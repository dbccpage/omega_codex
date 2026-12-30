import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem common_sq {n : ℕ} {β β' : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)}
    {L L' : List (Cl x)} (d : Dat β π L) (d' : Dat β' π' L')
    (S : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π i).Y) →ₗ[ℂ] (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π' i).Y))
    (hS : ∀ f ∈ ParabolicInducedSpace β π 0, S f ∈ ParabolicInducedSpace β' π' 0) (he : ∀ g, ∀ f ∈ ParabolicInducedSpace β π 0, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f))
    (h0 : ∃ f ∈ ParabolicInducedSpace β π 0, S f ≠ 0) : ∃ J, ClassSubquotientOfProduct J L ∧ ClassSubquotientOfProduct J L' := by
  have hP := AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0
  have hP' := AutomorphicComparison.rightInvariant_parabolicInducedSpace β' π' 0
  let A' : Submodule ℂ (ParabolicInducedSpace β' π' 0) := ((ParabolicInducedSpace β π 0).map S).comap (ParabolicInducedSpace β' π' 0).subtype
  have inv : LocalHarmonicAnalysis.Jac.Inv hP'.rep A' := by
    rintro g ⟨f, hf⟩ ⟨f0, hf0, e⟩
    exact ⟨SymplecticTransfer.rt g f0, hP g f0 hf0, by rw [he g f0 hf0, e]; rfl⟩
  have ne : A' ≠ ⊥ := by
    obtain ⟨f, hf, h⟩ := h0
    exact (Submodule.ne_bot_iff _).2 ⟨⟨S f, hS f hf⟩, ⟨f, hf, rfl⟩, fun e => h (congrArg Subtype.val e)⟩
  obtain ⟨ρ, g, T, eT, iT, mT⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sub_irr (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.admissible_IX_of_good d'.1) inv ne
  have emb : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace β' π' 0) ρ := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of hP').2 ⟨T, eT, iT⟩
  refine ⟨cl ρ, ?_, LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq ⟨_, ρ, β', π', g, rfl, d', emb⟩⟩
  let U : ρ.Y →ₗ[ℂ] (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π' i).Y) := (ParabolicInducedSpace β' π' 0).subtype ∘ₗ T
  have iU : Function.Injective U := (ParabolicInducedSpace β' π' 0).subtype_injective.comp iT
  have eU : ∀ g y, U (ρ.π g y) = SymplecticTransfer.rt g (U y) := fun g y => congrArg Subtype.val (eT g y trivial)
  let A : Submodule ℂ (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π i).Y) :=
    ParabolicInducedSpace β π 0 ⊓ (LinearMap.range U).comap S
  have hA : SymplecticTransfer.IsRightInvariantSpace A := by
    rintro h f ⟨hf, y, hy⟩
    exact ⟨hP h f hf, ρ.π h y, by rw [eU, hy, he h f hf]⟩
  let E := LinearEquiv.ofInjective U iU
  let T0 : A →ₗ[ℂ] ρ.Y := E.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range U) (S ∘ₗ A.subtype) fun f => f.2.2
  have kT0 : ∀ f : A, U (T0 f) = S f := fun f => by
    have := congrArg Subtype.val (E.apply_symm_apply ⟨S f, f.2.2⟩)
    exact this
  have q : Quo A ρ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.quo_of hA (T := T0) (fun h f _ => iU (by
      rw [kT0, eU, kT0]; exact he h f.1 f.2.1)) (by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f0, hf0, e0⟩ := mT y
    refine ⟨⟨f0, hf0, y, e0.symm⟩, trivial, iU ?_⟩
    rw [kT0]; exact e0)
  exact ⟨_, ρ, β, π, g, rfl, d, A, inf_le_left, hA, q⟩
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem exists_unlinked_segments_of_generic (G : GoodPsi x ψ) {a : Cl x} (h : 0 < dm a) (p : IsGenericClass ψ a) :
    ∃ l : List (Sg x), IsUnlinkedSegmentList l ∧ ClassEmbedsInProduct a (l.map (Q ψ)) ∧ IsQuotientOfProduct₂ a (l.map (Q ψ)) := by
  obtain ⟨g, e⟩ := BaseChangeAndInduction.out_good h
  have w : Generic a.out.2 ψ := (BaseChangeAndInduction.generic_class_iff_generic g).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact p)
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_holds x _ a.out.2 ψ (e ▸ h) g G w
  obtain ⟨l, o, d⟩ := LocalHarmonicAnalysis.ClassTwistDual.exists_unlinked_list_of_isQ (LocalHarmonicAnalysis.ClassTwistDual.hy G) q u
  have c : cl (AutomorphicRepresentationsGL.parabolicProduct β π) = a := (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i).trans (LocalHarmonicAnalysis.LinkedSegments.cl_out a)
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i).symm g
  refine ⟨l, o, ⟨_, AutomorphicRepresentationsGL.parabolicProduct β π, β, π, gX, c, d, ?_⟩, ⟨_, AutomorphicRepresentationsGL.parabolicProduct β π, β, π, gX, c, d,
    AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩⟩
  exact (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨LinearMap.id, fun _ _ _ => rfl, Function.injective_id⟩

def cen (p : Sg x) : ℝ := LocalHarmonicAnalysis.ClassTwistDual.ex p.1 - p.2 / 2

theorem one_le_centre_sub {p q : Sg x} (hq : LocalHarmonicAnalysis.ClassTwistDual.Cu q.1) (h : LocalHarmonicAnalysis.ClassTwistDual.SegmentPrecedes₂ p q) : 1 ≤ cen q - cen p := by
  obtain ⟨m, m1, -, m3, e⟩ := h
  have k : LocalHarmonicAnalysis.ClassTwistDual.ex p.1 = LocalHarmonicAnalysis.ClassTwistDual.ex q.1 - m := by rw [e, LocalHarmonicAnalysis.ClassTwistDual.ex_tw hq]; ring
  have m3' : (q.2 : ℝ) + 1 ≤ m + p.2 := by exact_mod_cast m3
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  simp only [cen, k]
  rcases le_total (p.2 : ℝ) q.2 with c | c <;> linarith

theorem unlinked_of_abs_centre_sub_lt_one {p q : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) (hq : LocalHarmonicAnalysis.ClassTwistDual.Cu q.1) (h : |cen p - cen q| < 1) : Un p q := by
  rw [abs_lt] at h
  exact ⟨fun c => by have := one_le_centre_sub hq c; linarith, fun c => by have := one_le_centre_sub hp c; linarith⟩
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem exponent_eq_normalizedExponent {a : Cl x} (h : 0 < dm a) : LocalHarmonicAnalysis.ClassTwistDual.ex a = LocalHarmonicAnalysis.GeometricLemma.nx a := by
  obtain ⟨n, ne, ρ, g, rfl⟩ := LocalHarmonicAnalysis.GeometricLemma.rep' h
  exact LocalHarmonicAnalysis.ClassTwistDual.ex_eq g h (LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 (LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl g))

theorem realTwist_eq (a : Cl x) (t : ℝ) : LocalHarmonicAnalysis.ClassTwistDual.twistClass a t = LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass a t := rfl

theorem segmentClass_discrete_and_exponent (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) :
    LocalHarmonicAnalysis.GeometricLemma.IsSegmentClass (Q ψ p) ∧ LocalHarmonicAnalysis.GeometricLemma.nx (Q ψ p) = cen p := by
  obtain ⟨m, σ0, s0, e0⟩ := hp
  set t0 : ℝ := -(p.2 / 2 : ℝ)
  have s : SC (σ0.tw t0) := AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw s0 _
  obtain ⟨Δ, hΔ⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := p.2) s rfl
  obtain ⟨a, -, g, -⟩ := LocalHarmonicAnalysis.ClassTwistDual.seg_cl H.G hΔ
  have top : twistClass (cl (σ0.tw t0)) (p.2 / 2) = p.1 := by
    rw [← LocalHarmonicAnalysis.ClassTwistDual.twistClass_cl, LocalHarmonicAnalysis.ClassTwistDual.twistClass_twistClass, show t0 + p.2 / 2 = 0 by simp [t0], LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero, e0]
  rw [top] at a
  have hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1 := ⟨m, σ0, s0, e0⟩
  have e : cl Δ = Q ψ p := LocalHarmonicAnalysis.ClassTwistDual.Q_eq H hp g (LocalHarmonicAnalysis.ClassTwistDual.sup_eq a.sq (LocalHarmonicAnalysis.ClassTwistDual.cus_dsc hp))
  have sg : LocalHarmonicAnalysis.GeometricLemma.IsSegmentClassOf (Q ψ p) (cl (σ0.tw t0)) p.2 := ⟨_, _, Δ, _, hΔ, e, rfl⟩
  refine ⟨⟨_, _, sg⟩, ?_⟩
  rw [sg.nx, cen, ← LocalHarmonicAnalysis.ClassTwistDual.twistClass_cl, realTwist_eq, LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add (LocalHarmonicAnalysis.LinkedSegments.Cu.pos ⟨m, σ0, s0, rfl⟩),
    ← exponent_eq_normalizedExponent (LocalHarmonicAnalysis.LinkedSegments.Cu.pos ⟨m, σ0, s0, rfl⟩), e0]
  simp [t0]; ring

theorem segmentClass_twistedDiscreteSeries (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (e : cl ρ = Q ψ p) : InD ρ (cen p) := by
  obtain ⟨⟨c, k, sg⟩, nx⟩ := segmentClass_discrete_and_exponent H hp
  obtain ⟨_, _, Δ, σ, hs, -, rfl⟩ := id sg
  have := LocalHarmonicAnalysis.GeometricLemma.IsSegmentClassOf.any hs.1 (e ▸ sg)
  obtain ⟨t, ht⟩ := (LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ x ι ρ ‹_› g).2 ⟨⟨_, σ, k, hs.1⟩, this⟩
  have := (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ ht).2
  rw [e, nx] at this
  exact this ▸ ht
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem exists_segments_sorted_by_centre (G : GoodPsi x ψ) (D : Multiset (Cl x)) (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) :
    ∃ (sg : Cl x → List (Sg x)) (ps : List (Sg x)), (∀ a ∈ D, IsUnlinkedSegmentList (sg a) ∧ ClassEmbedsInProduct a ((sg a).map (Q ψ)) ∧
      IsQuotientOfProduct₂ a ((sg a).map (Q ψ))) ∧ (ps : Multiset (Sg x)) = D.bind (fun a => (sg a : Multiset (Sg x))) ∧
      ps.Pairwise (fun p q => cen q ≤ cen p) := by
  choose! sg h using fun a (ha : a ∈ D) => exists_unlinked_segments_of_generic G (hD a ha).1 (hD a ha).2
  let M := D.bind (fun a => (sg a : Multiset (Sg x)))
  let le : Sg x → Sg x → Bool := fun p q => decide (cen q ≤ cen p)
  refine ⟨sg, M.toList.mergeSort le, h, ?_, ?_⟩
  · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
  · have := List.pairwise_mergeSort (le := le) (fun a b c h h' => by
        simp only [le, decide_eq_true_eq] at *; linarith) (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) M.toList
    exact this.imp fun h => by simpa [le] using h

theorem cuspidal_of_mem_segments {D : Multiset (Cl x)} {sg : Cl x → List (Sg x)} (h : ∀ a ∈ D, IsUnlinkedSegmentList (sg a)) {ps : List (Sg x)}
    (e : (ps : Multiset (Sg x)) = D.bind (fun a => (sg a : Multiset (Sg x)))) : ∀ p ∈ ps, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1 := by
  intro p hp
  have : p ∈ D.bind (fun a => (sg a : Multiset (Sg x))) := e ▸ hp
  obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 this
  exact (h a ha).1 p hp

theorem loc_fam (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {n : ℕ} (ps : List (Sg x)) (hc : ∀ p ∈ ps, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1)
    (hn : ((ps.map (Q ψ)).map dm).sum = n) :
    ∃ (f : SymplecticTransfer.Fam n x.v) (c : Fin f.β.r → Sg x), List.ofFn c = ps ∧
      Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) (ps.map (Q ψ)) := by
  have pos : ∀ a ∈ ps.map (Q ψ), 0 < dm a := by
    simp only [List.mem_map]; rintro _ ⟨p, hp, rfl⟩
    exact (segmentClass_discrete_and_exponent H (hc p hp)).1.pos
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat pos hn
  obtain ⟨c, hc', e⟩ := d.fn
  have hci : ∀ i, LocalHarmonicAnalysis.ClassTwistDual.Cu (c i).1 := fun i => hc _ (hc' ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
  have := fun i => @segmentClass_twistedDiscreteSeries x ψ H (c i) (hci i) (β.B i) _ _ (AutomorphicRepresentationsGL.Lc.ne_B β i) (π i) (d.1 i) (e i)
  choose δ hδ using this
  refine ⟨⟨β, δ⟩, c, hc', fun i => AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _, ?_⟩
  rw [← hc', List.map_ofFn]
  exact congrArg _ (funext fun i => ((LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (hδ i)).symm.trans (e i)))
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
variable {x : Pt} {ψ : AddChar x.K Circle}

def wm {n : ℕ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (Λ : (GLv (Fin n) x.v → Y) →ₗ[ℂ] ℂ) :
    (GLv (Fin n) x.v → Y) →ₗ[ℂ] (GLv (Fin n) x.v → ℂ) where
  toFun ξ a := Λ (SymplecticTransfer.rt a ξ)
  map_add' ξ η := funext fun a => by
    show Λ (SymplecticTransfer.rt a (ξ + η)) = Λ (SymplecticTransfer.rt a ξ) + Λ (SymplecticTransfer.rt a η); rw [← map_add]; rfl
  map_smul' c ξ := funext fun a => by
    show Λ (SymplecticTransfer.rt a (c • ξ)) = c • Λ (SymplecticTransfer.rt a ξ); rw [← map_smul]; rfl

theorem wm_comm_right_translate {n : ℕ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (Λ : (GLv (Fin n) x.v → Y) →ₗ[ℂ] ℂ) (g ξ) :
    wm Λ (SymplecticTransfer.rt g ξ) = SymplecticTransfer.rt g (wm Λ ξ) :=
  funext fun a => congrArg Λ (funext fun h => by simp only [SymplecticTransfer.rt, mul_assoc])

theorem exists_whittaker_functional_map_ne_zero {n : ℕ} (f : SymplecticTransfer.Fam n x.v) (z) {X : Type} [AddCommGroup X] [Module ℂ X]
    {I : Set (GLv (Fin n) x.v → X)} {T} (hT : SymplecticTransfer.NzMap (f.FamilyWhittakerModel ψ z) I T) :
    ∃ Λ, f.IsWhittakerFunctional₂ ψ z Λ ∧ ∃ ξ ∈ f.InducedFamilySpace z, T (wm Λ ξ) ≠ 0 := by
  by_contra c
  push Not at c
  obtain ⟨W, hW, ne⟩ := hT.2.2
  refine ne ((Submodule.span_le (p := LinearMap.ker T)).2 ?_ hW)
  rintro _ ⟨Λ, hΛ, ξ, hξ, rfl⟩
  exact c Λ hΛ ξ hξ

theorem mem_tw {n : ℕ} {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ}
    {f : GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π' i).Y} :
    f ∈ ParabolicInducedSpace β' (fun i => (π' i).tw (zz i)) 0 ↔ f ∈ ParabolicInducedSpace β' π' zz := by rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact .rfl

theorem exists_common_subquotient_of_nonzero_map {n : ℕ} (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) {L : List (Cl x)}
    (dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) L)
    {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ} {L' : List (Cl x)}
    (d' : Dat β' (fun i => (π' i).tw (zz i)) L') {T} (hT : SymplecticTransfer.NzMap (f.FamilyWhittakerModel ψ z) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) :
    ∃ J, ClassSubquotientOfProduct J L ∧ ClassSubquotientOfProduct J L' := by
  obtain ⟨Λ, hΛ, ξ0, hξ0, ne⟩ := exists_whittaker_functional_map_ne_zero f z hT
  have mem : ∀ ξ ∈ ParabolicInducedSpace f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) 0, wm Λ ξ ∈ f.FamilyWhittakerModel ψ z := fun ξ hξ =>
    Submodule.subset_span ⟨Λ, hΛ, ξ, by rw [AutomorphicComparison.pi_eq, ← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact hξ, rfl⟩
  let S : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)).Y) →ₗ[ℂ]
      (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((π' i).tw (zz i)).Y) :=
    { toFun := fun ξ => T (wm Λ ξ)
      map_add' := fun a b => (congrArg T ((wm Λ).map_add a b)).trans (T.map_add _ _)
      map_smul' := fun c a => (congrArg T ((wm Λ).map_smul c a)).trans (T.map_smul _ _) }
  have eI : ParabolicInducedSpace β' (fun i => (π' i).tw (zz i)) 0 = ParabolicInducedSpace β' π' zz := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq _ _
  refine common_sq dat d' S (fun ξ hξ => ?_) (fun g ξ hξ => ?_) ⟨ξ0, ?_, ne⟩
  · exact mem_tw.2 (hT.1 _ (mem ξ hξ))
  · exact (congrArg T (wm_comm_right_translate Λ g ξ)).trans (hT.2.1 g _ (mem ξ hξ))
  · rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq, ← AutomorphicComparison.pi_eq]; exact hξ0

theorem QL_induced_of_nonzero_whittaker_map {n : ℕ} (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) {L : List (Cl x)}
    (dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) L)
    {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ}
    (gd : ∀ i, ((π' i).tw (zz i)).Good) (irr : IrrFn (ParabolicInducedSpace β' π' zz)) {T}
    (hT : SymplecticTransfer.NzMap (f.FamilyWhittakerModel ψ z) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) :
    IsQuotientOfProduct₂ (cl (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i))) L := by
  obtain ⟨Λ, hΛ, ξ0, hξ0, ne⟩ := exists_whittaker_functional_map_ne_zero f z hT
  set P := ParabolicInducedSpace f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) 0
  set I := ParabolicInducedSpace β' (fun i => (π' i).tw (zz i)) 0
  have hP : SymplecticTransfer.IsRightInvariantSpace P := AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _
  have mem : ∀ ξ ∈ P, wm Λ ξ ∈ f.FamilyWhittakerModel ψ z := fun ξ hξ =>
    Submodule.subset_span ⟨Λ, hΛ, ξ, by rw [AutomorphicComparison.pi_eq, ← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact hξ, rfl⟩
  let S : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)).Y) →ₗ[ℂ]
      (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((π' i).tw (zz i)).Y) :=
    { toFun := fun ξ => T (wm Λ ξ)
      map_add' := fun a b => (congrArg T ((wm Λ).map_add a b)).trans (T.map_add _ _)
      map_smul' := fun c a => (congrArg T ((wm Λ).map_smul c a)).trans (T.map_smul _ _) }
  have hS : ∀ ξ ∈ P, S ξ ∈ I := fun ξ hξ => mem_tw.2 (hT.1 _ (mem ξ hξ))
  have he : ∀ g, ∀ ξ ∈ P, S (SymplecticTransfer.rt g ξ) = SymplecticTransfer.rt g (S ξ) := fun g ξ hξ =>
    (congrArg T (wm_comm_right_translate Λ g ξ)).trans (hT.2.1 g _ (mem ξ hξ))
  rw [← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq] at irr
  have onto : P.map S = I := by
    refine (irr.2 _ (by rintro _ ⟨ξ, hξ, rfl⟩; exact hS ξ hξ)
      (by rintro h _ ⟨ξ, hξ, rfl⟩; exact ⟨SymplecticTransfer.rt h ξ, hP _ _ hξ, he h ξ hξ⟩)).resolve_left fun e => ne ?_
    have : S ξ0 ∈ P.map S := ⟨ξ0, by rw [AutomorphicComparison.pi_eq, ← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq] at hξ0; exact hξ0, rfl⟩
    rw [e] at this; exact this
  obtain ⟨gπ, hc⟩ := dat
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i)).Good := ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 irr⟩
  let p : P →ₗ[ℂ] (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i)).Y :=
    LinearMap.codRestrict I (S ∘ₗ P.subtype) fun ξ => hS ξ.1 ξ.2
  refine ⟨_, _, f.β, _, gX, rfl, ⟨gπ, hc⟩, AutomorphicComparison.quo_of hP p (fun y => ?_) fun g ξ => Subtype.ext (he g ξ.1 ξ.2)⟩
  obtain ⟨ξ, hξ, e⟩ : y.1 ∈ P.map S := onto ▸ y.2
  exact ⟨⟨ξ, hξ⟩, Subtype.ext e⟩

theorem spherical_of_nonzero_whittaker_map {n : ℕ} (G : GoodPsi x ψ) (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) (hU : f.Unr)
    (hz : Antitone fun i => (z i).re) {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ} {T}
    (hT : SymplecticTransfer.NzMap (f.FamilyWhittakerModel ψ z) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) (i) : (π' i).Sph := by
  obtain ⟨W, hW, W0, hK, -, hu, hs⟩ := LocalHarmonicAnalysis.Sph.e7Sph x.k n x.v ψ f z G.1 G.2 hU hz
  exact (UnitaryConverseTheorem.IsSphericalGenerator.loc_unr ⟨hW, W0, hK, hu, hs⟩ hT).2.2 i
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem Q_inj (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p q : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) (hq : LocalHarmonicAnalysis.ClassTwistDual.Cu q.1) (e : Q ψ p = Q ψ q) :
    p = q := by
  have s := (LocalHarmonicAnalysis.ClassTwistDual.Q_sup H hp).symm.trans ((congrArg LocalHarmonicAnalysis.ClassTwistDual.sup e).trans (LocalHarmonicAnalysis.ClassTwistDual.Q_sup H hq))
  have l : p.2 = q.2 := by
    have := congrArg Multiset.card s
    simpa [LocalHarmonicAnalysis.ClassTwistDual.dsc] using this
  have m1 : p.1 ∈ LocalHarmonicAnalysis.ClassTwistDual.dsc p.1 p.2 := LocalHarmonicAnalysis.ClassTwistDual.mem_dsc_iff.2 ⟨0, Nat.zero_le _, by simp [LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero]⟩
  have m2 : q.1 ∈ LocalHarmonicAnalysis.ClassTwistDual.dsc q.1 q.2 := LocalHarmonicAnalysis.ClassTwistDual.mem_dsc_iff.2 ⟨0, Nat.zero_le _, by simp [LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero]⟩
  have m1' : p.1 ∈ (LocalHarmonicAnalysis.ClassTwistDual.dsc q.1 q.2 : Multiset (Cl x)) := s ▸ Multiset.mem_coe.2 m1
  have m2' : q.1 ∈ (LocalHarmonicAnalysis.ClassTwistDual.dsc p.1 p.2 : Multiset (Cl x)) := s.symm ▸ Multiset.mem_coe.2 m2
  obtain ⟨i, -, hi⟩ := LocalHarmonicAnalysis.ClassTwistDual.mem_dsc_iff.1 (Multiset.mem_coe.1 m1')
  obtain ⟨j, -, hj⟩ := LocalHarmonicAnalysis.ClassTwistDual.mem_dsc_iff.1 (Multiset.mem_coe.1 m2')
  have ei := congrArg LocalHarmonicAnalysis.ClassTwistDual.ex hi
  have ej := congrArg LocalHarmonicAnalysis.ClassTwistDual.ex hj
  rw [LocalHarmonicAnalysis.ClassTwistDual.ex_tw hq] at ei
  rw [LocalHarmonicAnalysis.ClassTwistDual.ex_tw hp] at ej
  have : (i : ℝ) = 0 := by have := Nat.cast_nonneg (α := ℝ) i; have := Nat.cast_nonneg (α := ℝ) j; linarith
  rw [this, neg_zero, LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero] at hi
  exact Prod.ext hi l

theorem unlinked_segments_of_perm {l l' : List (Sg x)} (h : IsUnlinkedSegmentList l) (p : l.Perm l') : IsUnlinkedSegmentList l' :=
  ⟨fun a ha => h.1 a (p.symm.subset ha), (p.pairwise_iff fun u => LocalHarmonicAnalysis.ClassTwistDual.Un.symm u).1 h.2⟩

theorem unlinked_segments_reverse {l : List (Sg x)} (h : IsUnlinkedSegmentList l) : IsUnlinkedSegmentList l.reverse := unlinked_segments_of_perm h (List.reverse_perm l).symm

open scoped Classical in
def SegmentLeftInverse (ψ : AddChar x.K Circle) (c : Cl x) : Sg x :=
  if h : ∃ p : Sg x, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1 ∧ Q ψ p = c then h.choose else (c, 0)

theorem Qi_Q_eq_self_of_cuspidal (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) : SegmentLeftInverse ψ (Q ψ p) = p := by
  have h : ∃ q : Sg x, LocalHarmonicAnalysis.ClassTwistDual.Cu q.1 ∧ Q ψ q = Q ψ p := ⟨p, hp, rfl⟩
  rw [SegmentLeftInverse, dif_pos h]
  exact Q_inj H h.choose_spec.1 hp h.choose_spec.2

theorem perm_of_Q (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {l l' : List (Sg x)} (hl : ∀ p ∈ l, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1)
    (hl' : ∀ p ∈ l', LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) (h : (l.map (Q ψ)).Perm (l'.map (Q ψ))) : l.Perm l' := by
  have := h.map (SegmentLeftInverse ψ)
  rw [List.map_map, List.map_map] at this
  have e1 : l.map (SegmentLeftInverse ψ ∘ Q ψ) = l :=
    (List.map_congr_left (g := id) fun p hp => Qi_Q_eq_self_of_cuspidal H (hl p hp)).trans (List.map_id l)
  have e2 : l'.map (SegmentLeftInverse ψ ∘ Q ψ) = l' :=
    (List.map_congr_left (g := id) fun p hp => Qi_Q_eq_self_of_cuspidal H (hl' p hp)).trans (List.map_id l')
  rwa [e1, e2] at this

theorem sort_up (l : List (Sg x)) : ∃ l', l.Perm l' ∧ l'.Pairwise fun p q => cen p ≤ cen q := by
  let le : Sg x → Sg x → Bool := fun p q => decide (cen p ≤ cen q)
  refine ⟨l.mergeSort le, (List.mergeSort_perm _ _).symm, ?_⟩
  have := List.pairwise_mergeSort (le := le) (fun a b c h h' => by
      simp only [le, decide_eq_true_eq] at *; linarith) (fun a b => by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  exact this.imp fun h => by simpa [le] using h

theorem sd_of (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {l : List (Sg x)} (hc : ∀ p ∈ l, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1)
    (h : l.Pairwise fun p q => cen p ≤ cen q) : LocalHarmonicAnalysis.GeometricLemma.IsStandardList (l.map (Q ψ)) := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨p, hp, rfl⟩; exact (segmentClass_discrete_and_exponent H (hc p hp)).1
  · rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by
      rw [(segmentClass_discrete_and_exponent H (hc a ha)).2, (segmentClass_discrete_and_exponent H (hc b hb)).2]; exact hab) h

theorem generic_product_segments_perm (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {g : Cl x} {l l' : List (Sg x)} (o : IsUnlinkedSegmentList l) (e : ClassEmbedsInProduct g (l.map (Q ψ)))
    (gg : IsGenericClass ψ g) (p : l.Perm l') : ClassEmbedsInProduct g (l'.map (Q ψ)) := by
  have o' := unlinked_segments_of_perm o p
  have pos : ∀ a ∈ l'.map (Q ψ), 0 < dm a := by
    simp only [List.mem_map]; rintro _ ⟨q, hq, rfl⟩; exact LocalHarmonicAnalysis.ClassTwistDual.Q_pos H (o'.1 q hq)
  obtain ⟨φ, hφ⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product pos
  have gφ : IsGenericClass ψ φ := LocalHarmonicAnalysis.ClassTwistDual.generic_of_subquotient_unlinked H (LocalHarmonicAnalysis.ClassTwistDual.hn H _) o' le_rfl hφ.sq
  have : φ = g := LocalHarmonicAnalysis.ClassTwistDual.gu H gφ gg (by
    rw [LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp hφ.sq, LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp e.sq]
    exact ((p.map (Q ψ)).map LocalHarmonicAnalysis.ClassTwistDual.sup).sum_eq.symm)
  exact this ▸ hφ

theorem unlinked_of_generic_langlands_quotient (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {ps : List (Sg x)} (hc : ∀ p ∈ ps, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1)
    (hs : ps.Pairwise fun p q => cen q ≤ cen p) {g : Cl x} (q : IsQuotientOfProduct₂ g (ps.map (Q ψ))) (gg : IsGenericClass ψ g)
    (g0 : 0 < dm g) : IsUnlinkedSegmentList ps := by
  have sdr : LocalHarmonicAnalysis.GeometricLemma.IsStandardList (ps.map (Q ψ)).reverse := by
    rw [← List.map_reverse]
    exact sd_of H (fun p hp => hc p (List.mem_reverse.1 hp)) (List.pairwise_reverse.2 hs)
  have e1 : ClassEmbedsInProduct g (ps.map (Q ψ)).reverse := LocalHarmonicAnalysis.GeometricLemma.EL_reverse_of_QL_of_Sd LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ LocalHarmonicAnalysis.ClassTwistDual.comm_all sdr q
  obtain ⟨lg, og, eg, -⟩ := exists_unlinked_segments_of_generic H.G g0 gg
  obtain ⟨lg', pg, sg⟩ := sort_up lg
  have e2 := generic_product_segments_perm H og eg gg pg
  have sd2 := sd_of H (fun p hp => (unlinked_segments_of_perm og pg).1 p hp) sg
  have pe := LocalHarmonicAnalysis.GeometricLemma.sd_uniq LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ sdr sd2 e1 e2
  rw [← List.map_reverse] at pe
  have := perm_of_Q H (fun p hp => hc p (List.mem_reverse.1 hp)) (fun p hp => (unlinked_segments_of_perm og pg).1 p hp) pe
  exact unlinked_segments_of_perm (unlinked_segments_reverse (unlinked_segments_of_perm (unlinked_segments_of_perm og pg) this.symm)) (by rw [List.reverse_reverse])
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem flat_map_Q (sg : Cl x → List (Sg x)) (L : List (Cl x)) :
    (L.map fun a => (sg a).map (Q ψ)).flatten = (L.flatMap sg).map (Q ψ) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem perm_flat {D : Multiset (Cl x)} {sg : Cl x → List (Sg x)} {ps : List (Sg x)}
    (e : (ps : Multiset (Sg x)) = D.bind (fun a => (sg a : Multiset (Sg x)))) {L : List (Cl x)} (hL : (L : Multiset (Cl x)) = D) :
    ps.Perm (L.flatMap sg) := by
  rw [← Multiset.coe_eq_coe, e, ← hL, Multiset.coe_bind]

theorem irrM_of_unlinked_segments (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {D : Multiset (Cl x)} {sg : Cl x → List (Sg x)} {ps : List (Sg x)}
    (hD : ∀ a ∈ D, ClassEmbedsInProduct a ((sg a).map (Q ψ)))
    (e : (ps : Multiset (Sg x)) = D.bind (fun a => (sg a : Multiset (Sg x)))) (o : IsUnlinkedSegmentList ps) : BaseChangeAndInduction.IrrM ψ D := by
  intro L hL a hq
  have f2 : List.Forall₂ ClassEmbedsInProduct L (L.map fun a => (sg a).map (Q ψ)) := by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun c hc => hD c (hL ▸ Multiset.mem_coe.2 hc)
  have := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.stage f2 hq
  rw [flat_map_Q] at this
  have o' := unlinked_segments_of_perm o (perm_flat e hL)
  exact LocalHarmonicAnalysis.ClassTwistDual.generic_of_subquotient_unlinked H (LocalHarmonicAnalysis.ClassTwistDual.hn H _) o' le_rfl this

theorem irreducible_generic_of_unlinked_segments (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {n : ℕ} {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {L : List (Cl x)}
    (d : Dat β π L) {sg : Cl x → List (Sg x)} (hL : ∀ a ∈ L, ClassEmbedsInProduct a ((sg a).map (Q ψ)))
    (o : IsUnlinkedSegmentList (L.flatMap sg)) : IrrFn (ParabolicInducedSpace β π 0) ∧ IsGenericClass ψ (cl (AutomorphicRepresentationsGL.parabolicProduct β π)) := by
  have f2 : List.Forall₂ ClassEmbedsInProduct L (L.map fun a => (sg a).map (Q ψ)) := by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun c hc => hL c hc
  obtain ⟨γ, σ, dγ, le⟩ := d.stage f2
  rw [flat_map_Q] at dγ
  have ir : IrrFn (ParabolicInducedSpace γ σ 0) := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.2 (LocalHarmonicAnalysis.ClassTwistDual.isIrreducibleProduct_of_unlinked H o n γ σ dγ)
  have irr := (AutomorphicRepresentationsGL.Lc.EmbedsEquivariantly₂.irr (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0) (AutomorphicRepresentationsGL.Lc.ind_ne d.1) ir le).1
  refine ⟨irr, ?_⟩
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 irr⟩
  have q : IsQuotientOfProduct₂ (cl (AutomorphicRepresentationsGL.parabolicProduct β π)) L := ⟨_, _, β, π, gX, rfl, d,
    AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩
  have := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.stage f2 q.sq
  rw [flat_map_Q] at this
  exact LocalHarmonicAnalysis.ClassTwistDual.generic_of_subquotient_unlinked H (LocalHarmonicAnalysis.ClassTwistDual.hn H _) o le_rfl this
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem cuspidal_iff_cuspidal {c : Cl x} : LocalHarmonicAnalysis.ClassTwistDual.Cu c ↔ LocalHarmonicAnalysis.LinkedSegments.Cu c := Iff.rfl

theorem sup_supp {a : Cl x} (h : 0 < dm a) : LocalHarmonicAnalysis.ClassTwistDual.sup a = supp a := by
  obtain ⟨M, e, c⟩ := (LocalHarmonicAnalysis.ClassTwistDual.isIrreducibleClass_of_dim_pos h).cs
  rw [LocalHarmonicAnalysis.ClassTwistDual.sup_eq e.sq c, LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal e.sq fun a ha => c a ha]

theorem exists_exponent_of_supercuspidal {n : ℕ} {σ : Rp (GLv (Fin n) x.v)} (h : SC σ) : ∃ t, HasCentralExponent₄ σ t := by
  obtain ⟨e, he⟩ := LocalHarmonicAnalysis.DescendingProductExponents.essentiallySquareIntegrable_of_isSeg (AutomorphicRepresentationsGL.ZelevinskyClassification.seg_self h)
  exact ⟨e, fun ω c z => by simpa using AutomorphicRepresentationsGL.ZelevinskyClassification.d_cc h.2.1 c he z⟩

theorem ex_of_cc {c : Cl x} (h : 0 < dm c) {t : ℝ}
    (hb : ∀ u : x.Kˣ, ‖(BaseChangeAndInduction.cc c u : ℂ)‖ = ‖(u : x.K)‖ ^ (dm c * t)) : LocalHarmonicAnalysis.ClassTwistDual.ex c = t := by
  obtain ⟨n, ne, ρ, g, rfl⟩ := LocalHarmonicAnalysis.GeometricLemma.rep' h
  have cc := BaseChangeAndInduction.cc_spec g
  refine LocalHarmonicAnalysis.ClassTwistDual.ex_eq g h (LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 fun m => ?_)
  refine ⟨BaseChangeAndInduction.cc (cl ρ) (SymplecticTransfer.unif x.v ^ m), (congrArg _ (Units.ext (LocalHarmonicAnalysis.Jac.uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize SymplecticTransfer.unif x.v ^ m = u; simp [diagonal_apply]))).trans (cc _), ?_⟩
  rw [hb, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, SymplecticTransfer.norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ _).le]; simp
def _root_.BaseChangeAndInduction.UnitaryCuspSegmentsUnlinked : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k)
  (ψ : AddChar (ptV k v).K Circle), 0 < n → π.Unitary → GoodPsi (ptV k v) ψ → (π.loc v).Good → Generic (π.loc v) ψ →
  ∃ l : List (Sg (ptV k v)), IsUnlinkedSegmentList l ∧ ClassEmbedsInProduct (AutomorphicTensorProduct.localComponentClass π v) (l.map (Q ψ)) ∧ ∀ p ∈ l, |cen p| < 1 / 2

theorem exists_unlinked_segments_abs_centre_lt_half (E : RankinSelbergTheory.FiniteSegmentExponentBound) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k)
    {ψ : AddChar (ptV k v).K Circle} (hn : 0 < n) (hu : π.Unitary) (G : GoodPsi (ptV k v) ψ)
    (hg : (π.loc v).Good) (hw : Generic (π.loc v) ψ) :
    ∃ l : List (Sg (ptV k v)), IsUnlinkedSegmentList l ∧ ClassEmbedsInProduct (AutomorphicTensorProduct.localComponentClass π v) (l.map (Q ψ)) ∧ ∀ p ∈ l, |cen p| < 1 / 2 := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  obtain ⟨β, π', Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_holds (ptV k v) n (π.loc v) ψ hn hg G hw
  choose t ht using fun j => exists_exponent_of_supercuspidal (Δ j).sc
  have b := E k n π v β π' t hn hu (fun j => ⟨_, _, _, q j, ht j⟩) (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i)
  let pe : Fin β.r → Sg (ptV k v) := fun j => (twistClass (cl (Δ j).σ) ((Δ j).k / 2), (Δ j).k)
  have cu : ∀ j, LocalHarmonicAnalysis.ClassTwistDual.Cu (pe j).1 := fun j => LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ ⟨_, _, (Δ j).sc, rfl⟩
  have e : ∀ j, cl (π' j) = Q ψ (pe j) := fun j => by
    obtain ⟨a, -, b, -⟩ := LocalHarmonicAnalysis.ClassTwistDual.seg_cl H.G (q j)
    rw [AutomorphicRepresentationsGL.reindexToFin, LocalHarmonicAnalysis.ClassTwistDual.cl_rx'] at a b
    exact LocalHarmonicAnalysis.ClassTwistDual.Q_eq H (cu j) b (LocalHarmonicAnalysis.ClassTwistDual.sup_eq a.sq (LocalHarmonicAnalysis.ClassTwistDual.cus_dsc (cu j)))
  obtain ⟨l0, o0, d0⟩ := LocalHarmonicAnalysis.ClassTwistDual.exists_unlinked_list_of_isQ H q u
  have d : Dat β π' ((List.ofFn pe).map (Q ψ)) := ⟨d0.1, by rw [List.map_ofFn]; exact congrArg _ (funext e)⟩
  have pm : l0.Perm (List.ofFn pe) := perm_of_Q H (fun p hp => o0.1 p hp) (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact cu j) (by rw [← d0.2, ← d.2])
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β π').Good := LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i).symm hg
  refine ⟨List.ofFn pe, unlinked_segments_of_perm o0 pm, ⟨_, AutomorphicRepresentationsGL.parabolicProduct β π', β, π', gX, LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i, d,
    (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π' 0)).2 ⟨LinearMap.id, fun _ _ _ => rfl, Function.injective_id⟩⟩, ?_⟩
  intro p hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
  have : cen (pe j) = t j := by
    simp only [cen, pe]
    rw [LocalHarmonicAnalysis.ClassTwistDual.ex_tw ⟨_, _, (Δ j).sc, rfl⟩, LocalHarmonicAnalysis.ClassTwistDual.ex_eq (Δ j).sc.2.1 (LocalHarmonicAnalysis.LinkedSegments.Cu.pos ⟨_, _, (Δ j).sc, rfl⟩)
      (LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 (by simpa using LocalHarmonicAnalysis.DescendingProductExponents.CE_of_expo (Δ j).sc.2.1 (ht j)))]
    simp
  rw [this]; exact b j
end BaseChangeAndInduction.Cv
end
end
