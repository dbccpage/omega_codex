import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.CrystallinePoints
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.UniversalProperty
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.TopologicalGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

open IsLocalRing

def incl {E E' : PField p} (h : E ≤ E') : LocalLiftingRing.OE E →+* IntegerSubring₂ E' :=
  (LocalLiftingRing.OE E).subtype.codRestrict (IntegerSubring₂ E') fun o => by
    have m : (o : PadicAlgCl p) ∈ IntegerSubring₂ E := ringOfIntegers_eq_ints E ▸ o.2
    exact ⟨h m.1, m.2⟩

@[simp] theorem incl_val {E E' : PField p} (h : E ≤ E') (o : LocalLiftingRing.OE E) : ((incl h o : IntegerSubring₂ E') : PadicAlgCl p) = o := rfl

theorem incl_lam {E E' : PField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (o : LocalLiftingRing.OE E)
    (ho : ‖(o : PadicAlgCl p)‖ < 1) : incl h o ∈ maximalIdeal (IntegerSubring₂ E') :=
  (mem_maximalIdeal _).2 (IntegerSubring₂.not_isUnit.2 ho)

theorem toL_restrict_eq_on_fixingSubgroup {𝒦 : PField p} {n : ℕ} (V : PadicHodge.LRep p (n + 1)) :
    ∀ g ∈ 𝒦.fixingSubgroup, toL (fun s : 𝒦.fixingSubgroup => ((V s.1 : GL (Fin (n + 1)) (PadicAlgCl p)) : Mat n (PadicAlgCl p))) g = V g := by
  intro g hg
  have hu : IsUnit ((V g : GL (Fin (n + 1)) (PadicAlgCl p)) : Mat n (PadicAlgCl p)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (V g))
  ext i l
  simp only [toL, dif_pos hg, dif_pos hu]
  rfl

instance fixCompact (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : CompactSpace 𝒦.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed 𝒦).isCompact

section
variable {C : Const p} {w : ℕ} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb}
  {j : DworkFamily.St.Qb →+* PadicAlgCl p} {h : LocalLiftingRing.HodgeTateWeightFamily p} (hp : Presents 𝒦 k P j)
  (hd : ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
  {E : PField p} [FiniteDimensional ℚ_[p] E] {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep C.N R.R} {I : Ideal R.R}
  (hc : ArtinGalois.Loc.CrysRing E k P h R ρ I)
include hp hc

theorem exists_map {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
    [Finite (ResidueField T)] [Algebra (LocalLiftingRing.OE E) T]
    (hlam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) T o ∈ maximalIdeal T)
    {r : 𝒦.fixingSubgroup → Mat (2 * C.b) T} (hr : IsLift r) :
    ∃ F : R.R →+* T, (∀ o : LocalLiftingRing.OE E, F (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (LocalLiftingRing.OE E) T o) ∧
      ∀ s : 𝒦.fixingSubgroup, (ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map F = r s := by
  obtain ⟨σ, hom, cont, res, hσ⟩ := transfer hp hr
  obtain ⟨F, hF1, hF2⟩ := glue hc.univ hlam hom cont res
  refine ⟨F, hF1, fun s => ?_⟩
  have e := congrArg (fun g : GL (Fin C.N) T => (g : Matrix (Fin C.N) (Fin C.N) T)) (hF2 _ ((res_mem hp s.1).1 s.2))
  exact e.trans (hσ s)

theorem dom_map {E' : PField p} (hE' : E ≤ E') (B : Dom E') {ρ' : 𝒦.fixingSubgroup → Mat (2 * C.b) B.R}
    (hρ' : IsLift ρ') :
    ∃ F : R.R →+* B.R, (∀ o : LocalLiftingRing.OE E, F (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E') B.R (incl hE' o)) ∧
      ∀ s : 𝒦.fixingSubgroup, (ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map F = ρ' s := by
  have := B.fd
  let _ : Algebra (LocalLiftingRing.OE E) B.R := ((algebraMap (IntegerSubring₂ E') B.R).comp (incl hE')).toAlgebra
  exact exists_map hp hc (T := B.R) (fun o ho => (mem_maximalIdeal _).2 fun hu =>
    (mem_maximalIdeal _).1 (incl_lam hE' o ho) (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E') B.R) _ hu)) hρ'

omit hp in
theorem dom_pt {E' : PField p} (hE' : E ≤ E') {B : Dom E'} {F : R.R →+* B.R}
    (hF1 : ∀ o : LocalLiftingRing.OE E, F (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E') B.R (incl hE' o)) (b : B.Pt) :
    ∀ o : LocalLiftingRing.OE E, (b.f.comp F) (algebraMap (LocalLiftingRing.OE E) R.R o) = o := fun o => by
  rw [RingHom.comp_apply, hF1, b.lin]; rfl

omit [FiniteDimensional ℚ_[p] E] in
include hd in
theorem point_of_rep [FiniteDimensional ℚ_[p] E] (V : PadicHodge.LRep p C.N) (hV : IsCrys 𝒦 (hodge C w) V)
    (hL : IsLiftQ (fun s : 𝒦.fixingSubgroup => ((V s : GL (Fin C.N) (PadicAlgCl p)) : Mat (2 * C.b) (PadicAlgCl p)))) :
    ∃ x : R.R →+* PadicAlgCl p, (∀ o : LocalLiftingRing.OE E, x (algebraMap (LocalLiftingRing.OE E) R.R o) = o) ∧ I ≤ RingHom.ker x ∧
      ∀ s : 𝒦.fixingSubgroup, (ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map x = (V s.1 : Matrix (Fin C.N) (Fin C.N) (PadicAlgCl p)) := by
  obtain ⟨L, fdL, hLm⟩ := hL.finite
  let L' : PField p := L ⊔ E
  have hEL : E ≤ L' := le_sup_right
  have : FiniteDimensional ℚ_[p] L' := IntermediateField.finiteDimensional_sup L E
  obtain ⟨r, hr, hrv⟩ := hL.int (E := L') fun g i l => (le_sup_left : L ≤ L') (hLm g i l)
  let _ : Algebra (LocalLiftingRing.OE E) (IntegerSubring₂ L') := (incl hEL).toAlgebra
  obtain ⟨F, hF1, hF2⟩ := exists_map hp hc (T := IntegerSubring₂ L') (fun o ho => incl_lam hEL o ho) hr
  refine ⟨(IntegerSubring₂ L').subtype.comp F, fun o => ?_, ?_, fun s => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, hF1]; rfl
  · refine (pts_iff hp hd hc _ fun o => ?_).2 ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, hF1]; rfl
    · refine (isCrys_congr fun g hg => ?_).2 hV
      rw [← toL_restrict_eq_on_fixingSubgroup V g hg]
      congr 1
      funext s
      rw [RingHom.coe_comp, ← Matrix.map_map, hF2 s]
      exact hrv s
  · rw [RingHom.coe_comp, ← Matrix.map_map, hF2 s]; exact hrv s
omit [FiniteDimensional ℚ_[p] E] in
include hd in
theorem nonempty_kisinRing [FiniteDimensional ℚ_[p] E] (V : PadicHodge.LRep p C.N) (hV : IsCrys 𝒦 (hodge C w) V)
    (hL : IsLiftQ (fun s : 𝒦.fixingSubgroup => ((V s : GL (Fin C.N) (PadicAlgCl p)) : Mat (2 * C.b) (PadicAlgCl p)))) :
    Nonempty (KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E) := by
  obtain ⟨x₀, -, hI₀, -⟩ := point_of_rep hp hd hc V hV hL
  have hI : I ≠ ⊤ := fun e => by
    have h1 : (1 : R.R) ∈ RingHom.ker x₀ := hI₀ (e ▸ Submodule.mem_top)
    simp at h1
  letI := qAlg R I
  haveI := quotient_isCNL R I hI
  haveI := q_loc R I hI
  haveI := q_fin R I hI
  have hmax := q_max R I hI
  haveI hmk : IsLocalHom (Ideal.Quotient.mk I) := ⟨fun a ha => by
    by_contra hna
    have : Ideal.Quotient.mk I a ∈ maximalIdeal (R.R ⧸ I) := hmax ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hna)
    exact (mem_maximalIdeal _).1 this ha⟩
  have hpt : ∀ x : R.R ⧸ I →ₐ[IntegerSubring₂ E] PadicAlgCl p, ∀ o : LocalLiftingRing.OE E,
      (x.toRingHom.comp (Ideal.Quotient.mk I)) (algebraMap (LocalLiftingRing.OE E) R.R o) = o := fun x o => by
    have e := x.commutes ((integersRingEquiv₂ E).symm o)
    rw [qAlg_apply, RingEquiv.apply_symm_apply] at e
    exact e
  refine ⟨{ R := R.R ⧸ I
            ρ := fun s => ((ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map (Ideal.Quotient.mk I) : Mat (2 * C.b) (R.R ⧸ I))
            lift := isLift_res hp hc.univ.1 (Ideal.Quotient.mk I)
            reduced := hc.quot.red
            flat := ?_
            gen := ?_
            crys := ?_
            ofRep := ?_
            univ := ?_
            closed := ?_ }⟩
  · intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hc.quot.tf r hr)
  · intro a n
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, hq, hrq⟩ := gen_R hc.univ r n
    refine ⟨Ideal.Quotient.mk I q, ?_, ?_⟩
    · clear hrq
      induction hq using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨g, hg, i, l, rfl⟩ := hx
        obtain ⟨s, hs, rfl⟩ := res_onto hp hg
        exact Algebra.subset_adjoin ⟨⟨s, hs⟩, i, l, rfl⟩
      | algebraMap o =>
        have e : Ideal.Quotient.mk I (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E) (R.R ⧸ I) ((integersRingEquiv₂ E).symm o) := by
          rw [qAlg_apply, RingEquiv.apply_symm_apply]
        rw [e]; exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · rw [← map_sub, hmax, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hrq
  · intro f
    have e := (pts_iff hp hd hc (f.toRingHom.comp (Ideal.Quotient.mk I)) (hpt f)).1 (fun i hi => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hi])
    convert e using 3
    rw [Matrix.map_map]; rfl
  · intro V' hV' hL'
    obtain ⟨x, hx, hIx, hxV⟩ := point_of_rep hp hd hc V' hV' hL'
    refine ⟨{ toRingHom := Ideal.Quotient.lift I x (fun a ha => RingHom.mem_ker.1 (hIx ha)), commutes' := fun a => ?_ }, fun s => ?_⟩
    · show Ideal.Quotient.lift I x (fun a ha => RingHom.mem_ker.1 (hIx ha)) (@algebraMap _ _ _ _ (qAlg R I) a) = _
      rw [qAlg_apply]; exact (Ideal.Quotient.lift_mk _ _ _).trans (hx _)
    · rw [← hxV s, Matrix.map_map]; rfl
  · intro E' hE' B ρ' hρ' hcr
    obtain ⟨F, hF1, hF2⟩ := dom_map hp hc hE' B hρ'
    have ptE : ∀ b : B.Pt, (fun s : 𝒦.fixingSubgroup =>
        ((ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map (b.f.comp F) : Mat (2 * C.b) (PadicAlgCl p))) = pt ρ' b :=
      fun b => funext fun s => by rw [RingHom.coe_comp, ← Matrix.map_map, hF2 s]; rfl
    have hFI : ∀ i ∈ I, F i = 0 := fun i hi => Dom.dense B (F i) fun b _ =>
      (pts_iff hp hd hc (b.f.comp F) (dom_pt hc hE' hF1 b)).2 (by rw [ptE b]; exact hcr b) hi
    refine ⟨Ideal.Quotient.lift I F hFI, fun a a' e => ?_, fun s => ?_⟩
    · rw [qAlg_apply]
      refine (Ideal.Quotient.lift_mk _ _ _).trans ((hF1 _).trans (congrArg _ (Subtype.ext ?_)))
      exact e
    · rw [← hF2 s, Matrix.map_map]; rfl
  · intro E' hE' B ρ' hρ' hden b
    obtain ⟨F, hF1, hF2⟩ := dom_map hp hc hE' B hρ'
    have ptE : ∀ b : B.Pt, (fun s : 𝒦.fixingSubgroup =>
        ((ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map (b.f.comp F) : Mat (2 * C.b) (PadicAlgCl p))) = pt ρ' b :=
      fun b => funext fun s => by rw [RingHom.coe_comp, ← Matrix.map_map, hF2 s]; rfl
    have hFI : ∀ i ∈ I, F i = 0 := fun i hi => hden (F i) fun b hb =>
      (pts_iff hp hd hc (b.f.comp F) (dom_pt hc hE' hF1 b)).2 (by rw [ptE b]; exact hb) hi
    rw [← ptE b]
    exact (pts_iff hp hd hc (b.f.comp F) (dom_pt hc hE' hF1 b)).1 fun i hi => by
      rw [RingHom.mem_ker, RingHom.comp_apply, hFI i hi, map_zero]
end

theorem main : ST.kisinRingSmoothGenericFibre (p := p) := by
  intro C w 𝒦 k P j h h𝒦 hp hd V hV hL
  obtain ⟨E₀, fd₀, lg₀⟩ := exists_large (p := p) k P hp.1.1
  refine ⟨E₀, fd₀, fun E hE fdE => ?_⟩
  obtain ⟨⟨R, ρ, I, hc⟩, -⟩ := ArtinGalois.Loc.kisinCrystallineLiftingRings_holds p C.N k P h E hp.1 fdE (large_mono hE lg₀)
  exact nonempty_kisinRing hp hd hc V hV hL

end ArtinAllFieldsProofs.CrystallineLiftingRing
