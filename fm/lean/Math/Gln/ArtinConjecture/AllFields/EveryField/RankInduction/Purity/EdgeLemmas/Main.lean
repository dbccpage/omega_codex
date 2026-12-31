import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Geometry
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.FrameComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Pure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Word
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.VanishingAboveTop
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

open Sh.OperatorProjectors (Eqv)
theorem eqv_htpy {κ : Type*} {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (e : HomotopyEquiv Y Y') {a : κ → (Y ⟶ Y)} {c : κ → (Y' ⟶ Y')} (h : ∀ k, ArtinAllFields.OperatorCalculus.Htpy (a k ≫ e.hom) (e.hom ≫ c k)) (j) :
    Eqv (fun k => MC.GeneralisedEigenspace₂.hm j (a k)) fun k => (HomologicalComplex.homologyMap (c k) j).hom := ⟨(e.toHomologyIso j).toLinearEquiv, fun k x => by
  have := congrArg (·.hom x) ((h k).some.homologyMap_eq j)
  simp only [HomologicalComplex.homologyMap_comp] at this; exact this⟩

section
variable {B : Type} [CommRing B] {Q Q' : ℕ → Type} [∀ j, CommRing (Q j)] [∀ j, Algebra ℤ_[p] (Q j)] [∀ j, CommRing (Q' j)] [∀ j, Algebra ℤ_[p] (Q' j)] (𝔫 : Sh.Num D.K)
theorem eqv_point (x : Sh.StageRingProduct Q →+* B) (φ : B →+* R) (y : Sh.Datum n (Sh.StageRingProduct Q) S) (𝒜 j) :
    Eqv (fun T => Sh.OperatorProjectors.hm φ j (𝔫.patchedOperatorEnd x 𝒜 T y)) fun T => (HomologicalComplex.homologyMap (𝔫.patchedOperatorEnd (φ.comp x) 𝒜 T y) j).hom := Sh.OperatorProjectors.eqv_nat j (Sh.nonempty_patF_comp_tens_iso x φ).some _
theorem push_hecke (φ : ∀ i : StageIndex₂, Q i.1 →+* Q' i.1) (v k) : 𝔫.push S φ (𝔫.hecke n S Q v k) = 𝔫.hecke n S Q' v k := funext fun i => by
  by_cases h : 𝔫.pl v i.2 ∈ 𝔫.lev S i.2
  · simpa only [Sh.Num.push, Sh.Num.hecke, Sh.Oper.hecke, if_pos h, map_zero] using Sh.Oper.push_algebraMap (N := n) (X := 𝔫.X) (S := 𝔫.lev S i.2) (φ i) le_rfl 0
  · exact Sh.Oper.push_hecke (φ i) le_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ h _
end

theorem lift_hecke (Z) (i : HIx S) : lift ν (hkP Z i).1 = 𝔱.𝔫.hecke _ S _ i.1.1.1 i.2 := push_hecke ..

theorem eqv_frame (dp : S.IsDeep) {g : 𝕋 (OO W) D.K n →+* R} {f : OO ν.Λ →+* R} (ov : ∀ a, f (ν.oo a) = g ((𝔱.fr n S).ι a)) (Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫))
    (un : IsUnit (f (p * Sh.lim _ ν.y.st.disc))) (j) :
    Eqv (fun T : (𝔱.fr n S).polys Z => Sh.OperatorProjectors.hm f j (𝔱.𝔫.patchedOperatorEnd (Sh.lim ν.Λ) ⊥ (lift ν T.1) ν.y.st)) fun T => MC.GeneralisedEigenspace₂.hm j (opP Z g T) := by
  obtain ⟨e, h⟩ := ν.equiv_ord dp (f := f) (g := g) (RingHom.ext ov) (by rwa [map_mul, map_natCast] at un)
  exact .trans ((eqv_point 𝔱.𝔫 (Sh.lim ν.Λ) f ν.y.st ⊥ j).imp fun _ c T => c (lift ν T.1)) (eqv_htpy e (fun T : (𝔱.fr n S).polys Z => h T.1) j).symm

theorem act_rename_id_eq_zero {B H : Type} {ι κ : Type*} [CommRing B] [AddCommGroup H] [Module R H] {φ : B →+* R} {t : κ → Module.End R H} {τ : ι → κ} {t' w} (z : Sh.OperatorProjectors.act φ t' w = 0)
    (e : ∀ i, t (τ i) = t' i) : Sh.OperatorProjectors.act φ t (freeAlgebraRenameMap (.id B) τ w) = 0 := by rwa [act_rename₂, RingHom.comp_id, funext e]
theorem evalAt_rename_notMem_ker {B G L : Type} {ι κ : Type*} [CommRing B] [CommRing G] [CommRing L] {f : R →+* B} {γ : B →+* G} {q : G →+* L} {t : κ → G} {τ : ι → κ} {t' : ι → L} {w}
    (ne : evalAt ((q.comp γ).comp f) t' w ≠ 0) (e : ∀ i, q (t (τ i)) = t' i) : evalAt (γ.comp f) t (freeAlgebraRenameMap (.id R) τ w) ∉ RingHom.ker q := by
  rw [evalAt_rename₂]; exact (map_evalAt (φ := γ.comp f) (φ' := (q.comp γ).comp f) q (fun _ => rfl) e w).trans_ne ne

omit [Algebra ℤ_[p] W] in
theorem eqn_zero_condition [Algebra W R] {P : Loc D.K n R} {Z r} (h : Cond.Eqn W { zero := Z } P r) : (zer D b Z).Eqn W P r := by
  cases h <;> first | contradiction | (constructor <;> assumption) | exact .cut _ _ _ _ ‹_›

namespace Site
variable [Module.Finite W₀ W] (σ : Site 𝒪 𝔰 ν)
theorem hat₀_eq (e) : (Pat.real 𝒪.κ).toEnds.hat₀ e σ.x = (Pat.real 𝒪.κ).toEnds.hat e σ.x := by
  rw [Ends.hat₀, (Ideal.map_eq_bot_iff_le_ker σ.x).2 fun a m => (congrArg σ.f (σ.atSeed.tf m)).trans (map_zero _), sup_bot_eq]

variable (s : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S)
include s U
theorem pure_le {I : Ideal σ.B} (l : 𝒪.Th.sheet σ.x ≤ I) (w : σ.f (wOf ν) ∈ I) : (I.map σ.γ).comap σ.γ ≤ I :=
  (σ.pure s U I).trans (sup_le (sup_le le_rfl l) ((Ideal.span_singleton_le_iff_mem _).2 w))

theorem branch_w {m} (lt : m < n) (e) : ¬ Sh.PatchedCrossing.LeAt ((σ.I b {m}).comap σ.γ) (𝒪.Th.sheet σ.x) ((Pat.real 𝒪.κ).toEnds.hat e σ.x ⊔ .span {σ.f (wOf ν)}) := fun h => by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B, _, _, q, γ, su, eγ, w, fl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : σ.B →+* B) (γ : B →+* σ.G), Function.Surjective q ∧ γ.comp q = σ.γ ∧ q (σ.f (wOf ν)) = 0 ∧
      ((q.comp σ.f).comp (Ideal.Quotient.lift _ σ.δ σ.atSeed.tf)).Flat := by
    let γ := Ideal.Quotient.lift _ σ.γ ((Ideal.span_singleton_le_iff_mem (RingHom.ker σ.γ)).2 σ.γ_w)
    have := γ.domain_nontrivial
    have su := Ideal.Quotient.mk_surjective (I := .span {σ.f (wOf ν)})
    exact ⟨_, _, isCNL_of_surjective_of_nontrivial _ su, _, γ, su, rfl, Ideal.Quotient.mk_singleton_self _, σ.flat_w⟩
  have nr := σ.near.map_finite (.of_surjective q su)
  have sh := (𝒪.real.partI.atLevel σ.chain.large _).sheet_map _ _ σ.near nr
  have := σ.prime s U {m}
  refine Sh.PatchedCrossing.branch 𝒪.real σ.chain.large nr (fun a m => (congrArg (q.comp σ.f) (σ.atSeed.tf m)).trans (map_zero _))
    ((congrArg RingHom.Flat (Ideal.Quotient.ringHom_ext (by rfl))).mp fl) e (Nat.le_of_lt_succ lt) (fun _ J ne => le_trans ?_ Ideal.le_radical) ((σ.I b {m}).comap γ) ?_ ?_
  · rw [sh, Sh.PatchedCrossing.edge, Sh.PatchedCrossing.fam_map _ q, Sh.PatchedCrossing.fam_map _ q, ← Ideal.map_sup, Ideal.map_le_iff_le_comap]
    exact le_trans (σ.edge_le lt (σ.fam_le.1 ((le_sup_right.trans Ideal.le_comap_map).trans Ideal.le_comap_map) ⟨m, lt⟩ ne.symm))
      (σ.pure_le s U (le_sup_left.trans Ideal.le_comap_map) (Ideal.ker_le_comap q w))
  · rw [sh, Sh.PatchedCrossing.edge, Sh.PatchedCrossing.fam_map _ q, ← Ideal.map_sup, Ideal.map_le_iff_le_comap, Ideal.comap_comap, eγ]
    exact sup_le (σ.on.trans (Ideal.ker_le_comap _)) (σ.edge_le lt ((σ.t_mem s U _).2 rfl))
  · rw [← eγ, ← Ideal.comap_comap] at h
    rw [sh, Sh.PatchedCrossing.hat₀_map 𝒪.real σ.chain.large σ.near nr, σ.hat₀_eq]
    exact h.map.trans (.of_le (Ideal.map_le_of_le_comap (sup_le Ideal.le_comap_map ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.ker_le_comap q w)))))

theorem branch {m} (lt : m < n) (e) : ¬ Sh.PatchedCrossing.LeAt ((σ.I b {m}).comap σ.γ) (𝒪.Th.sheet σ.x) ((Pat.real 𝒪.κ).toEnds.hat e σ.x) := fun h =>
  have := σ.prime s U {m}
  σ.branch_w s U lt e (h.trans (.of_le le_sup_left))

theorem exists_th (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (RankInduction₂.hecke (Cond.locus {} 𝔶 S))) (𝔞 : LevelAlphabet 𝔱 S) : ∃ θ : (𝔱.fr n S).polys (𝔞.set n) →+* σ.G, IsTh (Cond.locus {} 𝔶 S) σ.u θ :=
  have := (σ.domain s U).1
  EdgeLemmas.exists_th σ.chain.deep (U.nice (U.at_of_std nil_std)).ge line (Set.forall_mem_range.2 (𝔞.letter n))
    (U.regAt (U.at_of_std nil_std) (nice s U nil_std ((sheet_le_all _).trans (s.zero_condition_all_le ∅)))) (σ.domain s U).2 σ.unit

theorem disc_notMem (Z) : σ.γ (σ.f (p * Sh.lim _ ν.y.st.disc)) ∉ σ.I b Z := by
  rw [map_mul, map_mul, map_natCast, map_natCast]; exact mt (Ideal.mul_unit_mem_iff_mem _ (σ.disc.map σ.γ)).1 (σ.p_notMem s U Z)

theorem exists_point (Z) : ∃ (L : Type) (_ : Field L) (q : σ.G →+* L), RingHom.ker q = σ.I b Z :=
  have := σ.prime s U Z
  ⟨(σ.I b Z).ResidueField, inferInstance, _, Ideal.ker_algebraMap_residueField _⟩

theorem exists_edge {m} (lt : m < n) : ∃ u, σ.γ (σ.f u) ∉ σ.I b {m} ∧ EdgeOfAnyRank (m + 1) (n - m) (Sh.lim ν.Λ) u ν.y.st := by
  obtain ⟨L, _, q, k⟩ := σ.exists_point s U {m}
  have h := σ.atSeed
  rw [← k]
  exact EdgeOfAnyRank.of_point (by omega) (by omega) (by omega) h.ok h.large.1 h.lim h.nb ((q.comp σ.γ).comp σ.f) (fun e => σ.disc_notMem s U _ (k.le e))
    fun J c => σ.faces s U (by rw [← k]; exact h.mem_fams_ker_of_contributes (q.comp σ.γ) c)

variable {𝔞 : LevelAlphabet 𝔱 S} (kz : 𝔞.HasKatz 𝒪 S) {θ : (𝔱.fr n S).polys (𝔞.set n) →+* σ.G} (th : IsTh (Cond.locus {} 𝔶 S) σ.u θ)
include kz th
theorem gen : Gen 𝔱.𝔫 (Sh.lim ν.Λ) 𝒪 ν.y.st σ.δ σ.γ (fun T => lift ν T.1) θ.toMonoidHom := by
  refine ⟨σ.atSeed, σ.loc_δ, σ.on, σ.interior s U, fun l la hl ap => ?_, ?_⟩
  · obtain ⟨w, h⟩ := σ.exists_letter kz hl ap
    exact ⟨freeAlgebraRenameMap (.id _) (fun l => ⟨𝔞.op n l, Subring.subset_closure (.inl ⟨l, rfl⟩)⟩) w, fun R _ φ i un => by rw [act_rename₂, RingHom.comp_id]; exact h R φ i un⟩
  have := (σ.domain s U).1
  obtain ⟨Ω, _, ω, inj⟩ := exists_field σ.G
  exact ⟨Ω, _, ω, _, _, hkP _, inj, eqv_frame σ.chain.deep (f := (ω.comp σ.γ).comp (algebraMap _ _)) (g := (ω.comp σ.u).comp (data (OO W) D.K n).toRingHom) (fun a => congrArg ω (σ.gamma_ultrapowerMap a)) _
    ((map_ne_zero_iff ω inj).2 (ne_of_mem_of_not_mem (zero_mem _) (σ.disc_notMem s U ∅)).symm).isUnit _,
    fun i => ⟨lift_hecke _ i, (th.hecke i).trans (σ.hecke _ i.1.2 _).symm, fun T => commute_homologyMap_of_mem_centralizer (Sh.AutomorphicLocus.central th.letter T.2 (hkP ∅ i).2)⟩,
    fun c h => (th.vec inj).2 c fun i => (h i).trans (congrArg (fun t => ω t • c) (th.hecke i))⟩

set_option maxHeartbeats 600000 in
theorem div (fo : Forced S 𝔱 ((zer D b {C.edge}).locus 𝔶 S) C) :
    Div (C.edge + 1) (n - C.edge) 𝔱.𝔫 (Sh.lim ν.Λ) 𝒪 ν.y.st σ.δ σ.γ (fun T => lift ν T.1) θ.toMonoidHom (σ.I b {C.edge}) := by
  have lt : C.edge < n := by have := cut_cases C; omega
  refine ⟨σ.gen s U kz th, σ.exists_edge s U lt, by simpa only [σ.hat₀_eq] using σ.meet s U lt, fun c => ?_⟩
  have := (σ.domain s U).1
  obtain ⟨L, _, q, k⟩ := σ.exists_point s U {C.edge}
  have : CharZero L := TowerConstituents.charZero (((q.comp σ.u).comp (algebraMap (OO W) _)).comp (padicIntHom p (OO W))) fun e => σ.p_notMem s U _ (k.le ((map_natCast q p).trans e))
  have le : Cond.all (OO W) n { zero := {C.edge} } S ≤ (zer D b {C.edge}).all (OO W) n S := sup_le_sup_left (Ideal.span_mono fun _ => eqn_zero_condition) _
  obtain ⟨w, ne, h⟩ := exists_above σ.chain.deep σ.chain.large (s := q.comp σ.u) (fun a m => k.ge (Ideal.mem_map_of_mem σ.u (le m))) (by rwa [← RingHom.comap_ker, k, σ.comap_I s U])
    (φ := (q.comp σ.γ).comp σ.f) (fun a => congrArg q (σ.gamma_ultrapowerMap a)) (σ.disc.map (q.comp σ.γ)).ne_zero (σ.splits s q k.ge) c
  rw [← k]
  refine ⟨freeAlgebraRenameMap (.id _) (hkP _) w, ?_, fun L' _ ψ e i lt => ?_⟩
  · exact evalAt_rename_notMem_ker ne fun i => congrArg q (th.hecke i)
  · refine act_rename_id_eq_zero (h L' ψ (by rw [e, RingHom.comap_ker, RingHom.comp_assoc]) i lt) fun i => ?_
    rw [lift_hecke]
end Site

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
