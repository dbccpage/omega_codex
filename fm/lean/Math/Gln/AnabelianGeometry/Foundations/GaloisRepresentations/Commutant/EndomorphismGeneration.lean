import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.AdjoinRootAction
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.AdjoinRootFinrank

set_option maxHeartbeats 800000 in
theorem adjoin_finrank (hAI : PadicSections.G.LocalCurveModels.IrreducibleMatrixSetStatement) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (q : Polynomial K) (hq : Irreducible q) (a : Module.End K V) (h : Polynomial.aeval a q = 0)
    (hV : Module.finrank K V = 2 * q.natDegree) (G : Set (Module.End K V)) (hGa : ∀ x ∈ G, Commute x a)
    (hNo : ∀ W : Submodule K V, (∀ w ∈ W, a w ∈ W) → (∀ x ∈ G, ∀ w ∈ W, x w ∈ W) → Module.finrank K W ≠ q.natDegree)
    (hCm : ∀ η : Module.End K V, Commute η a → (∀ x ∈ G, Commute η x) → ∃ c : Polynomial K, η = Polynomial.aeval a c) :
    Module.finrank K (Algebra.adjoin K (insert a G)) = 4 * q.natDegree := by
  haveI : Fact (Irreducible q) := ⟨hq⟩
  letI : Module (AdjoinRoot q) V := Module.compHom V (psi q a h).toRingHom
  have hsm : ∀ (c : AdjoinRoot q) (v : V), c • v = psi q a h c v := fun _ _ => rfl
  haveI : IsScalarTower K (AdjoinRoot q) V := ⟨fun c x v => by
    rw [hsm, hsm, map_smul]; rfl⟩
  haveI : Module.Finite (AdjoinRoot q) V := Module.Finite.of_restrictScalars_finite K _ V
  haveI : CharZero (AdjoinRoot q) := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot q)).injective
  have hd : Module.finrank K (AdjoinRoot q) = q.natDegree :=
    (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (by simp)
  have hdpos : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hq)
  have h2 : Module.finrank (AdjoinRoot q) V = 2 := by
    have h1 := Module.finrank_mul_finrank K (AdjoinRoot q) V
    rw [hd, hV] at h1
    exact Nat.eq_of_mul_eq_mul_left hdpos (h1.trans (Nat.mul_comm 2 _))
  have ha : ∀ v, a v = AdjoinRoot.root q • v := fun v => by rw [hsm, psi_root]
  let bF : Module.Basis (Fin 2) (AdjoinRoot q) V := Module.finBasisOfFinrankEq _ V h2
  let toF : ∀ x : Module.End K V, Commute x a → V →ₗ[AdjoinRoot q] V := fun x hx =>
    { toFun := x, map_add' := x.map_add, map_smul' := fun c v => by
        rw [RingHom.id_apply, hsm, hsm]
        show (x * psi q a h c) v = (psi q a h c * x) v
        rw [(comm_psi q a h x hx c).eq] }
  have htoF : ∀ x hx v, toF x hx v = x v := fun _ _ _ => rfl
  let GM : Set (Matrix (Fin 2) (Fin 2) (AdjoinRoot q)) := Set.range (fun x : G => LinearMap.toMatrix bF bF (toF x.1 (hGa x.1 x.2)))
  have hi : ∀ v : Fin 2 → AdjoinRoot q, v ≠ 0 → ∃ m ∈ GM, ∀ c : AdjoinRoot q, m.mulVec v ≠ c • v := by
    intro v hv
    by_contra hc
    push_neg at hc
    set w := bF.equivFun.symm v with hwdef
    have hrep : ⇑(bF.repr w) = v := by rw [← bF.equivFun_apply]; exact bF.equivFun.apply_symm_apply v
    have hw : w ≠ 0 := by
      intro h0; apply hv; rw [← hrep, h0, map_zero]; rfl
    have hx : ∀ x (hxG : x ∈ G), ∃ c : AdjoinRoot q, x w = c • w := by
      intro x hxG
      obtain ⟨c, hcv⟩ := hc (LinearMap.toMatrix bF bF (toF x (hGa x hxG))) ⟨⟨x, hxG⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e2 := LinearMap.toMatrix_mulVec_repr bF bF (toF x (hGa x hxG)) w
      rw [hrep, hcv] at e2
      refine bF.repr.injective (Finsupp.ext fun i => ?_)
      have e3 := congrFun e2 i
      rw [map_smul, Finsupp.smul_apply, ← htoF x (hGa x hxG), ← e3, Pi.smul_apply, ← hrep]
    apply hNo ((Submodule.span (AdjoinRoot q) {w}).restrictScalars K)
    · intro w' hw'
      rw [ha]
      exact Submodule.smul_mem (Submodule.span (AdjoinRoot q) {w}) (AdjoinRoot.root q) hw'
    · intro x hxG w' hw'
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hw'
      obtain ⟨c, hcx⟩ := hx x hxG
      rw [← htoF x (hGa x hxG), map_smul, htoF x (hGa x hxG), hcx, smul_smul]
      exact Submodule.smul_mem (Submodule.span (AdjoinRoot q) {w}) _ (Submodule.mem_span_singleton_self w)
    · have h1 := Module.finrank_mul_finrank K (AdjoinRoot q) ((Submodule.span (AdjoinRoot q) {w}).restrictScalars K)
      have h3 : Module.finrank (AdjoinRoot q) ((Submodule.span (AdjoinRoot q) {w}).restrictScalars K) = 1 :=
        finrank_span_singleton hw
      rw [h3, hd, mul_one] at h1
      exact h1.symm
  have hii : ∀ η : Matrix (Fin 2) (Fin 2) (AdjoinRoot q), (∀ m ∈ GM, Commute η m) → ∃ c : AdjoinRoot q, η = c • 1 := by
    intro η hη
    have hcomA : Commute ((Matrix.toLin bF bF η).restrictScalars K) a := by
      show _ * _ = _ * _
      refine LinearMap.ext fun v => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
        ha, ha, map_smul]
    have hcomG : ∀ x ∈ G, Commute ((Matrix.toLin bF bF η).restrictScalars K) x := by
      intro x hxG
      have hm := hη _ ⟨⟨x, hxG⟩, rfl⟩
      have h3 : Matrix.toLin bF bF (η * LinearMap.toMatrix bF bF (toF x (hGa x hxG))) =
          Matrix.toLin bF bF (LinearMap.toMatrix bF bF (toF x (hGa x hxG)) * η) := by rw [hm.eq]
      rw [Matrix.toLin_mul bF bF bF, Matrix.toLin_mul bF bF bF, Matrix.toLin_toMatrix] at h3
      show _ * _ = _ * _
      refine LinearMap.ext fun v => ?_
      have h4 := LinearMap.congr_fun h3 v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, htoF x (hGa x hxG), htoF x (hGa x hxG)] at h4
      rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply]
      exact h4
    obtain ⟨c, hc⟩ := hCm _ hcomA hcomG
    refine ⟨AdjoinRoot.mk q c, ?_⟩
    have h5 : Matrix.toLin bF bF η = (AdjoinRoot.mk q c) • LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      have h6 := LinearMap.congr_fun hc v
      rw [LinearMap.restrictScalars_apply] at h6
      rw [LinearMap.smul_apply, LinearMap.id_apply, hsm, psi_mk]
      exact h6
    calc η = LinearMap.toMatrix bF bF (Matrix.toLin bF bF η) := (LinearMap.toMatrix_toLin bF bF η).symm
      _ = _ := by rw [h5, map_smul, LinearMap.toMatrix_id]
  have hTop := hAI (AdjoinRoot q) GM hi hii
  let Φ : Matrix (Fin 2) (Fin 2) (AdjoinRoot q) →ₗ[K] Module.End K V :=
    { toFun := fun m => (Matrix.toLin bF bF m).restrictScalars K
      map_add' := fun m n => by
        refine LinearMap.ext fun v => ?_
        simp only [map_add, LinearMap.restrictScalars_apply, LinearMap.add_apply]
      map_smul' := fun c m => by
        refine LinearMap.ext fun v => ?_
        rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
          ← algebraMap_smul (AdjoinRoot q) c m, map_smul, LinearMap.smul_apply, algebraMap_smul] }
  have hΦ : ∀ m, Φ m = (Matrix.toLin bF bF m).restrictScalars K := fun _ => rfl
  have hΦmul : ∀ m n, Φ (m * n) = Φ m * Φ n := by
    intro m n; rw [hΦ, hΦ, hΦ, Matrix.toLin_mul bF bF bF]; rfl
  have hΦinj : Function.Injective Φ := fun m n hmn =>
    (Matrix.toLin bF bF).injective (LinearMap.restrictScalars_injective K hmn)
  have hΦG : ∀ x (hx : Commute x a), Φ (LinearMap.toMatrix bF bF (toF x hx)) = x := by
    intro x hx; rw [hΦ, Matrix.toLin_toMatrix]; rfl
  have hΦin : ∀ m, Φ m ∈ Algebra.adjoin K (insert a G) := by
    intro m
    have hm : m ∈ Algebra.adjoin (AdjoinRoot q) GM := by rw [hTop]; exact Algebra.mem_top
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨y, hyG⟩, rfl⟩ := hx
      show Φ (LinearMap.toMatrix bF bF (toF y (hGa y hyG))) ∈ _
      rw [hΦG y (hGa y hyG)]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hyG)
    | algebraMap c =>
      induction c using AdjoinRoot.induction_on with
      | ih p =>
        have e : Φ (algebraMap (AdjoinRoot q) _ (AdjoinRoot.mk q p)) = Polynomial.aeval a p := by
          refine LinearMap.ext fun v => ?_
          rw [hΦ, Algebra.algebraMap_eq_smul_one, map_smul, Matrix.toLin_one, LinearMap.restrictScalars_apply,
            LinearMap.smul_apply, LinearMap.id_apply, hsm, psi_mk]
        rw [e]
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert a G))
          (Polynomial.aeval_mem_adjoin_singleton K a)
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [hΦmul]; exact Subalgebra.mul_mem _ hx hy
  have descentField1 : Algebra.adjoin K (insert a G) ≤ Subalgebra.centralizer K {a} := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rcases hy with rfl | hy
    · rfl
    · exact (hGa y hy).eq.symm
  have hrange : Subalgebra.toSubmodule (Algebra.adjoin K (insert a G)) = LinearMap.range Φ := by
    ext y
    constructor
    · intro hy
      have hy' := descentField1 hy
      rw [Subalgebra.mem_centralizer_iff] at hy'
      have hya : Commute y a := (hy' a rfl).symm
      exact ⟨_, hΦG y hya⟩
    · rintro ⟨m, rfl⟩
      exact hΦin m
  rw [← Subalgebra.finrank_toSubmodule, hrange, LinearMap.finrank_range_of_inj hΦinj,
    ← Module.finrank_mul_finrank K (AdjoinRoot q), hd, Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self]
  ring
end PadicSections.G.AdjoinRootFinrank
