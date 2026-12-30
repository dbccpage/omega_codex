import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.BoundedFibre
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.FibreContraction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.BasicTestFree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

theorem rankAt_zero_of_fibre {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (Y : ArtinAllFields.OperatorCalculus.Cx R) (j : ℤ)
    [Module.Free R (Y.X j)] [Module.Free R (Y.X (j + 1))]
    (h : ((ArtinAllFields.OperatorCalculus.tens (IsLocalRing.residue R)).cx.obj Y).ExactAt j) : ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 Y) j 0 := by
  classical
  let k := IsLocalRing.ResidueField R
  let P := Y.X (j - 1)
  let Q := Y.X j
  let T := Y.X (j + 1)
  let d' : P →ₗ[R] Q := (Y.d (j - 1) j).hom
  let d : Q →ₗ[R] T := (Y.d j (j + 1)).hom
  have dd : d ∘ₗ d' = 0 := congrArg ModuleCat.Hom.hom (Y.d_comp_d (j - 1) j (j + 1))
  let fb : TensorProduct R k P →ₗ[k] TensorProduct R k Q := LinearMap.baseChange k d'
  let gb : TensorProduct R k Q →ₗ[k] TensorProduct R k T := LinearMap.baseChange k d
  have ex : ∀ v, gb v = 0 → ∃ u, fb u = v := by
    rw [HomologicalComplex.exactAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h
    exact h
  have gf : ∀ u, gb (fb u) = 0 := fun u => by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, dd, LinearMap.baseChange_zero, LinearMap.zero_apply]
  obtain ⟨sb, tb, hst⟩ := exists_split_of_exact fb gb gf ex
  let mk : ∀ Z : ModuleCat.{0} R, Z →ₗ[R] TensorProduct R k Z := fun Z => TensorProduct.mk R k Z 1
  have mk_surj (Z : ModuleCat.{0} R) : Function.Surjective (mk Z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul c z =>
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨r • z, ?_⟩
      simp only [mk, TensorProduct.mk_apply, TensorProduct.tmul_smul]
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have mk_map {Z Z' : ModuleCat.{0} R} (φ : Z →ₗ[R] Z') (z : Z) : mk Z' (φ z) = LinearMap.baseChange k φ (mk Z z) :=
    (LinearMap.baseChange_tmul _ _ _).symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (mk P) ((sb.restrictScalars R) ∘ₗ mk Q) (mk_surj P)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (mk Q) ((tb.restrictScalars R) ∘ₗ mk T) (mk_surj Q)
  let u : Module.End R Q := d' ∘ₗ s + t ∘ₗ d
  have key (q : Q) : mk Q ((1 - u) q) = 0 := by
    have e1 : mk Q (d' (s q)) = fb (sb (mk Q q)) := by
      rw [mk_map d' (s q)]
      exact congrArg fb (LinearMap.congr_fun hs q)
    have e2 : mk Q (t (d q)) = tb (gb (mk Q q)) := by
      rw [← mk_map d q]
      exact LinearMap.congr_fun ht (d q)
    have e3 := LinearMap.congr_fun hst (mk Q q)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e3
    simp only [u, LinearMap.sub_apply, Module.End.one_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      e1, e2, e3, sub_self]
  have ker (q : Q) (hq : mk Q q = 0) : q ∈ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R Q) := by
    have hq' : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1 ⊗ₜ[R] q :
        TensorProduct R (R ⧸ IsLocalRing.maximalIdeal R) Q) = 0 := hq
    have e := congrArg (TensorProduct.quotTensorEquivQuotSMul (Q : Type) (IsLocalRing.maximalIdeal R)) hq'
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, LinearEquiv.map_zero, one_smul,
      Submodule.Quotient.mk_eq_zero] at e
    exact e
  obtain ⟨N, hN⟩ : IsNilpotent (IsLocalRing.maximalIdeal R) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  have hnil := pow_eq_zero_of_smul (IsLocalRing.maximalIdeal R) (1 - u) (fun q => ker _ (key q)) N
    (by rw [hN]; rfl)
  obtain ⟨a, b, hab⟩ := exists_contraction_of_nil d' d dd s t N hnil
  let a' : Y.X j ⟶ Y.X (j - 1) := ModuleCat.ofHom a
  let b' : Y.X (j + 1) ⟶ Y.X j := ModuleCat.ofHom b
  refine ⟨1, isUnit_one, a', b', 0, 0, ?_⟩
  convert Submodule.zero_mem _
  ext q
  have t1 : (a' ≫ Y.d (j - 1) j).hom q = d' (a q) := rfl
  have t2 : (Y.d j (j + 1) ≫ b').hom q = b (d q) := rfl
  have t3 := LinearMap.congr_fun hab q
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at t3
  rw [Limits.comp_zero, sub_zero, one_smul, ModuleCat.hom_sub, ModuleCat.hom_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    t1, t2, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, sub_sub,
    t3, sub_self]

theorem bound_basic {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K}
    (𝔫 : NeatLevel p B) (pos : n ≠ 0) (s : ℕ) :
    ∃ b : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ),
      IsChar p S δ → S.ncard ≤ s → ∀ j : ℤ, (b : ℤ) < |j| →
      ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 ((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R))) j 0 := by
  obtain ⟨Bd, hB⟩ := PatchedLaws.fibre_exact X 𝔫 pos s
  refine ⟨Bd, fun R _ _ _ S δ hδ hs j hj => ?_⟩
  have : IsLocalRing R := ‹IsSt p R›.isLocal
  have : IsArtinianRing R := ‹IsSt p R›.artinian
  rcases le_or_gt j 0 with hj0 | hj0
  ·
    have hjB : j < -(Bd : ℤ) := by rw [abs_of_nonpos hj0] at hj; omega
    have fr : ∀ i, Module.Free R (((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R)).X i) := fun i => by
      obtain ⟨ι, e, -⟩ := (isSum X (𝔫.wild.trans hδ.lev.wild) hδ pos).1 i
      have := free_basic S 𝔫 hδ.lev.finite (R := R) R
      exact Module.Free.of_equiv (e _ (isLevel_basic S 𝔫 R)).symm
    have := fr j
    have := fr (j + 1)
    exact rankAt_zero_of_fibre _ j (hB R S δ hδ hs j hjB)
  ·
    have hsub : Subsingleton (((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R)).X j) :=
      ExactFreeChains.nonpos X (S := S) (A := ∅) (indSub (torRel X S (Fin.init δ) B id) (𝔫.basic R S R)) j hj0
    refine ⟨1, isUnit_one, 0, 0, 0, 0, ?_⟩
    convert Submodule.zero_mem _
    ext x
    exact Subsingleton.elim _ _

theorem bounded {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K}
    (𝔫 : NeatLevel p B) (pos : n ≠ 0) (s : ℕ) :
    ∃ lo hi : ℤ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
      (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s → ∀ j : ℤ, (j < lo ∨ hi < j) →
      ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {(p : R)})) (𝟙 ((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R))) j 0 := by
  obtain ⟨b, hb⟩ := bound_basic X 𝔫 pos s
  refine ⟨-b, b, fun R _ _ _ S δ hδ hs j hj => ?_⟩
  obtain ⟨h, hu, a, c, s', t, m⟩ := hb R S δ hδ hs j (by rcases hj with hj | hj <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  refine ⟨h, hu.map _, a, c, s', t, ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot _).1 (fun _ _ e => e), Submodule.bot_smul] at m
  rw [(Submodule.mem_bot R).1 m]
  exact Submodule.zero_mem _

end ArtinAllFieldsProofs.BasicTestFiniteness
