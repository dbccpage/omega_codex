import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
open CategoryTheory HomologicalComplex IsLocalRing Sh.Kunneth₂
open ArtinAllFields.OperatorCalculus (RankAt tens Htpy)
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (StageRingProduct FactorsThroughGerm patchingFunctor toPatched)
variable {A B K : Type} [CommRing A] [CommRing B] [Field K] {R : ℕ → Type} [∀ j, CommRing (R j)] {y : StageRingProduct R →+* K} {P : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)}
  {M : StageIndex₂ → Type 1} [∀ i, AddCommMonoid (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] {j : ℤ}

variable (y) in
def Staged (F : (∀ i, M i) → K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → K) (A : ι → ∀ i : StageIndex₂, M i →ₗ[R i.1] R i.1), ∀ T, F T = ∑ q, (y fun i => A q i (T i)) * z q

variable (y) in
def HasStages (Y : ArtinAllFields.OperatorCalculus.Cx K) (op : (∀ i, M i) → (Y ⟶ Y)) : Prop :=
  ∀ j, FiniteDimensional K (Y.homology j) ∧ ∀ ℓ : Module.End K (Y.homology j) →ₗ[K] K, Staged y fun T => ℓ (homologyMap (op T) j).hom

theorem patF_hom_ext {N : ModuleCat K} {f g : ((patchingFunctor y).obj P).X j ⟶ N} (h : ∀ v, f.hom (toPatched y P j v) = g.hom (toPatched y P j v)) : f = g :=
  let := y.toAlgebra
  ModuleCat.hom_ext ((TensorProduct.isBaseChange (StageRingProduct R) ((ArtinAllFields.OperatorCalculus.pi P).X j) K).algHom_ext f.hom g.hom h)

theorem hasStages {u : StageRingProduct R} (h : IsPerf u P) (pr : ∀ (i : StageIndex₂) j, Module.Projective (R i.1) ((P i).X j)) (ae : FactorsThroughGerm y) (ne : y u ≠ 0)
    (op : ∀ i, M i → (P i ⟶ P i)) (lin : ∀ i : StageIndex₂, IsLinearMap (R i.1) (op i)) : HasStages y ((patchingFunctor y).obj P) fun T => (patchingFunctor y).map fun i => op i (T i) := fun j => by
  have fin := (Sh.HomotopyMultiplicities.finite_homology (h.perf K y ae).choose_spec ne j).1
  refine ⟨fin, fun ℓ => ?_⟩
  obtain ⟨J, Φ, -, eq⟩ := AdicMatrixCoefficients.form_sub (Y := (patchingFunctor y).obj P) (op := fun T => T) (ρ := fun T => (homologyMap T j).hom) ⟨j, ⊤, .id, Submodule.map_id _, fun _ _ _ => ⟨trivial, rfl⟩⟩ ℓ
  obtain ⟨t, ab⟩ := h.above
  obtain ⟨k, φ, ht, fac⟩ := isFin (t := t) (fun i j l _ => (ModuleCat.subsingleton_of_isZero (ab i j l)).elim _ _) pr (fun A _ x a => (h.perf A x a).elim fun _ h => ⟨_, h⟩) J
  obtain ⟨r, fac⟩ := fac J le_rfl
  choose s v fac using fac
  choose E hE using fun q : Fin r × Fin r => of_map y (Y := P) (Y' := P) fun i => (s i q.1).smulRight (v i q.2)
  have one : homologyMap ((y u ^ k)⁻¹ • pt y φ) j = 𝟙 _ := by
    rw [← ((htpy_pt_of_eventually ae ht).some.smul (y u ^ k)⁻¹).homologyMap_eq, inv_smul_smul₀ (pow_ne_zero k ne), homologyMap_id]
  have key (T : ∀ i, P i ⟶ P i) : (pt y φ ≫ pt y T ≫ pt y φ).f J = ∑ q : Fin r × Fin r, (y fun i => s i q.2 (((T i).f J).hom (v i q.1))) • ModuleCat.ofHom (E q) := patF_hom_ext fun w => by
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, pt_of, ModuleCat.hom_sum, ModuleCat.hom_smul, ModuleCat.hom_ofHom, LinearMap.sum_apply, LinearMap.smul_apply, hE,
      ← of_smul, ← of_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [fac i (w i), map_sum, map_smul]
    simp [fac, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_comm]
  refine ⟨Fin r × Fin r, inferInstance, fun q => (y u ^ k)⁻¹ * (y u ^ k)⁻¹ * Φ (ModuleCat.ofHom (E q)),
    fun q i => ⟨⟨fun T => s i q.2 (((op i T).f J).hom (v i q.1)), by simp [(lin i).1]⟩, by simp [(lin i).2]⟩, fun T => ?_⟩
  have := eq (((y u ^ k)⁻¹ • pt y φ) ≫ (pt y fun i => op i (T i)) ≫ ((y u ^ k)⁻¹ • pt y φ))
  rw [homologyMap_comp, homologyMap_comp, one, Category.id_comp, Category.comp_id] at this
  refine this.symm.trans ?_
  rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_f_apply, key, map_smul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul]; exact mul_left_comm ..

variable [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g]

theorem map_pow_le (e : ℕ) : (maximalIdeal A ^ e).map g ≤ maximalIdeal B ^ e := by
  rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (map_nonunit g)) e

theorem polar {φ : B →+* K} (inj : Function.Injective φ) {Y₀ : ArtinAllFields.OperatorCalculus.Cx A} {Y₁ Y : ArtinAllFields.OperatorCalculus.Cx K} {L : Type 1} {op₀ : L → (Y₀ ⟶ Y₀)} {op₁ : L → (Y₁ ⟶ Y₁)} {op : L → (Y ⟶ Y)}
    (i : (tens (φ.comp g)).cx.obj Y₀ ≅ Y₁) (hi : Sh.Carries i.hom (fun l => (tens (φ.comp g)).cx.map (op₀ l)) op₁) (e : HomotopyEquiv Y₁ Y)
    (he : ∀ l, Htpy (op₁ l ≫ e.hom) (e.hom ≫ op l)) [CharZero K] {u : ℕ} {r} (b : Sh.Betti (u : A) Y₀ r) (ne : u ≠ 0) (_ : FiniteDimensional K (Y.homology j))
    (ℓ : Module.End K (Y.homology j) →ₗ[K] K) : ∃ J, ∀ v : ℕ, v ≠ 0 → ∃ (m : ℕ) (z : Fin m → K), ∀ l (e : ℕ), RankAt (Ideal.Quotient.mk (maximalIdeal A ^ e)) (v • op₀ l) J 0 →
      ∃ c : Fin m → B, (∀ q, c q ∈ maximalIdeal B ^ e) ∧ ℓ (homologyMap (op l) j).hom = ∑ q, z q * φ (c q) := by
  obtain ⟨J, Φ, fo, eq⟩ := AdicMatrixCoefficients.form_sub (L := {T : (Y₁ ⟶ Y₁) × (Y ⟶ Y) // Htpy (T.1 ≫ e.hom) (e.hom ≫ T.2)}) (op := (·.1.1)) (ρ := fun T => (homologyMap T.1.2 j).hom)
    ⟨j, ⊤, (homologyMap e.hom j).hom, (Submodule.map_top _).trans (e.toHomologyIso j).toLinearEquiv.range, fun T v _ => ⟨trivial, by
      have := T.2.some.homologyMap_eq j
      rw [homologyMap_comp, homologyMap_comp] at this
      exact congrArg (·.hom v) this⟩⟩ ℓ
  obtain ⟨Ψ, fo, eq'⟩ := fo.tens _ i
  obtain ⟨k, rk⟩ := b J
  refine ⟨J, fun v nv => ?_⟩
  obtain ⟨m, z, c, h⟩ := fo.coords rfl inj (v := v) rk (by simp [ne]) (by simpa)
  exact ⟨m, z, fun l n rk => ⟨(c · (op₀ l)), fun q => map_pow_le g n ((h _).2 _ (by rwa [Nat.cast_smul_eq_nsmul]) q),
    (eq ⟨(_, _), he l⟩).symm.trans ((eq' _ _ (hi l)).symm.trans (h _).1)⟩⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
