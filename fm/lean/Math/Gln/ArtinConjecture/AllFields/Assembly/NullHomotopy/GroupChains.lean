import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open CategoryTheory MonoidalCategory groupHomology
namespace ArtinAllFields.Top.HomotopyCayleyHamilton
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

section
variable {X Y : ChainComplex (ModuleCat.{0} Λ) ℕ} {k : ℕ}

theorem exists_cycle (x : X.X k) (h : X.d k (k - 1) x = 0) : ∃ z, X.iCycles k z = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (X.iCycles_d k (k - 1)))
    (X.cyclesIsKernel k (k - 1) (by cases k <;> simp))) x h

theorem exists_boundary (z : X.cycles k) (h : X.homologyπ k z = 0) : ∃ y, X.d (k + 1) k y = X.iCycles k z := by
  obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (.mk _ _ (X.toCycles_comp_homologyπ (k + 1) k)) (X.homologyIsCokernel (k + 1) k (by simp))) z h
  exact ⟨y, congr($(X.toCycles_i (k + 1) k) y).symm⟩

theorem boundary_of_homologyMap {φ : X ⟶ Y} (h : HomologicalComplex.homologyMap φ k = 0) (x : X.X k) (hx : X.d k (k - 1) x = 0) :
    ∃ y, Y.d (k + 1) k y = φ.f k x := by
  obtain ⟨z, rfl⟩ := exists_cycle x hx
  have e := HomologicalComplex.homologyπ_naturality φ k
  rw [h, Limits.comp_zero] at e
  obtain ⟨y, hy⟩ := exists_boundary (HomologicalComplex.cyclesMap φ k z) congr($e z).symm
  exact ⟨y, hy.trans congr($(HomologicalComplex.cyclesMap_i φ k) z)⟩

theorem homologyMap_eq_zero_of_isNullHomotopicInDegree {φ : X ⟶ Y} (h : IsNullHomotopicInDegree φ k) : HomologicalComplex.homologyMap φ k = 0 := by
  obtain ⟨h, h', e⟩ := h
  have : HomologicalComplex.cyclesMap φ k = X.iCycles k ≫ h' ≫ Y.toCycles (k + 1) k := by
    rw [← cancel_mono (Y.iCycles k)]; simp [e]
  rw [← cancel_epi (X.homologyπ k)]
  simp [this]

theorem exists_reps {g : ℕ} (h : ENat.card (X.homology k) ≤ g) {α : Type} (c : α → X.X k) (hc : ∀ a, X.d k (k - 1) (c a) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → α), Fintype.card ι ≤ g ∧ ∀ a, ∃ i y, X.d (k + 1) k y = c a - c (v i) := by
  classical
  choose z hz using fun a => exists_cycle _ (hc a)
  have : Finite (X.homology k) := ENat.card_lt_top.1 (h.trans_lt (by simp))
  have := Fintype.ofFinite (X.homology k)
  let f (a : α) := X.homologyπ k (z a)
  refine ⟨Set.range f, inferInstance, Set.rangeSplitting f, (Fintype.card_subtype_le _).trans (by simpa using h), fun a => ⟨⟨_, a, rfl⟩, ?_⟩⟩
  rw [← hz, ← hz, ← map_sub]
  refine exists_boundary _ ?_
  rw [map_sub, sub_eq_zero]
  exact (Set.apply_rangeSplitting f ⟨_, a, rfl⟩).symm
end

variable {P P' P'' : Rep.{0} Λ Γ} {V : Type} [AddCommGroup V] [Module Λ V]

def dd (ρ : Representation Λ Γ V) (i j : ℕ) : ((Fin i → Γ) →₀ V) →ₗ[Λ] (Fin j → Γ) →₀ V := ((inhomogeneousChains (Rep.of ρ)).d i j).hom

def cm (φ : P ⟶ P') (i : ℕ) : ((Fin i → Γ) →₀ P.V) →ₗ[Λ] (Fin i → Γ) →₀ P'.V := Finsupp.mapRange.linearMap φ.hom.toLinearMap

theorem cm_apply (φ : P ⟶ P') (i x g) : cm φ i x g = φ.hom (x g) := rfl

theorem cm_comp (φ : P ⟶ P') (ψ : P' ⟶ P'') (i x) : cm (φ ≫ ψ) i x = cm ψ i (cm φ i x) := by ext; rfl

theorem cm_eq (φ : P ⟶ P') (i x) : (((chainsFunctor Λ Γ).map φ).f i).hom x = cm φ i x :=
  LinearMap.congr_fun (chainsMap_id_f_hom_eq_mapRange i φ) x

theorem groupBoundary_single (ρ : Representation Λ Γ V) (n g a) : dd ρ (n + 1) n (.single g a) = .single (fun i => g i.succ) (ρ (g 0)⁻¹ a) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • .single (Fin.contractNth j (· * ·) g) a := by
  unfold dd
  rw [inhomogeneousChains.d_def]
  refine (inhomogeneousChains.d_single (A := Rep.of ρ) n g a).trans ?_
  simp only [← Int.cast_smul_eq_zsmul Λ, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem dd_eq_zero_of_ne (ρ : Representation Λ Γ V) {i j : ℕ} (h : j + 1 ≠ i) : dd ρ i j = 0 :=
  congrArg ModuleCat.Hom.hom ((inhomogeneousChains (Rep.of ρ)).shape i j h)

theorem groupBoundary_groupBoundary (ρ : Representation Λ Γ V) (i j l x) : dd ρ j l (dd ρ i j x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((inhomogeneousChains (Rep.of ρ)).d_comp_d i j l)) x

theorem chainMap_groupBoundary (φ : P ⟶ P') (i j x) : cm φ j (dd P.ρ i j x) = dd P'.ρ i j (cm φ i x) :=
  (cm_eq φ j _).symm.trans ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (((chainsFunctor Λ Γ).map φ).comm i j)) x).symm.trans
    (congrArg (dd P'.ρ i j) (cm_eq φ i x)))

theorem groupBoundary_congr {B : Type} [CommRing B] [Module B V] {ρ : Representation B Γ V} {ρ' : Representation Λ Γ V}
    (hρ : ∀ γ v, ρ' γ v = ρ γ v) (i j x) : dd ρ' i j x = dd ρ i j x := by
  obtain rfl | h := eq_or_ne (j + 1) i
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g a => rw [groupBoundary_single, groupBoundary_single, hρ]
  · simp [dd_eq_zero_of_ne _ h]

theorem null_iff {φ : P ⟶ P'} {k : ℕ} : Null φ k ↔ ∃ (h : ((Fin (k - 1) → Γ) →₀ P.V) →ₗ[Λ] (Fin k → Γ) →₀ P'.V)
    (h' : ((Fin k → Γ) →₀ P.V) →ₗ[Λ] (Fin (k + 1) → Γ) →₀ P'.V), ∀ x, cm φ k x = h (dd P.ρ k (k - 1) x) + dd P'.ρ (k + 1) k (h' x) :=
  ⟨fun ⟨h, h', e⟩ => ⟨h.hom, h'.hom, fun x => (cm_eq φ k x).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x)⟩,
    fun ⟨h, h', e⟩ => ⟨ModuleCat.ofHom h, ModuleCat.ofHom h', ModuleCat.hom_ext (LinearMap.ext fun x => (cm_eq φ k x).trans (e x))⟩⟩

variable (P) in
def cmAlg (i : ℕ) : End P →ₐ[Λ] Module.End Λ ((Fin i → Γ) →₀ P.V) where
  toFun φ := cm φ i
  map_one' := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl
  commutes' _ := LinearMap.ext fun _ => Finsupp.ext fun _ => rfl

variable (P) (M : Type) [AddCommGroup M] [Module Λ M]

open Classical in
def te (i : ℕ) : TensorProduct Λ ((Fin i → Γ) →₀ P.V) M ≃ₗ[Λ] (Fin i → Γ) →₀ (P ⊗ Rep.trivial Λ Γ M).V :=
  TensorProduct.finsuppLeft Λ Λ P.V M _

def tm (m : M) : P ⟶ P ⊗ Rep.trivial Λ Γ M := Rep.ofHom (σ := (P ⊗ Rep.trivial Λ Γ M).ρ) (ρ := P.ρ) ⟨(TensorProduct.mk Λ P.V M).flip m, fun _ => rfl⟩

open Classical in
theorem tensorChains_tmul (i x m) : te P M i (x ⊗ₜ m) = cm (tm P M m) i x := Finsupp.ext fun g => TensorProduct.finsuppLeft_apply_tmul_apply x m g

theorem dd_te_eq_te_rTensor (i j z) : dd (P ⊗ Rep.trivial Λ Γ M).ρ i j (te P M i z) = te P M j ((dd P.ρ i j).rTensor M z) := by
  induction z with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x m => rw [LinearMap.rTensor_tmul, tensorChains_tmul, tensorChains_tmul, chainMap_groupBoundary]

variable {P} in
theorem chainMap_tensorChains (φ : P ⟶ P') (i z) : cm (φ ▷ Rep.trivial Λ Γ M) i (te P M i z) = te P' M i ((cm φ i).rTensor M z) := by
  induction z with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x m => rw [LinearMap.rTensor_tmul, tensorChains_tmul, tensorChains_tmul]; ext; rfl

variable {P M}

theorem tensor_boundary {φ : P ⟶ P'} {k : ℕ} (h : (groupHomology.functor Λ Γ k).map (φ ▷ Rep.trivial Λ Γ M) = 0) (z)
    (hz : (dd P.ρ k (k - 1)).rTensor M z = 0) : ∃ w, (dd P'.ρ (k + 1) k).rTensor M w = (cm φ k).rTensor M z := by
  have h0 := dd_te_eq_te_rTensor P M k (k - 1) z
  rw [hz, map_zero] at h0
  obtain ⟨y, hy⟩ := boundary_of_homologyMap (φ := (chainsFunctor Λ Γ).map (φ ▷ Rep.trivial Λ Γ M)) h (te P M k z) h0
  obtain ⟨w, rfl⟩ := (te P' M (k + 1)).surjective y
  refine ⟨w, (te P' M k).injective ?_⟩
  rw [← dd_te_eq_te_rTensor, ← chainMap_tensorChains]
  exact hy.trans (cm_eq _ _ _)

theorem tensor_reps {k g : ℕ} (h : ENat.card (groupHomology (P ⊗ Rep.trivial Λ Γ M) k) ≤ g) {α : Type}
    (c : α → TensorProduct Λ ((Fin k → Γ) →₀ P.V) M) (hc : ∀ a, (dd P.ρ k (k - 1)).rTensor M (c a) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → α), Fintype.card ι ≤ g ∧ ∀ a, ∃ i y, (dd P.ρ (k + 1) k).rTensor M y = c a - c (v i) := by
  obtain ⟨ι, _, v, hg, hv⟩ := exists_reps (X := inhomogeneousChains (P ⊗ Rep.trivial Λ Γ M)) h (fun a => te P M k (c a)) fun a => by
    have h0 := dd_te_eq_te_rTensor P M k (k - 1) (c a)
    rwa [hc, map_zero] at h0
  refine ⟨ι, _, v, hg, fun a => ?_⟩
  obtain ⟨i, y, hy⟩ := hv a
  obtain ⟨w, rfl⟩ := (te P M (k + 1)).surjective y
  refine ⟨i, w, (te P M k).injective ?_⟩
  rw [← dd_te_eq_te_rTensor, map_sub]
  exact hy
end ArtinAllFields.Top.HomotopyCayleyHamilton
