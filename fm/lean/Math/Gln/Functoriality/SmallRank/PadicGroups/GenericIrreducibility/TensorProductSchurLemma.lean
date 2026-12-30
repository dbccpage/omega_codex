import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v}
theorem schur {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (ha : Admis δ.π)
    (T : Module.End ℂ δ.V) (hT : ∀ h x, T (δ.π h x) = δ.π h (T x)) : ∃ c : ℂ, ∀ x, T x = c • x := by
  have := δ.irr.1
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : δ.V)
  let J := (MulAction.stabilizer (Module.End ℂ _)ˣ x₁).comap δ.π.asGroupHom
  have := LB.fd_adm ha (J := J) (ha.1 x₁)
  have : Nontrivial (LB.fx δ.π J) := ⟨⟨x₁, fun _ h => h⟩, 0, fun h => hx₁ (congrArg Subtype.val h)⟩
  have hm : ∀ x ∈ LB.fx δ.π J, T x ∈ LB.fx δ.π J := fun x hx j hj => by rw [← hT, hx j hj]
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue (T.restrict hm)
  obtain ⟨⟨x₀, _⟩, hx⟩ := hχ.exists_hasEigenvector
  have e : T x₀ = χ • x₀ := congrArg Subtype.val hx.apply_eq_smul
  have h0 : x₀ ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨χ, fun x => ?_⟩
  have := (δ.irr.2 (Module.End.eigenspace T χ) fun h ξ hξ => by
    rw [Module.End.mem_eigenspace_iff] at hξ ⊢
    rw [hT, hξ, map_smul]).resolve_left fun h =>
      h0 ((Submodule.eq_bot_iff _).1 h x₀ (Module.End.mem_eigenspace_iff.2 e))
  exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)
theorem loc (y : 𝔣.Y) : ∃ S : ∀ i, Finset (𝔣.δ i).V, ∀ A B : ∀ i, Module.End ℂ (𝔣.δ i).V,
    (∀ i, ∀ x ∈ S i, A i x = B i x) → PiTensorProduct.map A y = PiTensorProduct.map B y := by
  classical
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨fun i => {x i}, fun A B h => ?_⟩
    simp only [map_smul, PiTensorProduct.map_tprod]
    congr 2; funext i; exact h i _ (by simp)
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨fun i => S i ∪ S' i, fun A B h => ?_⟩
    rw [map_add, map_add, hS A B fun i x hx => h i x (by simp [hx]), hS' A B fun i x hx => h i x (by simp [hx])]
theorem map_smulRight_inner_eq_smul_tprod (x₀ x : ∀ i, (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => ((𝔣.δ i).ip (x₀ i)).smulRight (x i)) y =
      𝔣.cof x₀ y • PiTensorProduct.tprod ℂ x := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y => simp [G1.cof_tprod, MultilinearMap.map_smul_univ, smul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
theorem map_sum {κ : Fin 𝔣.β.r → Type} (s : ∀ i, Finset (κ i)) (A : ∀ i, κ i → Module.End ℂ (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => ∑ a ∈ s i, A i a) y =
      ∑ a ∈ Fintype.piFinset s, PiTensorProduct.map (fun i => A i (a i)) y := by
  have := (PiTensorProduct.mapMultilinear ℂ (fun i => (𝔣.δ i).V) fun i => (𝔣.δ i).V).map_sum_finset A s
  simp only [PiTensorProduct.mapMultilinear_apply] at this
  rw [this, LinearMap.sum_apply]
theorem map_smul' (c : Fin 𝔣.β.r → ℂ) (A : ∀ i, Module.End ℂ (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => c i • A i) y = (∏ i, c i) • PiTensorProduct.map A y := by
  have := (PiTensorProduct.mapMultilinear ℂ (fun i => (𝔣.δ i).V) fun i => (𝔣.δ i).V).map_smul_univ c A
  simp only [PiTensorProduct.mapMultilinear_apply] at this
  rw [this, LinearMap.smul_apply]
theorem graph (hA : InAdm 𝔣) (Γ : Submodule ℂ (𝔣.Y × 𝔣.Y))
    (hΓ : ∀ b, ∀ p ∈ Γ, (dl 𝔣 b p.1, dl 𝔣 b p.2) ∈ Γ) (h0 : ∀ y, ((0 : 𝔣.Y), y) ∈ Γ → y = 0) :
    ∃ c : ℂ, ∀ p ∈ Γ, p.2 = c • p.1 := by
  classical
  have key : ∀ p ∈ Γ, ∀ A : ∀ i, Module.End ℂ (𝔣.δ i).V,
      (PiTensorProduct.map A p.1, PiTensorProduct.map A p.2) ∈ Γ := fun p hp A => by
    obtain ⟨S, hS⟩ := loc p.1
    obtain ⟨S', hS'⟩ := loc p.2
    choose r hr hr' using fun i => dens (𝔣.δ i).π (𝔣.δ i).irr.1 (𝔣.δ i).irr.2 (schur _ (hA i)) (A i) (S i ∪ S' i)
    rw [hS A r fun i x hx => hr' i x (by simp [hx]), hS' A r fun i x hx => hr' i x (by simp [hx])]
    choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hr i)
    obtain rfl : r = _ := funext fun i => (hc i).symm
    simp only [Finsupp.sum, map_sum, map_smul']
    convert Γ.sum_mem (t := Fintype.piFinset fun i => (c i).support)
      fun a _ => Γ.smul_mem (∏ i, c i (a i)) (hΓ a p hp) using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, tensorRep_apply₂]
  by_cases h : ∀ p ∈ Γ, p.1 = 0
  · exact ⟨0, fun p hp => by rw [zero_smul]; exact h0 _ (h p hp ▸ hp)⟩
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨x₀, hx⟩ := not_forall.1 fun e => h (cof_sep 𝔣 _ e)
  set c := 𝔣.cof x₀ p.2 / 𝔣.cof x₀ p.1
  have all : ∀ y, (y, c • y) ∈ Γ := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      have := Γ.smul_mem (a / 𝔣.cof x₀ p.1) (key p hp fun i => ((𝔣.δ i).ip (x₀ i)).smulRight (x i))
      rw [map_smulRight_inner_eq_smul_tprod, map_smulRight_inner_eq_smul_tprod] at this
      convert this using 1
      simp only [Prod.smul_mk, smul_smul, c]
      congr 2 <;> field_simp
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
  refine ⟨c, fun q hq => sub_eq_zero.1 (h0 _ ?_)⟩
  convert sub_mem hq (all q.1) using 1
  ext <;> simp
theorem conj_tensorCoeff_tprod (x y : ∀ i, (𝔣.δ i).V) :
    starRingEnd ℂ (𝔣.cof x (PiTensorProduct.tprod ℂ y)) = 𝔣.cof y (PiTensorProduct.tprod ℂ x) := by
  rw [G1.cof_tprod, G1.cof_tprod, map_prod]
  exact Finset.prod_congr rfl fun i _ => ((𝔣.δ i).ip_symm _ _).symm
def TensorInnerFunctional₂ (y' : 𝔣.Y) : 𝔣.Y →ₗ[ℂ] ℂ := PiTensorProduct.lift
  { toFun := fun x => starRingEnd ℂ (𝔣.cof x y')
    map_update_add' := fun x i a b => by
      induction y' using PiTensorProduct.induction_on with
      | smul_tprod c y =>
        simp [conj_tensorCoeff_tprod, mul_add]
      | add x y hx hy => simp only [map_add, hx, hy]; ring
    map_update_smul' := fun x i a b => by
      induction y' using PiTensorProduct.induction_on with
      | smul_tprod c y =>
        simp [conj_tensorCoeff_tprod, mul_left_comm]
      | add x y hx hy => simp only [map_add, hx, hy, smul_add] }
theorem LY_tprod_eq_conj_cof (y' : 𝔣.Y) (x) : TensorInnerFunctional₂ y' (PiTensorProduct.tprod ℂ x) = starRingEnd ℂ (𝔣.cof x y') := by simp [TensorInnerFunctional₂]
variable (𝔣) in
def TensorInnerProduct₂ : 𝔣.Y →ₗ⋆[ℂ] 𝔣.Y →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _ (fun y y' => starRingEnd ℂ (TensorInnerFunctional₂ y' y))
  (fun a b c => by simp) (fun a b c => by simp)
  (fun a b c => by
    rw [← map_add, show TensorInnerFunctional₂ (b + c) = TensorInnerFunctional₂ b + TensorInnerFunctional₂ c from PiTensorProduct.ext (by ext x; simp [LY_tprod_eq_conj_cof])]; rfl)
  (fun a b c => by
    rw [show TensorInnerFunctional₂ (a • c) = starRingEnd ℂ a • TensorInnerFunctional₂ c from PiTensorProduct.ext (by ext x; simp [LY_tprod_eq_conj_cof])]; simp)
theorem HY_tprod_eq_cof (x) (y : 𝔣.Y) : TensorInnerProduct₂ 𝔣 (PiTensorProduct.tprod ℂ x) y = 𝔣.cof x y := by simp [TensorInnerProduct₂, LY_tprod_eq_conj_cof]
theorem HY_dl_dl (b) (y y' : 𝔣.Y) : TensorInnerProduct₂ 𝔣 (dl 𝔣 b y) (dl 𝔣 b y') = TensorInnerProduct₂ 𝔣 y y' := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction y' using PiTensorProduct.induction_on with
    | smul_tprod c' x' => simp [dl_tprod_eq_tprod_apply, HY_tprod_eq_cof, G1.cof_tprod, SqInt.ip_inv]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
theorem HY_self_re_pos (y : 𝔣.Y) (hy : y ≠ 0) : 0 < (TensorInnerProduct₂ 𝔣 y y).re := by
  obtain ⟨S, hS⟩ := loc y
  choose m e he using fun i => frame (𝔣.δ i).ip (𝔣.δ i).ip_pos (𝔣.δ i).ip_symm (S i)
  have h := hS (fun i => ∑ a, ((𝔣.δ i).ip (e i a)).smulRight (e i a)) 1 fun i x hx => by
    simpa using he i x hx
  rw [map_sum] at h
  simp only [map_smulRight_inner_eq_smul_tprod] at h
  replace h := h.trans (show _ = y from congrArg (fun A => A y) PiTensorProduct.map_one)
  have : TensorInnerProduct₂ 𝔣 y y = ∑ a ∈ Fintype.piFinset fun i => Finset.univ,
      ((Complex.normSq (𝔣.cof (fun i => e i (a i)) y) : ℝ) : ℂ) := by
    conv_lhs => enter [1, 2]; rw [← h]
    simp [HY_tprod_eq_cof, Complex.normSq_eq_conj_mul_self]
  rw [this, Complex.re_sum]
  simp only [Complex.ofReal_re]
  refine (Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _).lt_of_ne fun z => hy ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).1 z.symm
  rw [← h]
  exact Finset.sum_eq_zero fun a ha => by rw [Complex.normSq_eq_zero.1 (this a ha), zero_smul]
end SymplecticTransfer.GenericIrreducibility
