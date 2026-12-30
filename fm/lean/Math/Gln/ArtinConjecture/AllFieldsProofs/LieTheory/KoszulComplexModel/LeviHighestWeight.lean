import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeHighestVector
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix Topology
open Filter

namespace ArtinAllFieldsLemmas.LeviHighestWeight
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof

def EntrywiseDifferentiableAtZero {m n : Type} (M : ℂ → Matrix m n ℂ) : Prop := ∀ i j, DifferentiableAt ℂ (fun s => M s i j) 0

theorem df_det {n : Type} [Fintype n] [DecidableEq n] {M : ℂ → Matrix n n ℂ} (h : EntrywiseDifferentiableAtZero M) :
    DifferentiableAt ℂ (fun s => (M s).det) 0 := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (DifferentiableAt.fun_finsetProd fun i _ => h _ _).const_mul _

theorem df_mul {l m n : Type} [Fintype m] {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ}
    (hA : EntrywiseDifferentiableAtZero A) (hB : EntrywiseDifferentiableAtZero B) : EntrywiseDifferentiableAtZero fun s => A s * B s := fun i j => by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem df_const {m n : Type} (A : Matrix m n ℂ) : EntrywiseDifferentiableAtZero fun _ => A := fun _ _ => differentiableAt_const _

theorem df_inv {n : ℕ} {g : ℂ → GL (Fin n) ℂ} (h : EntrywiseDifferentiableAtZero fun s => (g s).val) : EntrywiseDifferentiableAtZero fun s => ((g s)⁻¹).val := by
  intro i j
  have e : ∀ s, ((g s)⁻¹).val i j = ((g s).val.det)⁻¹ * (g s).val.adjugate i j := fun s => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [e]
  refine DifferentiableAt.mul ((df_det h).inv (Matrix.GeneralLinearGroup.det (g 0)).ne_zero) ?_
  simp only [Matrix.adjugate_apply]
  refine df_det fun p q => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact h p q

theorem df_xi {n d : ℕ} {lam : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ)
    {g : ℂ → GL (Fin n) ℂ} (h : EntrywiseDifferentiableAtZero fun s => (g s).val) (r c : Fin d) :
    DifferentiableAt ℂ (fun s => ξ (g s) r c) 0 := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := hξ
  have hd : ∀ s, (g s).val.det ^ N ≠ 0 := fun s => pow_ne_zero _ (Matrix.GeneralLinearGroup.det (g s)).ne_zero
  have e : (fun s => ξ (g s) r c) =
      fun s => MvPolynomial.eval (fun p => (g s).val p.1 p.2) (P r c) / (g s).val.det ^ N :=
    funext fun s => (eq_div_iff (hd s)).2 (hP (g s) r c)
  have h1 : DifferentiableAt ℂ (fun s => MvPolynomial.eval (fun p : Fin n × Fin n => (g s).val p.1 p.2) (P r c)) 0 :=
    ArtinAllFieldsLemmas.InfinitesimalHighestWeight.diff_eval (fun s (p : Fin n × Fin n) => (g s).val p.1 p.2) (fun z => h z.1 z.2) (P r c)
  have h2 : DifferentiableAt ℂ (fun s => (g s).val.det ^ N) 0 :=
    DifferentiableAt.fun_pow (df_det (M := fun s => (g s).val) h) N
  rw [e]
  exact DifferentiableAt.fun_div h1 h2 (hd 0)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem df_lR {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) {x : ℂ → (E →+* ℂ) → GL (Fin N) ℂ}
    (h : ∀ τ, EntrywiseDifferentiableAtZero fun s => (x s τ).val) : EntrywiseDifferentiableAtZero fun s => lR l (x s) := by
  intro p q
  simp only [lR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  exact DifferentiableAt.fun_finsetProd fun i _ => (df_xi (l.hw i) (h _) _ _).mul (df_xi (l.hw' i) (h _) _ _)

theorem df_Lam {ι : Type} [LinearOrder ι] [Fintype ι] {A : ℂ → Matrix ι ι ℂ} (h : EntrywiseDifferentiableAtZero A) :
    EntrywiseDifferentiableAtZero fun s => UnitaryBaseChange.Lam (A s) := by
  intro S T
  simp only [UnitaryBaseChange.Lam, Matrix.of_apply]
  split_ifs
  · exact df_det fun i j => h _ _
  · exact differentiableAt_const _

theorem df_RcM {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (z : ℂ → ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ))
    (h1 : ∀ τ, EntrywiseDifferentiableAtZero fun s => ((z s).1 τ).val) (h2 : ∀ τ, EntrywiseDifferentiableAtZero fun s => ((z s).2 τ).val) :
    EntrywiseDifferentiableAtZero fun s => RcM l (z s) := by
  have hD : EntrywiseDifferentiableAtZero fun s => Dm (z s).1⁻¹ (z s).2⁻¹ := by
    intro P Q
    simp only [Dm, Matrix.blockDiagonal_apply]
    split_ifs
    · simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Pi.inv_apply, inv_inv]
      exact (df_inv (h1 _) _ _).mul (h2 _ _ _)
    · exact differentiableAt_const _
  have hB : ∀ τ, EntrywiseDifferentiableAtZero fun s => (blockDiagonalGL a b ((z s).1 τ, (z s).2 τ)).val := by
    intro τ i j
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
      simp [blockDiagonalGL]
    · exact h1 τ i' j'
    · exact h2 τ i' j'
  intro P Q
  simp only [RcM, LeviExteriorRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.kroneckerMap_apply]
  refine DifferentiableAt.mul (df_Lam ?_ _ _) (df_lR l hB _ _)
  intro i j
  simp only [Matrix.transpose_apply, complexifiedBlockAction]
  exact df_mul (df_mul (df_const _) hD) (df_const _) j i

theorem eig_deriv {m : Type} [Fintype m] {M : ℂ → Matrix m m ℂ} (hM : EntrywiseDifferentiableAtZero M) {ψ : m → ℂ} {w : ℂ → ℂ} {w' : ℂ}
    (hw : HasDerivAt w w' 0) (h : ∀ᶠ s in 𝓝 0, M s *ᵥ ψ = w s • ψ) :
    (Matrix.of fun P Q => deriv (fun s => M s P Q) 0) *ᵥ ψ = w' • ψ := by
  funext r
  have hl : HasDerivAt (fun s => ∑ c, M s r c * ψ c) (∑ c, deriv (fun s => M s r c) 0 * ψ c) 0 :=
    HasDerivAt.fun_sum fun c _ => ((hM r c).hasDerivAt).mul_const (ψ c)
  have e : (fun s => ∑ c, M s r c * ψ c) =ᶠ[𝓝 0] fun s => w s * ψ r := by
    filter_upwards [h] with s hs
    simpa [Matrix.mulVec, dotProduct] using congrFun hs r
  simpa [Matrix.mulVec, dotProduct] using hl.unique ((hw.mul_const (ψ r)).congr_of_eventuallyEq e)

omit [NumberField E] in
theorem df_single {n : ℕ} (τ₀ : E →+* ℂ) {g : ℂ → GL (Fin n) ℂ} (h : EntrywiseDifferentiableAtZero fun s => (g s).val) (τ : E →+* ℂ) :
    EntrywiseDifferentiableAtZero fun s => ((Pi.mulSingle τ₀ (g s) : (E →+* ℂ) → GL (Fin n) ℂ) τ).val := by
  rcases eq_or_ne τ τ₀ with e | e
  · subst e; simpa using h
  · simpa [Pi.mulSingle_eq_of_ne e] using df_const (m := Fin n) (n := Fin n) 1

theorem df_gE {n : ℕ} {k k' : Fin n} (h : k ≤ k') : EntrywiseDifferentiableAtZero fun s => (KosD.gE k k' s).val := fun i j => by
  refine DifferentiableAt.congr_of_eventuallyEq (f₁ := fun s => (KosD.gE k k' s).val i j)
    (f := fun s => (1 + s • Matrix.single k k' (1 : ℂ)) i j) ?_ ?_
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · filter_upwards [ArtinAllFieldsLemmas.InfinitesimalHighestWeight.gE_val k k' h] with s hs
    rw [hs]

theorem borel_elementary_weight_char {n : ℕ} (τ₀ : E →+* ℂ) {k k' : Fin n} (h : k ≤ k') (μ : (E →+* ℂ) → Fin n → ℤ) :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      (∀ τ, ((Pi.mulSingle τ₀ (KosD.gE k k' s) : (E →+* ℂ) → GL (Fin n) ℂ) τ).val.BlockTriangular id) ∧
      ∏ τ, ∏ i, ((Pi.mulSingle τ₀ (KosD.gE k k' s) : (E →+* ℂ) → GL (Fin n) ℂ) τ).val i i ^ μ τ i =
        if k = k' then (1 + s) ^ μ τ₀ k else 1 := by
  filter_upwards [ArtinAllFieldsLemmas.InfinitesimalHighestWeight.gE_val k k' h] with s hs
  refine ⟨fun τ => ?_, ?_⟩
  · rcases eq_or_ne τ τ₀ with e | e
    · subst e; simpa [hs] using ArtinAllFieldsLemmas.InfinitesimalHighestWeight.one_add_smul_single_blockTriangular k k' h s
    · rw [Pi.mulSingle_eq_of_ne e]; exact Matrix.blockTriangular_one
  · rw [Finset.prod_eq_single τ₀ (fun τ _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
    simp only [Pi.mulSingle_eq_same, hs, ArtinAllFieldsLemmas.InfinitesimalHighestWeight.one_add_diag]
    split_ifs with hk
    · subst hk
      rw [Finset.prod_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
      simp
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [if_neg fun e => hk (e.1.symm.trans e.2), _root_.one_zpow]

theorem hasDerivAt_ite_one_add_zpow {n : ℕ} (k k' : Fin n) (m : ℤ) :
    HasDerivAt (fun s : ℂ => if k = k' then (1 + s) ^ m else 1) (if k = k' then (m : ℂ) else 0) 0 := by
  split_ifs
  · have h1 : HasDerivAt (fun s : ℂ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa [Function.comp_def] using
      (hasDerivAt_zpow m ((1 : ℂ) + 0) (Or.inl (by norm_num))).comp 0 h1
  · exact hasDerivAt_const 0 1

theorem dx {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (μ₁ : (E →+* ℂ) → Fin a → ℤ) (μ₂ : (E →+* ℂ) → Fin b → ℤ)
    {ψ : Finset (Fin (rE E * (a * b))) × l.δ → ℂ} (hψ : ∀ z, IsBorelPoint z → RcM l z *ᵥ ψ = chB μ₁ μ₂ z • ψ)
    (τ : E →+* ℂ) {k k' : Fin a} (h : k ≤ k') :
    (Matrix.of fun P Q => deriv (fun s : ℂ => RcM l (Pi.mulSingle τ (KosD.gE k k' s), 1) P Q) 0) *ᵥ ψ =
      (if k = k' then (μ₁ τ k : ℂ) else 0) • ψ := by
  refine eig_deriv (M := fun s => RcM l (Pi.mulSingle τ (KosD.gE k k' s), 1))
    (df_RcM l _ (df_single τ (df_gE h)) fun _ => df_const _) (hasDerivAt_ite_one_add_zpow k k' (μ₁ τ k)) ?_
  filter_upwards [borel_elementary_weight_char τ h μ₁] with s hs
  rw [hψ _ fun τ' => ⟨hs.1 τ', Matrix.blockTriangular_one⟩]
  simp [chB, hs.2]

theorem dy {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (μ₁ : (E →+* ℂ) → Fin a → ℤ) (μ₂ : (E →+* ℂ) → Fin b → ℤ)
    {ψ : Finset (Fin (rE E * (a * b))) × l.δ → ℂ} (hψ : ∀ z, IsBorelPoint z → RcM l z *ᵥ ψ = chB μ₁ μ₂ z • ψ)
    (τ : E →+* ℂ) {k k' : Fin b} (h : k ≤ k') :
    (Matrix.of fun P Q => deriv (fun s : ℂ => RcM l (1, Pi.mulSingle τ (KosD.gE k k' s)) P Q) 0) *ᵥ ψ =
      (if k = k' then (μ₂ τ k : ℂ) else 0) • ψ := by
  refine eig_deriv (M := fun s => RcM l (1, Pi.mulSingle τ (KosD.gE k k' s)))
    (df_RcM l _ (fun _ => df_const _) (df_single τ (df_gE h))) (hasDerivAt_ite_one_add_zpow k k' (μ₂ τ k)) ?_
  filter_upwards [borel_elementary_weight_char τ h μ₂] with s hs
  rw [hψ _ fun τ' => ⟨Matrix.blockTriangular_one, hs.1 τ'⟩]
  simp [chB, hs.2]

end ArtinAllFieldsLemmas.LeviHighestWeight

open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsLemmas.LeviHighestWeight in
theorem ArtinAllFieldsProofs.P3_11.leviBorelEigenvectorWeight_holds : ArtinAllFieldsProofs.P3_11.LeviBorelEigenvectorWeight := by
  unfold ArtinAllFieldsProofs.P3_11.LeviBorelEigenvectorWeight
  intro hL E _ a b l l₁ l₂ ψ hψ
  refine ⟨fun t x => ?_, fun t y => ?_, fun t x x' hx => ?_, fun t y y' hy => ?_⟩
  · rw [← (hL E a b l t ψ).1 x x, dx l _ _ hψ _ le_rfl, if_pos rfl, muA, Fin.append_left]
    rfl
  · rw [← (hL E a b l t ψ).2 y y, dy l _ _ hψ _ le_rfl, if_pos rfl, muA, Fin.append_right]
    rfl
  · rw [← (hL E a b l t ψ).1 x x', dx l _ _ hψ _ hx.le, if_neg hx.ne, zero_smul]
    rfl
  · rw [← (hL E a b l t ψ).2 y y', dy l _ _ hψ _ hy.le, if_neg hy.ne, zero_smul]
    rfl
