import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.IrreducibilityAdmissibility
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
section sun
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
def GenIrrAdm (M : Mp n v ψ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M.G V) : Prop :=
  Irred π ∧ (∀ x, π M.zz x = -x) ∧ (∀ x, IsOpen {k : M.K' | π (M.s k) x = x}) ∧
  ∀ J : Subgroup M.K', IsOpen (J : Set M.K') →
    ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ ∀ x, (∀ j ∈ J, π (M.s j) x = x) → x ∈ W
end sun
def SunFourierJacobiMultiplicityOne : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (ψ : AddChar (Fv F v) Circle),
  Continuous ψ → ψ ≠ 1 → ∀ (M : Mp n v ψ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (Sp n (Fv F v)) V) (V' : Type) [AddCommGroup V'] [Module ℂ V']
  (π' : Representation ℂ M.G V'), Admis π → Irred π → GenIrrAdm M π' →
  ∀ T T' : V' →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] V →ₗ[ℂ] ℂ,
    (∀ x a Φ b, T (π' x a) (M.ω x Φ) (π (M.pr x) b) = T a Φ b) →
    (∀ x a Φ b, T' (π' x a) (M.ω x Φ) (π (M.pr x) b) = T' a Φ b) → T ≠ 0 → ∃ c : ℂ, T' = c • T
abbrev SymplecticRealProduct (W : Type) (n : ℕ) := W → Sp n ℝ
section jsz
variable {W : Type} [Fintype W] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul ℂ V] (π : Representation ℂ (SymplecticRealProduct W n) V)
def IsDer (γ : ℝ → SymplecticRealProduct W n) (D : V →L[ℂ] V) : Prop :=
  ∀ x, Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (π (γ t) x - x)) (𝓝[≠] 0) (𝓝 (D x))
def OnePar (γ : ℝ → SymplecticRealProduct W n) : Prop := ∃ X : W → Mat n ℝ, ∀ t w, (γ t w).val = NormedSpace.exp (t • X w)
def SymplecticRealProductCompact (W : Type) (n : ℕ) : Subgroup (SymplecticRealProduct W n) := Subgroup.pi Set.univ fun _ => Kre n
structure IsFrechetHarishChandraClass : Prop where
  frechet : ∃ p : ℕ → Seminorm ℂ V, WithSeminorms p
  cont : Continuous fun q : SymplecticRealProduct W n × V => π q.1 q.2
  smooth : ∀ γ, OnePar γ → ∃ D, IsDer π γ D
  moderate : ∀ p : Seminorm ℂ V, Continuous p → ∃ (q : Seminorm ℂ V) (N : ℕ), Continuous q ∧
    ∀ g x, p (π g x) ≤ (1 + ∑ w, matrixEntrySupNorm (g w).val) ^ N * q x
  adm : ∀ (d : ℕ) (τ : Representation ℂ (SymplecticRealProductCompact W n) (Fin d → ℂ)), (∀ x, Continuous fun k => τ k x) → Irred τ →
    ∃ B : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V), FiniteDimensional ℂ B ∧
      ∀ T : (Fin d → ℂ) →ₗ[ℂ] V, (∀ k x, T (τ k x) = π k.1 (T x)) → T ∈ B
  centerFinite : ∀ z ∈ Algebra.adjoin ℂ {D : V →L[ℂ] V | ∃ γ, OnePar γ ∧ IsDer π γ D},
    (∀ γ D, OnePar γ → IsDer π γ D → z * D = D * z) → ∃ c : ℂ, ∀ x, z x = c • x
def TopIrr : Prop := Nontrivial V ∧
  ∀ S : Submodule ℂ V, IsClosed (S : Set V) → (∀ g, ∀ x ∈ S, π g x ∈ S) → S = ⊥ ∨ S = ⊤
end jsz
def symplecticGenericCharacter {W : Type} [Fintype W] {n : ℕ} (α : W → ℝ) (u : SymplecticRealProduct W n) : ℂ :=
  ∏ w, Complex.exp (2 * Real.pi * Complex.I * (α w * genericCharacterArg 2⁻¹ (u w) : ℝ))
def ArchimedeanWhittakerUniqueness : Prop := ∀ (W : Type) [Fintype W] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [CompleteSpace V] [T2Space V]
  (π : Representation ℂ (SymplecticRealProduct W n) V), IsFrechetHarishChandraClass π → TopIrr π → ∀ α : W → ℝ, (∀ w, α w ≠ 0) →
  ∀ lam lam' : V →L[ℂ] ℂ,
    (∀ u, (∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) → ∀ x, lam (π u x) = symplecticGenericCharacter α u * lam x) →
    (∀ u, (∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) → ∀ x, lam' (π u x) = symplecticGenericCharacter α u * lam' x) →
    lam ≠ 0 → ∃ c : ℂ, lam' = c • lam
end LocalHarmonicAnalysis
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
open Matrix AdelicSymplecticBasics
open scoped Matrix.Norms.Operator
variable {W : Type} [Fintype W] {n : ℕ}
abbrev SymplecticProductMatrixAlgebra (W : Type) (n : ℕ) := W → Mat n ℝ
theorem exp_mem_Sp {X : Mat n ℝ} (h : X * J (Fin n) ℝ + J (Fin n) ℝ * Xᵀ = 0) : exp X ∈ Sp n ℝ := by
  have u : IsUnit (J (Fin n) ℝ) := (isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)
  have e := Matrix.exp_conj (J (Fin n) ℝ) Xᵀ u
  rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mul, mul_nonsing_inv_cancel_right _ _ (isUnit_det_J _ _)] at e
  rw [SymplecticGroup.mem_iff, ← Matrix.exp_transpose, Matrix.mul_assoc,
    ← nonsing_inv_mul_cancel_right _ (J _ _ * exp Xᵀ) (isUnit_det_J _ _), ← e, ← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp
variable (W n) in
def spL : LG (SymplecticRealProduct W n) (SymplecticProductMatrixAlgebra W n) where
  r := MonoidHom.pi fun w => (Sp n ℝ).subtype.comp (Pi.evalMonoidHom _ w)
  emb := IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal
  g := { carrier := {X | ∀ w, X w * J (Fin n) ℝ + J (Fin n) ℝ * (X w)ᵀ = 0}
         zero_mem' := fun w => by simp
         add_mem' := fun {a b} ha hb w => by
           have := congrArg₂ (· + ·) (ha w) (hb w)
           simp only [Pi.add_apply, transpose_add, Matrix.add_mul, Matrix.mul_add, add_zero] at this ⊢
           rw [← this]; abel
         smul_mem' := fun c a ha w => by
           have := congrArg (c • ·) (ha w)
           simpa using this }
  ex X t w := ⟨exp (t • X.1 w), exp_mem_Sp (by simpa using congrArg (t • ·) (X.2 w))⟩
  r_ex X t := funext fun w => (Pi.coe_exp (t • X.1) w).symm
  ad x X hX w := by
    show ((x w)⁻¹).val * X w * (x w).val * _ + _ * (((x w)⁻¹).val * X w * (x w).val)ᵀ = 0
    have e1 : ((x w)⁻¹).val * (x w).val = 1 := congrArg Subtype.val (inv_mul_cancel (x w))
    have e2 : (x w).val * ((x w)⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel (x w))
    have h1 := SymplecticGroup.mem_iff.1 (x w).2
    have h2 := SymplecticGroup.mem_iff.1 ((x w)⁻¹).2
    generalize ((x w)⁻¹).val = p at *
    generalize (x w).val = q at *
    have a : q * J (Fin n) ℝ = J (Fin n) ℝ * pᵀ := by
      rw [← h1, Matrix.mul_assoc (q * _), ← transpose_mul, e1, transpose_one, Matrix.mul_one, h1]
    have b : J (Fin n) ℝ * qᵀ = p * J (Fin n) ℝ := by
      rw [← h2, Matrix.mul_assoc (p * _), ← transpose_mul, e2, transpose_one, Matrix.mul_one, h2]
    have := congrArg (fun M => p * M * pᵀ) (hX w)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
    rw [← this, transpose_mul, transpose_mul, Matrix.mul_assoc _ q, a, ← Matrix.mul_assoc (J _ _) qᵀ, b]
    simp only [Matrix.mul_assoc]
theorem onePar {γ : ℝ → SymplecticRealProduct W n} (h : OnePar γ) : ∃ Y, γ = (spL W n).ex Y := by
  obtain ⟨X, hX⟩ := h
  refine ⟨⟨X, fun w => ?_⟩, funext fun t => funext fun w => Subtype.ext (hX t w)⟩
  have h1 := ((hasDerivAt_exp_smul_const (X w) (0 : ℝ)).mul_const (J (Fin n) ℝ)).mul
    (hasDerivAt_exp_smul_const (X w)ᵀ (0 : ℝ))
  have h2 : HasDerivAt (fun _ : ℝ => J (Fin n) ℝ) 0 0 := hasDerivAt_const _ _
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    have := SymplecticGroup.mem_iff.1 (γ t w).2
    rwa [hX, ← Matrix.exp_transpose, transpose_smul] at this))
  simpa using this
theorem exp_nil {N : Mat n ℝ} (h : N * N = 0) : exp N = 1 + N := by
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hk))
    rw [pow_add, sq, h]; simp]
  simp [Finset.sum_range_succ]
theorem gen (S : Subgroup (SymplecticRealProduct W n)) (h : ∀ Y t, (spL W n).ex Y t ∈ S) (g) : g ∈ S := by
  classical
  suffices H : ∀ w (g : Sp n ℝ), Pi.mulSingle w g ∈ S by
    refine Subgroup.pi_mem_of_mulSingle_mem g fun w => H w _
  intro w
  set S' := S.comap (MonoidHom.mulSingle (fun _ : W => Sp n ℝ) w)
  have k : ∀ (g : Sp n ℝ) (N : Mat n ℝ), N * N = 0 → N * J (Fin n) ℝ + J (Fin n) ℝ * Nᵀ = 0 → g.val = 1 + N → g ∈ S' :=
    fun g N h1 h2 h3 => by
    have := h ⟨Pi.single w N, fun w' => by by_cases e : w' = w <;> simp [e, h2]⟩ 1
    show Pi.mulSingle w g ∈ S
    convert this using 1
    funext w'
    refine Subtype.ext ?_
    by_cases e : w' = w
    · subst e; simp [spL, exp_nil h1, h3]
    · simp [spL, e]
  have hn : ∀ b, nS b ∈ S' := fun b => k _ (fromBlocks 0 b.1 0 0) (by simp [fromBlocks_multiply])
    (by simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add, show b.1ᵀ = b.1 from b.2])
    (by rw [siegelUnipotent_val, ← fromBlocks_one, fromBlocks_add]; simp)
  have hl : ∀ b, HarishChandraAdmissibility.spT (nS b) ∈ S' := fun b => k _ (fromBlocks 0 0 b.1 0) (by simp [fromBlocks_multiply])
    (by simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add, show b.1ᵀ = b.1 from b.2])
    (by
      show (nS b).valᵀ = _
      rw [siegelUnipotent_val, ← fromBlocks_one, fromBlocks_add, fromBlocks_transpose]; simp [show b.1ᵀ = b.1 from b.2])
  have hs : ∀ a : GL (Fin n) ℝ, a.val.IsSymm → mS a * wSp n ℝ ∈ S' := fun a ha => by
    have hi : (a⁻¹).val.IsSymm := by rw [Matrix.coe_units_inv]; exact ha.inv
    convert mul_mem (mul_mem (hn ⟨_, ha⟩) (hl (-⟨_, hi⟩))) (hn ⟨_, ha⟩) using 1
    refine Subtype.ext ?_
    show (mS a).val * (wSp n ℝ).val = (nS _).val * (nS _).valᵀ * (nS _).val
    simp only [siegelLevi_val, wSp_val, siegelUnipotent_val, fromBlocks_transpose, fromBlocks_multiply, AddSubgroup.coe_neg, transpose_neg,
      hi.eq]
    simp [-Matrix.coe_units_inv]
  have hw : wSp n ℝ ∈ S' := by simpa using hs 1 (by simp)
  refine WhittakerFunctionals.mem_of_siegelParabolic_weyl_mem S' (fun a => ?_) hn hw
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ a : GL (Fin n) ℝ, a.val = M → mS a ∈ S') a.val
    a.det_ne_zero (fun D _ a e => (S'.mul_mem_cancel_right hw).1 (hs a (e ▸ isSymm_diagonal D))) (fun t a e => ?_)
    (fun A B hA hB pA pB x hx => ?_) a rfl
  · have i : (a⁻¹).val = transvection t.i t.j (-t.c) := by
      rw [Matrix.coe_units_inv, e]; exact inv_eq_left_inv t.inv_mul
    refine k _ (fromBlocks (single t.i t.j t.c) 0 0 (-single t.j t.i t.c))
      (by simp [fromBlocks_multiply, single_mul_single_of_ne, t.hij, t.hij.symm])
      (by simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add]) ?_
    rw [siegelLevi_val, i, e, ← fromBlocks_one, fromBlocks_add]
    simp [TransvectionStruct.toMatrix, transvection, single_neg]
  · have : x = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext hx
    rw [this, siegelLevi_mul]; exact mul_mem (pA _ rfl) (pB _ rfl)
def eA : (W → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) ≃L[ℝ] SymplecticProductMatrixAlgebra W n :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.refl ℝ _)
theorem contDiff_eA : ContDiff ℝ (⊤ : ℕ∞) (eA (W := W) (n := n)) :=
  ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := W → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (F := SymplecticProductMatrixAlgebra W n) eA
theorem contDiff_eA_variant : ContDiff ℝ (⊤ : ℕ∞) (eA (W := W) (n := n)).symm :=
  ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (F := W → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (E := SymplecticProductMatrixAlgebra W n) eA.symm
theorem exists_norm_eA_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : W → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ, ‖eA x‖ ≤ C * ‖x‖ :=
  ⟨_, norm_nonneg _, ContinuousLinearMap.le_opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (F := SymplecticProductMatrixAlgebra W n) eA.toContinuousLinearMap⟩
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {μ : Measure (SymplecticRealProduct W n)}
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ρ : SymplecticRealProduct W n →* B →L[ℂ] B} {h : Iso ρ} {E : URep (SymplecticRealProduct W n)} {i : B →L[ℂ] E.E}
instance : IsUniformAddGroup (SmoothVectorJets (spL W n) μ h) := (SmoothVectorJets (spL W n) μ h).toAddSubgroup.isUniformAddGroup
theorem fh (H : Emb (spL W n) μ ρ E i) {u : SmoothVectorJets (spL W n) μ h} (h0 : u ≠ 0) (hu : E.IsKFiniteVector (SymplecticRealProductCompact W n) (i (co [] u))) :
    IsFrechetHarishChandraClass (piV (spL W n) μ h) where
  frechet := frechet
  cont := pi_cont
  smooth γ hγ := by obtain ⟨Y, rfl⟩ := onePar hγ; exact ⟨LieDerivativeOperator Y, isDer Y⟩
  moderate := by
    obtain ⟨C, C0, hC⟩ := exists_norm_eA_le (W := W) (n := n)
    have k : ∀ g : SymplecticRealProduct W n, ‖(spL W n).r g‖ ≤ C * (1 + ∑ w, matrixEntrySupNorm (g w).val) := fun g => by
      have s : 0 ≤ ∑ w, matrixEntrySupNorm (g w).val := Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine (hC fun w i j => (g w).val i j).trans
        (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun w => ?_) C0)
      exact (Finset.single_le_sum (f := fun w => matrixEntrySupNorm (g w).val) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)).trans
        (by linarith)
    refine moderate (fun g => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun g => ⟨k g, ?_⟩
    simpa only [Pi.inv_apply, mnorm_symplectic_inv] using k g⁻¹
  adm d τ _ _ := (H.fin (admissible_symplectic_real_pi W n E).2.1).adm d τ
  centerFinite z _ hz := H.scalar (admissible_symplectic_real_pi W n E).2.1 h0 hu z fun g => gen
    { carrier := {g | ∀ x, z (piV (spL W n) μ h g x) = piV (spL W n) μ h g (z x)}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by simp only [map_mul, Module.End.mul_apply, ha _, hb _]
      inv_mem' := fun {a} ha x => by
        have := congrArg (piV (spL W n) μ h a⁻¹) (ha (piV (spL W n) μ h a⁻¹ x))
        simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one] at this
        exact this.symm }
    (fun Y t => comm_ex z Y (hz _ _ ⟨Y.1, fun _ _ => rfl⟩ (isDer Y)) t) g
theorem kf_V (H : Emb (spL W n) μ ρ E i) {y} (hy : E.IsKFiniteVector (SymplecticRealProductCompact W n) y) : ∃ f : SmoothVectorJets (spL W n) μ h, i (co [] f) = y := by
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := fixed_symplectic_real_pi W n μ inferInstance E Unit (fun _ => y) (fun _ => hy) _ univ_mem
  obtain rfl : α = _ := funext a2
  have t : (spL W n).Test (a ∘ eA.symm) := ⟨a1.comp contDiff_eA_variant, a3⟩
  have e : op (spL W n) μ (HarishChandraAdmissibility.boundedOperatorHom E) (a ∘ eA.symm) y = y := a4 ()
  obtain ⟨S, hS⟩ := H.exS (h := h) t t t
  exact ⟨S y, by rw [hS, e, e, e]⟩
include h in
theorem pair (hJ : ArchimedeanWhittakerUniqueness) (H : Emb (spL W n) μ ρ E i) {α : W → ℝ} (hα : ∀ w, α w ≠ 0) {l l' : B →L[ℂ] ℂ}
    (h1 : ∀ u, (∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) → ∀ x, l (ρ u x) = symplecticGenericCharacter α u * l x)
    (h2 : ∀ u, (∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) → ∀ x, l' (ρ u x) = symplecticGenericCharacter α u * l' x) {x0 g0}
    (k0 : E.IsKFiniteVector (SymplecticRealProductCompact W n) (i x0)) (n0 : l (ρ g0 x0) ≠ 0) :
    ∃ c : ℂ, ∀ x, E.IsKFiniteVector (SymplecticRealProductCompact W n) (i x) → ∀ g, l' (ρ g x) = c * l (ρ g x) := by
  obtain ⟨u, hu⟩ := kf_V (h := h) H k0
  obtain rfl := H.inj hu
  have u0 : u ≠ 0 := fun e => n0 (by simp [e])
  obtain ⟨c, hc⟩ := hJ W n _ _ (fh H u0 k0) ⟨⟨u, 0, u0⟩, H.irr⟩ α hα (l.comp (co [])) (l'.comp (co []))
    (fun u a x => (congrArg l (co_pi u x)).trans (h1 u a _)) (fun u a x => (congrArg l' (co_pi u x)).trans (h2 u a _))
    fun e => n0 (by rw [← co_pi]; exact DFunLike.congr_fun e _)
  refine ⟨c, fun x hx g => ?_⟩
  obtain ⟨v, hv⟩ := kf_V (h := h) H hx
  obtain rfl := H.inj hv
  rw [← co_pi]; exact DFunLike.congr_fun hc _
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N BoundedContinuousFunction
open scoped Matrix.Norms.Operator
theorem l1_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] {α : G → ℂ}
    (h1 : Continuous α) (h2 : HasCompactSupport α) (k : G) :
    Tendsto (fun h => ∫ g, ‖α (h⁻¹ * g) - α (k⁻¹ * g)‖ ∂ν) (𝓝 k) (𝓝 0) := by
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds k
  obtain ⟨M, hM⟩ := h1.bounded_above_of_compact_support h2
  have hC := k1.mul h2
  have z : ∀ h ∈ K, ∀ g ∉ K * tsupport α, α (h⁻¹ * g) = 0 := fun h hh g hg =>
    image_eq_zero_of_notMem_tsupport fun e => hg ⟨h, hh, _, e, by simp⟩
  have := continuousAt_of_dominated (μ := ν) (F := fun h g => ‖α (h⁻¹ * g) - α (k⁻¹ * g)‖) (x₀ := k)
    (bound := (K * tsupport α).indicator fun _ => M + M)
    (.of_forall fun h => Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.mono k2 fun h hh => .of_forall fun g => by
      by_cases e : g ∈ K * tsupport α
      · rw [indicator_of_mem e, norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
      · simp [indicator_of_notMem e, z h hh g e, z k (mem_of_mem_nhds k2) g e])
    ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const hC.measure_lt_top.ne))
    (.of_forall fun g => Continuous.continuousAt (by fun_prop))
  simpa using this.tendsto
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X]
  [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {Γ : Subgroup X} [Countable Γ] {μ : Measure X} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set X}
  [IsFiniteMeasure (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ)
def τ (g : X) : (X →ᵇ ℂ) →L[ℂ] (X →ᵇ ℂ) := LinearMap.mkContinuous
  { toFun := fun f => f.compContinuous ⟨(· * g), continuous_mul_const g⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } 1 fun f => by rw [one_mul]; exact norm_compContinuous_le _ _
theorem τ_mul (g h : X) (f) : τ (g * h) f = τ g (τ h f) := BoundedContinuousFunction.ext fun x => congrArg f (mul_assoc x g h).symm
theorem τ_one (f : X →ᵇ ℂ) : τ 1 f = f := BoundedContinuousFunction.ext fun x => congrArg f (mul_one x)
theorem τ_norm (g : X) (f) : ‖τ g f‖ = ‖f‖ := le_antisymm (norm_compContinuous_le _ _) (by
  conv_lhs => rw [← τ_one f, ← inv_mul_cancel g, τ_mul]
  exact norm_compContinuous_le _ _)
abbrev AutomorphicHilbertSpace := HS (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD)
def Rep (v : AutomorphicHilbertSpace hD) (φ : X → ℂ) : Prop := ∃ h, v = jH (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD) ⟨φ, h⟩
theorem Rep.uniq {v φ φ'} (h : Rep hD v φ) (h' : Rep hD v φ') : φ = φ' :=
  congrArg Subtype.val (hilbertEmbedding_injective _ hD (h.choose_spec.symm.trans h'.choose_spec))
theorem Rep.rt {v φ} (h : Rep hD v φ) (g) : Rep hD (π0 _ g v) (rt g φ) := by
  obtain ⟨h, rfl⟩ := h; exact ⟨_, π0_j _ hD g _⟩
theorem rep_iff {v} {f : X →ᵇ ℂ} :
    Rep hD v f ↔ (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) ∧ v.1 = toLp 2 (μ.restrict D) ℂ f :=
  ⟨fun ⟨h, e⟩ => ⟨h.2.1, e ▸ Lp.ext ((jH_ae_eq_restrict _ _).trans (coeFn_toLp _ _ _ f).symm)⟩, fun ⟨a, b⟩ =>
    ⟨⟨f.continuous, a, f.memLp_top.mono_exponent le_top, fun _ h => h.elim⟩,
      Subtype.ext (b.trans (Lp.ext ((coeFn_toLp _ _ _ f).trans (jH_ae_eq_restrict _ ⟨f, _⟩).symm)))⟩⟩
variable {W : Type} [Fintype W] {n : ℕ} (j : SymplecticRealProduct W n →* X) {E : URep (SymplecticRealProduct W n)}
def BoundedRepresentativeRelation (ι : E.E →L[ℂ] AutomorphicHilbertSpace hD) : Submodule ℂ (E.E × (X →ᵇ ℂ)) where
  carrier := {p | Rep hD (ι p.1) p.2 ∧ Continuous fun g => τ (j g) p.2}
  zero_mem' := ⟨(rep_iff hD).2 ⟨fun _ _ _ => rfl, by simp; rfl⟩, by simpa using continuous_const⟩
  add_mem' := fun {a b} ⟨⟨p, q⟩, r⟩ ⟨⟨p', q'⟩, r'⟩ => ⟨⟨add_mem p p', by
    rw [Prod.fst_add, map_add, q, q', ← map_add]; rfl⟩, (r.add r').congr fun g => (map_add (τ (j g)) _ _).symm⟩
  smul_mem' := fun c a ⟨⟨p, q⟩, r⟩ => ⟨⟨Submodule.smul_mem _ c p, by
    rw [Prod.smul_fst, map_smul, q, ← map_smul]; rfl⟩, (r.const_smul c).congr fun g => (map_smul (τ (j g)) _ _).symm⟩
theorem isClosed_Rl (ι : E.E →L[ℂ] AutomorphicHilbertSpace hD) : IsClosed (BoundedRepresentativeRelation hD j ι : Set (E.E × (X →ᵇ ℂ))) := by
  refine IsClosed.inter (s₁ := {p : E.E × (X →ᵇ ℂ) | Rep hD (ι p.1) p.2}) ?_ (IsClosed.preimage continuous_snd
    (t := {f : X →ᵇ ℂ | Continuous fun g => τ (j g) f}) (isClosed_of_closure_subset fun f hf => ?_))
  · simp only [rep_iff, Set.setOf_and, Set.ofPred_forall]
    exact (isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_eq (by fun_prop)
      (by fun_prop)).inter (isClosed_eq (continuous_subtype_val.comp (by fun_prop)) (by fun_prop))
  · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, e0, he⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨f', h1, h2⟩ := Metric.mem_closure_iff.1 hf ε e0
    exact ⟨_, h1, fun g => he (by rwa [dist_eq_norm, ← map_sub, τ_norm, ← dist_eq_norm])⟩
variable (ν : Measure (SymplecticRealProduct W n)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
def Gd (ι : E.E →L[ℂ] AutomorphicHilbertSpace hD) : Prop := (∀ g x, ι (E.ρ g x) = π0 _ (j g) (ι x)) ∧ ∀ b c, (spL W n).Test b →
  (spL W n).Test c → ∀ y, ∃ f : X →ᵇ ℂ, Rep hD (ι (op (spL W n) ν (HarishChandraAdmissibility.boundedOperatorHom E) b (op (spL W n) ν (HarishChandraAdmissibility.boundedOperatorHom E) c y))) f
variable {hD j ν}
theorem Gd.sm (hj : Continuous j) {ι : E.E →L[ℂ] AutomorphicHilbertSpace hD} (h : Gd hD j ν ι) {a b c} (ha : (spL W n).Test a)
    (hb : (spL W n).Test b) (hc : (spL W n).Test c) (y) : ∃ f, (op (spL W n) ν (HarishChandraAdmissibility.boundedOperatorHom E) a
      (op (spL W n) ν (HarishChandraAdmissibility.boundedOperatorHom E) b (op (spL W n) ν (HarishChandraAdmissibility.boundedOperatorHom E) c y)), f) ∈ BoundedRepresentativeRelation hD j ι := by
  obtain ⟨f, m, e⟩ := h.2 b c hb hc y
  obtain ⟨m', e'⟩ := integral_smul_rep_jH_eq_jH_conv _ hD ν hj ha.cont ha.2 ⟨f, m⟩
  have ia := ha.cont.integrable_of_hasCompactSupport (μ := ν) ha.2
  have fc : ∀ x, Continuous fun g => f (x * j g) := fun x => f.continuous.comp (continuous_const.mul hj)
  let F := ofNormedAddCommGroup _ m'.1 _ fun x => norm_integral_le_of_norm_le (ia.norm.mul_const ‖f‖)
    (.of_forall fun g => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
  refine ⟨F, ⟨m', Eq.trans ?_ e'⟩, continuous_iff_continuousAt.2 fun k => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  · rw [← e, op, ← ι.integral_comp_comm (int_t ν ha ((isoE E).2 _))]
    simp only [map_smul]
    exact integral_congr_ae (.of_forall fun g => congrArg _ (h.1 g _))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => (norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))).2 fun x => ?_)
    (by simpa using (l1_cont ν ha.cont ha.2 k).mul_const ‖f‖)
  have r : ∀ h, τ (j h) F x = ∫ g, a ((spL W n).r (h⁻¹ * g)) * f (x * j g) ∂ν := fun h => by
    rw [← integral_mul_left_eq_self _ h]
    simp only [inv_mul_cancel_left, map_mul j, ← mul_assoc x]; rfl
  have i : ∀ h, Integrable (fun g => a ((spL W n).r (h⁻¹ * g))) ν := fun h => ia.comp_mul_left _
  have i' : ∀ h, Integrable (fun g => a ((spL W n).r (h⁻¹ * g)) * f (x * j g)) ν := fun h =>
    (i h).mul_bdd (c := ‖f‖) (fc x).aestronglyMeasurable (.of_forall fun g => f.norm_coe_le_norm _)
  rw [coe_sub, Pi.sub_apply, r, r, ← integral_sub (i' _) (i' _), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((i _).sub (i _)).norm.mul_const _) (.of_forall fun g => ?_)
  rw [← sub_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
theorem Gd.inv {ι : E.E →L[ℂ] AutomorphicHilbertSpace hD} (h : Gd hD j ν ι) (g) {x f} (e : (x, f) ∈ BoundedRepresentativeRelation hD j ι) :
    (E.ρ g x, τ (j g) f) ∈ BoundedRepresentativeRelation hD j ι := ⟨h.1 g x ▸ e.1.rt hD _, by
  simp only [← τ_mul, ← map_mul]; exact e.2.comp (continuous_mul_const g)⟩
set_option maxHeartbeats 2000000 in
theorem exists_Wf_rt_eq_const_mul (hJ : ArchimedeanWhittakerUniqueness) (hj : Continuous j) {ι ι' : E.E →L[ℂ] AutomorphicHilbertSpace hD} (h : Gd hD j ν ι) (h' : Gd hD j ν ι')
    {α : W → ℝ} (hα : ∀ w, α w ≠ 0) (Wf : (X → ℂ) → ℂ) (w : (X →ᵇ ℂ) →L[ℂ] ℂ) (hw : ∀ f, w f = Wf f)
    (h1 : ∀ u, (∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) → ∀ v f, Rep hD v f → Wf (rt (j u) f) = symplecticGenericCharacter α u * Wf f)
    {x0 φ0 g0} (k0 : E.IsKFiniteVector (SymplecticRealProductCompact W n) x0) (r0 : Rep hD (ι x0) φ0) (n0 : Wf (rt (j g0) φ0) ≠ 0) :
    ∃ c : ℂ, ∀ x φ φ', E.IsKFiniteVector (SymplecticRealProductCompact W n) x → Rep hD (ι x) φ → Rep hD (ι' x) φ' → ∀ g,
      Wf (rt (j g) φ') = c * Wf (rt (j g) φ) := by
  let p1 : (E.E × (X →ᵇ ℂ) × (X →ᵇ ℂ)) →L[ℂ] E.E × (X →ᵇ ℂ) := (ContinuousLinearMap.id ℂ _).prodMap (.fst ℂ _ _)
  let p2 : (E.E × (X →ᵇ ℂ) × (X →ᵇ ℂ)) →L[ℂ] E.E × (X →ᵇ ℂ) := (ContinuousLinearMap.id ℂ _).prodMap (.snd ℂ _ _)
  let B := (BoundedRepresentativeRelation hD j ι).comap p1.toLinearMap ⊓ (BoundedRepresentativeRelation hD j ι').comap p2.toLinearMap
  have : CompleteSpace B := IsClosed.completeSpace_coe
    (hs := ((isClosed_Rl hD j ι).preimage p1.continuous).inter ((isClosed_Rl hD j ι').preimage p2.continuous))
  let ρ : SymplecticRealProduct W n →* B →L[ℂ] B :=
    { toFun := fun g => (((HarishChandraAdmissibility.boundedOperatorHom E g).prodMap ((τ (j g)).prodMap (τ (j g)))).comp
        B.subtypeL).codRestrict B fun x => ⟨h.inv g x.2.1, h'.inv g x.2.2⟩
      map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (Prod.ext ((ur E).one _)
        (Prod.ext ((congrArg (τ · _) (map_one j)).trans (τ_one _)) ((congrArg (τ · _) (map_one j)).trans (τ_one _))))
      map_mul' := fun a b => ContinuousLinearMap.ext fun x => Subtype.ext (Prod.ext ((ur E).mul a b _)
        (Prod.ext ((congrArg (τ · _) (map_mul j a b)).trans (τ_mul _ _ _))
          ((congrArg (τ · _) (map_mul j a b)).trans (τ_mul _ _ _)))) }
  have iso : Iso ρ := ⟨fun g x => by
      show max ‖E.ρ g x.1.1‖ (max ‖τ _ x.1.2.1‖ ‖τ _ x.1.2.2‖) = _
      rw [τ_norm, τ_norm, (E.ρ g).norm_map]; rfl,
    fun x => ((E.cont _).prodMk (x.2.1.2.prodMk x.2.2.2)).subtype_mk _⟩
  let i : B →L[ℂ] E.E := (ContinuousLinearMap.fst ℂ _ _).comp B.subtypeL
  have H : Emb (spL W n) ν ρ E i := ⟨fun a b e => Subtype.ext (Prod.ext e (Prod.ext
      (DFunLike.coe_injective (Rep.uniq hD a.2.1.1 ((show a.1.1 = b.1.1 from e).symm ▸ b.2.1.1)))
      (DFunLike.coe_injective (Rep.uniq hD a.2.2.1 ((show a.1.1 = b.1.1 from e).symm ▸ b.2.2.1))))),
    fun _ _ => rfl, fun a b c ha hb hc y => by
      obtain ⟨f, hf⟩ := h.sm hj ha hb hc y
      obtain ⟨f', hf'⟩ := h'.sm hj ha hb hc y
      exact ⟨⟨(_, f, f'), hf, hf'⟩, rfl⟩⟩
  let l : B →L[ℂ] ℂ := w.comp ((ContinuousLinearMap.snd ℂ _ _).comp (p1.comp B.subtypeL))
  let l' : B →L[ℂ] ℂ := w.comp ((ContinuousLinearMap.snd ℂ _ _).comp (p2.comp B.subtypeL))
  have e1 : ∀ g x, l (ρ g x) = Wf (rt (j g) x.1.2.1) := fun g x => hw _
  have e2 : ∀ g x, l' (ρ g x) = Wf (rt (j g) x.1.2.2) := fun g x => hw _
  obtain ⟨u, rfl⟩ := kf_V (h := iso) H k0
  obtain rfl := Rep.uniq hD (co [] u).2.1.1 r0
  obtain ⟨c, hc⟩ := pair (h := iso) hJ H hα (l := l) (l' := l')
    (fun u a x => (e1 u x).trans ((h1 u a _ _ x.2.1.1).trans (congrArg _ (hw _).symm)))
    (fun u a x => (e2 u x).trans ((h1 u a _ _ x.2.2.1).trans (congrArg _ (hw _).symm))) k0 (e1 g0 _ ▸ n0)
  refine ⟨c, fun x φ φ' kx r r' g => ?_⟩
  obtain ⟨v, rfl⟩ := kf_V (h := iso) H kx
  obtain rfl := Rep.uniq hD (co [] v).2.1.1 r
  obtain rfl := Rep.uniq hD (co [] v).2.2.1 r'
  exact (e2 g _).symm.trans ((hc _ kx g).trans (congrArg _ (e1 g _)))
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
end
end
