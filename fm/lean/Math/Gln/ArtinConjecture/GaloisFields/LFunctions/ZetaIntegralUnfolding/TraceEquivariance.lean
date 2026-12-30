import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.KernelContinuity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def hermitianCoordinatesEquiv (X : Setup K N) : X.H ≃ₗ[ℝ] (X.ι → ℝ) where
  toFun x i := x i.1 i.2.1 i.2.2
  invFun y σ a b := y (σ, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def bH (X : Setup K N) : Module.Basis X.ι ℝ X.H := (Pi.basisFun ℝ X.ι).map (hermitianCoordinatesEquiv X).symm

lemma hermitianSpaceBasis_apply (X : Setup K N) (i : X.ι) : bH X i = X.e i := by
  funext σ a b
  simp only [bH, Module.Basis.map_apply, Pi.basisFun_apply, Setup.e]
  show (Pi.single i (1 : ℝ) : X.ι → ℝ) (σ, a, b) = _
  rw [Pi.single_apply]

def bJ (X : Setup K N) : Module.Basis (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q) ℝ (X.H × X.H) :=
  ((bH X).prod (bH X)).reindex X.b₂.symm

lemma productSlotBasis_apply (X : Setup K N) (j : Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q) :
    bJ X j = Sum.elim (fun i => (X.e i, (0 : X.H))) (fun i => ((0 : X.H), X.e i)) (X.b₂ j) := by
  simp only [bJ, Module.Basis.reindex_apply, Equiv.symm_symm]
  rcases X.b₂ j with i | i
  · simp [Module.Basis.prod_apply, hermitianSpaceBasis_apply]
  · simp [Module.Basis.prod_apply, hermitianSpaceBasis_apply]

lemma hermitianMatrix_add_eq₃ {n : ℕ} (x y : Fin n → Fin n → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; push_cast; ring

lemma hermitianMatrix_smul_eq {n : ℕ} (c : ℝ) (x : Fin n → Fin n → ℝ) : hm (c • x) = (c : ℂ) • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma matrixDifferential_add (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (w w' : X.H × X.H) :
    X.du x x' l (w + w') = X.du x x' l w + X.du x x' l w' := by
  funext σ
  simp only [Setup.du, Prod.fst_add, Prod.snd_add, Pi.add_apply, hermitianMatrix_add_eq₃, Matrix.add_mul, Matrix.mul_add]
  abel

lemma du_smul_vector (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (c : ℝ) (w : X.H × X.H) :
    X.du x x' l (c • w) = (c : ℂ) • X.du x x' l w := by
  funext σ
  simp only [Setup.du, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hermitianMatrix_smul_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub]

lemma dlog_add (X : Setup K N) (x v w : X.H) : X.dlog x (v + w) = X.dlog x v + X.dlog x w := by
  simp only [Setup.dlog, Pi.add_apply, hermitianMatrix_add_eq₃, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]

lemma dlog_smul (X : Setup K N) (x v : X.H) (c : ℝ) : X.dlog x (c • v) = (c : ℂ) * X.dlog x v := by
  simp only [Setup.dlog, Pi.smul_apply, hermitianMatrix_smul_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]

section multi
variable (X : Setup K N)
abbrev TraceArgumentIndex : Type := Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q
def jA : Fin X.q' → TraceArgumentIndex X := fun i => .inr (.inl i)
def jD : X.ι → TraceArgumentIndex X := fun i => .inr (.inr (.inl i))
def lastBlockInclusion : Fin X.q → TraceArgumentIndex X := fun i => .inr (.inr (.inr i))

lemma jA_injective : Function.Injective (jA X) := fun a b h => by simpa [jA] using h
lemma jD_injective : Function.Injective (jD X) := fun a b h => by simpa [jD] using h
lemma jB_injective₄ : Function.Injective (lastBlockInclusion X) := fun a b h => by simpa [lastBlockInclusion] using h

def KernelAlternationSource (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : TraceArgumentIndex X → X.H × X.H) : ℂ :=
  X.dlog x (w (.inl ())).1 * (Matrix.of fun i j : X.ι => X.du x x' l (w (jD X i)) j.1 j.2.1 j.2.2).det *
    (α (fun i => (w (jA X i)).1) ⬝ᵥ X.Q x x' l *ᵥ β (fun i => (w (lastBlockInclusion X i)).2))

lemma update_comp_fst [DecidableEq (TraceArgumentIndex X)] {ι' : Type} [DecidableEq ι'] (g : ι' → TraceArgumentIndex X) (hg : Function.Injective g) (w : TraceArgumentIndex X → X.H × X.H)
    (a : ι') (v : X.H × X.H) :
    (fun i => (Function.update w (g a) v (g i)).1) = Function.update (fun i => (w (g i)).1) a v.1 := by
  funext i
  by_cases h : i = a
  · subst h; simp
  · rw [Function.update_of_ne (hg.ne h), Function.update_of_ne h]

lemma update_comp_snd [DecidableEq (TraceArgumentIndex X)] {ι' : Type} [DecidableEq ι'] (g : ι' → TraceArgumentIndex X) (hg : Function.Injective g) (w : TraceArgumentIndex X → X.H × X.H)
    (a : ι') (v : X.H × X.H) :
    (fun i => (Function.update w (g a) v (g i)).2) = Function.update (fun i => (w (g i)).2) a v.2 := by
  funext i
  by_cases h : i = a
  · subst h; simp
  · rw [Function.update_of_ne (hg.ne h), Function.update_of_ne h]

lemma update_comp_of_forall_ne [DecidableEq (TraceArgumentIndex X)] {ι' : Type} (g : ι' → TraceArgumentIndex X) (w : TraceArgumentIndex X → X.H × X.H) (k : TraceArgumentIndex X) (v : X.H × X.H)
    (h : ∀ i, g i ≠ k) : (fun i => Function.update w k v (g i)) = fun i => w (g i) := by
  funext i; exact Function.update_of_ne (h i) _ _

lemma of_du_update_eq_updateRow [DecidableEq (TraceArgumentIndex X)] (x x' : X.H) (l : GL (Fin N) K) (w : TraceArgumentIndex X → X.H × X.H) (a : X.ι) (v : X.H × X.H) :
    (Matrix.of fun i j : X.ι => X.du x x' l (Function.update w (jD X a) v (jD X i)) j.1 j.2.1 j.2.2) =
      (Matrix.of fun i j : X.ι => X.du x x' l (w (jD X i)) j.1 j.2.1 j.2.2).updateRow a
        (fun j => X.du x x' l v j.1 j.2.1 j.2.2) := by
  ext i j
  by_cases h : i = a
  · subst h; simp [Matrix.updateRow_self]
  · rw [Matrix.updateRow_ne h]
    simp only [Matrix.of_apply]
    rw [Function.update_of_ne ((jD_injective X).ne h)]

lemma inl_ne_jA (i : Fin X.q') : (Sum.inl () : TraceArgumentIndex X) ≠ jA X i := by simp [jA]
lemma inl_ne_jD (i : X.ι) : (Sum.inl () : TraceArgumentIndex X) ≠ jD X i := by simp [jD]
lemma inl_ne_jB (i : Fin X.q) : (Sum.inl () : TraceArgumentIndex X) ≠ lastBlockInclusion X i := by simp [lastBlockInclusion]
lemma index_jA_ne_jD (i : Fin X.q') (i' : X.ι) : jA X i ≠ jD X i' := by simp [jA, jD]
lemma index_jA_ne_jB (i : Fin X.q') (i' : Fin X.q) : jA X i ≠ lastBlockInclusion X i' := by simp [jA, lastBlockInclusion]
lemma index_jD_ne_jB (i : X.ι) (i' : Fin X.q) : jD X i ≠ lastBlockInclusion X i' := by simp [jD, lastBlockInclusion]

def TraceTermMultilinear (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : TraceArgumentIndex X => X.H × X.H) ℂ where
  toFun := KernelAlternationSource X x x' l α β
  map_update_add' := by
    intro _ w k a b
    rcases k with ⟨⟩ | i0 | i0 | i0
    · unfold KernelAlternationSource
      simp only [Function.update_self, Function.update_of_ne (inl_ne_jA X _).symm, Function.update_of_ne (inl_ne_jD X _).symm,
        Function.update_of_ne (inl_ne_jB X _).symm, Prod.fst_add, dlog_add]
      ring
    · change KernelAlternationSource X x x' l α β (Function.update w (jA X i0) (a + b)) =
        KernelAlternationSource X x x' l α β (Function.update w (jA X i0) a) + KernelAlternationSource X x x' l α β (Function.update w (jA X i0) b)
      unfold KernelAlternationSource
      simp only [update_comp_fst X (jA X) (jA_injective X), Function.update_of_ne (inl_ne_jA X _), Function.update_of_ne (index_jA_ne_jD X _ _).symm,
        Function.update_of_ne (index_jA_ne_jB X _ _).symm, Prod.fst_add,
        ContinuousAlternatingMap.map_update_add, add_dotProduct]
      ring
    · change KernelAlternationSource X x x' l α β (Function.update w (jD X i0) (a + b)) =
        KernelAlternationSource X x x' l α β (Function.update w (jD X i0) a) + KernelAlternationSource X x x' l α β (Function.update w (jD X i0) b)
      unfold KernelAlternationSource
      simp only [of_du_update_eq_updateRow, Function.update_of_ne (inl_ne_jD X _), Function.update_of_ne (index_jA_ne_jD X _ _),
        Function.update_of_ne (index_jD_ne_jB X _ _).symm]
      have hrow : (fun j : X.ι => X.du x x' l (a + b) j.1 j.2.1 j.2.2) =
          (fun j : X.ι => X.du x x' l a j.1 j.2.1 j.2.2) + (fun j : X.ι => X.du x x' l b j.1 j.2.1 j.2.2) := by
        funext j; simp [matrixDifferential_add]
      rw [hrow, Matrix.det_updateRow_add]
      ring
    · change KernelAlternationSource X x x' l α β (Function.update w (lastBlockInclusion X i0) (a + b)) =
        KernelAlternationSource X x x' l α β (Function.update w (lastBlockInclusion X i0) a) + KernelAlternationSource X x x' l α β (Function.update w (lastBlockInclusion X i0) b)
      unfold KernelAlternationSource
      simp only [update_comp_snd X (lastBlockInclusion X) (jB_injective₄ X), Function.update_of_ne (inl_ne_jB X _), Function.update_of_ne (index_jA_ne_jB X _ _),
        Function.update_of_ne (index_jD_ne_jB X _ _), Prod.snd_add, ContinuousAlternatingMap.map_update_add,
        Matrix.mulVec_add, dotProduct_add]
      ring
  map_update_smul' := by
    intro _ w k c a
    rcases k with ⟨⟩ | i0 | i0 | i0
    · unfold KernelAlternationSource
      simp only [Function.update_self, Function.update_of_ne (inl_ne_jA X _).symm, Function.update_of_ne (inl_ne_jD X _).symm,
        Function.update_of_ne (inl_ne_jB X _).symm, Prod.smul_fst, dlog_smul, Complex.real_smul]
      ring
    · change KernelAlternationSource X x x' l α β (Function.update w (jA X i0) (c • a)) = c • KernelAlternationSource X x x' l α β (Function.update w (jA X i0) a)
      unfold KernelAlternationSource
      simp only [update_comp_fst X (jA X) (jA_injective X), Function.update_of_ne (inl_ne_jA X _), Function.update_of_ne (index_jA_ne_jD X _ _).symm,
        Function.update_of_ne (index_jA_ne_jB X _ _).symm, Prod.smul_fst, ContinuousAlternatingMap.map_update_smul,
        smul_dotProduct, Complex.real_smul]
      simp only [dotProduct, Finset.mul_sum]
      ring_nf
    · change KernelAlternationSource X x x' l α β (Function.update w (jD X i0) (c • a)) = c • KernelAlternationSource X x x' l α β (Function.update w (jD X i0) a)
      unfold KernelAlternationSource
      simp only [of_du_update_eq_updateRow, Function.update_of_ne (inl_ne_jD X _), Function.update_of_ne (index_jA_ne_jD X _ _),
        Function.update_of_ne (index_jD_ne_jB X _ _).symm]
      have hrow : (fun j : X.ι => X.du x x' l (c • a) j.1 j.2.1 j.2.2) =
          (c : ℂ) • (fun j : X.ι => X.du x x' l a j.1 j.2.1 j.2.2) := by
        funext j; simp [du_smul_vector]
      rw [hrow, Matrix.det_updateRow_smul, Complex.real_smul]
      ring
    · change KernelAlternationSource X x x' l α β (Function.update w (lastBlockInclusion X i0) (c • a)) = c • KernelAlternationSource X x x' l α β (Function.update w (lastBlockInclusion X i0) a)
      unfold KernelAlternationSource
      simp only [update_comp_snd X (lastBlockInclusion X) (jB_injective₄ X), Function.update_of_ne (inl_ne_jB X _), Function.update_of_ne (index_jA_ne_jB X _ _),
        Function.update_of_ne (index_jD_ne_jB X _ _), Prod.smul_snd, ContinuousAlternatingMap.map_update_smul,
        Matrix.mulVec_smul, dotProduct_smul, Complex.real_smul]
      ring_nf

lemma alt_det (A : (X.H × X.H) [⋀^TraceArgumentIndex X]→ₗ[ℝ] ℂ) (L : (X.H × X.H) →ₗ[ℝ] (X.H × X.H)) :
    A (fun j => L (bJ X j)) = ((LinearMap.det L : ℝ) : ℂ) * A (bJ X) := by
  have key : ∀ f : (X.H × X.H) [⋀^TraceArgumentIndex X]→ₗ[ℝ] ℝ, f (fun j => L (bJ X j)) = LinearMap.det L * f (bJ X) := by
    intro f
    have h := AlternatingMap.eq_smul_basis_det (bJ X) f
    rw [h]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    rw [show (fun j => L (bJ X j)) = L ∘ bJ X from rfl, Module.Basis.det_comp, Module.Basis.det_self]
    ring
  apply Complex.ext
  · have := key (Complex.reLm.compAlternatingMap A)
    simpa using this
  · have := key (Complex.imLm.compAlternatingMap A)
    simpa using this
end multi

lemma realCoords_hermitianMatrix_cancel {n : ℕ} (x : Fin n → Fin n → ℝ) : un (hm x) = x := by
  funext a b
  simp only [un, hm, Matrix.of_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

lemma realCoords_map_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : un (A + B) = un A + un B := by
  funext a b; simp only [un, Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]; ring

lemma realCoords_map_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : un ((c : ℂ) • A) = c • un A := by
  funext a b; simp only [un, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Pi.smul_apply]; ring

def actLin (X : Setup K N) (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' v w := by
    funext σ
    simp only [Setup.act, Pi.add_apply, hermitianMatrix_add_eq₃, Matrix.mul_add, Matrix.add_mul, realCoords_map_add]
  map_smul' c v := by
    funext σ
    simp only [Setup.act, Pi.smul_apply, hermitianMatrix_smul_eq, Matrix.mul_smul, Matrix.smul_mul, realCoords_map_smul, RingHom.id_apply]

lemma map_mul_inv (g : GL (Fin N) K) (σ : K →+* ℂ) : g.val.map σ * (g⁻¹).val.map σ = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one σ σ.map_zero σ.map_one]

lemma map_inv_mul (g : GL (Fin N) K) (σ : K →+* ℂ) : (g⁻¹).val.map σ * g.val.map σ = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one σ σ.map_zero σ.map_one]

lemma act_act_inv (X : Setup K N) (g : GL (Fin N) K) (v : X.H) : X.act g (X.act g⁻¹ v) = v := by
  funext σ
  show un (g.val.map σ.1 * hm (X.act g⁻¹ v σ) * (g.val.map σ.1)ᴴ) = v σ
  rw [hermitianMatrix_act_eq_congruence]
  have h1 : g.val.map σ.1 * ((g⁻¹).val.map σ.1 * hm (v σ) * ((g⁻¹).val.map σ.1)ᴴ) * (g.val.map σ.1)ᴴ = hm (v σ) := by
    have h2 : ((g⁻¹).val.map σ.1)ᴴ * (g.val.map σ.1)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, map_mul_inv, Matrix.conjTranspose_one]
    calc _ = (g.val.map σ.1 * (g⁻¹).val.map σ.1) * hm (v σ) * (((g⁻¹).val.map σ.1)ᴴ * (g.val.map σ.1)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = hm (v σ) := by rw [map_mul_inv, h2, Matrix.one_mul, Matrix.mul_one]
  rw [h1, realCoords_hermitianMatrix_cancel]

lemma u_act (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (σ : X.Φ) :
    X.u x (X.act g x') 1 σ = g.val.map σ.1 * X.u x x' g σ := by
  unfold Setup.u
  rw [hermitianMatrix_act_eq_congruence]
  simp only [Units.val_one, Matrix.map_one σ.1 σ.1.map_zero σ.1.map_one, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.mul_assoc]

lemma matrixDifferential_act (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (w : X.H × X.H) (σ : X.Φ) :
    X.du x (X.act g x') 1 w σ = g.val.map σ.1 * X.du x x' g (w.1, X.act g⁻¹ w.2) σ := by
  unfold Setup.du
  rw [u_act, hermitianMatrix_act_eq_congruence]
  have h2 : ((g⁻¹).val.map σ.1)ᴴ * (g.val.map σ.1)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, map_mul_inv, Matrix.conjTranspose_one]
  simp only [Units.val_one, Matrix.map_one σ.1 σ.1.map_zero σ.1.map_one, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.mul_sub]
  congr 1
  · calc hm (w.2 σ) * (hm (x σ))⁻¹ = (g.val.map σ.1 * (g⁻¹).val.map σ.1) * hm (w.2 σ) *
          (((g⁻¹).val.map σ.1)ᴴ * (g.val.map σ.1)ᴴ) * (hm (x σ))⁻¹ := by
          rw [map_mul_inv, h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]

lemma trace_act (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) :
    (∑ σ : X.Φ, (X.u x (X.act g x') 1 σ * (1 : GL (Fin N) K).val.map σ.1).trace) =
      ∑ σ : X.Φ, (X.u x x' g σ * g.val.map σ.1).trace := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [u_act, Units.val_one, Matrix.map_one σ.1 σ.1.map_zero σ.1.map_one, Matrix.mul_one, Matrix.trace_mul_comm]
end ArtinGaloisProofs.ThetaIntegralUnfolding
