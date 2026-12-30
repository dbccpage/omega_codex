import Gln.Functoriality.TensorProducts.ExactParameter.Defs
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.E0
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicRepComparison (AtI)
open RamanujanSelberg (cj)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem fd_pi {ι : Type} [Fintype ι] {X : ι → Type} (V : ∀ i, Submodule ℂ (X i → ℂ)) [∀ i, FiniteDimensional ℂ (V i)] :
    FiniteDimensional ℂ (Submodule.span ℂ {F : (∀ i, X i) → ℂ | ∃ f : ∀ i, X i → ℂ, (∀ i, f i ∈ V i) ∧
      F = fun x : (∀ i, X i) => ∏ i, f i (x i)}) := by
  let b := fun i => Module.finBasis ℂ (V i)
  let S := Set.range fun σ : (∀ i, Fin (Module.finrank ℂ (V i))) => fun x : (∀ i, X i) => ∏ i, (b i (σ i)).1 (x i)
  have : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ S) (Submodule.span_le.2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  have e : ∀ i (y : X i), f i y = ∑ j, ((b i).repr ⟨f i, hf i⟩ j) * (b i j).1 y := fun i y => by
    have h2 := congrArg (fun z : V i => (z : X i → ℂ) y) ((b i).sum_repr ⟨f i, hf i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have : (fun x : (∀ i, X i) => ∏ i, f i (x i)) = ∑ σ ∈ Fintype.piFinset fun i => (Finset.univ : Finset (Fin (Module.finrank ℂ (V i)))),
      (∏ i, (b i).repr ⟨f i, hf i⟩ (σ i)) • fun x : (∀ i, X i) => ∏ i, (b i (σ i)).1 (x i) := funext fun x => by
    simp only [e, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [this]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
theorem finiteDimensional_span_mul_prod {X Y : Type} (A : Submodule ℂ (X → ℂ)) (B : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] :
    FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ a ∈ A, ∃ b ∈ B, F = fun x : X × Y => a x.1 * b x.2}) := by
  let ba := Module.finBasis ℂ A
  let bb := Module.finBasis ℂ B
  let S := Set.range fun p : Fin (Module.finrank ℂ A) × Fin (Module.finrank ℂ B) => fun x : X × Y => (ba p.1).1 x.1 * (bb p.2).1 x.2
  have : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ S) (Submodule.span_le.2 ?_)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ea : ∀ y, a y = ∑ i, ba.repr ⟨a, ha⟩ i * (ba i).1 y := fun y => by
    have h2 := congrArg (fun z : A => (z : X → ℂ) y) (ba.sum_repr ⟨a, ha⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have eb : ∀ y, b y = ∑ i, bb.repr ⟨b, hb⟩ i * (bb i).1 y := fun y => by
    have h2 := congrArg (fun z : B => (z : Y → ℂ) y) (bb.sum_repr ⟨b, hb⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have : (fun x : X × Y => a x.1 * b x.2) = ∑ p : Fin (Module.finrank ℂ A) × Fin (Module.finrank ℂ B),
      (ba.repr ⟨a, ha⟩ p.1 * bb.repr ⟨b, hb⟩ p.2) • fun x : X × Y => (ba p.1).1 x.1 * (bb p.2).1 x.2 := funext fun x => by
    simp only [ea, eb, Finset.sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.univ_product_univ,
      Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
def sR (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w : RP K) : (GL (Fin m) ℝ → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ) where
  toFun φ g := φ (g.1 w) * ((∏ w' ∈ Finset.univ.erase w, f w' (g.1 w')) * ∏ w', f' w' (g.2 w'))
  map_add' a b := funext fun g => add_mul _ _ _
  map_smul' c a := funext fun g => mul_assoc _ _ _
def sC (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w : CP K) : (GL (Fin m) ℂ → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ) where
  toFun φ g := φ (g.2 w) * ((∏ w', f w' (g.1 w')) * ∏ w' ∈ Finset.univ.erase w, f' w' (g.2 w'))
  map_add' a b := funext fun g => add_mul _ _ _
  map_smul' c a := funext fun g => mul_assoc _ _ _
theorem prod_update_apply₃ {ι α : Type} [Fintype ι] [DecidableEq ι] (f : ι → α → ℂ) (w : ι) (φ : α → ℂ) (x : ι → α) :
    (∏ w', Function.update f w φ w' (x w')) = φ (x w) * ∏ w' ∈ Finset.univ.erase w, f w' (x w') := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun w' h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
theorem sR_eq (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ) : sR f f' w φ = archimedeanPureTensor (Function.update f w φ) f' :=
  funext fun g => by
    show φ (g.1 w) * ((∏ w' ∈ Finset.univ.erase w, f w' (g.1 w')) * ∏ w', f' w' (g.2 w')) = _
    simp only [archimedeanPureTensor, prod_update_apply₃]; ring
theorem sC_eq (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ) : sC f f' w φ = archimedeanPureTensor f (Function.update f' w φ) :=
  funext fun g => by
    show φ (g.2 w) * ((∏ w', f w' (g.1 w')) * ∏ w' ∈ Finset.univ.erase w, f' w' (g.2 w')) = _
    simp only [archimedeanPureTensor, prod_update_apply₃]; ring
theorem rt_pur_eq_pur_rt (κ : ArchimedeanGL₃ K m) (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) :
    rt κ (archimedeanPureTensor f f') = archimedeanPureTensor (fun w => rt (κ.1 w) (f w)) (fun w => rt (κ.2 w) (f' w)) := rfl
theorem pur_mul_jR (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w : RP K) (a) (g : ArchimedeanGL₃ K m) :
    archimedeanPureTensor f f' (g * ((MonoidHom.fst _ _).comp (jR (ι := Fin m) w)) a) = sR f f' w (rt a (f w)) g := by
  rw [sR_eq, archimedeanPureTensor, archimedeanPureTensor]
  congr 1
  · refine Finset.prod_congr rfl fun w' _ => ?_
    by_cases e : w' = w
    · subst e; simp [jR, rt]
    · simp [jR, Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
  · exact Finset.prod_congr rfl fun w' _ => by simp [jR]
theorem pur_mul_jC (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w : CP K) (a) (g : ArchimedeanGL₃ K m) :
    archimedeanPureTensor f f' (g * ((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) a) = sC f f' w (rt a (f' w)) g := by
  rw [sC_eq, archimedeanPureTensor, archimedeanPureTensor]
  congr 1
  · exact Finset.prod_congr rfl fun w' _ => by simp [jC]
  · refine Finset.prod_congr rfl fun w' _ => ?_
    by_cases e : w' = w
    · subst e; simp [jC, rt]
    · simp [jC, Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
theorem realSlot_update (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ) : sR (Function.update f w φ) f' w = sR f f' w :=
  LinearMap.ext fun ψ => funext fun g => by
    show ψ (g.1 w) * ((∏ w' ∈ Finset.univ.erase w, Function.update f w φ w' (g.1 w')) * _) = ψ (g.1 w) * ((∏ w' ∈ Finset.univ.erase w, f w' (g.1 w')) * _)
    congr 2
    exact Finset.prod_congr rfl fun w' h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
theorem complexSlot_update (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ) : sC f (Function.update f' w φ) w = sC f f' w :=
  LinearMap.ext fun ψ => funext fun g => by
    show ψ (g.2 w) * (_ * ∏ w' ∈ Finset.univ.erase w, Function.update f' w φ w' (g.2 w')) = ψ (g.2 w) * (_ * ∏ w' ∈ Finset.univ.erase w, f' w' (g.2 w'))
    congr 2
    exact Finset.prod_congr rfl fun w' h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
theorem realSlot_rightTranslate (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w a φ) :
    sR f f' w (rt a φ) = rt (((MonoidHom.fst _ _).comp (jR (ι := Fin m) w)) a) (sR f f' w φ) := funext fun g => by
  show _ = sR f f' w φ (g * _)
  rw [sR_eq f f' w φ, pur_mul_jR, realSlot_update, Function.update_self]
theorem complexSlot_rightTranslate (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w a φ) :
    sC f f' w (rt a φ) = rt (((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) a) (sC f f' w φ) := funext fun g => by
  show _ = sC f f' w φ (g * _)
  rw [sC_eq f f' w φ, pur_mul_jC, complexSlot_update, Function.update_self]
theorem sR_ap (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ g) :
    sR f f' w φ g = φ (g.1 w) * ((∏ w' ∈ Finset.univ.erase w, f w' (g.1 w')) * ∏ w', f' w' (g.2 w')) := rfl
theorem sC_ap (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w φ g) :
    sC f f' w φ g = φ (g.2 w) * ((∏ w', f w' (g.1 w')) * ∏ w' ∈ Finset.univ.erase w, f' w' (g.2 w')) := rfl
theorem sR_has (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w) {φ} (hφ : SmoothG φ) (X g) :
    HasDerivAt (fun t : ℝ => sR f f' w φ (g * ((MonoidHom.fst _ _).comp (jR (ι := Fin m) w)) (matrixExpGL X t)))
      (sR f f' w (lieDerivativeAlong (.id _) X φ) g) 0 := by
  have e : ∀ t : ℝ, sR f f' w φ (g * ((MonoidHom.fst _ _).comp (jR (ι := Fin m) w)) (matrixExpGL X t)) =
      φ (g.1 w * matrixExpGL X t) * ((∏ w' ∈ Finset.univ.erase w, f w' (g.1 w')) * ∏ w', f' w' (g.2 w')) := fun t => by
    rw [show φ (g.1 w * matrixExpGL X t) = rt (matrixExpGL X t) φ (g.1 w) from rfl, ← sR_ap, realSlot_rightTranslate]; rfl
  simp only [e]
  exact (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG hφ X (g.1 w)).mul_const _
theorem sC_has (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w) {φ} (hφ : SmoothG φ) (X g) :
    HasDerivAt (fun t : ℝ => sC f f' w φ (g * ((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) (matrixExpGL X t)))
      (sC f f' w (lieDerivativeAlong (.id _) X φ) g) 0 := by
  have e : ∀ t : ℝ, sC f f' w φ (g * ((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) (matrixExpGL X t)) =
      φ (g.2 w * matrixExpGL X t) * ((∏ w', f w' (g.1 w')) * ∏ w' ∈ Finset.univ.erase w, f' w' (g.2 w')) := fun t => by
    rw [show φ (g.2 w * matrixExpGL X t) = rt (matrixExpGL X t) φ (g.2 w) from rfl, ← sC_ap, complexSlot_rightTranslate]; rfl
  simp only [e]
  exact (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG hφ X (g.2 w)).mul_const _
theorem sCc_has (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (w) {φ} (hφ : SmoothG φ) (X) :
    ∃ Y, ∀ g, HasDerivAt (fun t : ℝ => sC f f' w φ (g * ((MonoidHom.fst _ _).comp ((jC (ι := Fin m) w).comp (cj m))) (matrixExpGL X t)))
      (sC f f' w (lieDerivativeAlong (.id _) Y φ) g) 0 := by
  obtain ⟨Y, hY⟩ := RamanujanSelberg.CapelliAlongHomomorphism.cEx X
  refine ⟨Y, fun g => ?_⟩
  have e : (fun t : ℝ => sC f f' w φ (g * ((MonoidHom.fst _ _).comp ((jC (ι := Fin m) w).comp (cj m))) (matrixExpGL X t))) =
      fun t : ℝ => sC f f' w φ (g * ((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) (matrixExpGL Y t)) := funext fun t => by
    simp only [MonoidHom.comp_apply, hY]
  rw [e]; exact sC_has f f' w hφ Y g
variable {P : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)} {Q : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)}
theorem pure_mem_archimedeanTensorSubmodule {f f'} (hf : ∀ w, f w ∈ P w) (hf' : ∀ w, f' w ∈ Q w) : archimedeanPureTensor f f' ∈ ArchimedeanTensorSubmodule P Q :=
  Submodule.subset_span ⟨f, f', hf, hf', rfl⟩
theorem update_mem_submodule {ι α : Type} [DecidableEq ι] {R : ι → Submodule ℂ (α → ℂ)} {f : ι → α → ℂ} (hf : ∀ w, f w ∈ R w) (w) {φ}
    (hφ : φ ∈ R w) : ∀ w', Function.update f w φ w' ∈ R w' := fun w' => by
  by_cases e : w' = w
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact hf w'
theorem sR_mem {f f'} (hf : ∀ w, f w ∈ P w) (hf' : ∀ w, f' w ∈ Q w) (w) {φ} (hφ : φ ∈ P w) : sR f f' w φ ∈ ArchimedeanTensorSubmodule P Q := by
  rw [sR_eq]; exact pure_mem_archimedeanTensorSubmodule (update_mem_submodule hf w hφ) hf'
theorem sC_mem {f f'} (hf : ∀ w, f w ∈ P w) (hf' : ∀ w, f' w ∈ Q w) (w) {φ} (hφ : φ ∈ Q w) : sC f f' w φ ∈ ArchimedeanTensorSubmodule P Q := by
  rw [sC_eq]; exact pure_mem_archimedeanTensorSubmodule hf (update_mem_submodule hf' w hφ)
theorem rightTranslate_mem_archimedeanTensorSubmodule (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) {κ : ArchimedeanGL₃ K m} (hκ : κ ∈ ArchimedeanMaximalCompactGL K m) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) :
    rt κ F ∈ ArchimedeanTensorSubmodule P Q := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hκ
  have : ArchimedeanTensorSubmodule P Q ≤ (ArchimedeanTensorSubmodule P Q).comap (AutomorphicRepresentationsGL.Loc.rtL κ) := Submodule.span_le.2 (by
    rintro _ ⟨f, f', hf, hf', rfl⟩
    exact pure_mem_archimedeanTensorSubmodule (fun w => (hP w _ (hf w)).2.2.1 _ ((Subgroup.mem_pi Set.univ).1 h1 w (Set.mem_univ w)))
      (fun w => (hQ w _ (hf' w)).2.2.1 _ ((Subgroup.mem_pi Set.univ).1 h2 w (Set.mem_univ w))))
  exact this hF
theorem has_span {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin m) 𝕜 →* ArchimedeanGL₃ K m) (X : Matrix (Fin m) (Fin m) 𝕜)
    (h : ∀ f f', (∀ w, f w ∈ P w) → (∀ w, f' w ∈ Q w) → ∃ F' ∈ ArchimedeanTensorSubmodule P Q, ∀ g,
      HasDerivAt (fun t : ℝ => archimedeanPureTensor f f' (g * j (matrixExpGL X t))) (F' g) 0) :
    ∀ F ∈ ArchimedeanTensorSubmodule P Q, lieDerivativeAlong j X F ∈ ArchimedeanTensorSubmodule P Q ∧ ∀ g, HasDerivAt (fun t : ℝ => F (g * j (matrixExpGL X t))) (lieDerivativeAlong j X F g) 0 := by
  have key : ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∃ F' ∈ ArchimedeanTensorSubmodule P Q, ∀ g, HasDerivAt (fun t : ℝ => F (g * j (matrixExpGL X t))) (F' g) 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF => obtain ⟨f, f', hf, hf', rfl⟩ := hF; exact h f f' hf hf'
    | zero => exact ⟨0, zero_mem _, fun g => hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ma, da⟩ := ha; obtain ⟨b', mb, db⟩ := hb
      exact ⟨a' + b', add_mem ma mb, fun g => (da g).add (db g)⟩
    | smul c a _ ha =>
      obtain ⟨a', ma, da⟩ := ha
      exact ⟨c • a', Submodule.smul_mem _ c ma, fun g => (da g).const_mul c⟩
  intro F hF
  obtain ⟨F', m', d⟩ := key F hF
  have e : lieDerivativeAlong j X F = F' := funext fun g => (d g).deriv
  exact ⟨e ▸ m', fun g => e ▸ d g⟩
theorem archimedeanTensorSubmodule_lieDeriv_stable (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) : AtI (K := K) (n := m) fun _ _ j => ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q,
    lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F ∈ ArchimedeanTensorSubmodule P Q ∧
      ∀ g, HasDerivAt (fun t : ℝ => F (g * ((MonoidHom.fst _ _).comp j) (matrixExpGL X t))) (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F g) 0 := by
  refine ⟨fun w X => has_span _ X fun f f' hf hf' => ⟨_, sR_mem hf hf' w ((hP w _ (hf w)).2.2.2 X), fun g => ?_⟩,
    fun w => ⟨fun X => has_span _ X fun f f' hf hf' => ⟨_, sC_mem hf hf' w ((hQ w _ (hf' w)).2.2.2 X), fun g => ?_⟩,
      fun X => has_span _ X fun f f' hf hf' => ?_⟩⟩
  · have := sR_has f f' w (hP w _ (hf w)).1 X g
    rwa [sR_eq, Function.update_eq_self] at this
  · have := sC_has f f' w (hQ w _ (hf' w)).1 X g
    rwa [sC_eq, Function.update_eq_self] at this
  · obtain ⟨Y, hY⟩ := sCc_has f f' w (hQ w _ (hf' w)).1 X
    refine ⟨_, sC_mem hf hf' w ((hQ w _ (hf' w)).2.2.2 Y), fun g => ?_⟩
    have := hY g
    rwa [sC_eq, Function.update_eq_self] at this
end FontaineMazurTheory.E0
