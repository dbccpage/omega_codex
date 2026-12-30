import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.ExtensionToEmbeddingProduct
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison
variable {n : ℕ} {I : Type} [Fintype I]

def co (k : I → GL (Fin n) ℂ) : I × Fin n × Fin n → ℂ := fun x => (k x.1).val x.2.1 x.2.2
def dd (k : I → GL (Fin n) ℂ) : ℂ := ∏ i, (k i).val.det
theorem dd_ne_zero₃ (k : I → GL (Fin n) ℂ) : dd k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => ((Matrix.isUnit_iff_isUnit_det _).1 (k i).isUnit).ne_zero
def IsRegularFunction₂ (f : (I → GL (Fin n) ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (I × Fin n × Fin n) ℂ, ∃ m : ℕ, ∀ k, f k = MvPolynomial.eval (co k) P / dd k ^ m
def dP : MvPolynomial (I × Fin n × Fin n) ℂ :=
  ∏ i, (Matrix.of fun a b => MvPolynomial.X (i, a, b)).det
theorem eval_det_mvPolynomial_X (i : I) (k : I → GL (Fin n) ℂ) :
    MvPolynomial.eval (co k) (Matrix.of fun a b => MvPolynomial.X (i, a, b) :
      Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) ℂ)).det = (k i).val.det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [co]
theorem eval_dP (k : I → GL (Fin n) ℂ) : MvPolynomial.eval (co k) (dP (I := I) (n := n)) = dd k := by
  unfold dP dd
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => eval_det_mvPolynomial_X i k
theorem isRegularFunction_const (c : ℂ) : IsRegularFunction₂ (fun _ : I → GL (Fin n) ℂ => c) :=
  ⟨MvPolynomial.C c, 0, fun k => by simp⟩
theorem isRegularFunction_entry (i : I) (a b : Fin n) : IsRegularFunction₂ (fun k : I → GL (Fin n) ℂ => (k i).val a b) :=
  ⟨MvPolynomial.X (i, a, b), 0, fun k => by simp [co]⟩
theorem IsRegularFunction₂.mul {f g : (I → GL (Fin n) ℂ) → ℂ} (hf : IsRegularFunction₂ f) (hg : IsRegularFunction₂ g) : IsRegularFunction₂ (fun k => f k * g k) := by
  obtain ⟨P, m, hP⟩ := hf
  obtain ⟨Q, l, hQ⟩ := hg
  exact ⟨P * Q, m + l, fun k => by simp only; rw [hP, hQ, map_mul, pow_add, div_mul_div_comm]⟩
theorem IsRegularFunction₂.add {f g : (I → GL (Fin n) ℂ) → ℂ} (hf : IsRegularFunction₂ f) (hg : IsRegularFunction₂ g) : IsRegularFunction₂ (fun k => f k + g k) := by
  obtain ⟨P, m, hP⟩ := hf
  obtain ⟨Q, l, hQ⟩ := hg
  refine ⟨P * dP ^ l + dP ^ m * Q, m + l, fun k => ?_⟩
  simp only [map_add, map_mul, map_pow, eval_dP]
  rw [hP, hQ, pow_add, div_add_div _ _ (pow_ne_zero _ (dd_ne_zero₃ k)) (pow_ne_zero _ (dd_ne_zero₃ k))]
theorem isRegularFunction_prod {J : Type} (s : Finset J) (f : J → (I → GL (Fin n) ℂ) → ℂ) (h : ∀ j ∈ s, IsRegularFunction₂ (f j)) :
    IsRegularFunction₂ (fun k => ∏ j ∈ s, f j k) := by
  induction s using Finset.induction with
  | empty => simpa using isRegularFunction_const (I := I) (n := n) 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem isRegularFunction_sum {J : Type} (s : Finset J) (f : J → (I → GL (Fin n) ℂ) → ℂ) (h : ∀ j ∈ s, IsRegularFunction₂ (f j)) :
    IsRegularFunction₂ (fun k => ∑ j ∈ s, f j k) := by
  induction s using Finset.induction with
  | empty => simpa using isRegularFunction_const (I := I) (n := n) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem isRegularFunction_mvPolynomial_eval {σ : Type} (x : (I → GL (Fin n) ℂ) → σ → ℂ) (hx : ∀ s, IsRegularFunction₂ (fun k => x k s))
    (P : MvPolynomial σ ℂ) : IsRegularFunction₂ (fun k => MvPolynomial.eval (x k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using isRegularFunction_const (I := I) (n := n) c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p s hp => simpa using hp.mul (hx s)
theorem isRegularFunction_det (A : (I → GL (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ) (h : ∀ a b, IsRegularFunction₂ (fun k => A k a b)) :
    IsRegularFunction₂ (fun k => (A k).det) := by
  simp only [Matrix.det_apply']
  exact isRegularFunction_sum _ _ fun p _ => (isRegularFunction_const _).mul (isRegularFunction_prod _ _ fun a _ => h _ _)
theorem isRegularFunction_inv_det (i : I) : IsRegularFunction₂ (fun k : I → GL (Fin n) ℂ => ((k i).val.det)⁻¹) := by
  refine ⟨∏ l ∈ Finset.univ.erase i, (Matrix.of fun a b => MvPolynomial.X (l, a, b)).det, 1, fun k => ?_⟩
  rw [map_prod, Finset.prod_congr rfl (fun l _ => eval_det_mvPolynomial_X l k), pow_one]
  unfold dd
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (k l).val.det) (Finset.mem_univ i)]
  have h : ∏ l ∈ Finset.univ.erase i, (k l).val.det ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => ((Matrix.isUnit_iff_isUnit_det _).1 (k l).isUnit).ne_zero
  rw [div_mul_cancel_right₀ h]
theorem isRegularFunction_inv_entry (i : I) (a b : Fin n) : IsRegularFunction₂ (fun k : I → GL (Fin n) ℂ => ((k i)⁻¹ : GL (Fin n) ℂ).val a b) := by
  have e : ∀ k : I → GL (Fin n) ℂ, ((k i)⁻¹ : GL (Fin n) ℂ).val a b =
      ((k i).val.det)⁻¹ * ((k i).val.updateRow b (Pi.single a 1)).det := fun k => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_apply]
  simp only [e]
  refine (isRegularFunction_inv_det i).mul (isRegularFunction_det _ fun c d => ?_)
  by_cases hc : c = b
  · simpa [Matrix.updateRow_apply, hc] using isRegularFunction_const (I := I) (n := n) _
  · simpa [Matrix.updateRow_apply, hc] using isRegularFunction_entry i c d

theorem thGL_thGL (X : GL (Fin n) ℂ) : inverseTransposeHom₄ (inverseTransposeHom₄ X) = X :=
  Units.ext (Matrix.transpose_transpose X.val)

def untwistCoordinate (p : Prop) (i : I) : (I → GL (Fin n) ℂ) →* GL (Fin n) ℂ :=
  (if p then MonoidHom.id _ else inverseTransposeHom₄).comp (Pi.evalMonoidHom _ i)
theorem isA_unt_entry (p : Prop) (i : I) (a b : Fin n) : IsRegularFunction₂ (fun k => (untwistCoordinate (n := n) p i k).val a b) := by
  by_cases hp : p
  · simpa [untwistCoordinate, hp] using isRegularFunction_entry i a b
  · simpa [untwistCoordinate, hp, inverseTransposeHom₄] using isRegularFunction_inv_entry i b a
theorem isA_unt_inv_entry (p : Prop) (i : I) (a b : Fin n) :
    IsRegularFunction₂ (fun k => ((untwistCoordinate (n := n) p i k)⁻¹ : GL (Fin n) ℂ).val a b) := by
  by_cases hp : p
  · simpa [untwistCoordinate, hp] using isRegularFunction_inv_entry i a b
  · simpa [untwistCoordinate, hp, inverseTransposeHom₄] using isRegularFunction_entry i b a
theorem isRegularFunction_representation_entry {d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) {m : ℕ}
    (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g a b, ξ g a b * g.val.det ^ m = MvPolynomial.eval (fun q => g.val q.1 q.2) (P a b))
    (y : (I → GL (Fin n) ℂ) → GL (Fin n) ℂ) (hy : ∀ c d, IsRegularFunction₂ (fun k => (y k).val c d))
    (hy' : ∀ c d, IsRegularFunction₂ (fun k => ((y k)⁻¹ : GL (Fin n) ℂ).val c d))
    (a b : Fin d) : IsRegularFunction₂ (fun k => ξ (y k) a b) := by
  have e : ∀ g : GL (Fin n) ℂ, ξ g a b =
      MvPolynomial.eval (fun q => g.val q.1 q.2) (P a b) * (g⁻¹ : GL (Fin n) ℂ).val.det ^ m := fun g => by
    rw [← hP g a b, mul_assoc, ← mul_pow, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.det_one, one_pow, mul_one]
  have h0 : IsRegularFunction₂ (fun k => ∏ _x ∈ Finset.range m, ((y k)⁻¹ : GL (Fin n) ℂ).val.det) :=
    isRegularFunction_prod (Finset.range m) (fun _ k => ((y k)⁻¹ : GL (Fin n) ℂ).val.det)
      fun _ _ => isRegularFunction_det (fun k => ((y k)⁻¹ : GL (Fin n) ℂ).val) hy'
  have eq : (fun k => ξ (y k) a b) = fun k => MvPolynomial.eval (fun q => (y k).val q.1 q.2) (P a b) *
      ∏ _x ∈ Finset.range m, ((y k)⁻¹ : GL (Fin n) ℂ).val.det := funext fun k => by
    rw [Finset.prod_const, Finset.card_range]
    exact e (y k)
  rw [eq]
  have h1 : ∀ s : Fin n × Fin n, IsRegularFunction₂ (fun k => (fun q => (y k).val q.1 q.2) s) := fun s => hy s.1 s.2
  have h2 : IsRegularFunction₂ (fun k => MvPolynomial.eval ((fun k q => (y k).val q.1 q.2) k) (P a b)) := isRegularFunction_mvPolynomial_eval _ h1 (P a b)
  exact IsRegularFunction₂.mul h2 h0
theorem isRegularFunction_highestWeight_entry {d : ℕ} {w : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep w ξ) (p : Prop) (i : I)
    (a b : Fin d) : IsRegularFunction₂ (fun k => ξ (untwistCoordinate p i k) a b) := by
  obtain ⟨⟨m, P, hP⟩, -, -⟩ := hξ
  exact isRegularFunction_representation_entry ξ P hP (fun k => untwistCoordinate p i k) (isA_unt_entry p i) (isA_unt_inv_entry p i) a b

end ArtinGaloisProofs.ExtensionToEmbeddingProduct

namespace ArtinGaloisProofs.ExtensionToEmbeddingProduct
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}

def model (l : ArtinGalois.RCt.WeightWithModels E N) (P : (E →+* ℂ) → Prop) :
    ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix l.δ l.δ ℂ where
  toFun k := Matrix.of fun p q => ∏ i, l.ξ i (untwistCoordinate (P (AutomorphicRepresentationsGL.coE i)) (AutomorphicRepresentationsGL.coE i) k) (p i).1 (q i).1 *
    l.ξ' i (untwistCoordinate (P (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) k) (p i).2 (q i).2
  map_one' := by
    ext p q
    by_cases h : p = q
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [Matrix.of_apply, Matrix.one_apply_ne h]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [map_one]
      by_cases h1 : (p i).1 = (q i).1
      · rw [Matrix.one_apply_ne (fun h2 => hi (Prod.ext h1 h2)), mul_zero]
      · rw [Matrix.one_apply_ne h1, zero_mul]
  map_mul' g h := by
    ext p q
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => by ring

def rep (l : ArtinGalois.RCt.WeightWithModels E N) (P : (E →+* ℂ) → Prop) {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] (l.δ → ℂ)) : Representation ℂ ((E →+* ℂ) → GL (Fin N) ℂ) V where
  toFun k := e.symm.toLinearMap ∘ₗ Matrix.mulVecLin (model l P k) ∘ₗ e.toLinearMap
  map_one' := by ext v; simp
  map_mul' g h := by
    ext v
    simp only [map_mul, Matrix.mulVecLin_mul, Module.End.mul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.apply_symm_apply]

end ArtinGaloisProofs.ExtensionToEmbeddingProduct

open ArtinGaloisProofs.ExtensionToEmbeddingProduct ArtinGalois.Fam in
theorem ArtinGalois.HarmonicFormComparison.extEx_holds : ArtinGalois.HarmonicFormComparison.ExtEx := by
  unfold ArtinGalois.HarmonicFormComparison.ExtEx
  intro B D j wt V _ _ σ hσ
  obtain ⟨l, e, -, he⟩ := hσ
  refine ⟨rep l (Phi D j) e, fun γ => ?_, fun v ℓ => ?_⟩
  · refine LinearMap.ext fun v => e.injective (funext fun p => ?_)
    rw [he]
    simp only [rep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => congrArg (· * e v q) ?_
    have key : ∀ ι : D.K →+* ℂ, untwistCoordinate (Phi D j ι) ι (fun ι => if Phi D j ι then Matrix.GeneralLinearGroup.map ι γ
        else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map ι γ)) = Matrix.GeneralLinearGroup.map ι γ := fun ι => by
      by_cases hp : Phi D j ι <;> simp [untwistCoordinate, hp, thGL_thGL]
    show _ = ∏ i, _
    simp only [ArtinGalois.RCt.WeightWithModels.ent, key]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
  · have h : ArtinGaloisProofs.ExtensionToEmbeddingProduct.IsRegularFunction₂ (fun k => ℓ (rep l (Phi D j) e k v)) := by
      have e2 : ∀ k, ℓ (rep l (Phi D j) e k v) =
          ∑ p, (∑ q, model l (Phi D j) k p q * e v q) * ℓ (e.symm (Pi.single p 1)) := fun k => by
        have h0 : model l (Phi D j) k *ᵥ e v = ∑ p, (model l (Phi D j) k *ᵥ e v) p • Pi.single p (1 : ℂ) :=
          pi_eq_sum_univ' _
        show ℓ (e.symm (model l (Phi D j) k *ᵥ e v)) = _
        rw [h0, map_sum, map_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [map_smul, map_smul, smul_eq_mul]; rfl
      simp only [e2]
      refine isRegularFunction_sum _ _ fun p _ => (isRegularFunction_sum _ _ fun q _ => IsRegularFunction₂.mul ?_ (isRegularFunction_const _)).mul (isRegularFunction_const _)
      exact isRegularFunction_prod _ _ fun i _ => (isRegularFunction_highestWeight_entry (l.hw i) _ _ _ _).mul (isRegularFunction_highestWeight_entry (l.hw' i) _ _ _ _)
    obtain ⟨P, m, hP⟩ := h
    exact ⟨P, m, fun k => (hP k).trans (by rw [dd, ← Finset.prod_pow]; rfl)⟩
