import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatEquation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Products
open Matrix MvPowerSeries Filter Topology ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor hasTaylor hasTaylor_apply)
open MumfordTateTateForms (tc)

theorem tsum_mul_tsum {α β : Type} (f : α → ℂ) (g : β → ℂ) :
    (∑' i, f i) * ∑' j, g j = ∑' z : α × β, f z.1 * g z.2 := by
  by_cases h : Summable fun z : α × β => f z.1 * g z.2
  · simp only [h.tsum_prod, tsum_mul_left, tsum_mul_right]
  rw [tsum_eq_zero_of_not_summable h, mul_eq_zero]
  exact (not_and_or.1 fun k : Summable f ∧ Summable g => h (summable_mul_of_summable_norm k.1.norm k.2.norm)).imp
    tsum_eq_zero_of_not_summable tsum_eq_zero_of_not_summable

section series
variable {σ τ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem hasTaylor_rename {f : (σ → ℂ) → ℂ} (h : AnalyticAt ℂ f 0) (e : σ ↪ κ) :
    HasTaylor (fun u : κ → ℂ => f (u ∘ e)) (rename e (tc f)) := by
  rw [rename_eq_subst]
  exact (hasTaylor h).comp (fun i => hasTaylor_apply (e i)) rfl

theorem exists_coeff_taylorSeries_mul (e : σ ⊕ τ ≃ κ) (d : κ →₀ ℕ) : ∃ d₁ d₂, ∀ (f : (σ → ℂ) → ℂ) (g : (τ → ℂ) → ℂ),
    AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    coeff d (tc fun u => f (u ∘ e ∘ .inl) * g (u ∘ e ∘ .inr)) = coeff d₁ (tc f) * coeff d₂ (tc g) := by
  let e₁ : σ ↪ κ := .trans .inl e.toEmbedding
  let e₂ : τ ↪ κ := .trans .inr e.toEmbedding
  let d₁ := Finsupp.equivFunOnFinite.symm (d ∘ e₁)
  let d₂ := Finsupp.equivFunOnFinite.symm (d ∘ e₂)
  have split (x : σ →₀ ℕ) (y : τ →₀ ℕ) : x.embDomain e₁ + y.embDomain e₂ = d ↔ x = d₁ ∧ y = d₂ := by
    have h₁ (i) : y.embDomain e₂ (e₁ i) = 0 := Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e₁, e₂])
    have h₂ (i) : x.embDomain e₁ (e₂ i) = 0 := Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e₁, e₂])
    have all (p : κ → Prop) : (∀ k, p k) ↔ (∀ i, p (e₁ i)) ∧ ∀ j, p (e₂ j) := e.surjective.forall.trans Sum.forall
    simp [Finsupp.ext_iff, all, h₁, h₂, d₁, d₂]
  refine ⟨d₁, d₂, fun f g hf hg => ?_⟩
  refine (congrArg (coeff d) ((hasTaylor_rename hf e₁).mul (hasTaylor_rename hg e₂)).tc_eq).trans ?_
  rw [coeff_mul, Finset.sum_eq_single_of_mem (d₁.embDomain e₁, d₂.embDomain e₂) (by simp [split]),
    coeff_embDomain_rename, coeff_embDomain_rename]
  rintro ⟨x, y⟩ sum ne
  by_contra h
  obtain ⟨x, rfl⟩ := not_imp_comm.1 (coeff_rename_eq_zero e₁ (tc f) (x := x)) (left_ne_zero_of_mul h)
  obtain ⟨y, rfl⟩ := not_imp_comm.1 (coeff_rename_eq_zero e₂ (tc g) (x := y)) (right_ne_zero_of_mul h)
  simp only [← Finsupp.embDomain_eq_mapDomain] at sum ne
  obtain ⟨rfl, rfl⟩ := (split x y).1 (by simpa using sum)
  exact ne rfl

end series

variable {a b : ℕ}

section matrices
variable {R : Type} [CommRing R] (γ : Mat (a + a) R) (δ : Mat (b + b) R) (x : Fin (a + b + (a + b)) → R)

theorem prodMatrix_mulVec_inl :
    (prodMatrix γ δ *ᵥ x) ∘ prodIndex a b ∘ .inl = γ *ᵥ x ∘ prodIndex a b ∘ .inl :=
  funext fun i => prodMatrix_mulVec γ δ x (.inl i)

theorem prodMatrix_mulVec_inr :
    (prodMatrix γ δ *ᵥ x) ∘ prodIndex a b ∘ .inr = δ *ᵥ x ∘ prodIndex a b ∘ .inr :=
  funext fun i => prodMatrix_mulVec γ δ x (.inr i)

end matrices

theorem complexTheta_prod (A : Mat a ℂ) (B : Mat b ℂ) : complexTheta (prod A B) =
    fun x => complexTheta A (x ∘ prodIndex a b ∘ .inl) * complexTheta B (x ∘ prodIndex a b ∘ .inr) := by
  ext x
  unfold complexTheta
  rw [tsum_mul_tsum, ← (Fin.appendEquiv a b).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [← Complex.exp_add, ← mul_add, add_add_add_comm]
  congr 3 <;> simp [dotProduct, mulVec, Fin.sum_univ_add, prod, prodIndex_inl_castAdd, prodIndex_inl_natAdd,
    prodIndex_inr_castAdd, prodIndex_inr_natAdd, -Fin.natAdd_eq_addNat]

theorem complexWeyl_prod (x : Fin (a + b + (a + b)) → ℂ) (F : (Fin (a + a) → ℂ) → ℂ) (G : (Fin (b + b) → ℂ) → ℂ) :
    (complexWeyl x fun u => F (u ∘ prodIndex a b ∘ .inl) * G (u ∘ prodIndex a b ∘ .inr)) = fun u =>
      complexWeyl (x ∘ prodIndex a b ∘ .inl) F (u ∘ prodIndex a b ∘ .inl) *
        complexWeyl (x ∘ prodIndex a b ∘ .inr) G (u ∘ prodIndex a b ∘ .inr) := by
  ext u
  unfold complexWeyl
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← mul_add]
  refine congrArg₂ (fun t z : ℂ => Complex.exp (Real.pi * Complex.I * t) * z) ?_ rfl
  simp [riemannForm_prod, dotProduct, ← (prodIndex a b).sum_comp, prodMatrix_mulVec]

theorem thetaGerm_prod (A : Mat a ℂ) (B : Mat b ℂ) (N m β u) : thetaGerm (prod A B) N m β u =
    thetaGerm A N (m ∘ prodIndex a b ∘ .inl) (β ∘ prodIndex a b ∘ .inl) (u ∘ prodIndex a b ∘ .inl) *
      thetaGerm B N (m ∘ prodIndex a b ∘ .inr) (β ∘ prodIndex a b ∘ .inr) (u ∘ prodIndex a b ∘ .inr) := by
  rw [thetaGerm, complexTheta_prod, complexWeyl_prod, complexWeyl_prod]
  rfl

theorem eventually_analyticAt_thetaGerm {A : Mat a ℂ} (hA : IsPeriodMatrix A) (S : Mat a ℂ) (N m β) :
    ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ (thetaGerm (A + t • S) N m β) 0 := by
  have joint := Comparison.analyticAt_thetaGerm (Ω := fun z : ℂ × _ => A + z.1 • S) (e := 0) (by simpa)
    (fun _ _ => analyticAt_const.add (analyticAt_fst.mul analyticAt_const)) analyticAt_snd N m β
  exact joint.eventually_analyticAt.curry_nhds.mono fun _ h => h.self_of_nhds.curry_right

theorem exists_coeff_thetaJet_prod (d : Fin (a + b + (a + b)) →₀ ℕ) : ∃ d₁ d₂, ∀ A B T T' N m β,
    AnalyticAt ℂ (thetaGerm A N (m ∘ prodIndex a b ∘ .inl) (β ∘ prodIndex a b ∘ .inl)) 0 →
    AnalyticAt ℂ (thetaGerm B N (m ∘ prodIndex a b ∘ .inr) (β ∘ prodIndex a b ∘ .inr)) 0 →
      (thetaJet (prod A B) (prodMatrix T T') N m β).coeff d =
        (thetaJet A T N (m ∘ prodIndex a b ∘ .inl) (β ∘ prodIndex a b ∘ .inl)).coeff d₁ *
          (thetaJet B T' N (m ∘ prodIndex a b ∘ .inr) (β ∘ prodIndex a b ∘ .inr)).coeff d₂ := by
  obtain ⟨d₁, d₂, H⟩ := exists_coeff_taylorSeries_mul (prodIndex a b) d
  refine ⟨d₁, d₂, fun A B T T' N m β hA hB => ?_⟩
  simp only [thetaJet, thetaGerm_prod, prodMatrix_mulVec_inl, prodMatrix_mulVec_inr]
  have kA := ((hasTaylor hA).comp (Comparison.hasTaylor_mulVec T) (mulVec_zero _)).1
  have kB := ((hasTaylor hB).comp (Comparison.hasTaylor_mulVec T') (mulVec_zero _)).1
  exact (H _ _ kA kB :)

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Products
