import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Jets

open Complex Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
variable {g : ℕ} {κ : Type} [Fintype κ] {S S' : Set (MP κ ℂ)} {θ θ' : κ → (Fin g → ℂ) → ℂ} {r : Option (Fin g) → κ → ℂ}

def IsTangentVector₂ (S : Set (MP κ ℂ)) (c x : κ → ℂ) : Prop := ∀ F ∈ S, ∑ i, eval c (pderiv i F) * x i = 0

theorem tangent_eq_zero_of_mulVec_eq_zero {c : κ → ℂ} (h : Smt S g c) (hs : ∀ y : Option (Fin g) → ℂ, ∃ x, IsTangentVector₂ S c x ∧ of r *ᵥ x = y) {x} (hx : IsTangentVector₂ S c x)
    (h0 : of r *ᵥ x = 0) : x = 0 := by
  classical
  let W := Submodule.span ℂ ((fun f i => eval c (pderiv i f)) '' S)
  let T := (W.map (dotProductEquiv ℂ κ).toLinearMap).dualCoannihilator
  have hT : ∀ x, IsTangentVector₂ S c x → x ∈ T := fun x hx => by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨w, hw, rfl⟩
    change w ⬝ᵥ x = 0
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨F, hF, rfl⟩ := hw; exact hx F hF
    | zero => simp
    | add a b _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul a b _ p => rw [smul_dotProduct, p, smul_zero]
  have d := Subspace.finrank_add_finrank_dualCoannihilator_eq (W.map (dotProductEquiv ℂ κ).toLinearMap)
  rw [LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card] at d
  have d' : Module.finrank ℂ T = Module.finrank ℂ (Option (Fin g) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
    have : Module.finrank ℂ W + g + 1 = Fintype.card κ := h
    change _ + Module.finrank ℂ T = _ at d
    omega
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d' (f := (of r).mulVecLin.domRestrict T)).2 fun y => by
    obtain ⟨x, a, b⟩ := hs y
    exact ⟨⟨x, hT x a⟩, b⟩
  have := i (a₁ := ⟨x, hT x hx⟩) (a₂ := 0) (by rw [map_zero]; exact h0)
  exact congrArg Subtype.val this

def fj (r : Option (Fin g) → κ → ℂ) (θ : κ → (Fin g → ℂ) → ℂ) (j : Option (Fin g)) (z : Fin g → ℂ) : ℂ := ∑ i, r j i * θ i z
def nN (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Mat ℂ g := of fun j => gr (f (some j))
def Par (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Prop := ∀ z, f none (-z) = f none z ∧ ∀ j, f (some j) (-z) = -f (some j) z
def TakesValuesInCone (S : Set (MP κ ℂ)) (θ : κ → (Fin g → ℂ) → ℂ) : Prop :=
  (∀ i, AnalyticEverywhere (θ i)) ∧ ∀ F ∈ S, (∃ e, F.IsHomogeneous e) ∧ ∀ z, eval (fun i => θ i z) F = 0
def Nm (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Prop := Par f ∧ f none 0 ≠ 0 ∧ nN f = f none 0 • 1 ∧ HessianAtOrigin (f none) = 0

theorem TakesValuesInCone.tg (h : TakesValuesInCone S θ) (a : ℂ) (v : Fin g → ℂ) : IsTangentVector₂ S (fun i => θ i 0) fun i => a * θ i 0 + gr (θ i) ⬝ᵥ v := fun F hF => by
  obtain ⟨⟨e, he⟩, h0⟩ := h.2 F hF
  have p := congrArg (eval fun i => θ i 0) he.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, h0, mul_zero] at p
  have q : ∑ k, (∑ i, eval (fun i => θ i 0) (pderiv i F) * gr (θ i) k) * v k = 0 := by
    simp [fun k => (jet_eq h.1 h0 k k).1]
  simp only [Finset.sum_mul] at q
  rw [Finset.sum_comm] at q
  have p' := congrArg (a * ·) p
  simp only [Finset.mul_sum, mul_zero] at p'
  simp only [mul_add, Finset.sum_add_distrib, dotProduct, Finset.mul_sum, ← mul_assoc, q, add_zero]
  rw [← p']
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem rows_mulVec_tangent (h : ∀ i, AnalyticEverywhere (θ i)) (p : Par (fj r θ)) (a : ℂ) (v : Fin g → ℂ) :
    of r *ᵥ (fun i => a * θ i 0 + gr (θ i) ⬝ᵥ v) = fun j => j.elim (a * fj r θ none 0) (nN (fj r θ) *ᵥ v) := by
  have e : ∀ j, (of r *ᵥ fun i => a * θ i 0 + gr (θ i) ⬝ᵥ v) j = a * fj r θ j 0 + gr (fj r θ j) ⬝ᵥ v := fun j => by
    have : gr (fj r θ j) = fun k => ∑ i, r j i * gr (θ i) k := funext (gr_sum h _)
    simp only [this, mulVec, dotProduct, of_apply, fj, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [mul_assoc]
  funext j
  rw [e]
  cases j with
  | none => rw [gr_even (f := fj r θ none) (analyticEverywhere_sum_mul h _) fun z => (p z).1]; simp
  | some j => rw [(hs_odd (f := fj r θ (some j)) (analyticEverywhere_sum_mul h _) fun z => (p z).2 j).2]; simp [nN, mulVec]
theorem TakesValuesInCone.inj (h : TakesValuesInCone S θ) (s : Smt S g fun i => θ i 0) (p : Par (fj r θ)) (h0 : fj r θ none 0 ≠ 0) (h1 : (nN (fj r θ)).det ≠ 0)
    {x} (hx : IsTangentVector₂ S (fun i => θ i 0) x) (hr : of r *ᵥ x = 0) : x = 0 :=
  tangent_eq_zero_of_mulVec_eq_zero s (fun y => ⟨_, h.tg (y none / fj r θ none 0) ((nN (fj r θ))⁻¹ *ᵥ fun j => y (some j)), by
    rw [rows_mulVec_tangent h.1 p, mulVec_mulVec, mul_nonsing_inv _ h1.isUnit, one_mulVec, div_mul_cancel₀ _ h0]
    funext j; cases j <;> rfl⟩) hx hr
theorem TakesValuesInCone.det (h : TakesValuesInCone S θ) (h' : TakesValuesInCone S θ') (s : Smt S g fun i => θ i 0) (p : Par (fj r θ)) (p' : Par (fj r θ'))
    (h0 : fj r θ none 0 ≠ 0) (h1 : (nN (fj r θ)).det ≠ 0) (e : ∀ i, θ' i 0 = θ i 0) (im : ∀ v, (∀ i, gr (θ' i) ⬝ᵥ v = 0) → v = 0) :
    (nN (fj r θ')).det ≠ 0 := fun z => by
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 z
  have a := h'.tg 0 v
  have b := rows_mulVec_tangent h'.1 p' 0 v
  rw [funext e] at a
  have := h.inj s p h0 h1 a (by rw [b, hv]; funext j; cases j <;> simp)
  exact v0 (im v fun i => by simpa using congrFun this i)

theorem ev_map (σ : ℂ →+* ℂ) (c : κ → ℂ) (F : MP κ ℂ) : eval (fun i => σ (c i)) (map σ F) = σ (eval c F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b]
  | mul_X p i a => simp [a]
theorem Nm.gr (h : ∀ i, AnalyticEverywhere (θ i)) (n : Nm (fj r θ)) (k j) : ∑ i, r j i * gr (θ i) k = if j = some k then fj r θ none 0 else 0 := by
  have := congrFun (rows_mulVec_tangent h n.1 0 (Pi.single k 1)) j
  rw [n.2.2.1] at this
  cases j <;> simpa [mulVec, dotProduct, Pi.single_apply, one_apply] using this
theorem Nm.hs (h : ∀ i, AnalyticEverywhere (θ i)) (n : Nm (fj r θ)) (k l j) : ∑ i, r j i * HessianAtOrigin (θ i) k l = 0 := by
  rw [← hs_sum h]
  cases j with
  | none => exact congrFun (congrFun n.2.2.2 k) l
  | some j => exact congrFun (congrFun (hs_odd (analyticEverywhere_sum_mul h _) fun z => (n.1 z).2 j).1 k) l
theorem map_rowCombination_zero (σ : ℂ →+* ℂ) (hr : ∀ j i, σ (r j i) = r j i) (e : ∀ i, σ (θ i 0) = θ' i 0) (j) : σ (fj r θ j 0) = fj r θ' j 0 := by
  simp [fj, hr, e]
theorem uni (σ : ℂ →+* ℂ) (hS : S' ⊆ map σ '' S) (h : TakesValuesInCone S θ) (h' : TakesValuesInCone S' θ') (s : Smt S' g fun i => θ' i 0) (n : Nm (fj r θ))
    (n' : Nm (fj r θ')) (hr : ∀ j i, σ (r j i) = r j i) (e : ∀ i, σ (θ i 0) = θ' i 0) (k l) :
    (∀ i, σ (gr (θ i) k) = gr (θ' i) k) ∧ ∀ i, σ (HessianAtOrigin (θ i) k l) = HessianAtOrigin (θ' i) k l := by
  have I := @TakesValuesInCone.inj _ _ _ _ _ _ h' s n'.1 n'.2.1 (by rw [n'.2.2.1]; simp [n'.2.1])
  have m : ∀ F : MP κ ℂ, σ (eval (fun i => θ i 0) F) = eval (fun i => θ' i 0) (map σ F) := fun F => by
    rw [← ev_map, funext e]
  have A : ∀ k i, σ (gr (θ i) k) = gr (θ' i) k := fun k i => by
    refine sub_eq_zero.1 (congrFun (I (x := fun i => σ (gr (θ i) k) - gr (θ' i) k) (fun F' hF' => ?_) (funext fun j => ?_)) i)
    · obtain ⟨F, hF, rfl⟩ := hS hF'
      have a := congrArg σ (jet_eq h.1 (h.2 F hF).2 k k).1
      simp only [map_sum, map_mul, m, ← pderiv_map, map_zero] at a
      simp only [mul_sub, Finset.sum_sub_distrib, a, (jet_eq h'.1 (h'.2 _ hF').2 k k).1, sub_self]
    · have a := congrArg σ (n.gr h.1 k j)
      simp only [map_sum, map_mul, hr, apply_ite σ, map_zero, map_rowCombination_zero σ hr e] at a
      simp only [mulVec, dotProduct, of_apply, mul_sub, Finset.sum_sub_distrib, a, n'.gr h'.1, sub_self, Pi.zero_apply]
  refine ⟨A k, fun i => ?_⟩
  refine sub_eq_zero.1 (congrFun (I (x := fun i => σ (HessianAtOrigin (θ i) k l) - HessianAtOrigin (θ' i) k l) (fun F' hF' => ?_) (funext fun j => ?_)) i)
  · obtain ⟨F, hF, rfl⟩ := hS hF'
    have a := congrArg σ (jet_eq h.1 (h.2 F hF).2 k l).2
    simp only [map_sum, map_mul, map_neg, m, ← pderiv_map, A] at a
    simp only [mul_sub, Finset.sum_sub_distrib, a, (jet_eq h'.1 (h'.2 _ hF').2 k l).2, sub_self]
  · have a := congrArg σ (n.hs h.1 k l j)
    simp only [map_sum, map_mul, hr, map_zero] at a
    simp only [mulVec, dotProduct, of_apply, mul_sub, Finset.sum_sub_distrib, a, n'.hs h'.1, sub_self, Pi.zero_apply]

end MumfordTateTateForms.LG.LevelRing.J
