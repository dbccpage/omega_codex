import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ValueFormula
noncomputable section
namespace ArtinAllFields.EF.An.TensorDistribution
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole M)
open ArtinSoluble.L.Vec (GG Mat Two pol₂)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
  (x : Vec.Pt K) (α β : Pole p (F.Idx N))

structure Has (Ω : GG K N → ℂ_[p]) (c : ℂ_[p]) : Prop where
  inner : ∀ k, (fun k' => Ω (k, k')) ∈ BoundaryVector.dom N false x.χ
  outer : (fun k => tn F false (fun k' => Ω (k, k')) x β) ∈ BoundaryVector.dom N true x.χ
  eq : tn F true (fun k => tn F false (fun k' => Ω (k, k')) x β) x α = c

variable {F x α β} {s : Bool} {φ ψ : GL (Fin N) K → ℂ_[p]} {Ω Ω' : GG K N → ℂ_[p]} {c c' : ℂ_[p]}

theorem dilatedDistribution_add (a : φ ∈ BoundaryVector.dom N s x.χ) (b : ψ ∈ BoundaryVector.dom N s x.χ) : tn F s (fun k => φ k + ψ k) x α = tn F s φ x α + tn F s ψ x α := by
  obtain ⟨T, e⟩ := BoundaryVector.exists_form F s x α
  rw [e _ a, e _ b, ← map_add]; exact e _ (add_mem a b)

theorem dilatedDistribution_const_mul (a : φ ∈ BoundaryVector.dom N s x.χ) (r : ℂ_[p]) : tn F s (fun k => r * φ k) x α = r * tn F s φ x α := by
  obtain ⟨T, e⟩ := BoundaryVector.exists_form F s x α
  rw [e _ a]; exact (e _ (Submodule.smul_mem _ r a)).trans (T.map_smul r φ)

theorem Has.congr (h : Has F x α β Ω c) (e : ∀ k, Ω k = Ω' k) (q : c = c') : Has F x α β Ω' c' := funext e ▸ q ▸ h

theorem Has.prod (a : φ ∈ BoundaryVector.dom N true x.χ) (b : ψ ∈ BoundaryVector.dom N false x.χ) :
    Has F x α β (fun k => φ k.1 * ψ k.2) (tn F true φ x α * tn F false ψ x β) := by
  have e : (fun k => tn F false (fun k' => φ k * ψ k') x β) = fun k => tn F false ψ x β * φ k := funext fun k => (dilatedDistribution_const_mul b _).trans (mul_comm _ _)
  exact ⟨fun k => Submodule.smul_mem _ (φ k) b, Set.mem_of_eq_of_mem e (Submodule.smul_mem _ (tn F false ψ x β) a), by rw [e, dilatedDistribution_const_mul a, mul_comm]⟩

theorem Has.add (a : Has F x α β Ω c) (b : Has F x α β Ω' c') : Has F x α β (fun k => Ω k + Ω' k) (c + c') := by
  have e := funext fun k => dilatedDistribution_add (F := F) (α := β) (a.inner k) (b.inner k)
  exact ⟨fun k => add_mem (a.inner k) (b.inner k), Set.mem_of_eq_of_mem e (add_mem a.outer b.outer), by rw [e, dilatedDistribution_add a.outer b.outer, a.eq, b.eq]⟩

theorem Has.mul (a : Has F x α β Ω c) (r : ℂ_[p]) : Has F x α β (fun k => r * Ω k) (r * c) := by
  have e := funext fun k => dilatedDistribution_const_mul (F := F) (α := β) (a.inner k) r
  exact ⟨fun k => Submodule.smul_mem _ r (a.inner k), Set.mem_of_eq_of_mem e (Submodule.smul_mem _ r a.outer), by rw [e, dilatedDistribution_const_mul a.outer, a.eq]⟩

theorem Has.zero : Has F x α β (fun _ => 0) 0 := ((Has.prod (zero_mem _) (zero_mem _)).mul 0).congr (fun _ => zero_mul _) (zero_mul _)

theorem Has.sum {ι : Type} (t : Finset ι) {Ω : ι → GG K N → ℂ_[p]} {c : ι → ℂ_[p]} (h : ∀ i, Has F x α β (Ω i) (c i)) :
    Has F x α β (fun k => ∑ i ∈ t, Ω i k) (∑ i ∈ t, c i) := by
  induction t using Finset.cons_induction with
  | empty => exact .zero
  | cons i t _ ih => simpa only [Finset.sum_cons] using (h i).add ih

def fn (χ : Kˣ →ₜ* ℂ_[p]ˣ) (D : Emb p K → ℤ) (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (g : GL (Fin N) K) : ℂ_[p] :=
  sm χ g.det * algHom D g.det * ∏ σ, (f σ).eval fun i => embIn ℂ_[p] σ (g⁻¹ i.1 i.2)

variable {D : Emb p K → ℤ}

variable (F s) in
theorem mem_dom_and_tn_mul_fn_eq_dilate_pol (big : ∀ σ, N + D σ ≤ integerWeights x.χ σ) (a : IsCc φ) (f) : (fun g => φ g * fn x.χ D f g) ∈ BoundaryVector.dom N s x.χ ∧
    tn F s (fun g => φ g * fn x.χ D f g) x = dilate (x.n / 2 : ℕ) (F.pol s φ f fun σ => integerWeights x.χ σ - D σ) := by
  have := tt_pol F (s := s) (φ := fun g => (x.χ g.det : ℂ_[p])⁻¹ • (φ g * fn x.χ D f g)) a f (k := fun σ => integerWeights x.χ σ - D σ)
    (fun σ _ => le_sub_iff_add_le.2 (big σ)) fun g => by
      have e : (sm x.χ g.det : ℂ_[p]) = (x.χ g.det : ℂ_[p]) / algHom (integerWeights x.χ) g.det := by simp [sm]
      have q := BoundaryVector.algHom_add D (fun σ => integerWeights x.χ σ - D σ) g.det
      rw [show (D + fun σ => integerWeights x.χ σ - D σ) = integerWeights x.χ from add_sub_cancel D _] at q
      rw [fn, e, q, Units.val_mul, smul_eq_mul]; field_simp
  exact ⟨this.1, by rw [BoundaryVector.dilatedDistribution_eq_dilate, this.2]⟩

omit [NeZero N] in
theorem dil_tmul (n : ℕ) (u v : M p (F.Idx N)) (a) :
    Vec.dil N F n (u.tmul v) a = dilate (n / 2 : ℕ) u (subPole .inl a) * dilate (n / 2 : ℕ) v (subPole .inr a) := by
  have e := 𝔈.pull_fromBlocks (ι := F.Idx N) (κ := F.Idx N) (Vec.TwoAux.isUnit_dil (n / 2)) (Vec.TwoAux.isUnit_dil (n / 2))
  rw [Matrix.fromBlocks_diagonal, Sum.elim_lam_const_lam_const] at e
  rw [Vec.dil, e]
  simp only [← 𝔈.op_zpow, zpow_natCast, 𝔈.op_eq_pull (Vec.TwoAux.isUnit_dil _)]
  exact M.tmul_apply _ _ a

variable (F) in
open Vec.TwoAux in
theorem has_pol₂ (big : ∀ σ, N + D σ ≤ integerWeights x.χ σ) {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (f f') (a) :
    Has F x (subPole .inl a) (subPole .inr a) (fun k => Ψ (k.1.1, k.2.1) * (fn x.χ D f k.1 * fn x.χ D f' k.2))
      (Vec.dil N F x.n (pol₂ F Ψ f f' fun σ => integerWeights x.χ σ - D σ) a) := by
  have (A : GG K N → ℂ_[p]) (hA : IsCc A) : ∃ Ψ : Mat K N × Mat K N → ℂ_[p], IsCc Ψ ∧ (∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) ∧
      (∀ a b : GL (Fin N) K, Ψ (a.1, b.1) = A (a, b)) ∧ Has F x (subPole .inl a) (subPole .inr a) (fun k => A k * (fn x.χ D f k.1 * fn x.χ D f' k.2))
        (Vec.dil N F x.n (pol₂ F Ψ f f' fun σ => integerWeights x.χ σ - D σ) a) := by
    refine prod_ind A hA (fun A B hA hB => ?_) ?_
    · have u := mem_dom_and_tn_mul_fn_eq_dilate_pol F true big hA f
      have v := mem_dom_and_tn_mul_fn_eq_dilate_pol F false big hB f'
      exact ⟨_, cc_prod (LocalModelProperties.isCc_extendByZeroFromUnits hA) (LocalModelProperties.isCc_extendByZeroFromUnits hB), fun k h => (mul_ne_zero_iff.1 h).imp
        (not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _)) (not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _)), by simp [LocalModelProperties.extendByZeroFromUnits_val],
        (Has.prod u.1 v.1).congr (fun k => mul_mul_mul_comm ..) (by rw [pol_prod hA hB, dil_tmul, u.2, v.2])⟩
    rintro A B ⟨P, hP, ua, ra, ea⟩ ⟨Q, hQ, ub, rb, eb⟩
    refine ⟨P + Q, (Vec.TwoAux.cc _ _ ℂ_[p]).add_mem hP hQ, fun k h => (ne_or_eq (P k) 0).elim (ua k) fun z => ub k (by simpa [z] using h), by simp [ra, rb],
      (ea.add eb).congr (fun k => (add_mul ..).symm) ?_⟩
    unfold Vec.pol₂
    rw [(Vec.isRationalFractionData_num_mul_num hP ua _ _ _).add_left (Vec.isRationalFractionData_num_mul_num hQ ub _ _ _), LinearMap.add_apply, map_add]; rfl
  obtain ⟨P, -, uP, r, e⟩ := this _ (cc_res hΨ hu)
  obtain rfl : P = Ψ := funext fun (a, b) => by
    by_cases h : IsUnit a ∧ IsUnit b
    · exact r h.1.unit h.2.unit
    · rw [not_imp_comm.1 (uP (a, b)) h, not_imp_comm.1 (hu (a, b)) h]
  exact e

variable (F) in
theorem value (big : ∀ σ, N + D σ ≤ integerWeights x.χ σ) {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2)
    {ι : Type} [Fintype ι] (C : ι → ℂ_[p]) (f f' : ι → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (r : ℂ_[p])
    (e : ∀ k, c * Ω k = r * ∑ t, C t * (Ψ (k.1.1, k.2.1) * (fn x.χ D (f t) k.1 * fn x.χ D (f' t) k.2))) (a : Pole p (Two N F)) :
    c * tn F true (fun k => tn F false (fun k' => Ω (k, k')) x (subPole .inr a)) x (subPole .inl a) =
      r * Vec.dil N F x.n (∑ t, C t • pol₂ F Ψ (f t) (f' t) fun σ => integerWeights x.χ σ - D σ) a := by
  have h : Has F x (subPole .inl a) (subPole .inr a) (fun k => c * Ω k) (r * Vec.dil N F x.n (∑ t, C t • pol₂ F Ψ (f t) (f' t) fun σ => integerWeights x.χ σ - D σ) a) :=
    ((Has.sum .univ fun t => (has_pol₂ F big hΨ hu (f t) (f' t) a).mul (C t)).mul r).congr (fun k => (e k).symm) <| by
      let ev : M p (Two N F) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      simp only [show ∀ m : M p (Two N F), m a = ev m from fun _ => rfl, map_sum, map_smul, smul_eq_mul]
  obtain rfl | n := eq_or_ne c 0
  · exact (zero_mul _).trans (Has.zero.eq.symm.trans (h.congr (fun _ => zero_mul _) rfl).eq)
  · rw [((h.mul c⁻¹).congr (fun k => inv_mul_cancel_left₀ n (Ω k)) rfl).eq, mul_inv_cancel_left₀ n]

variable (F) in
theorem size_triv (χ : Kˣ →ₜ* ℂ_[p]ˣ) :
    Vec.size (EF.Op.triv N) χ = N * ∑ σ, integerWeights χ σ - (N : ℤ) ^ 2 * Fintype.card (Emb p K) + Fintype.card (F.Idx N) := by
  refine Int.ediv_eq_of_eq_mul_right two_ne_zero ?_
  have (w : ℤ) : (EF.Op.triv N).doubledWeightSize w = 2 * N * w - (N : ℤ) ^ 2 := by
    have := (EF.Op.triv N).two_mul_deg w
    have a : (EF.Op.triv N).shift = 0 := by simp [Weight.shift, EF.Op.triv]
    have b (i) : (EF.Op.triv N).hw i = 0 := rfl
    simp only [a, b] at this; push_cast at this; simp only [Finset.sum_const_zero] at this; linarith
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ← Fintype.card_congr F.emb]
  simp [Model.a]; ring

variable (F) in
theorem fac_triv : ∀ᶠ x in Vec.far 𝔈 K, Vec.fac F (EF.Op.triv N) x =
    Vec.gauss F x ^ N * (p : ℂ_[p]) ^ ((((x.n / 2) * Fintype.card (Two N F) : ℕ) : ℤ) + (x.n : ℤ) * N * ∑ σ, integerWeights x.χ σ -
      (x.n : ℤ) * (N : ℤ) ^ 2 * Fintype.card (Emb p K)) := Vec.eventually_far.2 fun _ => ⟨0, fun x _ h => by
  obtain ⟨r, e⟩ := h.even
  rw [Vec.fac, size_triv F, show x.n / 2 = r by omega, e, Fintype.card_sum]
  congr 2; push_cast; ring⟩

end ArtinAllFields.EF.An.TensorDistribution
