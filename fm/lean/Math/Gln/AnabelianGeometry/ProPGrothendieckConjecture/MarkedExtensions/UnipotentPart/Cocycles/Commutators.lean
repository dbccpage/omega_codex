import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {O R : Type} [Group O] [CommRing R] {g : ℕ} (a b : Fin g → O)
def cuR (k : Fin g) : O := a k * b k * (a k)⁻¹ * (b k)⁻¹
def sumBelowIndex (n : O → R) (r : Fin g → O) (k : Fin g) : R := ∑ i, if i < k then n (r i) else 0
def cuU (θ n : O → R) : Fin g ⊕ Fin g → R := Sum.elim (fun k => -n (b k) - n (cuR a b k) * θ (b k) - sumBelowIndex n (cuR a b) k * (θ (b k) - 1))
  fun k => n (a k) - n (cuR a b k) + sumBelowIndex n (cuR a b) k * (θ (a k) - 1)
def cuD (θ : O → R) : Fin g ⊕ Fin g → R := Sum.elim (fun k => 1 - θ (b k)) fun k => θ (a k) - 1
omit [Group O] in
theorem relationRow_eq_sum_foxCoeff_mul (θ : O → R) (v) : mu (θ ∘ Sum.elim a b - 1) v = ∑ i, cuD a b θ i * v i := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [cuD]; ring
theorem map_foxCoeff {S : Type} [CommRing S] (f : R →+* S) (θ n : O → R) (i) : f (cuU a b θ n i) = cuU a b (f ∘ θ) (f ∘ n) i ∧ f (cuD a b θ i) = cuD a b (f ∘ θ) i := by
  cases i <;> simp [cuU, cuD, sumBelowIndex, apply_ite f]
theorem commutatorWord_mul_eq (k) : cuR a b k * (b k * a k) = a k * b k := by simp [cuR, mul_assoc]
theorem map_commutatorWord_eq_one (θ : O →* R) (k) : θ (cuR a b k) = 1 := by
  have := θ.map_mul (a k) (a k)⁻¹
  have := θ.map_mul (b k) (b k)⁻¹
  simp only [cuR, map_mul, mul_inv_cancel, map_one] at *
  grind
theorem cocycle_proportional_key [IsDomain R] (θ : O →* R) (n : O → R) (hn : ∀ x y, n (x * y) = n x * θ y + n y) {D U : R} (h0 : D ≠ 0) (h : ∀ i, cuU a b θ n i * D = U * cuD a b θ i) (i) :
    D * n (Sum.elim a b i) = U * (θ (Sum.elim a b i) - 1) := by
  have r : ∀ k, n (cuR a b k) = 0 := fun k => by
    have e := hn (cuR a b k) (b k * a k)
    rw [commutatorWord_mul_eq, hn, hn, map_mul] at e
    have e1 := h (.inl k)
    have e2 := h (.inr k)
    simp only [cuU, cuD, Sum.elim_inl, Sum.elim_inr] at e1 e2
    exact (mul_eq_zero_iff_right h0).1 (by linear_combination (-D) * e + (θ (b k) - 1) * e2 + (θ (a k) - 1) * e1)
  have e := h i.swap
  cases i <;> simp only [cuU, cuD, sumBelowIndex, r, Sum.swap, Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero] at e ⊢
  · linear_combination e
  · linear_combination -e
variable (ψ θ : O →* R) (n c β : O → R) (hc : ∀ x y, c (x * y) = c x + ψ x * c y + n x * β y) (hβ : ∀ x y, β (x * y) = β x + θ x * β y)
include hc hβ
theorem cocycle_prod_ofFn_eq_sum (r : Fin g → O) (h : ∀ i, ψ (r i) = 1 ∧ θ (r i) = 1) :
    β (List.ofFn r).prod = ∑ i, β (r i) ∧ c (List.ofFn r).prod = ∑ i, (c (r i) + sumBelowIndex n r i * β (r i)) := by
  induction g with
  | zero =>
    have e : β 1 = 0 := by simpa using hβ 1 1
    simpa [e] using hc 1 1
  | succ g ih =>
    obtain ⟨i1, i2⟩ := ih (fun i => r i.succ) fun i => h _
    rw [List.ofFn_succ, List.prod_cons, hc, hβ, i1, i2, (h 0).1, (h 0).2]
    simp [sumBelowIndex, Fin.sum_univ_succ, Finset.sum_add_distrib, add_mul, Finset.mul_sum, add_assoc, add_comm, add_left_comm]
theorem relationRow_eq_neg_sum_of_prod_eq_one (h : (List.ofFn (cuR a b)).prod = 1) : mu (ψ ∘ Sum.elim a b - 1) (c ∘ Sum.elim a b) = -∑ i, cuU a b θ n i * β (Sum.elim a b i) := by
  have e := (cocycle_prod_ofFn_eq_sum ψ θ n c β hc hβ (cuR a b) fun i => ⟨map_commutatorWord_eq_one a b ψ i, map_commutatorWord_eq_one a b θ i⟩).2
  have e1 : β 1 = 0 := by simpa using hβ 1 1
  have e2 : c 1 = 0 := by simpa [e1] using hc 1 1
  rw [h, e2] at e
  rw [eq_neg_iff_add_eq_zero, e, mu, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := hc (cuR a b k) (b k * a k)
  have h2 := hβ (cuR a b k) (b k * a k)
  rw [commutatorWord_mul_eq, map_commutatorWord_eq_one, hc, hc, hβ] at h1
  rw [commutatorWord_mul_eq, map_commutatorWord_eq_one, hβ, hβ] at h2
  simp only [cuU, Pi.sub_apply, Function.comp_apply, Pi.one_apply, Sum.elim_inl, Sum.elim_inr]
  linear_combination h1 + sumBelowIndex n (cuR a b) k * h2
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W}
theorem continuous_of_finiteOrderCharacter {R : Type} [Monoid R] [TopologicalSpace R] {χ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter χ) : Continuous χ := by
  obtain ⟨n, h⟩ := h
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have p0 : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have : ∀ᶠ y in nhds x, ∀ i, ‖(L.l (x⁻¹ * y)).toAdd i‖ < (p : ℝ) ^ (-(n : ℤ)) := eventually_all.2 fun i =>
    ContinuousAt.eventually_lt (((continuous_apply i).comp (continuous_toAdd.comp (L.l.continuous.comp (continuous_const_mul x⁻¹)))).norm.continuousAt) continuousAt_const (by simpa using p0)
  refine this.mono fun y k => ?_
  rw [← mul_inv_cancel_left x y, map_mul, h _ fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (k i).le), mul_one]
theorem universalCharacter_constantCoeff {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o) (x) : constantCoeff (Φ.θ x) = 1 := by
  let φ : L.O →* o := (constantCoeff : _ →+* o).toMonoidHom.comp Φ.θ
  have c : IsClosed (φ.ker.map L.l.toMonoidHom : Set (Multiplicative (Fin L.d → ℤ_[p]))) :=
    ((isClosed_eq ((WithPiTopology.continuous_constantCoeff o).comp Φ.ct.1) continuous_const).isCompact.image L.l.continuous).isClosed
  have s : ∀ i t, ofAdd (Pi.single i t) ∈ φ.ker.map L.l.toMonoidHom := fun i t => by
    refine PadicInt.denseRange_natCast.induction_on t (c.preimage (continuous_ofAdd.comp (continuous_single i))) fun k => ?_
    obtain ⟨y, hy⟩ := L.onto (ofAdd (Pi.single i 1))
    rw [← nsmul_one, Pi.single_nsmul, ofAdd_nsmul]
    exact pow_mem (Subgroup.mem_map.2 ⟨y, show constantCoeff (Φ.θ y) = 1 by simp [(Φ.val y).2 i hy], hy⟩) k
  obtain ⟨y, m, e⟩ : L.l x ∈ φ.ker.map L.l.toMonoidHom := by
    rw [← ofAdd_toAdd (L.l x), ← Finset.univ_sum_single (toAdd (L.l x)), ofAdd_sum]
    exact prod_mem fun i _ => s i _
  rw [← mul_inv_cancel_left y x, map_mul, (Φ.val (y⁻¹ * x)).1 (by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _), mul_one]
  exact m
end
section
variable {O R K : Type} [Group O] [CommRing R] [CommRing K] {g : ℕ} (a b : Fin g → O)
theorem exists_mul_eq_mul_character_sub_one [IsDomain R] (χ χ' : O →* R) (m : O → R) (J : O → Fin g ⊕ Fin g → R) (iv : ∀ x, χ x * χ' x = 1) (n1 : χ ≠ 1) (hm : ∀ x y, m (x * y) = m x + χ x * m y)
    (J0 : ∀ x, m x = ∑ i, J x i * m (Sum.elim a b i)) (J1 : ∀ x, χ x - 1 = ∑ i, J x i * (χ (Sum.elim a b i) - 1))
    (h : ∀ i k, cuU a b χ' (fun x => m x * χ' x) k * cuD a b χ' i = cuU a b χ' (fun x => m x * χ' x) i * cuD a b χ' k) : ∃ D U, D ≠ 0 ∧ ∀ x, D * m x = U * (χ x - 1) := by
  obtain ⟨i, h0⟩ : ∃ i, cuD a b χ' i ≠ 0 := by
    by_contra! h
    refine n1 (MonoidHom.ext fun x => sub_eq_zero.1 ((J1 x).trans (Finset.sum_eq_zero fun i _ => ?_)))
    have e : χ' (Sum.elim a b i) = 1 := by
      have := h i.swap
      cases i
      · exact sub_eq_zero.1 this
      · exact (sub_eq_zero.1 this).symm
    rw [← iv (Sum.elim a b i), e, mul_one, sub_self, mul_zero]
  have k := cocycle_proportional_key a b χ' (fun x => m x * χ' x) (fun x y => by rw [hm, map_mul]; linear_combination m y * χ' y * iv x) h0 (h i)
  generalize cuD a b χ' i = D at h0 k
  generalize cuU a b χ' (fun x => m x * χ' x) i = U at k
  refine ⟨D, -U, h0, fun x => ?_⟩
  rw [J0 x, J1 x, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination J x j * (χ (Sum.elim a b j) * k j + (U - D * m (Sum.elim a b j)) * iv (Sum.elim a b j))
theorem mu_eq_neg_sum_of_mem_Ys [TopologicalSpace O] [TopologicalSpace R] (f : R →+* K) (ψ θ χ : O →* R) (m : O → R) (e : ∀ x, χ x * θ x = ψ x) (h : (List.ofFn (cuR a b)).prod = 1) (w) (hw : w ∈ ExtensionCocycleSpan θ f χ m) :
    mu (f ∘ (ψ ∘ Sum.elim a b - 1)) (w.1 ∘ Sum.elim a b) = -∑ j, f (cuU a b θ (fun x => m x * θ x) j) * w.2 (Sum.elim a b j) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c, β, h1, -, h2, rfl⟩ := hw
    have := congrArg f (relationRow_eq_neg_sum_of_prod_eq_one a b ψ θ (fun x => m x * θ x) c β (fun x y => by rw [h2, e]) h1.2 h)
    simp only [mu, map_neg, map_sum, map_mul, map_sub] at this
    exact this
  | zero => simp [mu]
  | add x y _ _ h1 h2 =>
    simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add, ← h1, ← h2, mu]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.fst_add, Function.comp_apply, Pi.add_apply]; ring
  | smul t x _ h1 =>
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← Finset.mul_sum, ← mul_neg, ← h1, mu]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.smul_fst, Function.comp_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem sum_mul_single_sub_single {I : Type} [Fintype I] [DecidableEq I] (w : I → R) (i k : I) (s t : R) : ∑ j, w j * (Pi.single k s - Pi.single i t : I → R) j = w k * s - w i * t := by
  simp [mul_sub, Pi.single_apply]
end

theorem cupProductPerfect_of (_ : R0) (_ : SubstitutionsAndPoints) (_ : UniversalCharacterExists) (zv : CocyclesFromValues) : CupProductPerfect := by
  intro p _ E _ _ _ W hp ax L o Φ χ χ' m hχ n1 iv hm nb
  have iv' : ∀ x, χ x * χ' x = 1 := DFunLike.congr_fun iv
  have c1 : Continuous (cs χ) := WithPiTopology.continuous_C.comp (continuous_of_finiteOrderCharacter hχ)
  have c2 : Continuous (cs χ' * Φ.θ) := (WithPiTopology.continuous_C.comp (continuous_of_finiteOrderCharacter (χ := χ') (hχ.imp fun n h x k => by simpa [h x k] using iv' x))).mul Φ.ct.1
  obtain ⟨J, -, hJ⟩ := (zv p E W hp ax L o _ _ _ Φ.oi c1 c1).2.1
  replace hJ := fun z (h : IsContinuousCocycle₃ χ z) => hJ z ⟨h.1, by simpa using h.2⟩
  have J1 := hJ (fun x => χ x - 1) ⟨(continuous_of_finiteOrderCharacter hχ).sub continuous_const, fun x y => by simp only [map_mul]; ring⟩
  have e0 : ∀ x, cs χ x * (cs χ' * Φ.θ) x = Φ.θ x := fun x => by
    change C (χ x) * (C (χ' x) * Φ.θ x) = _
    rw [← mul_assoc, ← map_mul, iv', map_one, one_mul]
  have e1 : constantCoeff ∘ (cs χ' * Φ.θ : L.O →* _) = χ' := funext fun x => by
    change constantCoeff (C (χ' x) * Φ.θ x) = _
    rw [map_mul, universalCharacter_constantCoeff, mul_one, constantCoeff_C]
  have Z := (zv p E W hp ax L o _ _ _ Φ.oi c2 c1).1
  have A := mu_eq_neg_sum_of_mem_Ys L.S.a L.S.b (ge _ o) _ _ _ (C ∘ m) e0 ((mul_one _).symm.trans L.S.one)
  generalize cs χ' * Φ.θ = θ at e1 Z A ⊢
  have e2 : constantCoeff ∘ (fun x => (C ∘ m) x * θ x) = fun x => m x * χ' x := funext fun x => by
    change constantCoeff (C (m x) * θ x) = _
    rw [map_mul, constantCoeff_C, ← e1]; rfl
  have M := map_foxCoeff L.S.a L.S.b constantCoeff θ fun x => (C ∘ m) x * θ x
  have N := relationRow_eq_sum_foxCoeff_mul L.S.a L.S.b θ
  rw [e1, e2] at M
  generalize cuU L.S.a L.S.b θ (fun x => (C ∘ m) x * θ x) = u at A M
  generalize cuD L.S.a L.S.b θ = d at M N
  obtain ⟨i, k, h⟩ : ∃ i k, constantCoeff (u k * d i - u i * d k) ≠ 0 := by
    by_contra! h
    obtain ⟨D, U, h0, q⟩ := exists_mul_eq_mul_character_sub_one L.S.a L.S.b χ χ' m (fun x i => constantCoeff (J x i)) iv' n1 hm.2 (hJ m hm) J1 fun i k => by
      rw [← (M i).1, ← (M i).2, ← (M k).1, ← (M k).2, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, h]
    refine nb (Submodule.mem_span_singleton.2 ⟨U / D, funext fun x => ?_⟩)
    have : (D : PadicAlgCl p) * m x = U * (χ x - 1) := congrArg o.subtype (q x)
    have h1 : (D : PadicAlgCl p) ≠ 0 := fun e => h0 (Subtype.ext e)
    change (U / D : PadicAlgCl p) * (χ x - 1) = m x
    rw [div_mul_eq_mul_div, div_eq_iff h1, ← this, mul_comm]
  obtain ⟨b, hb, hv⟩ := (Z (Pi.single k (d i) - Pi.single i (d k))).1 (((N _).trans (sum_mul_single_sub_single d _ _ _ _)).trans (by ring))
  refine ⟨b, -(u k * d i - u i * d k), hb, by rwa [map_neg, neg_ne_zero], fun c hc => (A _ hc).trans ?_⟩
  rw [← sum_mul_single_sub_single u, ← hv, map_neg, map_sum]
  simp only [map_mul]
  rfl
end ProPGrothendieck.MarkedExtensions₂.B
