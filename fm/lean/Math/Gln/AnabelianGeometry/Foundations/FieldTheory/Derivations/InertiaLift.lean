import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.IntegralDerivations
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.InertiaClosed
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.ResidueAutomorphismLift
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaLift
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations
variable {K : Type} [Field K] {p : ℕ} {H U N : Subgroup (GK K)} {s : ClosureValuationSubring K} {g : GK K} {t τ : Cl K}
theorem iso (h : ∀ a, g a ∈ s ↔ a ∈ s) (x : Cl K) : s.valuation (g x) = s.valuation x := by
  have h1 : act g⁻¹ s = s := by ext x; rw [mem_act, inv_inv, h]
  have m : ∀ a b, s.valuation a ≤ s.valuation b → s.valuation (g a) ≤ s.valuation (g b) := fun a b e => by
    have := ale (s := s) g⁻¹ a b
    rw [h1, inv_inv] at this
    exact this.1 e
  have := fi (H := MulAction.stabilizer (GK K) x) (AffineCurveCorrespondences.evOpen x (· = x))
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero this.index_ne_zero g
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0.ne'
  have e : g ((g ^ n) x) = x := by rw [pow_succ'] at hn; exact hn
  rcases le_total (s.valuation (g x)) (s.valuation x) with c | c
  · have : ∀ n : ℕ, s.valuation ((g ^ n) x) ≤ s.valuation x := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [pow_succ']; exact (m _ _ ih).trans c
    exact le_antisymm c (by simpa only [e] using m _ _ (this n))
  · have : ∀ n : ℕ, s.valuation x ≤ s.valuation ((g ^ n) x) := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [pow_succ']; exact c.trans (m _ _ ih)
    exact le_antisymm (by simpa only [e] using m _ _ (this n)) c
theorem lower (L : GaloisDiscreteIntegralDerivations K) (E : LocalFrobeniusFacts p K) [Fact p.Prime] [CharP (Cl K) p] (hN : IsOpenGaloisSubgroup₂ N) [hn : N.Normal] (hs : s ≠ ⊤) (hH : H ≤ InertiaGroupAt s) (ht : ProductFormulaTraceTheory.IsSeparableFixedBy H t) (ht' : ProductFormulaTraceTheory.IsSeparableFixedBy N t)
    (hτ : IsUniformizerFixedBy N s τ) {e : ℕ} (e0 : 0 < e) (he : s.valuation t = s.valuation τ ^ e) : N.relIndex H ≤ e := by
  have := fi hN
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨f1, ⟨f2, -, f3⟩, -, hi, -⟩ := E N hN s hs
  obtain ⟨h0, hd, -⟩ := (L N hN).2 s hs τ hτ
  have hI := fun q : H ⧸ N.subgroupOf H => (hi _).1 (hH q.out.2)
  have cj : ∀ (g : GK K) x, x ∈ LL N → g x ∈ LL N := fun g x hx => (fx _).1 (fixedBy_apply_of_normalizes (fun u hu => hn.conj_mem' u hu g) ((fx _).2 hx))
  have mτ := (fx _).1 hτ.1
  have mt := (fx _).1 ht'
  have hf : ∀ (n : ℕ), ∀ x ∈ LL N, x ∈ s → s.valuation (x - x ^ p ^ (dg p N s * n)) < 1 := fun n x hx hxs => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := f3 _ (pow_mem hxs (p ^ (dg p N s * n)))
      rw [((fx _).2 (pow_mem hx _)).2 _ f1, ← pow_mul, ← pow_add, ← Nat.mul_succ] at this
      simpa using s.valuation.map_add_lt ih this
  have := LinearIndependent.fintype_card_le_finrank (R := LL N) (b := fun (q : H ⧸ N.subgroupOf H) (i : Fin e) => (⟨_, cj q.out.1 _ (pow_mem mτ i)⟩ : LL N))
    (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa [Subgroup.relIndex, Subgroup.index] using this
  have hc' : ∀ i < e, ∑ q, (c q : Cl K) * q.out.1 (τ ^ i) = 0 := fun i hi => by
    simpa [Finset.sum_apply] using congrArg Subtype.val (congrFun hc ⟨i, hi⟩)
  obtain ⟨q0, hq⟩ := Finite.exists_max fun q => s.valuation (c q : Cl K)
  have a : ∀ (n k j : ℕ), j + k = n → ∀ x ∈ LL N, s.valuation x ≤ s.valuation τ ^ j →
      s.valuation (∑ q, (c q : Cl K) * q.out.1 x) ≤ s.valuation (c q0 : Cl K) * s.valuation τ ^ n := fun n k => by
    induction k with
    | zero =>
      rintro j rfl x - hx
      exact s.valuation.map_sum_le fun q _ => by rw [map_mul, iso (hI q).1]; exact mul_le_mul' (hq q) hx
    | succ k ih =>
      intro j hj x hx hv
      have vz : s.valuation (t ^ (j / e) * τ ^ (j % e)) = s.valuation τ ^ j := by
        rw [map_mul, map_pow, map_pow, he, ← pow_mul, ← pow_add, Nat.div_add_mod]
      have mz := mul_mem (pow_mem mt (j / e)) (pow_mem mτ (j % e))
      have lz : ∑ q, (c q : Cl K) * q.out.1 (t ^ (j / e) * τ ^ (j % e)) = 0 := by
        rw [← mul_zero (t ^ (j / e)), ← hc' _ (Nat.mod_lt j e0), Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [map_mul, map_pow, ht.2 _ q.out.2, mul_left_comm]
      generalize t ^ (j / e) * τ ^ (j % e) = z at vz mz lz
      have z0 : z ≠ 0 := fun h => (pow_pos h0 j).ne (by rw [← vz, h, map_zero])
      have mu := div_mem hx mz
      have us : x / z ∈ s := by rwa [← s.valuation_le_one_iff, map_div₀, vz, div_le_one₀ (pow_pos h0 j)]
      rw [← div_mul_cancel₀ x z0]
      generalize x / z = u at mu us
      have m1 := sub_mem mu (pow_mem mu (p ^ (dg p N s * n)))
      have b := ih (j + 1) (by omega) _ (mul_mem m1 mz) (by
        rw [map_mul, vz, pow_succ']; exact mul_le_mul' (hτ.2.2 _ ((fx _).2 m1) (hf n u mu us)) le_rfl)
      have : ∑ q, (c q : Cl K) * q.out.1 (u * z) = ∑ q, (c q : Cl K) * q.out.1 ((u - u ^ p ^ (dg p N s * n)) * z) +
          ∑ q, (c q : Cl K) * ((q.out.1 u - u) ^ p ^ (dg p N s * n) * q.out.1 z) + u ^ p ^ (dg p N s * n) * ∑ q, (c q : Cl K) * q.out.1 z := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by simp only [map_mul, map_sub, map_pow, sub_pow_char_pow]; ring
      rw [this, lz, mul_zero, add_zero]
      refine s.valuation.map_add_le b (s.valuation.map_sum_le fun q _ => ?_)
      rw [map_mul, map_mul, map_pow, iso (hI q).1, vz]
      refine mul_le_mul' (hq q) ((mul_le_of_le_one_right' (pow_le_one' hτ.2.1.le _)).trans ?_)
      exact (pow_le_pow_left' (hτ.2.2 _ ((fx _).2 (sub_mem (cj _ _ mu) mu)) ((hI q).2 u us)) _).trans (pow_le_pow_right_of_le_one' hτ.2.1.le
        ((Nat.le_mul_of_pos_left n f2).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le))
  let B : Submonoid (Cl K) := (LL N).toSubalgebra.toSubmonoid ⊓ s.toSubring.toSubmonoid
  have li := (linearIndependent_monoidHom B (Cl K)).comp (fun q : H ⧸ N.subgroupOf H => (q.out.1 : Cl K →* Cl K).comp B.subtype) fun q q' e => by
    have b : ∀ x, x ∈ LL N → x ∈ s → (q.out.1⁻¹ * q'.out.1) x = x := fun x a b =>
      q.out.1.symm_apply_eq.2 (DFunLike.congr_fun e ⟨x, a, b⟩).symm
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ((L N hN).1 _ fun y hy => (s.mem_or_inv_mem y).elim (b y ((fx _).1 hy)) fun e => ?_)
    exact inv_injective ((map_inv₀ _ _).symm.trans (b _ (inv_mem ((fx _).1 hy)) e))
  refine fun q => Subtype.ext (Fintype.linearIndependent_iff.1 li (fun q => (c q : Cl K)) (funext fun x => ?_) q)
  rw [Finset.sum_apply]
  show ∑ q, (c q : Cl K) * q.out.1 x = 0
  by_contra z
  have a' := fun n => a n n 0 (zero_add n) x x.2.1 ((s.valuation_le_one_iff _).2 x.2.2)
  have c0 : (c q0 : Cl K) ≠ 0 := fun h => z (by simpa [h] using a' 0)
  obtain ⟨n, hn⟩ := hd _ ((fx _).2 (div_mem (sum_mem fun q (_ : q ∈ Finset.univ) => mul_mem (c q).2 (cj q.out.1 _ x.2.1)) (c q0).2)) (div_ne_zero z c0)
  have := a' (n.toNat + 1)
  rw [← div_le_iff₀' (zero_lt_iff.2 (by simpa using c0)), ← map_div₀, hn, ← zpow_natCast, (zpow_right_strictAnti₀ h0 hτ.2.1).le_iff_ge] at this
  omega
theorem sum_coeff_character_fiber_eq_zero {ι M k : Type} [Monoid M] [Field k] (T : Finset ι) (χ : ι → M →* k) (c : ι → k) (h : ∀ m, ∑ i ∈ T, c i * χ i m = 0) (ψ : M →* k) :
    ∑ i ∈ T with χ i = ψ, c i = 0 := by
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom M k) (insert ψ (T.image χ))
    (fun ψ => ∑ i ∈ T with χ i = ψ, c i) ?_ _ (Finset.mem_insert_self _ _)
  funext m
  rw [Finset.sum_apply, Pi.zero_apply, ← h m, ← Finset.sum_fiberwise_of_maps_to (g := χ) fun i hi => Finset.mem_insert_of_mem (b := ψ) (Finset.mem_image_of_mem χ hi)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
theorem real [Fact p.Prime] [CharP K p] (hU : IsOpenGaloisSubgroup₂ U) (h : ∀ a, g a ∈ s ↔ a ∈ s) (hb : ∀ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b → b ∈ s → s.valuation (g b - b) < 1) :
    ∃ u ∈ U, g * u ∈ InertiaGroupAt s := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have h' : ∀ a, g⁻¹ a ∈ s ↔ a ∈ s := fun a => by rw [← h]; simp
  obtain ⟨u, hu, a, b⟩ := StabilizerRealization.realize s U hU g⁻¹ h' fun b hs hf => by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K (Cl K)) p b
    have := hb (b ^ p ^ n) ⟨hy ▸ y.2, fun u hu => by rw [map_pow, hf u hu]⟩ (pow_mem hs _)
    rw [map_pow, ← sub_pow_char_pow, map_pow, pow_lt_one_iff (pow_pos (Fact.out : p.Prime).pos n).ne'] at this
    rw [← iso h, map_sub, Valuation.map_sub_swap]
    simpa using this
  refine ⟨u, hu, inv_mem_iff.1 (Subgroup.subset_closure ?_)⟩
  rw [mul_inv_rev]
  exact ⟨fun x => by rw [← a, ← h' x]; simp, b⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaLift
