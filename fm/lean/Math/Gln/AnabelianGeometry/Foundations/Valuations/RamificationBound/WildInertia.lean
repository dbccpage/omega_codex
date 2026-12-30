import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Different
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.WildInertia
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations Different₂
theorem aux {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) {q : ℕ} (hq : 2 ≤ q) (z : E)
    (h : v z ≤ 1 → v (z - z ^ q) < 1) : v (z ^ q - z + 1)⁻¹ ≤ 1 ∧ v (z * (z ^ q - z + 1)⁻¹) ≤ 1 ∧
    (v z ≤ 1 → v ((z ^ q - z + 1)⁻¹ - 1) < 1 ∧ v (z * (z ^ q - z + 1)⁻¹ - z) < 1) ∧ (1 < v z → v (z ^ q - z + 1)⁻¹ < 1) := by
  rcases le_or_gt (v z) 1 with hz | hz
  · have e : v (z ^ q - z + 1) = 1 := v1 v (by rw [add_sub_cancel_right, v.map_sub_swap]; exact h hz)
    have w0 : z ^ q - z + 1 ≠ 0 := fun e' => by simp [e'] at e
    have e2 : v ((z ^ q - z + 1)⁻¹ - 1) < 1 := by
      rw [show (z ^ q - z + 1)⁻¹ - 1 = (z - z ^ q) / (z ^ q - z + 1) by field_simp; ring, map_div₀, e, div_one]; exact h hz
    refine ⟨by simp [e], by simp [e, hz], fun _ => ⟨e2, ?_⟩, fun h' => absurd hz h'.not_ge⟩
    rw [← mul_sub_one, map_mul]
    exact (mul_le_of_le_one_left' hz).trans_lt e2
  · have l : v z < v (z ^ q) := by rw [map_pow]; exact lt_self_pow₀ hz hq
    have e : v (z ^ q - z + 1) = v (z ^ q) := by
      rw [sub_add, v.map_sub_eq_of_lt_left]
      exact v.map_sub_lt l (by rw [map_one]; exact hz.trans l)
    have e2 : v (z ^ q - z + 1)⁻¹ < 1 := by rw [map_inv₀, e]; exact inv_lt_one_of_one_lt₀ (hz.trans l)
    refine ⟨e2.le, ?_, fun h' => absurd h' hz.not_ge, fun _ => e2⟩
    rw [map_mul, map_inv₀, e]
    exact mul_inv_le_one_of_le₀ l.le zero_le
variable {K : Type} [Field K] {p : ℕ} {H J U : Subgroup (GK K)} {s : ClosureValuationSubring K} {t : Cl K} {σ : GK K}
theorem loc {q : ℕ} (hq : 2 ≤ q) (hf : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → s.valuation (x - x ^ q) < 1) (hn : ∀ g ∈ H, ∀ u ∈ U, g⁻¹ * u * g ∈ U)
    (hσ : σ ∈ H) (h : ∀ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b → (∀ g ∈ H, g b ∈ s) → s.valuation (σ b - b) < 1) (x : Cl K) (hx : ProductFormulaTraceTheory.IsSeparableFixedBy U x) (hs : x ∈ s) :
    s.valuation (σ x - x) < 1 := by
  have a := fun g hg => aux s.valuation hq _ fun e => hf _ (fixedBy_apply_of_normalizes (hn g hg) hx) ((s.valuation_le_one_iff _).1 e)
  have hx' := (fx _).1 hx
  have hw := inv_mem (add_mem (sub_mem (pow_mem hx' q) hx') (one_mem _))
  have e1 := h _ ((fx _).2 hw) fun g hg => (s.valuation_le_one_iff _).1 (by simpa only [map_inv₀, map_add, map_sub, map_pow, map_one] using (a g hg).1)
  have e2 := h _ ((fx _).2 (mul_mem hx' hw)) fun g hg => (s.valuation_le_one_iff _).1
    (by simpa only [map_mul, map_inv₀, map_add, map_sub, map_pow, map_one] using (a g hg).2.1)
  obtain ⟨b1, b2⟩ := (a 1 H.one_mem).2.2.1 ((s.valuation_le_one_iff _).2 hs)
  simp only [map_mul σ, map_inv₀ σ, map_add σ, map_sub σ, map_pow σ, map_one σ, AlgEquiv.one_apply] at e1 e2 b1 b2
  have c : s.valuation (σ x) ≤ 1 := by
    by_contra hc
    have := s.valuation.map_add_lt e1 b1
    rw [sub_add_sub_cancel] at this
    exact ((a σ hσ).2.2.2 (not_le.1 hc)).ne (v1 _ this)
  have := s.valuation.map_sub_lt (s.valuation.map_add_lt e2 b2) ((a σ hσ).2.2.1 c).2
  rwa [sub_add_sub_cancel, sub_sub_sub_cancel_left] at this
theorem rigid (L : GaloisDiscreteIntegralDerivations K) [Fact p.Prime] [CharP (Cl K) p] (hU : IsOpenGaloisSubgroup₂ U) (hs : s ≠ ⊤) {d : ℕ} (hq : 2 ≤ p ^ d)
    (hf : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → s.valuation (x - x ^ p ^ d) < 1) (hn : ∀ u ∈ U, σ⁻¹ * u * σ ∈ U) (ht : IsUniformizerFixedBy U s t) (hσ : σ t = t)
    (h : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → s.valuation (σ x - x) < 1) : σ ∈ U := by
  obtain ⟨h0, hd, -⟩ := (L U hU).2 s hs t ht
  have t0 : t ≠ 0 := by simpa using h0.ne'
  have a : ∀ (n : ℕ) x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → s.valuation (σ x - x) ≤ s.valuation t ^ n := fun n => by
    induction n with
    | zero => exact fun x a b => by rw [pow_zero]; exact (h x a b).le
    | succ n ih =>
      intro x hx hxs
      have hx' := sub_mem ((fx _).1 hx) (pow_mem ((fx _).1 hx) (p ^ d))
      have := ih _ ((fx _).2 (div_mem hx' ((fx _).1 ht.1))) ((s.valuation_le_one_iff _).1 (by
        rw [map_div₀, div_le_one₀ h0]; exact ht.2.2 _ ((fx _).2 hx') (hf x hx hxs)))
      rw [map_div₀, hσ, ← sub_div, map_div₀, div_le_iff₀ h0, ← pow_succ, map_sub σ, map_pow σ, sub_sub_sub_comm, ← sub_pow_char_pow,
        ← Nat.sub_add_cancel (one_le_two.trans hq), pow_succ (σ x - x), ← one_sub_mul, map_mul, Valuation.map_one_sub_of_lt, one_mul] at this
      · exact this
      · rw [map_pow]; exact pow_lt_one₀ zero_le (h x hx hxs) (by omega)
  have b : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → σ x = x := fun x hx hxs => by
    by_contra e
    obtain ⟨c, hc⟩ := hd _ ((fx _).2 (sub_mem ((fx _).1 (fixedBy_apply_of_normalizes hn hx)) ((fx _).1 hx))) (sub_ne_zero.2 e)
    have := a (c.toNat + 1) x hx hxs
    rw [hc, ← zpow_natCast, (zpow_right_strictAnti₀ h0 ht.2.1).le_iff_ge] at this
    omega
  refine (L U hU).1 σ fun y hy => (s.mem_or_inv_mem y).elim (b y hy) fun e => ?_
  simpa using b _ ((fx _).2 (inv_mem ((fx _).1 hy))) e
theorem nop (L : GaloisDiscreteIntegralDerivations K) (D : DK p K) (E : LocalFrobeniusFacts p K) [Fact p.Prime] [CharP (Cl K) p] (hU : IsOpenGaloisSubgroup₂ U) (hs : s ≠ ⊤) (hl : U ≤ J) (hl' : J ≤ H)
    [hN : (U.subgroupOf H).Normal] (hw : J.carrier ∩ WildInertiaOver p {below s} ⊆ U) (σ : H) (hσ : σ.1 ∈ J) (hp : σ.1 ^ p ∈ U)
    (h : ∀ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b → (∀ g ∈ H, g b ∈ s) → s.valuation (σ.1 b - b) < 1) : σ.1 ∈ U := by
  have hn : ∀ g ∈ H, ∀ u ∈ U, g⁻¹ * u * g ∈ U := fun g hg u hu => hN.conj_mem' ⟨u, hl' (hl hu)⟩ hu ⟨g, hg⟩
  obtain ⟨f1, ⟨f2, -, f3⟩, -⟩ := E U hU s hs
  have hq : 2 ≤ p ^ dg p U s := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hf : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy U x → x ∈ s → s.valuation (x - x ^ p ^ dg p U s) < 1 := fun x hx hxs => by
    have := f3 x hxs
    rwa [hx.2 _ f1] at this
  let π := QuotientGroup.mk' (U.subgroupOf H)
  have hπ : ∀ g : H, π g = 1 ↔ g.1 ∈ U := fun g => QuotientGroup.eq_one_iff g
  let A : Subgroup (GK K) := ((Subgroup.zpowers (π σ)).comap π).map H.subtype ⊓ J
  have hA : U ≤ A := fun u hu => ⟨⟨⟨u, hl' (hl hu)⟩, by
    show π _ ∈ Subgroup.zpowers _
    rw [(hπ ⟨u, _⟩).2 hu]; exact one_mem _, rfl⟩, hl hu⟩
  have oA : IsOpenGaloisSubgroup₂ A := Subgroup.isOpen_mono hA hU
  have m := ramificationIdx_eq_relIndex_mul (s := s) hA
  have nd := not_dvd_ramificationIndex_of_wildInertia_subset L D oA hU hA hs (fun x hx => hw ⟨hx.1.2, hx.2⟩) m
  have e1 : U.relIndex (A ⊓ InertiaGroupAt s) = 1 := Subgroup.relIndex_eq_one.2 (by
    rintro _ hτ
    obtain ⟨τ, ⟨n, hn'⟩, rfl⟩ := hτ.1.1
    have : (U.subgroupOf (A ⊓ InertiaGroupAt s)).Normal := ⟨fun u hu g => by simpa [Subgroup.mem_subgroupOf] using hn g.1⁻¹ (H.inv_mem (hl' g.2.1.2)) u.1 hu⟩
    have a1 : π τ ^ U.relIndex (A ⊓ InertiaGroupAt s) = 1 := by
      rw [← map_pow, hπ]; exact (U.subgroupOf (A ⊓ InertiaGroupAt s)).pow_index_mem ⟨_, hτ⟩
    have a2 : π τ ^ p = 1 := by
      rw [← show π σ ^ n = π τ from hn', ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, (hπ _).2 hp, one_zpow]
    exact (hπ τ).1 ((pow_eq_one_iff_of_coprime ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 nd)).1 ⟨a2, a1⟩))
  obtain ⟨⟨t, ht⟩, hD⟩ := D A s oA hs
  obtain ⟨t', ht'⟩ := (D U s hU hs).1
  obtain ⟨-, -, -, hv⟩ := hD U hA _ hU m
  have v := hv t t' ht ht'
  rw [e1, pow_one] at v
  exact rigid L hU hs hq hf (hn _ σ.2) ⟨fixedBy_of_le hA ht.1, ht.2.1, fun y a b => v ▸ ht'.2.2 y a b⟩
    (ht.1.2 _ ⟨⟨σ, Subgroup.mem_zpowers _, rfl⟩, hσ⟩) (loc hq hf hn σ.2 h)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.WildInertia
