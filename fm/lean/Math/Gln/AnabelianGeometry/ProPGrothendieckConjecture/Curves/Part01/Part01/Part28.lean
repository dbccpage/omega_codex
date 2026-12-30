import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.A.H
open scoped Pointwise
variable {p : ℕ} {X : CurveTowers.S.CharPTower p} {t : X.E} (U : Subgroup X.F)
variable (t) in
def p0L : AddSubgroup X.E where
  carrier := {z | ∃ f ≠ 0, X.IsFixedBySubgroup₆ U f ∧ z * t = X.d f / f}
  zero_mem' := ⟨1, one_ne_zero, fun _ _ => smul_one _, by simp⟩
  add_mem' := fun ⟨f, f0, a, b⟩ ⟨g, g0, c, d⟩ => ⟨f * g, mul_ne_zero f0 g0, fun γ m => by rw [smul_mul', a γ m, c γ m], by
    rw [add_mul, b, d, X.d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring⟩
  neg_mem' := fun ⟨f, f0, a, b⟩ => ⟨f⁻¹, inv_ne_zero f0, fun γ m => by rw [smul_inv'', a γ m], by
    rw [neg_mul, b, X.d.leibniz_inv, smul_eq_mul]; field_simp⟩
variable {U}
theorem mem_logForms_of_mul_eq_logDeriv {z f : X.E} (a : X.IsFixedBySubgroup₆ U f) (b : z * t = X.d f / f) : z ∈ p0L t U := by
  by_cases f0 : f = 0
  · exact ⟨1, one_ne_zero, fun _ _ => smul_one _, by simpa [f0] using b⟩
  · exact ⟨f, f0, a, b⟩
theorem place_smul_of_place {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) (γ : X.F) : IsPlaceTrivialOnConstants X.k (γ • W) := ⟨fun o => w.1 (top_unique fun _ _ => ValuationSubring.smul_mem_pointwise_smul_iff.1 (o.ge trivial)), fun _ o =>
  ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 (w.2 _ (o.algHom (MulSemiringAction.toAlgHom X.k X.E γ⁻¹)))⟩
variable (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s ∧ W.valuation (t / X.d s) = 1) ∧ (∀ a ∈ W, X.d a / t ∈ W) ∧ ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W)
include pa w
theorem logForm_mem_iff_prime_dvd_order {z g : X.E} {n : ℤ} (e : z * t = X.d g / g) (o : HasOrderAt₂ X W g n) : z ∈ W ↔ (p : ℤ) ∣ n := by
  obtain ⟨⟨s, a, b⟩, c, -⟩ := pa W w
  have q : t / X.d s ≠ 0 := fun o => by simp [o] at b
  obtain ⟨t0, d0⟩ := div_ne_zero_iff.1 q
  have s0 : s ≠ 0 := fun o => by simp [o] at d0
  have sn := zpow_ne_zero n s0
  have u1 : W.valuation (g / s ^ n) = 1 := by rw [map_div₀, o s a, map_zpow₀, div_self (zpow_ne_zero _ ((map_ne_zero _).2 s0))]
  obtain ⟨u, rfl⟩ : ∃ u, g = u * s ^ n := ⟨_, (div_mul_cancel₀ g sn).symm⟩
  rw [mul_div_cancel_right₀ _ sn] at u1
  have u0 : u ≠ 0 := fun o => by simp [o] at u1
  have : z = algebraMap X.k X.E n / (t / X.d s) / s + X.d u / t * u⁻¹ := by
    rw [eq_div_of_mul_eq t0 e, X.d.leibniz, X.d.leibniz_zpow, zpow_sub_one₀ s0, map_intCast]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  rw [this, add_mem_cancel_right (mul_mem (c u ((W.valuation_le_one_iff _).1 u1.le)) ((W.valuation_le_one_iff _).1 (by simp [u1]))), ← CharP.intCast_eq_zero_iff X.k p]
  refine ⟨fun m => by_contra fun n0 => ?_, fun o => by simp [o]⟩
  have := (W.valuation_le_one_iff _).2 (mul_mem m (w.2 _ (isAlgebraic_algebraMap (n : X.k)⁻¹)))
  rw [div_div, div_mul_eq_mul_div, ← map_mul, mul_inv_cancel₀ n0, map_one, map_div₀, map_mul, b, one_mul, map_one, one_div, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0))] at this
  exact a.2.2.1.not_ge this
theorem exists_sub_zsmul_mem_of_logForms (pp : p.Prime) {z z' : X.E} (m : z ∈ p0L t U) (m' : z' ∈ p0L t U) (n : z' ∉ W) : ∃ k : ℤ, z - k • z' ∈ W := by
  obtain ⟨f, f0, -, a⟩ := m
  obtain ⟨g, g0, -, b⟩ := m'
  obtain ⟨i, c⟩ := (pa W w).2.2 f f0
  obtain ⟨j, d⟩ := (pa W w).2.2 g g0
  obtain ⟨u, k, e⟩ := (Nat.prime_iff_prime_int.1 pp).irreducible.coprime_iff_not_dvd.2 (mt (logForm_mem_iff_prime_dvd_order pa w b d).2 n)
  refine ⟨i * k, (logForm_mem_iff_prime_dvd_order pa w (g := f / g ^ (i * k)) (n := i - j * (i * k)) ?_ fun s o => ?_).2 ⟨i * u, by linear_combination -i * e⟩⟩
  · have := zpow_ne_zero (i * k) g0
    rw [sub_mul, smul_mul_assoc, a, b, X.d.leibniz_div, X.d.leibniz_zpow, zpow_sub_one₀ g0]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  · have s0 : W.valuation s ≠ 0 := fun z => w.1 (top_unique fun b _ => by_contra fun i => by
      have := o.2.2.2 b⁻¹ (by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr i)
      rw [z, le_zero_iff, map_eq_zero, inv_eq_zero] at this
      exact i (this ▸ zero_mem _))
    rw [map_div₀, map_zpow₀, c s o, d s o, ← zpow_mul, zpow_sub₀ s0]
omit w
theorem logForm_mem_of_two_pole_forms_mem (pp : p.Prime) (ok : H.IsUnramifiedOrdinaryGenusOne X) (tf : X.IsFixedBySubgroup₆ ⊤ t) (t0 : t ≠ 0) (U : OpenSubgroup X.F) {r : ℕ} {C : Fin (r + 1) → ValuationSubring X.E} (ds : PlacesInDistinctOrbits X ⊤ C) (cs : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c)
    (dg : ∀ a ≠ 0, X.IsFixedBySubgroup₆ U a → ∃ (n : ℕ) (S : Fin n → _) (d : _), PlacesInDistinctOrbits X U S ∧ HasDivisor₂ X U S d a ∧ ∑ i, d i = 0) (G : AddSubgroup X.E) (le : G ≤ p0L t U) (ct : ∀ c, algebraMap X.k X.E c ∈ p0L t U → algebraMap X.k X.E c ∈ G)
    (tw : ∀ i γ, ¬ (i = 0 ∧ γ ∈ U) → ∃ z ∈ G, z ∉ γ • C i ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ u ∈ U, u • γ • C i ≠ W ∧ u • C 0 ≠ W) → z ∈ W) {z : X.E} (m : z ∈ H.Lo X U C ⊤ t) : z ∈ G := by
  classical
  have : Finite (X.F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have := Fintype.ofFinite (X.F ⧸ U.toSubgroup)
  have fx : ∀ z ∈ p0L t U, ∀ u ∈ U, ∀ W : ValuationSubring X.E, z ∈ W → z ∈ u • W := fun z ⟨f, _, a, b⟩ u i W o => by
    rw [show z = u • z by rw [eq_div_of_mul_eq t0 b, smul_div₀', smul_div₀', ← ok.2.2.2.2.2.1, a u i, tf u trivial]]
    exact ValuationSubring.smul_mem_pointwise_smul _ _ _ o
  have zL := m.1.elim fun f o => mem_logForms_of_mul_eq_logDeriv o.1 o.2
  have : ∀ o : Fin (r + 1) × (X.F ⧸ U.toSubgroup), ∃ e ∈ G, (¬ (o.1 = 0 ∧ o.2.out⁻¹ ∈ U) → z - e ∈ o.2.out⁻¹ • C o.1) ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ u ∈ U, u • o.2.out⁻¹ • C o.1 ≠ W ∧ u • C 0 ≠ W) → e ∈ W := fun o => by
    by_cases n : o.1 = 0 ∧ o.2.out⁻¹ ∈ U
    · exact ⟨0, zero_mem _, fun o => (o n).elim, fun _ _ _ => zero_mem _⟩
    obtain ⟨e, a, b, c⟩ := tw _ _ n
    obtain ⟨k, d⟩ := exists_sub_zsmul_mem_of_logForms pa (place_smul_of_place (ds _).1 _) pp zL (le a) b
    exact ⟨_, zsmul_mem a k, fun _ => d, fun W w o => zsmul_mem (c W w o) k⟩
  choose e e1 e2 e3 using this
  have sG := sum_mem (t := Finset.univ) fun o _ => e1 o
  have y1 := sub_mem zL (le sG)
  have y2 : ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ u ∈ U, u • C 0 ≠ W) → z - ∑ o, e o ∈ W := fun W w n => by
    by_cases o : ∃ i, ∃ γ : X.F, γ • C i = W
    swap
    · exact sub_mem (m.2 W ⟨w, fun i γ _ a => o ⟨i, γ, a⟩⟩) (sum_mem fun i _ => e3 i W w fun u a => ⟨fun b => o ⟨_, _, (mul_smul ..).trans b⟩, n u a⟩)
    obtain ⟨i, γ, rfl⟩ := o
    obtain ⟨u, a⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ⁻¹
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, QuotientGroup.mk γ⁻¹)), ← sub_sub]
    have b : γ = u * (QuotientGroup.mk γ⁻¹ : X.F ⧸ U.toSubgroup).out⁻¹ := by rw [a]; group
    refine sub_mem ?_ (sum_mem fun o c => e3 o _ w fun u' d => ⟨fun f => (Finset.mem_erase.1 c).1 ?_, n u' d⟩)
    · have := fx _ (sub_mem zL (le (e1 _))) u u.2 _ (e2 (i, QuotientGroup.mk γ⁻¹) fun o => n γ (b ▸ mul_mem u.2 o.2) (by rw [← o.1]))
      rwa [← mul_smul, ← b] at this
    rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul] at f
    obtain rfl := (ds _).2 _ _ trivial f
    have := ok.2.2.2.2.2.2.2.1 _ _ (ds _).1 f
    rw [mul_inv_eq_one] at this
    exact Prod.ext rfl (o.2.out_eq'.symm.trans (by rw [← this]; exact QuotientGroup.mk_mul_of_mem _ d))
  generalize ∑ o, e o = E at *
  obtain ⟨c, hc⟩ := cs (z - E) fun W w => by
    obtain ⟨f, f0, a, b⟩ := id y1
    obtain ⟨n, S, d, s1, s2, s3⟩ := dg f f0 a
    by_cases o : ∃ i, ∃ u ∈ U, u • S i = W
    swap
    · exact (logForm_mem_iff_prime_dvd_order pa w (n := 0) b fun s _ => by rw [zpow_zero, s2.2.2 W ⟨w, fun i γ a b => o ⟨i, γ, a, b⟩⟩]).2 (dvd_zero _)
    obtain ⟨j, u, i, rfl⟩ := o
    refine fx _ y1 u i _ (by_contra fun o => o ((logForm_mem_iff_prime_dvd_order pa (s1 j).1 b (s2.2.1 j)).2 ?_))
    obtain ⟨u, i, k⟩ : ∃ u ∈ U, u • C 0 = S j := by_contra fun n => o (y2 _ (s1 j).1 fun u a b => n ⟨u, a, b⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at s3
    rw [s3, dvd_neg]
    refine Finset.dvd_sum fun l c => (logForm_mem_iff_prime_dvd_order pa (s1 l).1 b (s2.2.1 l)).1 (y2 _ (s1 l).1 fun u' i' k' => (Finset.mem_erase.1 c).1 ((s1 l).2 j (u * u'⁻¹) (mul_mem i (inv_mem i')) ?_))
    rw [mul_smul, ← k', inv_smul_smul, k]
  rw [← sub_add_cancel z E]
  exact add_mem (hc ▸ ct c (hc ▸ y1)) sG
end ProPGrothendieck.CurveTowers.A.P
