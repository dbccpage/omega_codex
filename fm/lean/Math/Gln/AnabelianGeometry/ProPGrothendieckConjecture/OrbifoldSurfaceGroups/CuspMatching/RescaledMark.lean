import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {D E X P : Type} [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Group X] [TopologicalSpace X] [Group P] [TopologicalSpace P] [Pf P]

theorem padicUnit_eq_one_of_isOfFinOrder (hp : p ≠ 2) (u : ℤ_[p]ˣ) (h : IsOfFinOrder u) (h1 : (p : ℤ_[p]) ∣ u - 1) : u = 1 := by
  have P : p.Prime := Fact.out
  have pp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨k, k0, hk⟩ := h.exists_pow_eq_one
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd k0.ne' p P.ne_one
  have nu : ∀ v : ℤ_[p]ˣ, ¬ (p : ℤ_[p]) ∣ v := fun v hv => pp.not_unit (isUnit_of_dvd_unit hv v.isUnit)
  have e1 := emultiplicity_pow_prime_pow_sub_pow_prime_pow pp (P.odd_of_ne_two hp) h1 (nu u) a
  have d : (p : ℤ_[p]) ∣ (u : ℤ_[p]) ^ p ^ a - 1 ^ p ^ a := h1.trans (sub_dvd_pow_sub_pow _ _ _)
  have nb : ¬ (p : ℤ_[p]) ∣ (b : ℤ_[p]) := by
    intro hd
    have := (PadicInt.norm_lt_one_iff_dvd _).2 hd
    exact hb (PadicInt.norm_natCast_lt_one_iff.1 this)
  have e2 := emultiplicity_pow_sub_pow_of_prime pp d (by simpa using nu (u ^ p ^ a)) nb
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, hk, e1] at e2
  by_contra hne
  have f : FiniteMultiplicity (p : ℤ_[p]) ((u : ℤ_[p]) - 1) :=
    FiniteMultiplicity.of_prime_left pp fun e => hne (Units.ext (sub_eq_zero.1 e))
  rw [f.emultiplicity_eq_multiplicity] at e2
  simp only [Units.val_one, one_pow, sub_self, emultiplicity_zero] at e2
  exact ENat.top_ne_coe _ (e2.trans (Nat.cast_add _ _).symm)

def conjRescaledMark (ν : Multiplicative ℤ_[p] →ₜ* D) (q : D) (u : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* D where
  toFun t := q * ν (ofAdd (u * toAdd t)) * q⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_add, ofAdd_add, mul_assoc]
  continuous_toFun := by fun_prop

theorem conjRescaledMark_apply (ν : Multiplicative ℤ_[p] →ₜ* D) (q : D) (u t : ℤ_[p]) : conjRescaledMark ν q u (ofAdd t) = q * ν (ofAdd (u * t)) * q⁻¹ := rfl

theorem padicHom_mul_eq_conj_of_eq_conj (μ ν : Multiplicative ℤ_[p] →ₜ* D) {s u : ℤ_[p]} {q : D} (h : μ (ofAdd s) = q * ν (ofAdd u) * q⁻¹) (t : ℤ_[p]) :
    μ (ofAdd (s * t)) = q * ν (ofAdd (u * t)) * q⁻¹ := by
  have := map_apply_ofAdd_eq_conj_of_one (conjRescaledMark μ 1 s) ν (.id D) continuous_id u q (by simpa [conjRescaledMark_apply] using h) t
  simpa [conjRescaledMark_apply] using this

theorem padicHom_eq_one_of_dvd (μ : Multiplicative ℤ_[p] →ₜ* D) {s t : ℤ_[p]} (h : μ (ofAdd s) = 1) (d : s ∣ t) : μ (ofAdd t) = 1 := by
  obtain ⟨t, rfl⟩ := d
  simpa using padicHom_mul_eq_conj_of_eq_conj μ μ (u := 0) (q := 1) (by simpa using h) t

theorem isOfFinOrder_padicHom_one_of_eq_one (μ : Multiplicative ℤ_[p] →ₜ* D) {s : ℤ_[p]} (h : μ (ofAdd s) = 1) (s0 : s ≠ 0) : IsOfFinOrder (μ (ofAdd 1)) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ s.valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
  rw [← map_pow, ← ofAdd_nsmul]
  refine padicHom_eq_one_of_dvd μ h ⟨((PadicInt.unitCoeff s0)⁻¹ : ℤ_[p]ˣ), ?_⟩
  rw [Units.eq_mul_inv_iff_mul_eq]
  simpa [mul_comm] using (PadicInt.unitCoeff_spec s0).symm

omit [Pf D] in
theorem padicHom_sub_eq_one_iff (μ : Multiplicative ℤ_[p] →ₜ* D) (s t : ℤ_[p]) : μ (ofAdd (s - t)) = 1 ↔ μ (ofAdd s) = μ (ofAdd t) := by
  rw [ofAdd_sub, map_div, div_eq_one]

omit [Pf D] in
theorem padicHom_conj_self (μ : Multiplicative ℤ_[p] →ₜ* D) (s t) : μ s * μ t * (μ s)⁻¹ = μ t := by
  rw [← map_mul, mul_comm s, map_mul, mul_inv_cancel_right]

theorem exists_continuousHom_factor_of_injective (j : D →ₜ* E) (hj : Function.Injective j) (g : X →ₜ* E) (h : ∀ x, ∃ q, j q = g x) : ∃ δ : X →ₜ* D, ∀ x, j (δ x) = g x := by
  choose δ hδ using h
  exact ⟨⟨.mk' δ fun x y => hj (by simp only [hδ, map_mul]), (j.continuous_toFun.isClosedEmbedding hj).isEmbedding.continuous_iff.2
    (g.continuous_toFun.congr fun x => (hδ x).symm)⟩, hδ⟩

theorem Nv_of_surjective (δ : E →ₜ* D) (hδ : Function.Surjective δ) (h : NotVirtuallyCommutative D) : NotVirtuallyCommutative E := by
  intro U
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.toSubgroup.map δ.toMonoidHom).FiniteIndex := ⟨fun e => this.1 (zero_dvd_iff.1 (e ▸ Subgroup.index_map_dvd _ hδ))⟩
  have c : IsClosed (U.toSubgroup.map δ.toMonoidHom : Set D) := (U.isClosed.isCompact.image δ.continuous_toFun).isClosed
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, k⟩ := h ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ c⟩
  exact ⟨x, hx, y, hy, fun e => k (e.map _)⟩

def XdS (m : Fin n → Multiplicative ℤ_[p] →ₜ* X) (a : Fin n → ℤ_[p]) : Prop := (∀ x, IsOfFinOrder x → ∃ c q t, x = q * m c (ofAdd t) * q⁻¹) ∧
  (∀ c t, a c = 0 → m c (ofAdd t) = 1 → t = 0) ∧ (∀ c, m c (ofAdd (a c)) = 1) ∧
  ∀ c c' q t t', q * m c (ofAdd t) * q⁻¹ = m c' (ofAdd t') → m c' (ofAdd t') ≠ 1 → c = c' ∧ ∃ r, q = m c r

theorem rescaledMark_to (hT : OrbifoldQuotientLemma2) (S : ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p]) (h : IsCuspPowerQuotient S φ a) (hv : NotVirtuallyCommutative D) (hn : 0 < n) :
    XdS (fun c => φ.comp (S.c c)) a := by
  obtain ⟨-, t1, t2, t3, -⟩ := hT p g n P D S φ a h hv hn
  refine ⟨fun x hx => ?_, fun c t e k => t2 c _ e k, fun c => ?_, fun c c' q t t' e k => ?_⟩
  · obtain ⟨c, q, t, rfl⟩ := t1 x hx
    exact ⟨c, φ q, t.toAdd, by simp⟩
  · have : S.c c (ofAdd (a c)) ∈ (φ.toMonoidHom.ker : Set P) := h.2 ▸ subset_closure (Subgroup.subset_normalClosure ⟨c, rfl⟩)
    exact this
  · obtain ⟨q, rfl⟩ := h.1 q
    exact t3 c c' q _ _ (by simpa using e) k

theorem rescaledMark_of_isConj {m m' : Fin n → Multiplicative ℤ_[p] →ₜ* D} {a : Fin n → ℤ_[p]} (h : XdS m a)
    (k : ∀ c, ∃ u : ℤ_[p]ˣ, IsConj (m' c (ofAdd (u : ℤ_[p]))) (m c (ofAdd 1))) : XdS m' a := by
  choose u hu using k
  choose r hr using fun c => isConj_iff.1 (hu c)
  have e1 : ∀ c t, m c (ofAdd t) = r c * m' c (ofAdd (u c * t)) * (r c)⁻¹ := fun c t => by simpa using padicHom_mul_eq_conj_of_eq_conj _ _ (hr c).symm t
  have e2 : ∀ c t, m' c (ofAdd t) = (r c)⁻¹ * m c (ofAdd (↑(u c)⁻¹ * t)) * r c := fun c t => by
    rw [e1, Units.mul_inv_cancel_left]; group
  obtain ⟨t1, t2, t3, t4⟩ := h
  refine ⟨fun x hx => ?_, fun c t e k => ?_, fun c => ?_, fun c c' q t t' e k => ?_⟩
  · obtain ⟨c, q, t, rfl⟩ := t1 x hx
    exact ⟨c, q * r c, u c * t, by rw [e1]; group⟩
  · have := t2 c (↑(u c)⁻¹ * t) e (by rw [e1, Units.mul_inv_cancel_left, k]; group)
    simpa using this
  · rw [e2, padicHom_eq_one_of_dvd _ (t3 c) (dvd_mul_left _ _)]; group
  · obtain ⟨rfl, s, hs⟩ := t4 c c' (r c' * q * (r c)⁻¹) (↑(u c)⁻¹ * t) (↑(u c')⁻¹ * t')
      (by rw [e1, e1, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left, ← e]; group)
      (by rw [e1, Units.mul_inv_cancel_left]; simpa using k)
    refine ⟨rfl, ofAdd (u c * s.toAdd), ?_⟩
    have := e1 c s.toAdd
    rw [ofAdd_toAdd, ← hs] at this
    simpa using this

theorem rescaledMark_key {m : Fin n → Multiplicative ℤ_[p] →ₜ* D} {m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* E} {a a' : Fin n → ℤ_[p]} (h : XdS m a) (h₁ : XdS m₁ a')
    (ho : ∀ c t, m c (ofAdd t) = 1 → a c ∣ t) (δ : E →ₜ* D) (hδ : ∀ c t, δ (m₁ c t) = m c t) (c : Fin n) (ha : IsUnit (a c) → a' c = a c)
    (ν : Multiplicative ℤ_[p] →ₜ* E) (u : ℤ_[p]ˣ) (r : D) (e : δ (ν (ofAdd 1)) = r * m c (ofAdd (u : ℤ_[p])) * r⁻¹) (n1 : ν (ofAdd (a' c)) = 1)
    (n2 : a' c = 0 → ∃ s b q t, ν s ≠ 1 ∧ ν s = q * m₁ b (ofAdd t) * q⁻¹) : ∃ q t, ν (ofAdd 1) = q * m₁ c (ofAdd t) * q⁻¹ ∧ a c ∣ t - u := by
  by_cases k : m c (ofAdd (u : ℤ_[p])) = 1
  · have hu := isUnit_of_dvd_unit (ho c _ k) u.isUnit
    rw [← ha hu] at hu
    exact ⟨1, u, by rw [padicHom_eq_one_of_dvd _ n1 hu.dvd, padicHom_eq_one_of_dvd _ (h₁.2.2.1 c) hu.dvd]; simp, by simp⟩
  have : ∃ b q t, ν (ofAdd 1) = q * m₁ b (ofAdd t) * q⁻¹ := by
    by_cases a0 : a' c = 0
    · obtain ⟨s, b, q, t, s1, hs⟩ := n2 a0
      have w : m₁ b (ofAdd t) = q⁻¹ * ν s * q := by rw [hs]; group
      obtain ⟨-, r, hr⟩ := h₁.2.2.2 b b (q⁻¹ * ν (ofAdd 1) * q) t t
        (by rw [w]; conv_rhs => rw [← padicHom_conj_self ν (ofAdd 1) s]
            group) (fun e => s1 (by rw [hs, e]; group))
      exact ⟨b, q, r.toAdd, by rw [ofAdd_toAdd, ← hr]; group⟩
    · exact h₁.1 _ (isOfFinOrder_padicHom_one_of_eq_one ν n1 a0)
  obtain ⟨b, q, t, hb⟩ := this
  have w : r⁻¹ * δ q * m b (ofAdd t) * (r⁻¹ * δ q)⁻¹ = m c (ofAdd (u : ℤ_[p])) := by
    rw [hb, map_mul, map_mul, map_inv, hδ] at e
    rw [show m c (ofAdd (u : ℤ_[p])) = r⁻¹ * (r * m c (ofAdd (u : ℤ_[p])) * r⁻¹) * r by group, ← e]; group
  obtain ⟨rfl, s, hs⟩ := h.2.2.2 b c _ t u w k
  rw [hs, padicHom_conj_self] at w
  exact ⟨q, t, hb, ho _ _ ((padicHom_sub_eq_one_iff _ _ _).2 w)⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
