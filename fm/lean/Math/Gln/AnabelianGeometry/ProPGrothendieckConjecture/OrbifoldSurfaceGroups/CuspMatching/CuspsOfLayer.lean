import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [Pf D]
theorem conj_padicHom_mul_eq (f f' : Multiplicative ℤ_[p] →ₜ* D) (x : D) (r s : ℤ_[p]) (h : x * f (ofAdd r) * x⁻¹ = f' (ofAdd s)) (t : ℤ_[p]) :
    x * f (ofAdd (r * t)) * x⁻¹ = f' (ofAdd (s * t)) := by
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq (by fun_prop) (by fun_prop)) fun k => ?_
  rw [mul_comm r, mul_comm s, ← nsmul_eq_mul, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, ← h, conj_pow]
theorem exists_conj_mark_prime_pow_eq_cusp {g n k l : ℕ} (a : Fin n → ℤ_[p]) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (O : Subgroup D) [Pf O] (T : CuspidalExtension.ProPSurfaceGroup p g k O) (c : Fin l → Fin n) (d : Fin l → D) (e : Fin l → ℕ)
    (td : TorsionInMalnormalMarks m) (ho : ∀ i t, m i (ofAdd t) = 1 ↔ a i ∣ t) (hg : 2 < 2 * g + k)
    (c1 : ∀ b t, d b * m (c b) (ofAdd t) * (d b)⁻¹ ∈ O ↔ (p : ℤ_[p]) ^ e b ∣ t) (c2 : ∀ i x, ∃! b, c b = i ∧ ∃ v ∈ O, ∃ t, x = v * d b * m i t)
    (h1 : ∀ b, ∃ i q t, a i = 0 ∧ (T.c b (ofAdd 1) : D) = q * m i t * q⁻¹)
    (h2 : ∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * T.c b r * v⁻¹ : O)) :
    ∃ σ : Fin k → Fin l, σ.Injective ∧ (∀ b, b ∈ Set.range σ ↔ a (c b) = 0) ∧ ∀ b, ∃ (r : ℤ_[p]ˣ) (y : O), ∀ t,
      (y : D) * d (σ b) * m (c (σ b)) (ofAdd ((p : ℤ_[p]) ^ e (σ b) * t)) * ((y : D) * d (σ b))⁻¹ = T.c b (ofAdd ((r : ℤ_[p]) * t)) := by
  have cu := (unitriangular_CU_holds p g k O T hg).2.2
  let ι : O →ₜ* D := ⟨O.subtype, continuous_subtype_val⟩
  have A : ∀ b, ∃ b', a (c b') = 0 ∧ ∃ (r : ℤ_[p]ˣ) (y : O), ∀ t,
      (y : D) * d b' * m (c b') (ofAdd ((p : ℤ_[p]) ^ e b' * t)) * ((y : D) * d b')⁻¹ = T.c b (ofAdd ((r : ℤ_[p]) * t)) := fun b => by
    obtain ⟨i, q, t, ha, h⟩ := h1 b
    obtain ⟨b', ⟨rfl, v, hv, t', rfl⟩, -⟩ := c2 i q
    have h' : (T.c b (ofAdd 1) : D) = v * d b' * m (c b') t * (v * d b')⁻¹ := by
      rw [h, mul_assoc _ _ (m _ t), ← map_mul, mul_comm t', map_mul]; group
    have m1 : d b' * m (c b') (ofAdd (toAdd t)) * (d b')⁻¹ ∈ O := by
      have : d b' * m (c b') (ofAdd (toAdd t)) * (d b')⁻¹ = v⁻¹ * (T.c b (ofAdd 1) : D) * v := by rw [h', ofAdd_toAdd]; group
      rw [this]; exact O.mul_mem (O.mul_mem (O.inv_mem hv) (T.c b _).2) hv
    obtain ⟨τ, hτ⟩ := (c1 _ _).1 m1
    have m2 : v * d b' * m (c b') (ofAdd ((p : ℤ_[p]) ^ e b')) * (v * d b')⁻¹ ∈ O := by
      have := O.mul_mem (O.mul_mem hv ((c1 b' _).2 dvd_rfl)) (O.inv_mem hv)
      convert this using 1; group
    obtain ⟨r, hr⟩ := (cu b).2.1 ⟨_, m2⟩ (Subtype.ext (by
      change _ * (T.c b (ofAdd 1) : D) = (T.c b (ofAdd 1) : D) * _
      rw [h', conj_mul, conj_mul, ← map_mul, ← map_mul, mul_comm t]))
    have sc := conj_padicHom_mul_eq (m (c b')) (ι.comp (T.c b)) (v * d b') ((p : ℤ_[p]) ^ e b') (toAdd r) (congrArg Subtype.val hr)
    have u : toAdd r * τ = 1 := by
      have := sc τ
      rw [← hτ, ofAdd_toAdd, ← h'] at this
      exact (ofAdd.injective ((cu b).1 (Subtype.ext this))).symm
    exact ⟨b', ha, Units.mkOfMulEqOne _ _ u, ⟨v, hv⟩, sc⟩
  choose σ s0 r y hy using A
  refine ⟨σ, fun b b2 h => ?_, fun b => ⟨by rintro ⟨b, rfl⟩; exact s0 b, fun hb => ?_⟩, fun b => ⟨r b, y b, hy b⟩⟩
  · refine ((cu b2).2.2 b (r b * (r b2)⁻¹) (isConj_iff.2 ⟨y b2 * (y b)⁻¹, Subtype.ext ?_⟩)).1
    have e1 := hy b ((r b2)⁻¹ : ℤ_[p]ˣ)
    have e2 := hy b2 ((r b2)⁻¹ : ℤ_[p]ˣ)
    rw [Units.mul_inv] at e2
    rw [h] at e1
    push_cast
    rw [← e2, ← e1]; group
  · obtain ⟨b1, v, t, h⟩ := h2 (c b) (d b) (ofAdd ((p : ℤ_[p]) ^ e b)) hb ((c1 _ _).2 dvd_rfl)
    have e1 := hy b1 (((r b1)⁻¹ : ℤ_[p]ˣ) * toAdd t)
    rw [Units.mul_inv_cancel_left, ofAdd_toAdd] at e1
    push_cast at h
    rw [← e1] at h
    obtain ⟨e2, s, hs⟩ := td.2 (c (σ b1)) (c b) ((d b)⁻¹ * v * y b1 * d (σ b1)) (ofAdd ((p : ℤ_[p]) ^ e (σ b1) * (((r b1)⁻¹ : ℤ_[p]ˣ) * toAdd t))) (ofAdd ((p : ℤ_[p]) ^ e b))
      (by rw [← mul_inv_cancel_left (d b)⁻¹ (m (c b) _), ← inv_mul_cancel_right (_ * m (c b) _) (d b), inv_inv, h]; group)
      (by rw [Ne, ho, hb, zero_dvd_iff]; exact pow_ne_zero _ (NeZero.ne _))
    refine ⟨b1, (c2 (c b) (d b)).unique ⟨e2, v * y b1, (v * y b1).2, s⁻¹, ?_⟩ ⟨rfl, 1, O.one_mem, 1, by simp⟩⟩
    rw [map_inv, ← e2, ← hs]; group
end
theorem layerCuspMatching_holds : LayerCuspMatching := by
  intro p _ h g n k l P D _ _ _ _ _ _ S φ a m O _ T i c q e on td ho hu _ tf hi ht hg cs h1 h2
  have hx : ∀ i, ∃ (u : ℤ_[p]ˣ) (x : D), ∀ t, x * m i (ofAdd (u * t)) * x⁻¹ = φ (S.c i (ofAdd t)) := fun i => by
    obtain ⟨u, hu⟩ := hu i
    obtain ⟨x, hx⟩ := isConj_iff.1 hu
    exact ⟨u, x, fun t => by simpa using conj_padicHom_mul_eq (m i) (φ.comp (S.c i)) x u 1 hx t⟩
  choose u x hx using hx
  have hx' : ∀ i t, m i t = (x i)⁻¹ * φ (S.c i (ofAdd (((u i)⁻¹ : ℤ_[p]ˣ) * toAdd t))) * x i := fun i t => by
    rw [← hx, Units.mul_inv_cancel_left, ofAdd_toAdd]; group
  let d : Fin l → D := fun b => φ (q b) * x (c b)
  have c1 : ∀ b t, d b * m (c b) (ofAdd t) * (d b)⁻¹ ∈ O ↔ (p : ℤ_[p]) ^ e b ∣ t := fun b t => by
    rw [← Units.dvd_mul_left (u := (u (c b))⁻¹), ← cs.1, hx', Subgroup.mem_comap]
    refine iff_of_eq (congrArg (· ∈ O) ?_)
    simp [d, mul_assoc]
  have c2 : ∀ i z, ∃! b, c b = i ∧ ∃ v ∈ O, ∃ t, z = v * d b * m i t := fun i z => by
    obtain ⟨w, hw⟩ := on (z * (x i)⁻¹)
    refine (existsUnique_congr fun b => and_congr_right ?_).1 (cs.2 i w)
    rintro rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, t, rfl⟩
      refine ⟨φ v, hv, ofAdd (u (c b) * toAdd t), ?_⟩
      rw [map_mul, map_mul, ← ofAdd_toAdd t, ← hx] at hw
      rw [← inv_mul_cancel_right z (x (c b)), ← hw]; simp only [d]; group
    · rintro ⟨v, hv, t, rfl⟩
      refine ⟨w * (q b * S.c (c b) (ofAdd (((u (c b))⁻¹ : ℤ_[p]ˣ) * toAdd t)))⁻¹, ?_, _, by rw [mul_assoc, inv_mul_cancel_right]⟩
      change φ _ ∈ O
      rw [map_mul, hw, hx', map_inv, map_mul φ]
      convert hv using 1; simp only [d]; group
  obtain ⟨σ, s1, s2, s3⟩ := exists_conj_mark_prime_pow_eq_cusp a m O T c d e td ho hg c1 c2 h1 h2
  obtain ⟨b0, ⟨hb0, -⟩, ub⟩ := c2 i 1
  have ub' : ∀ b, c b = i → b = b0 := fun b hb => by
    obtain ⟨t, ht⟩ := ht (d b)
    exact ub b ⟨hb, _, O.inv_mem ht, t, by group⟩
  have ne : ∀ b, σ b ≠ b0 := fun b hb => hi (by rw [← hb0, ← hb]; exact (s2 _).1 ⟨b, rfl⟩)
  refine ⟨fun b hb => associated_of_dvd_dvd ((c1 b _).1 (by rw [(ho _ _).2 dvd_rfl]; simp)) ((ho _ _).1 ?_),
    ⟨Fin.snoc (α := fun _ => Fin l) σ b0, Fin.snoc_injective_of_injective s1 (by rintro ⟨b, hb⟩; exact ne b hb)⟩, by simpa using hb0, fun b => ?_, fun b => ?_⟩
  · refine conj_eq_one_iff.1 (tf _ ((c1 b _).2 dvd_rfl) (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ (a (c b)).valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩))
    rw [conj_pow, ← map_pow, ← ofAdd_nsmul, (ho _ _).2, mul_one, mul_inv_cancel]
    rw [nsmul_eq_mul, Nat.cast_pow]
    refine Dvd.dvd.mul_right ?_ _
    conv_lhs => rw [PadicInt.unitCoeff_spec hb]
    exact Units.mul_left_dvd.2 dvd_rfl
  · change b ∈ Set.range (Fin.snoc (α := fun _ => Fin l) σ b0) ↔ _
    rw [Fin.range_snoc, Set.mem_insert_iff, s2]
    by_cases hb : c b = i
    · simp [ub' b hb, hb0]
    · rw [Function.update_of_ne hb]
      exact or_iff_right (by rintro rfl; exact hb hb0)
  · simp only [Function.Embedding.coeFn_mk, Fin.snoc_castSucc]
    obtain ⟨r, y, hy⟩ := s3 b
    refine ⟨(s2 _).1 ⟨b, rfl⟩, r * u (c (σ b)), y⁻¹, ?_⟩
    push_cast
    rw [← hy, map_mul, map_mul, map_inv, ← hx, mul_comm (u _ : ℤ_[p])]
    simp only [d]; group
end ProPGrothendieck.OrbifoldSurfaceGroup
