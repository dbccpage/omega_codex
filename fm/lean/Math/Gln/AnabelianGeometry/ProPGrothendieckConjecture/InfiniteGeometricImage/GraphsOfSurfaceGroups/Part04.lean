import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {O : Subgroup Y.Q}
theorem form_on_line_mul {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) (o : IsOpen (O : Set Y.Q)) {e : Multiplicative ℤ_[p] →* Y.Q} (ce : Continuous e) {t₀ : ℤ_[p]} (m : e (ofAdd t₀) ∈ O) (t : ℤ_[p]) :
    e (ofAdd (t₀ * t)) ∈ O ∧ l (e (ofAdd (t₀ * t))) = t * l (e (ofAdd t₀)) := by
  have c : Continuous fun t : ℤ_[p] => e (ofAdd (t₀ * t)) := ce.comp (continuous_const.mul continuous_id : Continuous fun t : ℤ_[p] => t₀ * t)
  refine PadicInt.denseRange_natCast.induction_on t (((O.isClosed_of_isOpen o).preimage c).inter (isClosed_eq (h.1.comp c) (continuous_id.mul continuous_const))) fun k => ?_
  have q : e (ofAdd (t₀ * (k : ℤ_[p]))) = e (ofAdd t₀) ^ k := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  rw [q, u_n h m, nsmul_eq_mul]
  exact ⟨pow_mem m k, rfl⟩
theorem form_pow_eq_mul_of_Pw {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) (o : IsOpen (O : Set Y.Q)) {x z : Y.Q} {v : ℤ_[p]} (w : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v z) {n : ℕ} (m : x ^ n ∈ O) : z ^ n ∈ O ∧ l (z ^ n) = v * l (x ^ n) := by
  obtain ⟨e, ce, rfl, rfl⟩ := w
  have q : ∀ t : ℤ_[p], e (ofAdd ((n : ℤ_[p]) * t)) = e (ofAdd t) ^ n := fun t => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  have q1 : e (ofAdd (n : ℤ_[p])) = e (ofAdd 1) ^ n := by simpa using q 1
  have := form_on_line_mul h o ce (t₀ := n) (by rw [q1]; exact m) v
  rwa [q, q1] at this
theorem pairing_padicPow_right (h : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) {y z : Y.Q} {v : ℤ_[p]ˣ} (w : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y v z) (n : ℕ) (a : Y.Q) : I O a (z ^ n) = v * I O a (y ^ n) := by
  by_cases ma : a ∈ O
  · have l := u_ho h o ma
    by_cases m : y ^ n ∈ O
    · exact (form_pow_eq_mul_of_Pw l o w m).2
    · rw [l.2.1 _ m, l.2.1 _ fun m' => m (form_pow_eq_mul_of_Pw l o (padicPower_symm w) m').1, mul_zero]
  · rw [u_off h o ma, u_off h o ma, mul_zero]
theorem pairing_padicPow_both (h : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) {x x' y y' : Y.Q} {v : ℤ_[p]ˣ} (wx : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v x') (wy : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y v y') (n : ℕ) : I O (x' ^ n) (y' ^ n) = v * (v * I O (x ^ n) (y ^ n)) := by
  rw [pairing_padicPow_right h o wy, (h O o).2.1, pairing_padicPow_right h o wx, (h O o).2.1 (y ^ n)]; ring
theorem pairing_conj_right_of_mem (h : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) {q : Y.Q} (mq : q ∈ O) (a b : Y.Q) : I O a (q * b * q⁻¹) = I O a b := by
  by_cases ma : a ∈ O
  · have l := u_ho h o ma
    by_cases m : b ∈ O
    · obtain ⟨f, e⟩ := exists_monoidHom_eq_form l
      have i : f (⟨q, mq⟩ * ⟨b, m⟩ * ⟨q, mq⟩⁻¹) = f ⟨b, m⟩ := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      exact (e (⟨q, mq⟩ * ⟨b, m⟩ * ⟨q, mq⟩⁻¹)).trans (by rw [i, ← e])
    · rw [l.2.1 _ m, l.2.1 _ fun m' => m (by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem mq) m') mq)]
  · rw [u_off h o ma, u_off h o ma]
theorem exists_padicPow_conj_pow_mul {s : MulAut Y.Q} (cs : Continuous s) {u : ℤ_[p]ˣ} {x f : Y.Q} {N : ℕ} (w : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u ^ N : ℤ_[p]ˣ) (f⁻¹ * (s ^ N) x * f)) (j : ℕ) :
    ∃ c, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u ^ (N * j) : ℤ_[p]ˣ) (c * (s ^ (N * j)) x * c⁻¹) := by
  induction j with
  | zero => exact ⟨1, by simpa using padicPower_one_self w⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    have a : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (c * (s ^ (N * j)) x * c⁻¹) (u ^ N : ℤ_[p]ˣ) ((conj c * s ^ (N * j)) (f⁻¹ * (s ^ N) x * f)) := padicPower_map (conj c * s ^ (N * j)).toMonoidHom ((hasMultiplier_conj_one c).1.comp (continuous_coe_pow cs _)) w
    have e1 : ((u ^ (N * (j + 1)) : ℤ_[p]ˣ) : ℤ_[p]) = (u ^ (N * j) : ℤ_[p]ˣ) * (u ^ N : ℤ_[p]ˣ) := by rw [← Units.val_mul, ← pow_add, Nat.mul_succ]
    have e2 : c * (s ^ (N * j)) f⁻¹ * (s ^ (N * (j + 1))) x * (c * (s ^ (N * j)) f⁻¹)⁻¹ = (conj c * s ^ (N * j)) (f⁻¹ * (s ^ N) x * f) := by
      rw [Nat.mul_succ, pow_add]; simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]; group
    exact ⟨c * (s ^ (N * j)) f⁻¹, by rw [e1, e2]; exact padicPower_trans hc a⟩
theorem pairing_pow_conj_eq_zero_of_multiplier (h : IsIntersectionPairingFamily I) (c : IsOpenCharacteristicSubgroup O) {S : MulAut Y.Q} {v : ℤ_[p]ˣ} (hm : HasMultiplier₂ S v) (nv : ∀ r ≠ 0, v ^ r ≠ 1) {x y c₁ c₂ : Y.Q} (wx : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v (c₁ * S x * c₁⁻¹)) (wy : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y v (c₂ * S y * c₂⁻¹)) (n : ℕ) (g : Y.Q) :
    I O (x ^ n) (g * y ^ n * g⁻¹) = 0 := by
  have o := c.1
  obtain ⟨φ, hφ⟩ : ∃ φ : Y.Q → Y.Q, ∀ g, φ g = c₁ * S g * c₂⁻¹ := ⟨_, fun _ => rfl⟩
  have st : ∀ g, I O (x ^ n) (g * y ^ n * g⁻¹) = v * I O (x ^ n) (φ g * y ^ n * (φ g)⁻¹) := fun g => by
    have hk : HasMultiplier₂ (conj c₁ * S) v := by simpa using multiplier_Hm_mul (hasMultiplier_conj_one c₁) hm
    have e := (h O o).2.2.1 _ _ hk (Ke_of_Cr c hk.1) (x ^ n) (g * y ^ n * g⁻¹)
    have b := pairing_padicPow_both h o wx (padicPower_conj (φ g) wy) n
    rw [_root_.conj_pow (a := φ g) (b := y)] at b
    have e1 : (conj c₁ * S) (x ^ n) = (c₁ * S x * c₁⁻¹) ^ n := by simp only [MulAut.mul_apply, MulAut.conj_apply, map_pow, _root_.conj_pow]
    have e2 : (conj c₁ * S) (g * y ^ n * g⁻¹) = (φ g * (c₂ * S y * c₂⁻¹) * (φ g)⁻¹) ^ n := by
      simp only [hφ, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_pow, map_inv, _root_.conj_pow]; group
    rw [e1, e2, b] at e
    exact (mul_left_cancel₀ v.ne_zero e).symm
  have it : ∀ r g, I O (x ^ n) (g * y ^ n * g⁻¹) = (v : ℤ_[p]) ^ r * I O (x ^ n) (φ^[r] g * y ^ n * (φ^[r] g)⁻¹) := fun r => by
    induction r with
    | zero => intro g; simp
    | succ r ih => intro g; rw [st g, ih (φ g), Function.iterate_succ_apply, pow_succ']; ring
  have key : ∀ r d, d ≠ 0 → ((φ^[r] g : Y.Q) : Y.Q ⧸ O) = (φ^[r + d] g : Y.Q) → I O (x ^ n) (g * y ^ n * g⁻¹) = 0 := fun r d nd eq => by
    have m := QuotientGroup.eq.1 eq
    have e1 := it r g
    have e2 := it (r + d) g
    generalize φ^[r] g = A at m e1
    generalize φ^[r + d] g = B at m e2
    have jj : I O (x ^ n) (B * y ^ n * B⁻¹) = I O (x ^ n) (A * y ^ n * A⁻¹) := by
      rw [← pairing_conj_right_of_mem h o (c.2 (conj A) (hasMultiplier_conj_one A).1 _ m) (x ^ n) (A * y ^ n * A⁻¹)]
      congr 1; simp only [MulAut.conj_apply]; group
    rw [jj] at e2
    have t := e1.symm.trans e2
    rw [pow_add, mul_assoc ((v : ℤ_[p]) ^ r)] at t
    replace t := mul_left_cancel₀ (pow_ne_zero r v.ne_zero) t
    have z : ((v : ℤ_[p]) ^ d - 1) * I O (x ^ n) (A * y ^ n * A⁻¹) = 0 := by rw [sub_mul, one_mul, ← t, sub_self]
    rcases mul_eq_zero.1 z with z | z
    · exact (nv d nd (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact sub_eq_zero.1 z))).elim
    · rw [e1, z, mul_zero]
  have : Finite (Y.Q ⧸ O) := O.quotient_finite_of_isOpen o
  obtain ⟨r₁, r₂, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun r : ℕ => ((φ^[r] g : Y.Q) : Y.Q ⧸ O)
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    exact key r₁ (d + 1) d.succ_ne_zero eq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    exact key r₂ (d + 1) d.succ_ne_zero eq.symm
theorem multiplierLinesOrthogonal_holds : MultiplierLinesOrthogonal := by
  intro p _ Y s u hm nu x y ex ey O cO g n
  obtain ⟨N, nN, f, wx⟩ := ex
  obtain ⟨N', nN', f', wy⟩ := ey
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨c₁, h₁⟩ := exists_padicPow_conj_pow_mul hm.1 wx N'
  obtain ⟨c₂, h₂⟩ := exists_padicPow_conj_pow_mul hm.1 wy N
  rw [Nat.mul_comm N' N] at h₂
  exact (pairing_zero_iff hI cO.1).2 (pairing_pow_conj_eq_zero_of_multiplier hI cO (hasMultiplier_pow hm (N * N')) (fun r nr e => nu (isOfFinOrder_iff_pow_eq_one.2 ⟨N * N' * r, Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero nN nN') nr), by rw [pow_mul]; exact e⟩)) h₁ h₂ n g)
end ProPGrothendieck.SO.SurfaceGraphMultiplier
