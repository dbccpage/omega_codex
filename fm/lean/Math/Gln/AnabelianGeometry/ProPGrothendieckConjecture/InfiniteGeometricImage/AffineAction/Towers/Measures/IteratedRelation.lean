import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical

theorem g2_pick {O Q ι : Type} [Group O] [Group Q] (f P : O →* Q)
    (N : ∀ x y, f x = P y * P x * (P y)⁻¹ → P x = 1) (z : ι → O) :
    ∃ y : ι → O, ∀ a b w, f w = (f (y b) * P (z b) * (P (y b))⁻¹) * P w * (f (y a) * P (z a) * (P (y a))⁻¹)⁻¹ → P w = 1 := by
  let R : Setoid ι :=
    { r := fun a b => ∃ w, f w = P (z b) * P w * (P (z a))⁻¹
      iseqv := ⟨fun a => ⟨1, by simp⟩,
        fun {a b} ⟨w, hw⟩ => ⟨w⁻¹, by rw [map_inv, hw, map_inv]; group⟩,
        fun {a b c} ⟨w, hw⟩ ⟨v, hv⟩ => ⟨v * w, by rw [map_mul, hw, hv, map_mul]; group⟩⟩ }
  let e : ι → ι := fun a => (Quotient.mk R a).out
  have he : ∀ a, ∃ w, f w = P (z (e a)) * P w * (P (z a))⁻¹ := fun a => R.symm (Quotient.mk_out a)
  choose y hy using he
  refine ⟨y, fun a b w hw => ?_⟩
  have h1 : ∀ a, f (y a) * P (z a) * (P (y a))⁻¹ = P (z (e a)) := fun a => by rw [hy a]; group
  rw [h1, h1] at hw
  have h2 : R.r (e a) (e b) := ⟨w, hw⟩
  have h3 : R.r a b := R.trans (R.trans ⟨y a, hy a⟩ h2) (R.symm ⟨y b, hy b⟩)
  have h4 : e a = e b := by
    show (Quotient.mk R a).out = (Quotient.mk R b).out
    rw [Quotient.sound h3]
  rw [h4] at hw
  exact N w _ hw

theorem iteratedRelation_of_noFixedPoint {p : ℕ} [Fact p.Prime] {O : Type} [Group O] {V : ℕ → Subgroup O} {s : MulAut O}
    (h : NoFixedPointOfPowerLift (p := p) V s) {n : ℕ} (hn : n ≠ 0) : NoFixedPointOfPowerLift (p := p) V (s ^ n) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun m x y hm hx => ?_⟩
  · have : ∀ n x, (s ^ n) x ∈ V i ↔ x ∈ V i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro x; rw [pow_succ', MulAut.mul_apply, (h1 i).1, ih]
    exact this n
  · obtain ⟨j, hj⟩ := (h1 i).2
    refine ⟨j, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    have : ∀ n x, x⁻¹ * ((s ^ p ^ j) ^ n) x ∈ V i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x
        rw [pow_succ', MulAut.mul_apply]
        have := (V i).mul_mem (ih x) (hj (((s ^ p ^ j) ^ n) x))
        rwa [mul_assoc, mul_inv_cancel_left] at this
    exact this n
  · rw [← pow_mul] at hx
    exact h2 (n * m) x y (mul_ne_zero hn hm) hx

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k r : ℕ} (Γ : FloorPairingModule p O V s k)

theorem D_pow_apply_rho (y : O) (m : Γ.M) : (Γ.D ^ k) (Γ.ρ y m) = Γ.ρ y ((Γ.D ^ k) m) :=
  LinearMap.congr_fun ((Γ.du.2.2.1 y).pow_left k).eq m

theorem g2_SA (x : Γ.M) : Γ.S ((Γ.D ^ k) x) = (Γ.q ^ k : ℤ_[p]ˣ) • (Γ.D ^ k) (Γ.S x) :=
  LinearMap.congr_fun Γ.sm.2.1 x

theorem D_pow_S_eq_zero_iff {x : Γ.M} : (Γ.D ^ k) (Γ.S x) = 0 ↔ (Γ.D ^ k) x = 0 := by
  constructor
  · intro h
    have := g2_SA Γ x
    rw [h, smul_zero] at this
    exact (map_eq_zero_iff _ Γ.sm.1.injective).1 this
  · intro h
    have := g2_SA Γ x
    rw [h, map_zero] at this
    exact (smul_eq_zero_iff_eq _).1 this.symm

theorem g2_perp (i : ℕ) : ∀ (j : ℕ) (m w : Γ.M), (Γ.D ^ j) w = 0 → Γ.I i ((Γ.D ^ j) m) w = 0 := by
  have hD : ∀ m w : Γ.M, Γ.I i (Γ.D m) w = - Γ.I i m (Γ.D w) - Γ.I i (Γ.D m) (Γ.D w) := by
    intro m w
    have := (Γ.iv.1 i 1 m w).2.2.1
    simp only [map_add, LinearMap.add_apply] at this
    linear_combination this
  intro j
  induction j with
  | zero => intro m w h; simp at h; simp [h]
  | succ j ih =>
    intro m w h
    have h' : (Γ.D ^ j) (Γ.D w) = 0 := by rwa [pow_succ] at h
    have e1 : (Γ.D ^ (j + 1)) m = Γ.D ((Γ.D ^ j) m) := by rw [pow_succ']; rfl
    have e2 : (Γ.D ^ (j + 1)) m = (Γ.D ^ j) (Γ.D m) := by rw [pow_succ]; rfl
    rw [e1, hD, ih _ _ h', ← e1, e2, ih _ _ h']
    simp

theorem g2_st_mul (y z : O) (a : Γ.M) : Γ.st (y * z) a = Γ.st y (Γ.st z a) := by
  unfold FloorPairingModule.st
  rw [map_mul, Γ.du.2.2.2.1, map_add, Module.End.mul_apply]
  abel

theorem g2_st_one (a : Γ.M) : Γ.st 1 a = a := by
  have h := Γ.du.2.2.2.1 1 1
  rw [mul_one, map_one, Module.End.one_apply] at h
  unfold FloorPairingModule.st
  rw [map_one, Module.End.one_apply, left_eq_add.1 h, add_zero]

theorem g2_st_sub (y : O) (a b : Γ.M) : Γ.st y a - Γ.st y b = Γ.ρ y (a - b) := by
  unfold FloorPairingModule.st
  rw [map_sub]
  abel

theorem g2_Sa_st {a a' : Γ.M} (y : O) (h : Γ.PowerKillsAffineDifference a a') : Γ.PowerKillsAffineDifference (Γ.st y a) (Γ.st (s y) a') := by
  unfold FloorPairingModule.PowerKillsAffineDifference at h ⊢
  have e1 : Γ.S (Γ.ρ y a) = Γ.ρ (s y) (Γ.S a) := LinearMap.congr_fun (Γ.sm.2.2.2 y).1 a
  have e2 := (Γ.sm.2.2.2 y).2
  have e3 : Γ.S (Γ.st y a) + Γ.η - Γ.q • Γ.st (s y) a' = Γ.ρ (s y) (Γ.S a + Γ.η - Γ.q • a')
      + (Γ.S (Γ.c y) + Γ.η - Γ.ρ (s y) Γ.η - Γ.q • Γ.c (s y)) := by
    unfold FloorPairingModule.st
    simp only [Units.smul_def, map_add, map_sub, map_smul, e1, smul_add]
    abel
  rw [e3, map_add, e2, D_pow_apply_rho, h, map_zero, add_zero]

theorem g2_Sa_r {a a' a'' : Γ.M} (h : Γ.PowerKillsAffineDifference a a') (h' : (Γ.D ^ k) (a' - a'') = 0) : Γ.PowerKillsAffineDifference a a'' := by
  unfold FloorPairingModule.PowerKillsAffineDifference at h ⊢
  have e : Γ.S a + Γ.η - Γ.q • a'' = (Γ.S a + Γ.η - Γ.q • a') + Γ.q • (a' - a'') := by
    rw [smul_sub]; abel
  rw [e, map_add, h, zero_add, Units.smul_def, map_smul, h', smul_zero]

theorem g2_Sa_inj {a b c : Γ.M} (h : Γ.PowerKillsAffineDifference a c) (h' : Γ.PowerKillsAffineDifference b c) : (Γ.D ^ k) (a - b) = 0 := by
  unfold FloorPairingModule.PowerKillsAffineDifference at h h'
  rw [← D_pow_S_eq_zero_iff]
  have e : Γ.S (a - b) = (Γ.S a + Γ.η - Γ.q • c) - (Γ.S b + Γ.η - Γ.q • c) := by
    rw [map_sub]; abel
  rw [e, map_sub, h, h', sub_zero]

def iteratedRelation : ℕ → Γ.M → Γ.M → Prop
  | 0, a, a' => (Γ.D ^ k) (a - a') = 0
  | n + 1, a, a'' => ∃ a', iteratedRelation n a a' ∧ Γ.PowerKillsAffineDifference a' a''

theorem iteratedRelation_congr_right {n : ℕ} {a a' a'' : Γ.M} (h : iteratedRelation Γ n a a') (h' : (Γ.D ^ k) (a' - a'') = 0) : iteratedRelation Γ n a a'' := by
  cases n with
  | zero =>
    have h0 : (Γ.D ^ k) (a - a') = 0 := h
    show (Γ.D ^ k) (a - a'') = 0
    rw [← sub_add_sub_cancel a a' a'', map_add, h0, h', add_zero]
  | succ n =>
    obtain ⟨b, hb, hs⟩ := h
    exact ⟨b, hb, g2_Sa_r Γ hs h'⟩

theorem iteratedRelation_add {n : ℕ} {a a' : Γ.M} (h : iteratedRelation Γ n a a') : ∀ (m : ℕ) (a'' : Γ.M), iteratedRelation Γ m a' a'' → iteratedRelation Γ (n + m) a a'' := by
  intro m
  induction m with
  | zero => intro a'' h'; exact iteratedRelation_congr_right Γ h h'
  | succ m ih =>
    rintro a'' ⟨b, hb, hs⟩
    exact ⟨b, ih b hb, hs⟩

theorem iteratedRelation_split {n : ℕ} {a : Γ.M} : ∀ (m : ℕ) (a'' : Γ.M), iteratedRelation Γ (n + m) a a'' → ∃ a', iteratedRelation Γ n a a' ∧ iteratedRelation Γ m a' a'' := by
  intro m
  induction m with
  | zero =>
    intro a'' h
    refine ⟨a'', h, ?_⟩
    show (Γ.D ^ k) (a'' - a'') = 0
    rw [sub_self, map_zero]
  | succ m ih =>
    rintro a'' ⟨b, hb, hs⟩
    obtain ⟨a', h1, h2⟩ := ih b hb
    exact ⟨a', h1, b, h2, hs⟩

theorem iteratedRelation_inj : ∀ (n : ℕ) (a b c : Γ.M), iteratedRelation Γ n a c → iteratedRelation Γ n b c → (Γ.D ^ k) (a - b) = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b c h h'
    have h0 : (Γ.D ^ k) (a - c) = 0 := h
    have h1 : (Γ.D ^ k) (b - c) = 0 := h'
    rw [← sub_sub_sub_cancel_right a b c, map_sub, h0, h1, sub_zero]
  | succ n ih =>
    rintro a b c ⟨a', ha, sa⟩ ⟨b', hb, sb⟩
    exact ih a b b' (iteratedRelation_congr_right Γ ha (g2_Sa_inj Γ sa sb)) hb

theorem iteratedRelation_affine_action (y : O) : ∀ (n : ℕ) (a a' : Γ.M), iteratedRelation Γ n a a' → iteratedRelation Γ n (Γ.st y a) (Γ.st ((s ^ n) y) a') := by
  intro n
  induction n with
  | zero =>
    intro a a' h
    have h0 : (Γ.D ^ k) (a - a') = 0 := h
    show (Γ.D ^ k) (Γ.st y a - Γ.st ((s ^ 0) y) a') = 0
    rw [pow_zero, MulAut.one_apply, g2_st_sub, D_pow_apply_rho, h0, map_zero]
  | succ n ih =>
    rintro a a'' ⟨a', ha, sa⟩
    refine ⟨_, ih a a' ha, ?_⟩
    rw [pow_succ', MulAut.mul_apply]
    exact g2_Sa_st Γ _ sa

variable (t : Fin (r + 1) → Γ.M)

theorem g2_ex (H : ∀ a, ∃ b y, Γ.PowerKillsAffineDifference (t a) (Γ.st y (t b))) : ∀ (n : ℕ) a, ∃ b y, iteratedRelation Γ n (t a) (Γ.st y (t b)) := by
  intro n
  induction n with
  | zero =>
    intro a
    refine ⟨a, 1, ?_⟩
    show (Γ.D ^ k) (t a - Γ.st 1 (t a)) = 0
    rw [g2_st_one, sub_self, map_zero]
  | succ n ih =>
    intro a
    obtain ⟨b, y, h⟩ := ih a
    obtain ⟨b', y', h'⟩ := H b
    refine ⟨b', s y * y', Γ.st y (t b), h, ?_⟩
    rw [g2_st_mul]
    exact g2_Sa_st Γ y h'

theorem g2_ret (H : ∀ a, ∃ b y, Γ.PowerKillsAffineDifference (t a) (Γ.st y (t b))) (a : Fin (r + 1)) :
    ∃ n, n ≠ 0 ∧ ∃ z, iteratedRelation Γ n (t a) (Γ.st z (t a)) := by
  choose b y hb using g2_ex Γ t H
  have key : ∀ n m, n < m → b n a = b m a → ∃ n, n ≠ 0 ∧ ∃ z, iteratedRelation Γ n (t a) (Γ.st z (t a)) := by
    intro n m hnm he
    obtain ⟨d, hd, rfl⟩ : ∃ d, d ≠ 0 ∧ m = d + n := ⟨m - n, by omega, by omega⟩
    obtain ⟨c, h1, h2⟩ := iteratedRelation_split Γ n _ (hb (d + n) a)
    have h3 := iteratedRelation_affine_action Γ ((s ^ n)⁻¹ (y (d + n) a * (y n a)⁻¹)) n _ _ (hb n a)
    rw [← g2_st_mul, MulAut.apply_inv_self, inv_mul_cancel_right, he] at h3
    exact ⟨d, hd, _, iteratedRelation_congr_right Γ h1 (iteratedRelation_inj Γ n _ _ _ h2 h3)⟩
  obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => b n a)
  rcases lt_or_gt_of_ne hnm with h | h
  · exact key n m h he
  · exact key m n h he.symm

theorem g2_iter {n : ℕ} {a : Γ.M} {z : O} (h : iteratedRelation Γ n a (Γ.st z a)) : ∀ m : ℕ, ∃ z', iteratedRelation Γ (n * m) a (Γ.st z' a) := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    show (Γ.D ^ k) (a - Γ.st 1 a) = 0
    rw [g2_st_one, sub_self, map_zero]
  | succ m ih =>
    obtain ⟨z', h'⟩ := ih
    refine ⟨(s ^ n) z' * z, ?_⟩
    rw [Nat.mul_succ, g2_st_mul]
    exact iteratedRelation_add Γ h' _ _ (iteratedRelation_affine_action Γ z' n _ _ h)

theorem exists_pow_eq_one_and_iterated_relation (H : ∀ a, ∃ b y, Γ.PowerKillsAffineDifference (t a) (Γ.st y (t b))) :
    ∃ n, n ≠ 0 ∧ (Γ.μ / Γ.q ^ (k + 2)) ^ n = 1 ∧ ∀ a, ∃ z, iteratedRelation Γ n (t a) (Γ.st z (t a)) := by
  choose N hN z hz using g2_ret Γ t H
  obtain ⟨o, ho, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 Γ.sm.2.2.1
  refine ⟨(∏ a, N a) * o, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hN a) ho.ne', ?_, fun a => ?_⟩
  · rw [mul_comm, pow_mul, h1, one_pow]
  · obtain ⟨d, hd⟩ : N a ∣ (∏ a, N a) * o := Dvd.dvd.mul_right (Finset.dvd_prod_of_mem N (Finset.mem_univ a)) o
    rw [hd]
    exact g2_iter Γ (hz a) d
end
end ProPGrothendieck.SO.A.B
