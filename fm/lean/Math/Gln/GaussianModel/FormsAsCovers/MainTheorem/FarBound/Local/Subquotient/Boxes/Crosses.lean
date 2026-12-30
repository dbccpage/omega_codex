import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Poles

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] [Divisors P] {S : Surface K F P} {e f s z A V : P → ℝ} (all : ∀ {D}, IsConvex D → D ∈ S.cone)

omit [Divisors P] in
theorem IsPencil.symm (h : IsPencil S f z) (m : z - f ∈ S.cone) : IsPencil S z f := ⟨⟨h.1.2.1, h.1.1, m⟩, h.2.symm, h.3.symm, by rw [h.3, S.comm, h.3, h.4]⟩

structure Cross.Shares {f e} (R : Cross S f) (X : Cross S e) : Prop where
  band : R.U = X.U
  same : S.dot f = S.dot e
  fast : f ≤ X.z + e
  le : ∃ c : ℕ, R.A ≤ c • (X.A + X.z)

omit [Divisors P] in
@[simps -fullyApplied A U z] def Cross.more (X : Cross S f) (m : A ∈ S.cone) (p : 0 ≤ A) (zero : ∀ p, 0 < X.U p → 0 < X.z p → A p = 0) : Cross S f :=
  { X with
    A := X.A + A
    mem := add_mem X.mem m
    nonneg := add_nonneg X.nonneg p
    band := ⟨S.congr (add_mem X.band.1 m), S.congr (add_mem X.band.2 m)⟩
    fibre := ⟨S.congr (add_mem X.fibre.1 m), S.congr (add_mem X.fibre.2 m)⟩
    apart := funext fun q => by have a := congrFun X.apart q; have b := zero q; have c := p q; dsimp at a c ⊢; clear * - a b c; grind
    fast := ⟨X.fast.1, X.fast.2.1, X.fast.2.2.1, le_add_of_le_of_nonneg X.fast.2.2.2 p⟩ }

omit [Divisors P] in
theorem Cross.Shares.more {R : Cross S f} {X : Cross S e} (h : R.Shares X) (m : A ∈ S.cone) (p : 0 ≤ A) (zero) (k : ℕ) (le : ∀ p, 0 < X.U p → 0 < X.z p → A p ≤ k * X.z p) :
    ∃ E a b c, (R.more m p zero).Shares (X.more (A := E) a b c) := by
  obtain ⟨c, l⟩ := h.le
  refine ⟨(A + k • (e - X.z))⁺, S.sup_mem (add_mem m (nsmul_mem X.fast.2.1 k)) (zero_mem _), posPart_nonneg _, fun q x y => posPart_eq_zero.2 ?_, h.1, h.2, h.3, c + (k + 1), ?_⟩
  · have : e q = 0 := by have a := congrFun X.apart q; have b := X.fast.2.2.1 q; have d := X.fast.2.2.2 q; dsimp at a b; clear * - a b d x y; grind
    simpa [this] using le q x y
  have E0 := posPart_nonneg (A + k • (e - X.z))
  rw [Cross.more_A, Cross.more_A, Cross.more_z, add_smul, succ_nsmul]
  refine add_le_add (l.trans (nsmul_le_nsmul_right (by grw [← E0, add_zero]) c)) (le_trans ?_ (add_le_add (nsmul_le_nsmul_right (le_add_of_nonneg_left (add_nonneg X.nonneg E0)) k)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le X.nonneg (le_posPart _)) X.z_nonneg)))
  exact (le_add_of_nonneg_right (nsmul_nonneg X.fast.2.2.1 k)).trans_eq (by module)

include all in
theorem exists_crosses {graph 𝒰 w l} (B : Scales.Ball z V graph 𝒰 w l) (units : 𝒰 ⊆ Divisors.units P) (concavity : IsConvex (-V)) (n t : ℕ)
    (alone : ∃ M, ∀ p, 0 < e p → M * e p < V p → B.y n p ≤ M * V p) (first : IsPencil S e f) (second : IsPencil S f e) (pos : ∀ p, 0 < f p ↔ 0 < z p) (apart : e ⊓ f = 0)
    (slow : IsConvex s ∧ 0 ≤ s ∧ ∀ p, 0 < V p → 0 < e p ∨ 0 < z p → s p = 0) (poles : IsConvex A ∧ 0 ≤ A ∧ ∀ p, 0 < z p → B.wide p = z p → A p = 0) :
    ∃ (X : Cross S e) (R : Cross S f), X.z = f ∧ R.z = e ∧ R.Shares X ∧ s + A ≤ X.A ∧ s ≤ R.A ∧ (∃ k : ℕ, R.A ≤ k • (f + e + s + |B.y n| + V⁻)) ∧
      ∀ p, (0 < X.U p → t * e p < V p ∧ X.U p + t * e p ≤ B.y n p ∧ (0 < z p → B.wide p = z p)) ∧ (0 < B.wide p → X.U p = (B.y n p)⁺) := by
  obtain ⟨⟨a, alone⟩, b, narrow⟩ := And.intro alone (B.narrow n)
  obtain ⟨M, big⟩ := exists_nat_gt (a ⊔ b ⊔ t)
  obtain ⟨⟨la, lb⟩, lt⟩ : (a < M ∧ b < M) ∧ (t : ℝ) < M := by simpa only [max_lt_iff] using big
  have M0 := t.cast_nonneg.trans_lt lt
  have plus := all (Divisors.unit_mem (units (B.unit n))); have minus := all (Divisors.unit_mem (neg_mem (units (B.unit n))))
  have ⟨e0, f0⟩ := first.nonneg; have me := nsmul_mem first.mem.1 (M * M); have k0 := nsmul_nonneg e0 (M * M)
  have off {p} (h : 0 < z p) : e p = 0 := by have := congrFun apart p; have := (pos p).2 h; dsimp at *; grind only [min_def]
  have on {p} (x : 0 < (B.y n - (M * M) • e) p) (y : 0 < (M • V - (M * M) • e) p) : 0 < V p ∧ 0 < B.y n p :=
    ⟨pos_of_mul_pos_right (a := (M : ℝ)) (by simpa using y.trans_le (sub_le_self _ (k0 p))) M0.le, x.trans_le (sub_le_self _ (k0 p))⟩
  have under {p} (h : 0 < B.wide p) : B.y n p ≤ (M • V) p := by
    have z0 := h.trans_le ((B.shape _ (by simp)).1 p)
    simpa using (narrow p h).1.trans (mul_le_mul_of_nonneg_right lb.le (le_trans (by positivity) (B.on h).2.le))
  have make {f z A} (h : IsPencil S f z) (m : f - e ∈ S.cone) (cv : IsConvex A) (A0 : 0 ≤ A)
      (zero : ∀ p, 0 < V p ∧ 0 < B.y n p → 0 < (M • V - (M * M) • e) p → 0 < z p → f p = 0 ∧ A p = 0 ∧ B.y n p ≤ (M • V) p) :
      Isolates S f z (B.y n - (M * M) • e) (M • V - (M * M) • e) ((M * M) • f + f + A) :=
    have mf := nsmul_mem h.mem.1 (M * M); have mA := add_mem h.mem.1 (all cv)
    ⟨h, ⟨S.congr (add_mem mf (all cv)), S.congr (add_mem (add_mem mA plus) (nsmul_mem m (M * M))), S.congr (add_mem (add_mem mA minus) (add_mem mf me)),
      S.congr (add_mem (add_mem mA (nsmul_mem (all concavity) M)) (add_mem mf me))⟩, le_add_of_le_of_nonneg (le_add_of_nonneg_left (nsmul_nonneg h.2.1 _)) A0,
      fun p x y z => (zero p (on x y) y z).elim fun a k => ⟨by simp [a, k.1], sub_le_sub_right k.2 _⟩⟩
  have x := make first (by simp) (Divisors.add_mem slow.1 poles.1) (add_nonneg slow.2.1 poles.2.1) fun p k _ h =>
    have z := (pos p).1 h; have eq := B.alone z k.1 k.2
    ⟨off z, by simp [slow.2.2 p k.1 (.inr z), poles.2.2 p z eq], under (eq ▸ z)⟩
  have y := make second second.mem.2.2 slow.1 slow.2.1 fun p k deep h => ⟨not_not.1 fun ne => h.ne' (off ((pos p).1 ((f0 p).lt_of_ne' ne))), slow.2.2 p k.1 (.inl h), by
    replace deep : M * e p < V p := lt_of_mul_lt_mul_left (by simpa [mul_assoc] using deep) M0.le
    simpa using (alone p h ((mul_lt_mul_of_pos_right la h).trans deep)).trans (mul_le_mul_of_nonneg_right la.le k.1.le)⟩
  refine ⟨x.cross, y.cross, x.cross_z, y.cross_z, ⟨by simp only [Isolates.cross_U], first.same, x.cross_z.symm ▸ le_add_of_nonneg_right e0, 4 * (M * M + 1), fun p => ?_⟩,
    (le_add_of_nonneg_left (add_nonneg k0 e0)).trans x.le_cross, (le_add_of_nonneg_left (add_nonneg (nsmul_nonneg f0 _) f0)).trans y.le_cross,
    ⟨4 * (M * M + M + 1), fun p => ?_⟩, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [x.cross_A, y.cross_A, x.cross_z]
    have r := boundaryTerm_nonneg (y := B.y n - (M * M) • e) (c := M • V - (M * M) • e) p
    generalize boundaryTerm₂ (B.y n - _) _ = R at r ⊢
    obtain ⟨_, _, _, _, _⟩ : 0 ≤ R p ∧ 0 ≤ e p ∧ 0 ≤ f p ∧ 0 ≤ s p ∧ 0 ≤ A p := ⟨r, e0 p, f0 p, slow.2.1 p, poles.2.1 p⟩
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (_ : ℝ)]; push_cast; rw [← sub_nonneg]; ring_nf; positivity
  · obtain ⟨e0, _, _, V0⟩ : 0 ≤ e p ∧ 0 ≤ f p ∧ 0 ≤ s p ∧ 0 ≤ (V p)⁻ := ⟨e0 p, f0 p, slow.2.1 p, negPart_nonneg _⟩
    have rim : boundaryTerm₂ (B.y n - (M * M) • e) (M • V - (M * M) • e) p ≤ 2 * |B.y n p| + 2 * (M * (V p)⁻) + M * M * e p := by
      have a := (mul_neg ..).ge.trans (mul_le_mul_of_nonneg_left (neg_le_negPart (V p)) M0.le); have b := mul_nonneg M0.le V0; have c := mul_nonneg (mul_pos M0 M0).le e0
      simp only [boundaryTerm₂, negPart_def (_ ⊓ _), Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul _ (_ : ℝ), Nat.cast_mul]
      generalize M * (V p)⁻ = x, M * V p = y, M * M * e p = z at a b c ⊢; clear * - a b c; grind
    grw [y.cross_A, Pi.add_apply, rim]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.negPart_apply, nsmul_eq_mul _ (_ : ℝ)]; push_cast; rw [← sub_nonneg]; ring_nf; positivity
  · rw [x.cross_U] at h
    have k := (lt_min_iff.1 (posPart_pos_iff.1 h)).elim on
    exact ⟨(mul_le_mul_of_nonneg_right lt.le (e0 p)).trans_lt (lt_of_mul_lt_mul_left (by simpa [mul_assoc] using (lt_min_iff.1 (posPart_pos_iff.1 h)).2) M0.le),
      by
        have : 0 ≤ e p := e0 p
        grw [x.cross_U, Pi.posPart_apply, posPart_eq_self.2 (posPart_pos_iff.1 h).le, Pi.inf_apply, inf_le_left, lt, Nat.cast_le (α := ℝ).2 M.le_mul_self]; simp,
      (B.alone · k.1 k.2)⟩
  rw [x.cross_U, ← inf_sub]
  exact congrArg (·⁺ : ℝ → ℝ) ((congrArg₂ (· - ·) (min_eq_left (under h)) (congrArg ((M * M) • ·) (off (h.trans_le ((B.shape _ (by simp)).1 p))))).trans (by simp))

variable {𝒮 : Set P}

variable (V 𝒮) in
def IsFlat : Prop := ∃ A, IsConvex A ∧ 0 ≤ A ∧ IsConvex (A + V) ∧ ∀ p ∈ 𝒮, A p ≤ (V p)⁻

theorem IsFlat.sub {u} (h : IsFlat V 𝒮) (m : u ∈ Divisors.units P) (l : ∀ p ∈ 𝒮, 0 ≤ u p) : IsFlat (V - u⁺) 𝒮 := by
  obtain ⟨A, a, b, c, d⟩ := h
  have cv := Divisors.unit_mem (neg_mem m)
  refine ⟨A + u⁻, Divisors.add_mem a (Divisors.sup_mem cv (Divisors.unit_mem (zero_mem _))), add_nonneg b (negPart_nonneg _), ?_, fun p k => ?_⟩
  · rw [show A + u⁻ + (V - u⁺) = A + V + -(u⁺ - u⁻) by abel, posPart_sub_negPart]; exact Divisors.add_mem c cv
  exact (add_le_of_nonpos_right (negPart_eq_zero.2 (l p k)).le).trans ((d p k).trans (negPart_anti (sub_le_self _ (posPart_nonneg (u p)))))

include all in
theorem IsFlat.exists_cross (h : IsFlat V 𝒮) (concavity : IsConvex (-V)) (cv : IsConvex (A - f)) (le : f ≤ A) (f0 : 0 ≤ f) : ∃ E ≥ A, (∀ p ∈ 𝒮, E p ≤ 4 * A p + 5 * (V p)⁻) ∧
    ∀ z, IsPencil S f z → (∀ p, 0 < V p → 0 < z p → p ∈ 𝒮 ∧ A p = 0) → ∃ X : Cross S f, X.A = E ∧ X.U = V⁺ ∧ X.z = z := by
  obtain ⟨B, convex, B0, plus, small⟩ := h
  refine ⟨4 • (A + B) + boundaryTerm₂ V V, le_add_of_le_of_nonneg ((le_add_of_nonneg_right B0).trans (le_self_nsmul (add_nonneg (f0.trans le) B0) four_ne_zero)) boundaryTerm_nonneg,
    fun p m => by simp [boundaryTerm₂]; linarith [small p m], fun z pencil on => ?_⟩
  have mA : A ∈ S.cone := S.congr (add_mem (all cv) pencil.mem.1)
  have minus : A + B - V ∈ S.cone := S.congr (add_mem (add_mem mA (all convex)) (all concavity))
  have k : Isolates S f z V V (A + B) := ⟨pencil, ⟨S.congr (add_mem (all cv) (all convex)), S.congr (add_mem mA (all plus)), minus, minus⟩, le_add_of_le_of_nonneg le B0,
    fun p x _ y => by simp [(on p x y).2, ((small p (on p x y).1).trans (negPart_eq_zero.2 x.le).le).antisymm (B0 p)]⟩
  exact ⟨k.cross, k.cross_A, by simp, k.cross_z⟩

end FormsAsCovers.Summit.Far.Boxes
