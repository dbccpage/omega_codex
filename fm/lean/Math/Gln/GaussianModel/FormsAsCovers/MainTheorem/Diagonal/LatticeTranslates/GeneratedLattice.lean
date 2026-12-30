import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.CommonLatticeRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SiuSection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal NNReal

variable {P A R V : Type} [Divisors P] [Ring A] {d : ℕ} {F : Tests.Filtration (convex P) d A} [F.IsWhole] [Ring R] [BigLength R] [AddCommGroup V] [Module R V]
  {w : A →+* Module.End R V} {Z : Submodule R V} {𝒩 : Set (P → ℝ)} {a b h D U Q : P → ℝ} {δ θ c t u v : ℝ} {K n : ℕ} {m η : ℝ≥0}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

variable (F w Z) in
def spanned (D : P → ℝ) : Submodule R V := ⨆ s ∈ F.sec D, Z.map (w s)

local notation "Λ" => spanned F w Z

theorem mem_spanned {s x} (m : s ∈ F.sec D) (k : x ∈ Z) : w s x ∈ Λ D := Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem m ⟨x, k, rfl⟩)

theorem spanned_le {W} (h : ∀ s ∈ F.sec D, ∀ x ∈ Z, w s x ∈ W) : Λ D ≤ W := iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (h s m)

theorem spanned_mul {s} (h : ∀ x ∈ F.sec U, s * x ∈ F.sec D) : Λ U ≤ (Λ D).comap (w s) := spanned_le fun x m _ k => by simpa using mem_spanned (w := w) (h x m) k

theorem spanned_keeps {s} (m : s ∈ F.sec (D - U)) : Λ U ≤ (Λ D).comap (w s) := spanned_mul fun _ k => by simpa using F.mul m k

theorem spanned_mono : Monotone (spanned F w Z) := fun _ _ l => biSup_mono fun _ => sec_le l

theorem Nearby.len_le (near : LatticeTranslates.Nearby F 𝒩 δ) (x : a ∈ 𝒩) (y : b ∈ 𝒩) (z : 0 ≤ t) (l : t + t * δ ≤ u) : 𝔤 (spanned F w Z (t • b)) ⊥ ≤ 𝔤 (Λ (u • a)) ⊥ := by
  obtain ⟨s, -, unit, k⟩ := near.lowers x y z
  rw [← gauge_map (φ := w s) (by simp [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map w)).1]), Submodule.map_bot]
  exact (𝔤).mono_left (Submodule.map_le_iff_le_comap.2 (spanned_mul fun r m => sec_le (add_smul t _ a ▸ smul_le_smul_of_nonneg_right l (near.nef x).2) (k r m)))

variable (F w Z) in
structure Margins (h : P → ℝ) (c θ : ℝ) (K : ℕ) (m η : ℝ≥0) : Prop where
  bounded : 𝔤 (Λ ((K + c + θ) • h)) ⊥ ≤ m * η
  gap {n : ℕ} : n ≤ K → 𝔤 (Λ ((n + c + θ) • h)) (Λ ((n + c - θ) • h)) ≤ η

structure Room (c θ δ : ℝ) (K : ℕ) : Prop where
  pos : 0 < θ
  le : θ ≤ c
  small : (K + c + θ) * δ ≤ θ / 2

namespace Margins

variable (k : Margins F w Z h c θ K m η) (near : Nearby F 𝒩 δ) (mem : h ∈ 𝒩) (room : Room c θ δ K)

include near mem room

theorem upper (x : a ∈ 𝒩) (l : n ≤ K) (i : t ∈ Set.Icc 0 (θ / 2)) : 𝔤 (Λ ((n + c + t) • a)) ⊥ ≤ 𝔤 (Λ ((n + c + θ) • h)) ⊥ := by
  obtain ⟨⟨_, _, _⟩, _, _⟩ := And.intro room i
  have := near.1; have := n.cast_nonneg (α := ℝ); have : (n : ℝ) ≤ K := mod_cast l
  exact near.len_le mem x (by linarith) (by nlinarith)

include k

theorem le (x : a ∈ 𝒩) (l : n ≤ K) : 𝔤 (Λ ((n + c) • a)) ⊥ ≤ m * η := by
  simpa using (upper near mem room x l ⟨le_rfl, (half_pos room.1).le⟩).trans (k.1.trans' ((𝔤).mono_left (spanned_mono (smul_le_smul_of_nonneg_right (by gcongr) (near.nef mem).2))))

theorem close (x : a ∈ 𝒩) (y : b ∈ 𝒩) (l : n ≤ K) (i : t ∈ Set.Icc 0 (θ / 2)) : 𝔤 (Λ ((n + c + t) • a)) (Λ ((n + c) • b)) ≤ η := by
  have up := upper (w := w) (Z := Z) near mem room (near.sup x y) l i
  have fin := ne_top_of_le_ne_top (by finiteness) (k.le near mem room y l)
  obtain ⟨⟨_, _, _⟩, _, _⟩ := And.intro room i
  have := near.1; have := n.cast_nonneg (α := ℝ); have : (n : ℝ) ≤ K := mod_cast l
  refine ((𝔤).mono_left (spanned_mono (smul_le_smul_of_nonneg_left (le_sup_left (b := b)) (by linarith)))).trans (ENNReal.le_of_add_le_add_right fin ?_)
  rw [(𝔤).add_of_le (spanned_mono (smul_le_smul (by linarith) le_sup_right (by linarith) (near.nef (near.sup x y)).2)) bot_le]
  exact up.trans (((𝔤).triangle ..).trans (add_le_add (k.2 l) (near.len_le y mem (by linarith) (by nlinarith))))

theorem mixed (x : a ∈ 𝒩) (z : 0 ≤ t) : ∃ b ∈ 𝒩, t • a + c • h = (t + c) • b :=
  (near.mean.exists_mem_add_smul_eq x mem z (room.1.le.trans room.2)).imp fun _ => .imp_right Eq.symm

theorem steady : Steady F w (fun D => Λ (D + c • h)) 𝒩 K δ m η where
  keeps m := spanned_keeps (by simpa)
  gap {a b n} x y l := by
    have := near.1
    obtain ⟨⟨a', x, e⟩, b', y, f⟩ := And.intro (k.mixed near mem room x (t := n + K * δ) (by positivity)) (k.mixed near mem room y n.cast_nonneg)
    simp only [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, e, f, add_right_comm _ _ c]
    exact k.close near mem room x y l ⟨by positivity, by nlinarith [room.1, room.2, room.3]⟩
  bounded {a n} x l := by
    obtain ⟨a', x, e⟩ := k.mixed near mem room x n.cast_nonneg
    rw [← Nat.cast_smul_eq_nsmul ℝ, e]; exact k.le near mem room x l

end Margins

variable {X : Model P d}

theorem exists_wide_unit (c : IsConvex D) (q : IsConvex (Q + U)) : X.self.Lowers D Q U →
    ∃ g ∈ X.self.wideSec U, IsUnit g ∧ ∀ ⦃E⦄, IsConvex E → ∀ s ∈ X.self.wideSec (D + E), g * s ∈ X.self.wideSec (Q + U + E) := by
  rintro ⟨_, ⟨g, m, rfl⟩, unit, low⟩
  have eq (s) : X.self.steady s = (mk₃.comp (Pi.constRingHom ..)) (X.self.fn s) := rfl
  have zero : IsConvex (0 : P → ℝ) := zero_mem (convex P).Convex
  refine ⟨_, Model.Over.steady_mem m, unit.map (mk₃.comp (Pi.constRingHom ..)), fun E e s k => ?_⟩
  obtain ⟨x, chart, mem, -⟩ := X.self.all.params c
  obtain ⟨b, k, e⟩ := Model.Over.koszul_wide chart c (Divisors.add_mem q e) (c := Koszul.d (Model.Over.steadyCenter <| x ·) (Pi.single ∅ (X.self.steady g * s))) (fun T => by
    rw [Koszul.d_apply]
    refine sum_mem fun i a => zsmul_mem ?_ _
    by_cases e : T.erase i = ∅
    · obtain rfl : T = {i} := by grind [Finset.erase_eq_empty_iff]
      obtain ⟨t, n, e⟩ := low zero _ ⟨_, (add_zero D).symm ▸ mem i, rfl⟩
      replace e : X.self.steady t = X.self.steady (x i) * X.self.steady g := by
        rw [← map_mul, ← Subring.mem_center_iff.1 (x i).2, eq, eq, map_mul X.self.fn]; exact congrArg _ e
      simpa [e, mul_assoc, add_comm D, ← add_assoc] using! X.self.wide.mul (Model.Over.steady_mem n) k
    · simp [e]) (by simp)
  obtain ⟨z, n, u⟩ := X.self.exists_central (nsmul_mem (S := (convex P).Convex) c (d + 1))
  obtain ⟨a, -, sum⟩ := Model.exists_sum_of_koszul (N := fun j => X.self.wideSec (0 + j • D)) (Model.Over.steady_mem (X.self.sec_le (zero_add _).ge n))
    fun _ => Model.Over.koszul_wide chart c zero
  have same (i) : Model.Over.steadyCenter (x i) * b ∅ = Model.Over.steadyCenter (x i) * (X.self.steady g * s) := by
    simpa [Koszul.d_apply, Koszul.sign, Subring.smul_def, Finset.filter_singleton] using congrFun e {i}
  simpa [(u.map X.self.steady).mul_left_cancel (b := b ∅) (c := X.self.steady g * s) (by simp only [← sum, Finset.sum_mul, mul_assoc, same])] using k ∅

variable (X) in
def ball (H : P → ℝ) (ε : ℝ) : Set (P → ℝ) := {D | IsConvex D ∧ ∀ p, 0 ≤ D p ∧ |D p - H p| ≤ ε * X.weak p}

theorem ball_mono (l : u ≤ v) : ball X h u ⊆ ball X h v := fun _ m => ⟨m.1, fun p => (m.2 p).imp_right (·.trans (mul_le_mul_of_nonneg_right l (X.weak_pos p).le))⟩

theorem self_mem_ball (c : IsConvex h) (z : 0 ≤ h) (pos : 0 < u) : h ∈ ball X h u := ⟨c, fun p => ⟨z p, by simpa using (mul_pos pos (X.weak_pos p)).le⟩⟩

theorem convex_ball : Convex ℝ (ball X h u) := fun _ x _ y _ _ p q one => ⟨Divisors.add_mem (Divisors.smul_mem p x.1) (Divisors.smul_mem q y.1), fun i =>
  (convex_Ici 0).inter (convex_closedBall (h i) (u * X.weak i)) (x.2 i) (y.2 i) p q one⟩

theorem sup_mem_ball {ε} (x : a ∈ ball X h ε) (y : b ∈ ball X h ε) : a ⊔ b ∈ ball X h ε :=
  ⟨Divisors.sup_mem x.1 y.1, fun p => by obtain e | e := max_choice (a p) (b p) <;> rw [Pi.sup_apply, e]; exacts [x.2 p, y.2 p]⟩

theorem exists_radius (big : X.IsBig h) (pos : 0 < δ) : ∃ ε > 0, ∀ a ∈ ball X h ε, ∀ b ∈ ball X h ε, ∀ t > (0 : ℝ),
    ∃ g ∈ X.self.wideSec (t • δ • a), IsUnit g ∧ ∀ ⦃E⦄, IsConvex E → ∀ s ∈ X.self.wideSec (t • b + E), g * s ∈ X.self.wideSec (t • a + t • δ • a + E) := by
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt (big.smul pos).pos ((d + 1) * 2 + 1)
  obtain ⟨⟨r, pr, sum⟩, r', pr', narrow⟩ := And.intro (X.vol_near (Divisors.add_mem big.1 (big.smul pos).1) e pe) (X.vol_near (big.smul pos).1 e pe)
  obtain ⟨ε, pε, le⟩ := exists_pos_mul_lt (lt_min pr pr') (1 + δ)
  rw [lt_min_iff] at le
  refine ⟨ε, pε, fun a x b y t pt => ?_⟩
  have u := Divisors.smul_mem pos.le x.1
  have near {b} (y : b ∈ ball X h ε) := abs_le.1 (sum _ (Divisors.add_mem y.1 u) fun p => by
    have := abs_le.1 (x.2 p).2; have := abs_le.1 (y.2 p).2; have := X.weak_pos p
    dsimp; rw [abs_le]; constructor <;> nlinarith)
  have thin := abs_le.1 (narrow _ u fun p => by
    have := abs_le.1 (x.2 p).2; have := X.weak_pos p
    dsimp; rw [abs_le]; constructor <;> nlinarith)
  exact exists_wide_unit (Divisors.smul_mem pt.le y.1) (Divisors.add_mem (Divisors.smul_mem pt.le x.1) (Divisors.smul_mem pt.le u)) <|
    X.self.lowers (Divisors.smul_mem pt.le y.1) (Divisors.smul_mem pt.le x.1) (Divisors.smul_mem pt.le u) <| by
      rw [← sup_add, show t • b ⊔ t • a = t • (b ⊔ a) from funext fun _ => (mul_max_of_nonneg _ _ pt.le).symm, ← smul_add, ← smul_add,
        X.vol_smul (Divisors.add_mem (sup_mem_ball y x).1 u) pt.le, X.vol_smul (Divisors.add_mem x.1 u) pt.le, X.vol_smul u pt.le, ← mul_sub, mul_left_comm]
      gcongr; nlinarith [near x, near (sup_mem_ball y x), d.cast_nonneg (α := ℝ)]

theorem exists_nearby (big : X.IsBig h) (pos : 0 < δ) : ∃ ε > 0, ∀ ⦃E⦄, IsConvex E → 0 ≤ E → Nearby X.self.wide ((· + E) '' ball X h ε) δ := by
  obtain ⟨ε, pε, siu_theorem⟩ := exists_radius big pos
  refine ⟨ε, pε, fun E c z => ⟨pos.le, ?_, ?_, ?_, ?_⟩⟩
  · simp only [add_comm _ E]
    exact convex_ball.translate E
  · rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, sup_mem_ball x y, sup_add ..⟩
  · rintro _ ⟨a, x, rfl⟩; exact ⟨Divisors.add_mem x.1 c, add_nonneg (x.2 · |>.1) z⟩
  rintro _ _ t ⟨a, x, rfl⟩ ⟨b, y, rfl⟩ pt
  obtain rfl | pt := pt.eq_or_lt
  · exact ⟨1, X.self.wide.one (by simp), isUnit_one, by simp⟩
  obtain ⟨g, m, unit, low⟩ := siu_theorem a x b y t pt
  have more : t • δ • a ≤ (t * δ) • (a + E) := (smul_smul ..).trans_le (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right z) (by positivity))
  exact ⟨g, sec_le (F := X.self.wide) more m, unit, fun s k => sec_le (F := X.self.wide) (by grw [add_right_comm, ← smul_add, more]) (low (Divisors.smul_mem pt.le c) s (smul_add t b E ▸ k))⟩

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
