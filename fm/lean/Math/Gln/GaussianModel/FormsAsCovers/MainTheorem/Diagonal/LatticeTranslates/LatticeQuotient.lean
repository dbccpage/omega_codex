import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.QuotientComparison

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration
open Transport (Dom IsAmple)
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal NNReal

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {h q : (convex P).Convex} {ρ : P → P} {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V]
  {w : X.self.flat.Fn →+* Module.End R V} {Z : Submodule R V} {U D : P → ℝ}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem len_le_of_convex (c : IsConvex (U - D)) : 𝔤 (spanned X.self.wide w Z D) ⊥ ≤ 𝔤 (spanned X.self.wide w Z U) ⊥ := by
  obtain ⟨z, m, unit⟩ := X.self.exists_central c
  rw [← gauge_map (φ := w (X.self.steady z)) (by simp [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 ((unit.map X.self.steady).map w)).1]), Submodule.map_bot]
  exact (𝔤).mono_left (Submodule.map_le_iff_le_comap.2 (spanned_keeps (Model.Over.steady_mem m)))

theorem finite_rows {t : ℝ} (l : d ≤ t) (fin : 𝔤 (spanned X.self.wide w Z (t • h.1)) ⊥ ≠ ∞) (large : IsLarge h.1) (g : Deg q) : 𝔤 (spanned X.self.wide w Z g) ⊥ ≠ ∞ := by
  have ray (n : ℕ) : 𝔤 (spanned X.self.wide w Z ((t + n) • h.1)) ⊥ ≠ ∞ := by
    induction n with
    | zero => rwa [Nat.cast_zero, add_zero]
    | succ n ih =>
      refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top ih (by simpa using (𝔤).map_le (moved (.id _) w (coord X h _)) _ ⊥))
        (((𝔤).mono_left (spanned_le fun s m v z => ?_)).trans ((𝔤).iSup_le_sum (fun i => (spanned X.self.wide w Z ((t + n) • h.1)).map (moved (.id _) w (coord X h i))) ⊥))
      rw [Nat.cast_succ, ← add_assoc] at m
      obtain ⟨u, k, rfl⟩ := (moves_id X).exists_sum (H := h) (le_add_of_le_of_nonneg l n.cast_nonneg) m
      exact sum_mem_spanned k z
  obtain ⟨⟨k, -, c⟩, e, pe, big⟩ := And.intro g.2 large
  obtain ⟨M, le⟩ := Divisors.exists_le q.2
  obtain ⟨n, far⟩ := exists_nat_ge (|k| * |M| * e - t)
  refine ne_top_of_le_ne_top (ray n) ((len_le_of_convex c).trans ((𝔤).mono_left (spanned_mono fun p => ?_)))
  have : 0 ≤ h.1 p := large.nonneg p
  have := Divisors.majorant_pos p
  change k * q.1 p ≤ (t + n) * h.1 p
  grw [le_abs_self (k * _), abs_mul, le p, ← far, add_sub_cancel, mul_assoc, mul_assoc]; gcongr; exacts [le_abs_self M, big p]

variable [Algebra ℚ R]

theorem _root_.FormsAsCovers.Summit.Diagonal.Fits.weaken {T : PartialClassEmbedding.Test (X.self.all.axes h)} {K δ m η η' y ℓ a} {Z : Deg h → Submodule R V} (k : Fits T K δ m η y Z ℓ a) (l : η ≤ η') :
    Fits T K δ m η' y Z ℓ a := ⟨k.1, k.2.mono le_rfl l, fun n o => (k.3 n o).trans (by gcongr), fun n o => (k.4 n o).trans (by gcongr), fun n o => (k.5 n o).trans (by gcongr),
  fun n o => (k.6 n o).trans (by gcongr)⟩

structure Differs (T : PartialClassEmbedding.Test (X.self.all.axes h)) (ρ : P → P) (s : ℝ) (D : PartialClassEmbedding.Test (X.self.all.axes q)) : Prop where
  mean : q.1 = (2⁻¹ : ℝ) • h.1 + (2⁻¹ : ℝ) • h.1 ∘ ρ
  plain : D.IsPlain ∧ D.γ = (convex P).polar q
  eq (χ : (P → ℝ) → ℝ) : s * D.t.sum (fun a t => t * χ a) = T.t.sum (fun a t => t * χ (a.1 ∘ ρ)) - T.t.sum fun a t => t * χ a

variable (w) in
structure IsPair (T : PartialClassEmbedding.Test (X.self.all.axes h)) (𝒦 : Set (P → ℝ)) (c δ : ℝ) (C : ℕ) (m η ζ : ℝ≥0) (Z : Bool → Submodule R V) (a : Bool → ℝ) : Prop where
  le : Z false ≤ Z true
  margins (j) : Margins X.self.wide w (Z j) h c (2 * δ) C m η
  has (j) : T.Has ((IsAction.of w).res (termMap X h)).hom C (fun D => spanned X.self.wide w (Z j) (D + c • h.1)) η (a j)
  short {n : ℕ} : n ≤ C → 𝔤 (spanned X.self.wide w (Z true) ((n + c) • h.1)) (spanned X.self.wide w (Z false) ((n + c) • h.1)) ≤ ζ
  kills {n : ℕ} : n ≤ C → 𝔤 (⨆ z ∈ 𝒦, spanned X.self.wide w (Z true) ((n + c + δ) • h.1 - z)) (spanned X.self.wide w (Z false) ((n + c + δ) • h.1)) ≤ η

section

variable {T : PartialClassEmbedding.Test (X.self.all.axes h)} {D : PartialClassEmbedding.Test (X.self.all.axes q)} {g : X.self.Fn →ₒ X.self.Fn} {B C N : ℕ} {c δ ε ε' s : ℝ} {m η ζ : ℝ≥0} {Z : Bool → Submodule R V} {a b : Bool → ℝ}

theorem IsPair.mono {𝒦} (p : IsPair w T 𝒦 c δ C m η ζ Z a) (z : 0 ≤ h.1) (l : B ≤ C) : IsPair w T 𝒦 c δ B m η ζ Z a :=
  ⟨p.le, fun j => ⟨(p.margins j).1.trans' ((𝔤).mono_left (spanned_mono (smul_le_smul_of_nonneg_right (by gcongr) z))), fun k => (p.margins j).2 (k.trans l)⟩,
    fun j => (p.has j).mono l le_rfl, fun k => p.short (k.trans l), fun k => p.kills (k.trans l)⟩

theorem Moves.sees_mean {𝒩} (k : Moves g ρ) (mean : q.1 = (2⁻¹ : ℝ) • h.1 + (2⁻¹ : ℝ) • h.1 ∘ ρ) (mem : q.1 ∈ 𝒩) (sup : h.1 ⊔ h.1 ∘ ρ ∈ 𝒩) :
    ∃ dom, Sees X.self.wide 𝒩 (k.joint h) ⟨q.1 ∘ id, dom⟩ := by
  obtain ⟨⟨a, b⟩, u, v⟩ := And.intro (k.dominates (h := h) (.inl rfl)) (k.dominates (h := h) (.inr (.inl rfl)))
  have dom : (convex P).Dominates ((3 : ℝ) • (k.joint h).1) q := ⟨Set.mem_of_eq_of_mem (by rw [mean]; module) (Divisors.smul_mem (c := 2⁻¹) (by simp) (Divisors.add_mem a u)),
    Set.mem_of_eq_of_mem (by rw [mean]; module) (Divisors.smul_mem (c := 2⁻¹) (by simp) (Divisors.add_mem b v))⟩
  exact ⟨⟨3, dom⟩, mem, dom, ⟨_, 3, k.dominates (.inr (.inr rfl))⟩, sup, k.dominates (.inr (.inr rfl)), fun p => by dsimp; rw [mean]; dsimp; grind, fun p => by dsimp [Moves.joint]; grind⟩

theorem Differs.value_eq (e : Differs T ρ s D) (k : Moves g ρ) (dom : q.1 ∘ id ∈ Deg (k.joint h)) (F : (X.self.wide.axes (k.joint h)).Mod R) :
    s * PartialClassEmbedding.value (D.t.mapDomain ((moves_id X).axes dom).deg) F = PartialClassEmbedding.value (T.t.mapDomain (k.new h).deg) F - PartialClassEmbedding.value (T.t.mapDomain (k.old h).deg) F := by
  have value {α : Type} (t : α →₀ ℝ) (φ : α → Deg (k.joint h)) : PartialClassEmbedding.value (t.mapDomain φ) F = t.sum fun a t => t * Subtype.val.extend F.obj.chi 0 (φ a).1 := by
    simp only [Subtype.val_injective.extend_apply]; exact Finsupp.sum_mapDomain_index (h := fun a t => t * F.obj.chi a) (by simp) (by simp [add_mul])
  rw [value, value, value]; exact e.eq _

theorem bound_sub {x x' y y' a a' : ℝ} (u : |y - a| ≤ B * η) (v : |y' - a'| ≤ B * η) : |x - x' - (a - a') - (x - y - (x' - y'))| ≤ 2 * B * η := by
  rw [abs_le] at u v ⊢; constructor <;> linarith

theorem bound {x y A : ℝ} {C₁ : ℝ≥0} (near : |y - s * x| ≤ 2 * B * η) (small : |x| ≤ C₁ * ((B + 3) * η + A * (η + ζ + η))) (mA : A ∈ Set.Ioc 0 1) (one : 1 ≤ s)
    (cost : C₁ * (B + 3 + 2) + 2 * B ≤ (C : ℝ)) : |y| ≤ s * C * (η + A * ζ) := by
  have := mA.1
  replace small : |x| ≤ C₁ * (B + 3 + 2) * (η + A * ζ) := small.trans (by
    rw [mul_assoc]; gcongr _ * ?_; nlinarith [mA.2, η.coe_nonneg, show (0 : ℝ) ≤ (B + 4) * (A * ζ) by positivity])
  grw [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans near), abs_mul, abs_of_pos (a := s) (by linarith), small, ← cost]
  nlinarith [show (0 : ℝ) ≤ B * η by positivity, show 0 ≤ s * (B * (A * ζ)) by positivity]

variable (q) in
abbrev subOf (E : P → ℝ) (Λ : (P → ℝ) → Submodule R V) (keeps : ∀ {U D s}, s ∈ X.self.wide.sec (D - U) → Λ U ≤ (Λ D).comap (w s)) :
    Robustness.Sub (X.self.all.deg q) ((IsAction.of (moved (.id _) w)).exact q 1).hom := ⟨fun U => Λ (U.1 + E), fun a b x m => by
  rw [IsAction.hom_eq _ m]; exact keeps (s := termwise X (X.self.fn (X.self.all.value x))) (sec_le (add_sub_add_right_eq_sub b.1 a.1 E).ge (fn_mem (value_mem m)))⟩

attribute [local irreducible] spanned

set_option maxHeartbeats 800000 in
theorem IsPair.related {κ : Type} {z : κ → Deg q} {H E Q : P → ℝ} (pair : IsPair w T (.range (z ·)) c δ B m η ζ Z a) (huge : IsLarge h.1) (cE : IsConvex E) (zE : 0 ≤ E) (eq : h.1 = H + E)
    (split : Q + E = q) (self : H ∈ ball X H (min ε ε')) (half : Q ∈ ball X H (min ε ε')) (pδ : 0 < δ) (far : 2 * d ≤ c) (wide : N ≤ B) (inside : h.1 ∈ Deg q)
    (kill : ∀ y, 0 ≤ (z y).1 ∧ ∀ t ≥ (1 : ℝ), IsConvex (t • E - (z y).1))
    (rows : ∀ j, letI Λ := spanned X.self.wide w (Z j); ∀ S ∈ (· + E) '' ball X H ε, ∀ S' ∈ (· + E) '' ball X H ε, ∀ n ≤ B,
      𝔤 (Λ ((n + c + δ) • S)) (Λ ((n + c) • S')) ≤ η ∧ 𝔤 (Λ ((n + c) • S)) ⊥ ≤ m * η)
    (siu_theorem : ∀ a ∈ ball X H ε', ∀ b ∈ ball X H ε', ∀ t > (0 : ℝ), ∃ g ∈ X.self.wideSec (t • (δ / (B + c)) • a), IsUnit g ∧
      ∀ ⦃E⦄, IsConvex E → ∀ s ∈ X.self.wideSec (t • b + E), g * s ∈ X.self.wideSec (t • a + t • (δ / (B + c)) • a + E))
    (has : ∀ j, D.Has ((IsAction.of (moved (.id _) w)).exact q 1).hom N (fun U => spanned X.self.wide w (Z j) (U + c • h.1)) ((B + 3) * η) (b j)) :
    PartialClassEmbedding.Test.Related (l := stage X q (.range z) R) D N (m * η) ((B + 3) * η) (η + ζ + η) (b true - b false) := by
  have dim : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  have pc : 0 < c := by linarith
  have mh : h.1 ∈ (· + E) '' ball X H ε := ⟨_, ball_mono inf_le_left self, eq.symm⟩
  let Λ (j) := spanned X.self.wide w (Z j)
  let Sum (U : P → ℝ) := Λ false U ⊔ ⨆ y ∈ Set.range fun y => (z y).1, Λ true (U - y)
  have into {U U' t} (a : ∀ x ∈ X.self.wide.sec U, t * x ∈ X.self.wide.sec U') (b : ∀ y, ∀ x ∈ X.self.wide.sec (U - (z y).1), t * x ∈ X.self.wide.sec (U' - (z y).1)) :
      Sum U ≤ (Sum U').comap (w t) := sup_le ((spanned_mul a).trans (Submodule.comap_mono le_sup_left)) <| iSup₂_le <| Set.forall_mem_range.2 fun y =>
    (spanned_mul (b y)).trans (Submodule.comap_mono (le_sup_of_le_right (le_iSup₂_of_le _ ⟨y, rfl⟩ le_rfl)))
  let L (j) := subOf (w := w) q (c • h.1) (Λ j) spanned_keeps
  have mixed (n : ℕ) : ∃ S ∈ ball X H (min ε ε'), (n • (convex P).polar q).1 + c • h.1 = (n + c) • (S + E) :=
    (convex_ball.exists_mem_add_smul_eq half self n.cast_nonneg pc.le).imp fun S => .imp_right fun e => by change n • q.1 + _ = _; rw [smul_add, e, ← split, eq]; module
  have close (j) {S S' n} (x : S ∈ (· + E) '' ball X H ε) (y) (l : n ≤ B) : 𝔤 (Λ j ((n + c) • S)) (Λ j ((n + c) • S')) ≤ η := (rows j S x S' y n l).1.trans'
    ((𝔤).mono_left (spanned_mono (smul_le_smul_of_nonneg_right (by linarith) (x.elim fun _ k => k.2 ▸ add_nonneg (k.1.2 · |>.1) zE))))
  have finite := finite_rows (q := q) (by linarith [B.cast_nonneg (α := ℝ)]) (ne_top_of_le_ne_top (by finiteness) (rows true _ mh _ mh B le_rfl).2) huge
  refine PartialClassEmbedding.Test.Pair.related (l := stage X q (.range z) R) (Γ := L true) (Z := subOf q (c • h.1) Sum fun m =>
      into (fun _ k => sec_le (sub_add_cancel ..).le (X.self.wide.mul m k)) fun _ _ k => sec_le (sub_add_sub_cancel ..).le (X.self.wide.mul m k))
    ⟨fun U => finite (U + c • (⟨h.1, inside⟩ : Deg q)), fun _ => sup_le (spanned_le fun _ m _ k => mem_spanned m (pair.le k))
      (iSup₂_le (Set.forall_mem_range.2 fun y => spanned_mono (sub_le_self _ (kill y).1))), ?_, ?_, fun U low => ?_, has true, L false, fun _ => le_sup_left, fun n l => ?_, has false⟩ fun n l => ?_
  · rintro _ ⟨g, t, m, unit, rfl⟩ U
    rw [IsAction.hom_of _ m]
    exact (𝔤).eq_zero (inf_le_right.trans (LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 ((unit.map X.self.fn).map (moved (.id _) w))).1).le)
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ U
    rw [show ((X.self.all.cox q).form (z y)).x = X.self.all.of (z y) 1 from ite_eq_left (kill y).1, IsAction.hom_of _ (X.self.all.one (kill y).1), Function.comp, map_one, map_one]
    exact (Submodule.map_id _).trans_le (le_sup_of_le_right (le_iSup₂_of_le _ ⟨y, rfl⟩ (spanned_mono (le_of_eq (by change _ = U.1 + (z y).1 + _ - _; abel)))))
  · obtain ⟨S, x, e⟩ := mixed N
    exact ENNReal.toReal_le_coe_of_le_coe (b := m * η) ((len_le_of_convex (by rwa [← e, add_sub_add_right_eq_sub])).trans (rows true _ ⟨S, ball_mono inf_le_left x, rfl⟩ _ mh N wide).2)
  · obtain ⟨S, x, e⟩ := mixed n
    replace l := (Finset.mem_Icc.1 l).2.trans wide
    have pos := n.cast_nonneg (α := ℝ)
    have mS : S + E ∈ (· + E) '' ball X H ε := ⟨S, ball_mono inf_le_left x, rfl⟩
    obtain ⟨u, -, unit, low⟩ := siu_theorem H (ball_mono inf_le_right self) S (ball_mono inf_le_right x) (n + c) (by positivity)
    have up : (n + c) • H + (n + c) • (δ / (B + c)) • H + (n + c) • E ≤ (n + c + δ) • h.1 := by
      rw [add_right_comm, ← smul_add, ← eq, add_smul _ δ, smul_smul]
      exact add_le_add le_rfl (smul_le_smul (by grw [l, mul_div_cancel₀ _ (by positivity)]) (eq ▸ le_add_of_nonneg_right zE) (by positivity) huge.nonneg)
    have long := (𝔤).mono_left (Y := ⊥) (Submodule.map_le_iff_le_comap.2 (into (U := (n + c) • (S + E)) (U' := (n + c + δ) • h.1) (t := u)
      (fun t m => sec_le up (low (Divisors.smul_mem (by positivity) cE) t (by rwa [← smul_add]))) fun y t m => sec_le ((add_sub ..).trans_le (sub_le_sub_right up _))
        (low ((kill y).2 (n + c) (by linarith)) t (by rwa [add_sub, ← smul_add]))))
    nth_rw 1 [← Submodule.map_bot (w u), gauge_map (by simp [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map w)).1])] at long
    change 𝔤 (Sum (_ + _)) (Λ false (_ + _)) ≤ _
    rw [e]
    refine le_trans (b := (η + η + η : ℝ≥0∞)) (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by finiteness) (rows false _ mS _ mh n l).2) ?_) 
      (le_iff_exists_add.2 ⟨B * η, by push_cast; ring⟩)
    rw [(𝔤).add_of_le le_sup_left bot_le]
    exact long.trans (((𝔤).triangle ..).trans (add_le_add (le_add_right (((𝔤).triangle ..).trans (add_le_add (((𝔤).sup_left ..).trans_le
      ((add_le_add ((𝔤).eq_zero le_rfl).le (((𝔤).anti_right le_sup_left).trans (pair.kills l))).trans (zero_add _).le)) (rows false _ mh _ mS n l).1))) le_rfl))
  · obtain ⟨S, x, e⟩ := mixed n
    replace l := (Finset.mem_Icc.1 l).2.trans wide
    have mS : S + E ∈ (· + E) '' ball X H ε := ⟨S, ball_mono inf_le_left x, rfl⟩
    change 𝔤 (Λ true (_ + _)) (Sum (_ + _)) ≤ _
    rw [e]
    exact ((𝔤).anti_right le_sup_left).trans (((𝔤).triangle ..).trans (add_le_add (((𝔤).triangle ..).trans
      (add_le_add (close true mS mh l) (pair.short l))) (close false mh mS l)))

end

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
