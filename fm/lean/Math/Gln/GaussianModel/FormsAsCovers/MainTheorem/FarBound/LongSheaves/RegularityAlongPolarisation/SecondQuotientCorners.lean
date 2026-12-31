import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.EnvelopeBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead ContainsRowsAtPoints)
open Second (cover native second)
open Wide (via via_sup via_inf via_le worse)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I J ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {l : Filter I} {S : Diagonal.Scales J B H.1 l} {i : I}

variable (d) in
theorem eventually_margin : ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, ∃ C : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {h : (convex P).Convex} {A : Native X} {T J δ m η x} {Z : Deg h → A.Sub} {c : Deg h} {θ : ℝ},
    A.Tame T J δ m η (fun D => Z (D - k • 𝐩 h)) x → C ≤ J → 0 ≤ h.1 → Ahead (X.self.all.rich h) K c → c.1 ≤ K • h.1 → 0 < θ → 2 * d * θ ≤ 1 → 2 * d * θ * m ≤ η →
      𝔤 (Z (c + (3 * d : ℝ) • 𝐩 h)) (Z (c + (3 * d - θ) • 𝐩 h)) ≤ ↑(C * η) := (Subquotient₃.eventually_inner d).mono fun k inner K => by
  obtain ⟨C, lt, inner⟩ := inner K
  refine ⟨1 + C + 3 * d, fun {P _ X h A T J δ m η x Z c θ} tame far up ahead le pos small thin => ?_⟩
  obtain ⟨_, _, rounds, -⟩ := tame.has
  have growth := (inner ⟨X.self.all.rich h, ⟨A.R⟩⟩ (c := c) (rounds.mono (by omega) le_rfl) (tame.twist _).keeps ahead).growth pos small
  have mono {a b : Deg h} (l : a.1 ≤ b.1) : Z a ≤ Z b := by simpa using tame.mono (a := a + k • 𝐩 h) (c := b + k • 𝐩 h) (add_le_add l le_rfl)
  have sub := mono (a := c + (3 * d - θ) • 𝐩 h) (b := c + (3 * d : ℝ) • 𝐩 h) (add_le_add le_rfl (smul_le_smul_of_nonneg_right (sub_le_self _ pos.le) up))
  have size := (Gauge.mono_left _ (sub.trans (mono (b := (J : ℝ) • 𝐩 h - k • 𝐩 h) (le_sub_iff_add_le.2 ((add_le_add (add_le_add le (le_refl ((3 * d : ℝ) • h.1))) (le_refl (k • h.1))).trans
    (le_of_eq_of_le (b := ((K + 3 * d + k : ℕ) : ℝ) • h.1) (by module) (smul_le_smul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (by omega : K + 3 * d + k ≤ J)) up))))))).trans tame.bounded
  rw [show (X.self.all.axes h).h = 𝐩 h from rfl, show k • 𝐩 h + c + (3 * d : ℝ) • 𝐩 h - k • 𝐩 h = c + (3 * d : ℝ) • 𝐩 h by module,
    show k • 𝐩 h + c - θ • 𝐩 h + (3 * d : ℝ) • 𝐩 h - k • 𝐩 h = c + (3 * d - θ) • 𝐩 h by module] at growth
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.coe_ne_top size) ((Gauge.add_of_le _ sub bot_le).trans_le (growth.trans ?_))
  rw [add_comm (1 : ℝ), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_one_mul, add_right_comm]; refine add_le_add ?_ le_rfl
  grw [size, ← ENNReal.ofReal_coe_nnreal (p := m), ← ENNReal.ofReal_mul (by positivity), thin, ← Nat.le_add_right (1 + C)]; simp [add_mul]

variable (S i) in
abbrev fibre : Deg (S.h i) := lift (dom S i) (𝐩 (eighth H))

def behind (x : ℝ) (γ : Deg (S.h i)) : Deg (S.h i) := γ + x • (𝐩 (S.h i) - (8 : ℝ) • fibre S i)

theorem val_behind (x) (γ : Deg (S.h i)) : (behind x γ).1 = x • (S.E i).1 + γ.1 :=
  show γ.1 + x • ((S.h i).1 - (8 : ℝ) • (8⁻¹ : ℝ) • H.1) = _ by rw [congrArg (· - _) (S.eq i)]; module

abbrev lead (d s : ℕ) := 21 * d + 8 * s

variable (Q : LatticeQuotientFamily S) (f : ScaledKernel κ t) (i)

structure First where
  (o K : ℕ)
  θ : ℝ
  (m y e : ℝ≥0)
  U : P → ℝ
  c : Numbers P
  p : κ.S.Rule
  M : Subquotient₃.Sheet (f.AmbientQuotient (Q.L i).host p) X (S.h i) ⟨(Q.L i).host.R⟩
  Z₀ : (Q.L i).host.Sub
  𝒞 : Set (Deg (S.h i))
  numbers : 0 ≤ t ∧ c.b = 8 * (o + K) ∧ 2 * c.θ ≤ θ ∧ 8 * θ ≤ c.δ / 16 ∧ c.loss y ≤ e
  sub : Q.Z i ≤ Q.Γ i ∧ ∀ a, (M.row a).lo ≤ (M.row a).hi
  stand : Q.Stand c U (o + K) m y i
  gauges : ∀ γ ∈ 𝒞, behind o γ ∈ window S (o + K) i ∧ c.Gauges f (Q.L i) (dom S i) p y (Q.W U true i (behind o γ))
  row (j) : ∀ γ ∈ 𝒞, ∀ n ≤ 8 * K, letI R := M.row ((n : ℝ) • fibre S i + γ); letI V := f.row (Q.L i).host p (t • (o + θ + n / 8) • H.1) (Q.W U j i (behind o γ))
    V ≤ cond j R.hi R.lo ∧ 𝔤 (cond j R.hi R.lo) V ≤ e
  trade : ∀ γ ∈ 𝒞, ∀ n ≤ 8 * K, 𝔤 (cover f (Q.L i).host (t • (o + θ + n / 8) • H.1) (Q.W U true i (behind o γ))) (cover f (Q.L i).host (t • (o + θ + n / 8) • H.1 + t • γ.1) Z₀) ≤ e

namespace First

variable {Q f i}

variable (F : First i Q f) (s : ℕ) {γ a b : Deg (S.h i)} {n : ℕ} {V : (Q.L i).host.Sub}

abbrev part := second f F.M H (F.o + F.θ) s F.Z₀

def pull (j : Bool) (n : ℕ) (γ : Deg (S.h i)) : (native f (Q.L i).host).Sub := letI R := F.M.row ((n : ℝ) • fibre S i + γ); (cond j R.hi R.lo).comap (Submodule.mkQ _)

abbrev deg (n : ℕ) : P → ℝ := t • (F.o + F.θ + n / 8) • H.1

theorem corner_eq (j) : corner (dom S i) 0 (F.part s j) γ (lift (dom S i) ((n : ℝ) • 𝐩 (eighth H))) =
    cover f (Q.L i).host (F.deg (n + lead d s) + t • (behind (3 * d + s) γ).1) F.Z₀ ⊓ F.pull j (n + lead d s) (behind (3 * d + s) γ) := by
  have (x : Deg (S.h i)) (eq : x + s • 𝐩 (S.h i) = ((n + lead d s : ℕ) : ℝ) • fibre S i + behind (3 * d + s) γ) : F.part s j x =
      cover f (Q.L i).host (F.deg (n + lead d s) + t • (behind (3 * d + s) γ).1) F.Z₀ ⊓ F.pull j (n + lead d s) (behind (3 * d + s) γ) := by
    have val : x.1 + s • (S.h i).1 = ((n + lead d s : ℕ) : ℝ) • (8⁻¹ : ℝ) • H.1 + (behind (3 * d + s) γ).1 := congrArg Subtype.val eq
    exact congrArg₂ (fun D a => cover f (Q.L i).host D F.Z₀ ⊓ (cond j (F.M.row a).hi (F.M.row a).lo).comap (Submodule.mkQ _)) (by rw [eq_sub_of_add_eq val]; module) eq
  exact this _ (by simp only [behind, lead, map_smul]; module)

theorem exceeds (j) (mem : γ ∈ F.𝒞) (le : n ≤ 8 * F.K) : Exceeds (ParametrisedFamilies.gauge (Q.L i).R) F.e (F.pull j n γ) (blur f (Q.L i).host F.p (F.deg n) (Q.W F.U j i (behind F.o γ))) :=
  exceeds_of (F.row j γ mem n le)

theorem suits (mem : γ ∈ F.𝒞) (le : n ≤ 8 * F.K) :
    8 * F.o + n ≤ F.c.b ∧ F.deg n ∈ Set.Icc ((t * ((8 * F.o + n : ℕ) + 2 * F.c.θ)) • (eighth H).1) ((t * ((8 * F.o + n : ℕ) + F.c.δ / 16)) • (eighth H).1) :=
  let ⟨t0, eq, low, high, _⟩ := F.numbers; have g := (F.gauges γ mem).2; ⟨by omega, mem_lengths _ _ g.large.nonneg t0 (by linarith only [low, g.pos]) high⟩

abbrev first (γ : Deg (S.h i)) : Deg (S.h i) := behind F.o γ + (3 * d : ℝ) • 𝐩 (S.h i)

theorem fills (j) (mem : γ ∈ F.𝒞) (le : n ≤ 8 * F.K) (full : (Q.L i).host.Full V) (large : 𝔤 ((Q.L i).lim (Q.V j i (F.first γ))) V ≤ F.y) :
    𝔤 (F.pull j n γ) (blur f (Q.L i).host F.p (F.deg n) V) ≤ ↑(F.e + F.e) :=
  have ⟨inside, g⟩ := F.gauges γ mem; have s := (F.stand j inside.1 inside.2).2; have top := LatticeQuotientFamily.W_le (U := F.U) (j := j) (D := (behind F.o γ).1) F.sub.1 le_rfl
  via (F.exceeds j mem le).2 (worse (g.fills (F.suits mem le).1 (F.suits mem le).2 s top s.under top full
    ((Gauge.mono_left _ ((Q.L i).mono (congrArg (Q.V j i) (by simp)).le)).trans large)) F.numbers.2.2.2.2)

theorem alike [Boxes.Faithful (Q.L i)] {c : Numbers P} (far : c.b + 3 * d + lead d s ≤ 8 * F.K) (mem : behind (3 * d + s) a ∈ F.𝒞 ∧ behind (3 * d + s) b ∈ F.𝒞) (le : a.1 ≤ b.1)
    (lasts : ∀ n ≤ F.c.b, Double.Lasts (Q.Γ i) (Q.Z i) (b - a) ((n : ℝ) • fibre S i + F.first (behind (3 * d + s) a)) F.y) :
    letI V (j) := corner (dom S i) 0 (F.part s j); c.Alike (30 * F.e) (dom S i) (V true a) (V false a) (V true b) (V false b) := fun n low => by
  have later (x) {a b : Deg (S.h i)} (l : a.1 ≤ b.1) : (behind x a).1 ≤ (behind x b).1 := add_le_add l le_rfl
  have short : n + 3 * d + lead d s ≤ 8 * F.K := by omega
  have u := F.stand.presents le_rfl F.sub.1 (F.gauges _ mem.1).1 (LatticeQuotientFamily.W_le F.sub.1 (later F.o (later (3 * d + s) le)))
  have v := F.stand.presents le_rfl F.sub.1 (F.gauges _ mem.2).1 le_rfl
  have near := (F.gauges _ mem.2).2.akin (F.suits mem.1 short).1 (F.suits mem.1 short).2 u v fun n l =>
    near_lim (fun _ x y => (Boxes.Faithful.size le_rfl x y).ge) u.hi.regular.1 v.lo.regular.1 <| by
      have k := near_of_lasts (G := b - a) (a := lift (dom S i) ((n + 3 * d : ℝ) • 𝐩 (eighth H))) (e := F.y) u.hi.regular.1 u.lo.regular.1 (sub_nonneg.2 le)
        (le_of_eq_of_le (congrArg₂ (fun x z => 𝔤 (Q.Γ i z) (Q.Γ i x ⊔ Q.Z i z) + 𝔤 (Q.Γ i x ⊓ Q.Z i z) (Q.Z i x)) (by simp only [map_smul]; module) (by simp only [map_smul]; module)) (lasts n l))
      have eq (V : Deg (S.h i) → (Q.A i).Sub) (D) : corner (dom S i) 0 V (behind F.o (behind (3 * d + s) a)) (D + (b - a)) = corner (dom S i) 0 V (behind F.o (behind (3 * d + s) b)) D :=
        congrArg V (by simp only [behind]; module)
      rw [← eq, ← eq]; exact k
  have := near_parts (near_spots (near.mono F.numbers.2.2.2.2) ⟨F.exceeds true mem.1 short, F.exceeds false mem.1 short⟩ ⟨F.exceeds true mem.2 short, F.exceeds false mem.2 short⟩)
    (Second.cover_mono f (Z := F.Z₀) (add_le_add (le_refl (F.deg (n + 3 * d + lead d s))) (smul_le_smul_of_nonneg_left (later (3 * d + s) le) F.numbers.1)) le_rfl) (Submodule.comap_mono (F.sub.2 _))
    (worse (via (F.exceeds true mem.1 short).2 (via_sup (F.trade _ mem.1 _ short) (via_le (le_sup_right.trans (F.exceeds false mem.1 short).1)))) ((le_self_add (b := 8 * F.e)).trans_eq (by ring)))
  rw [show (n + 3 * d : ℝ) = (n + 3 * d : ℕ) by simp]; beta_reduce; rw [F.corner_eq, F.corner_eq, F.corner_eq, F.corner_eq]; exact this.mono (le_of_eq (by ring))

abbrev rows (V : (Q.L i).host.Sub) : Deg (S.h i) → (native f (Q.L i).host).Sub := block f H (F.o + F.θ + lead d s / 8) V

theorem rows_eq : F.rows s V (lift (dom S i) ((n : ℝ) • 𝐩 (eighth H))) = cover f (Q.L i).host (F.deg (n + lead d s)) V :=
  congrArg (cover f _ · V) (show _ + t • (n : ℝ) • (8⁻¹ : ℝ) • H.1 = _ by module)

theorem covers (far : n + lead d s ≤ 8 * F.K) (mem : behind (3 * d + s) γ ∈ F.𝒞) (full : (Q.L i).host.Full V) (null : 𝔤 V (Q.W F.U true i (behind F.o (behind (3 * d + s) γ))) = 0)
    (large : 𝔤 ((Q.L i).lim (Q.Γ i (F.first (behind (3 * d + s) γ)))) V ≤ F.y) : letI a := lift (dom S i) ((n : ℝ) • 𝐩 (eighth H)); letI W (j) := corner (dom S i) 0 (F.part s j) γ a
    𝔤 (F.rows s V a ⊔ W false) (W true) ≤ ↑(3 * F.e) ∧ 𝔤 (W true) (F.rows s V a ⊔ W false) ≤ ↑(3 * F.e) := by
  simp only [F.corner_eq]; rw [F.rows_eq]
  have inside := (Second.cover_null (f := f) (D := F.deg (n + lead d s)) null).le; have near := via (e := 0) inside (F.trade _ mem _ far)
  exact ⟨worse (via (via_sup (via_both near (via (e := 0) inside (via_le (le_sup_left.trans (F.exceeds true mem far).1))))
    (via_le (inf_le_inf_left _ (Submodule.comap_mono (F.sub.2 _))))) (via_le (sup_idem _).le)) ((le_self_add (b := 2 * F.e)).trans_eq (by ring)),
    worse (onto_part near ((Gauge.anti_right _ (sup_le_sup_left (le_sup_right.trans (F.exceeds false mem far).1) _)).trans (F.fills true mem far full large)))⟩

end First

end FormsAsCovers.Summit.Far.Slow
