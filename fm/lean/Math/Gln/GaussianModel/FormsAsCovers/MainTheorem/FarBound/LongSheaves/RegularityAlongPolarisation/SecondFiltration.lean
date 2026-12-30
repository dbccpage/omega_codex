import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondQuotientCorners

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow.First
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead)
open Second (cover native)
open Wide (via via_sup via_inf via_le worse envelope acting)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => ParametrisedFamilies.gauge _

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t θ : ℝ} {l : Filter I} {S : Diagonal.Scales J B H.1 l} {i : I} {Q : LatticeQuotientFamily S} {f : ScaledKernel κ t}
  (F : First i Q f) (s : ℕ) {γ G b : Deg (S.h i)} {n K : ℕ} {U V W N : (Q.L i).host.Sub} {x : X.self.Ring} {e m w : ℝ≥0}

local notation "𝐡" => Tests.Space.polar (Diagonal.Scales.h S i)

variable (U N x) in
def hem (a : Deg (S.h i)) : (native f (Q.L i).host).Sub := envelope (F.rows s U a) (kernel (f.scene (Q.L i).host) F.p) (F.rows s N a) (acting _ x)

variable (θ γ) in
abbrev foot : Deg (S.h i) := F.first (behind (3 * d + s) γ) - θ • 𝐡

variable (θ γ G K e m) in
structure Peak (Γ' : Deg (S.h i) → (Q.A i).Sub) : Prop where
  far : 3 * d + 8 * K + lead d s ≤ 8 * F.K
  mem : behind (3 * d + s) (behind K 0) ∈ F.𝒞 ∧ (behind K (-γ)).1 ∈ B.cone
  lifting : Lifting (Q.L i)
  twice : IsTwice (Q.Γ i) Γ'
  up : 0 ≤ G.1
  error : 3 * e + F.c.η ≤ F.y
  lattice : (Q.A i).Lattice (Q.Z i)
  lasts : ∀ n ≤ F.c.b + 3, ∀ δ ∈ [0, F.c.δ], Double.Lasts (Q.Γ i) (Q.Z i) G ((n : ℝ) • fibre S i + δ • 𝐡 + F.first (behind (3 * d + s) (behind K 0))) e
  top : letI c : Deg (S.h i) := behind F.o (behind (3 * d + s) (behind K 0)); letI D := θ • (S.h i).1 + (behind K (-γ)).1
    𝔤 ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) D) (Q.W F.U true i c) = 0 ∧ ∃ Δ, F.c.Stands (Q.L i) (dom S i) e (corner (dom S i) 0 Γ' c) Δ ∧
      F.c.Gauges f (Q.L i) (dom S i) F.p F.y Δ ∧ Q.W F.U true i c ≤ Δ ∧ (Q.L i).hull (Γ' (F.foot θ s γ)) D ≤ Δ
  trades : HullsTransferDivisors f H θ (F.o + F.θ + (3 * d + 8 * K + lead d s : ℕ) / 8) m F.e (S.h i)
  size : ∀ V ∈ [Γ' (F.foot θ s γ), Q.Z i (F.foot θ s γ + G)], 𝔤 ((Q.L i).hull V (θ • (S.h i).1 + (behind K (-γ)).1)) ⊥ ≤ m

variable {F s}

theorem rows_top : F.rows s V (K • 𝐡 + ((3 * d : ℝ) • fibre S i - γ)) = cover f (Q.L i).host (F.deg (3 * d + 8 * K + lead d s) + t • (behind K (-γ)).1) V :=
  congrArg (cover f _ · V) (show _ + t • (K • (S.h i).1 + ((3 * d : ℝ) • (8⁻¹ : ℝ) • H.1 - γ.1)) = _ + t • (-γ.1 + (K : ℝ) • ((S.h i).1 - (8 : ℝ) • (8⁻¹ : ℝ) • H.1)) by module)

theorem part_top (j) : letI c : Deg (S.h i) := behind (3 * d + s) (behind K 0)
    F.part s j (K • 𝐡 + (3 * d : ℝ) • 𝐡) = cover f (Q.L i).host (F.deg (3 * d + 8 * K + lead d s) + t • c.1) F.Z₀ ⊓ F.pull j (3 * d + 8 * K + lead d s) c :=
  Eq.trans (congrArg (F.part s j) (by simp only [behind, map_smul]; module)) (F.corner_eq s (γ := behind K 0) (n := 3 * d + 8 * K) j)

theorem Peak.lastRung_le [Boxes.Faithful (Q.L i)] {Γ'} (k : F.Peak θ s γ G K e m Γ') (scalar : x ∈ Wide.scalars X G)
    (lies : Wide.Over (f.scene (Q.L i).host) ((Q.L i).w (mk₃ fun _ => X.self.fn x)) (acting (native f (Q.L i).host) x)) :
    𝔤 (F.hem s ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1)) ((Q.L i).hull (Q.Z i (F.foot θ s γ + G)) (θ • (S.h i).1)) x (K • 𝐡 + ((3 * d : ℝ) • fibre S i - γ)))
      (F.part s false (K • 𝐡 + (3 * d : ℝ) • 𝐡)) ≤ ↑(9 * F.e) := by
  obtain ⟨null, Δ, stands, g, top, sub⟩ := k.top
  have pδ : 0 < F.c.δ := g.small.trans_lt' (mul_pos (by positivity) g.pos)
  have trade {V} := k.trades (Q.L i) V (b := θ • (S.h i).1) (Boxes.isConvex_congr convex_zero) k.mem.2
  have one := trade (k.size (Γ' (F.foot θ s γ)) (by simp)); have two := trade (k.size (Q.Z i (F.foot θ s γ + G)) (by simp))
  have three := (trade (V := Q.Γ i (F.foot θ s γ)) ((Gauge.mono_left _ ((Q.L i).hull_mono (let ⟨_, _, e⟩ := k.twice; le_sup_left.trans (e _).1.ge))).trans (k.size (Γ' (F.foot θ s γ)) (by simp)))).2.1
  have long := (Gauge.le_closure_iff _).1 ((Q.L i).hull_le (g.large.isBig (S.h i).2 g.le) k.lattice (F.foot θ s γ + G) (θ • 𝐡 + behind K (-γ)) (half_pos pδ))
  have eq (V : Deg (S.h i) → (Q.A i).Sub) : corner (dom S i) 0 V (behind F.o (behind (3 * d + s) (behind K 0))) ((3 * d : ℝ) • fibre S i - θ • 𝐡 - behind K (-γ)) = V (F.foot θ s γ) :=
    congrArg V (by simp only [foot, first, behind, map_smul]; module)
  have main := g.envelope (F.suits k.mem.1 k.far).1 (F.suits k.mem.1 k.far).2 k.lifting (F.stand.presents le_rfl F.sub.1 (F.gauges _ k.mem.1).1 top) stands le_rfl
    (k.twice.imp fun _ => .imp fun _ e _ => e _) k.up scalar (fun n l δ o => le_of_eq_of_le (congrArg₂ (fun x z => 𝔤 (Q.Γ i z) (Q.Γ i x ⊔ Q.Z i z) + 𝔤 (Q.Γ i x ⊓ Q.Z i z) (Q.Z i x))
      (by simp only [map_smul]; module) (by simp only [map_smul]; module)) (k.lasts n l δ o)) k.error (by rw [eq]; exact null) (by rw [eq]; exact sub)
    ((congrArg (fun a => 𝔤 _ ((Q.L i).lim (Q.Z i a))) (by simp only [foot, first, behind, map_smul]; module)).trans long) lies ⟨by rw [eq]; exact one.1, two.1⟩
  rw [eq] at main
  rw [hem, rows_top, rows_top, part_top]
  exact worse (via_both (via ((Gauge.mono_left _ inf_le_left).trans three) (via (e := 0) (Second.cover_null null).le (F.trade _ k.mem.1 _ k.far)))
    (via (via (envelope_gauge three two.2.1 _ _) main) (via_le (F.exceeds false k.mem.1 k.far).1))) (by grw [F.numbers.2.2.2.2]; exact le_of_eq (by ring))

theorem Peak.rows_le {Γ'} (k : F.Peak θ s γ G K e m Γ') :
    𝔤 (F.rows s ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1)) (K • 𝐡 + ((3 * d : ℝ) • fibre S i - γ))) (F.part s true (K • 𝐡 + (3 * d : ℝ) • 𝐡)) ≤ ↑(9 * F.e) := by
  have near := via (f := 0) (k.trades (Q.L i) (Q.Γ i (F.foot θ s γ)) (b := θ • (S.h i).1) (Boxes.isConvex_congr convex_zero) k.mem.2 ((Gauge.mono_left _ ((Q.L i).hull_mono
    (let ⟨_, _, e⟩ := k.twice; le_sup_left.trans (e _).1.ge))).trans (k.size (Γ' (F.foot θ s γ)) (by simp)))).2.1 (Second.cover_null k.top.1).le
  rw [rows_top, part_top]
  exact worse (via_both (via near (F.trade _ k.mem.1 _ k.far)) (via near (via_le (le_sup_left.trans (F.exceeds true k.mem.1 k.far).1)))) ((le_self_add (b := 6 * F.e)).trans_eq (by ring))

theorem lattice_of_mem_center (on : F.p.RuleLiesOnSites (.range TestsBoundedBy.odd)) (top : (native f (Q.L i).host).Lattice (F.rows s U)) (bot : (native f (Q.L i).host).Lattice (F.rows s N))
    (central : x ∈ Subring.center X.self.Ring) : (native f (Q.L i).host).Lattice (F.hem s U N x) :=
  envelope_lattice top bot (fun _ _ m => closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 fun v k => (Submodule.Quotient.mk_eq_zero ((f.scene (Q.L i).host).T.whole F.p.ker)).1
    ((f.act_mk (A := (Q.L i).host) on (PartialClassEmbedding.fn_mem m) v).symm.trans ((congrArg (f.act _ _ _) ((Submodule.Quotient.mk_eq_zero _).2 k)).trans (map_zero _)))))) central

variable (F s γ K w) in
def Bounds (j : Bool) (E : Deg (S.h i) → (native f (Q.L i).host).Sub) : Prop := (native f (Q.L i).host).Lattice E ∧
  ∀ ⦃c⦄, Ahead (X.self.all.rich (S.h i)) K c → 𝔤 (E (c + ((3 * d : ℝ) • fibre S i - γ))) (F.part s j (c + (3 * d : ℝ) • 𝐡)) ≤ w

theorem Bounds.near {j E} {c : Numbers P} (k : F.Bounds s γ K w j E) (regular : IsRegular c.N c.δ m e (dom S i) (corner (dom S i) 0 (F.part s j) b)) (far : n + 3 * d ≤ c.N)
    (ahead : Ahead (X.self.all.rich (S.h i)) K (b + ((n : ℝ) • fibre S i + c.δ • 𝐡))) : letI a := lift (dom S i) ((n + 3 * d : ℝ) • Tests.Space.polar (eighth H))
    𝔤 (E (a + (b - γ + c.δ • 𝐡))) (corner (dom S i) 0 (F.part s j) b a) ≤ ↑(w + e) := by
  have margin := regular.margin (n + 3 * d) (Finset.mem_Icc.2 ⟨by have := NeZero.pos d; omega, far⟩); push_cast at margin
  exact via (le_of_eq_of_le (congrArg₂ (fun x z => 𝔤 (E x) (F.part s j z)) (by simp only [map_smul]; module) (by simp only [map_smul]; module)) (k.2 ahead)) margin

theorem exists_ladder {T : Set X.self.Ring} {Y R : ℕ → (native f (Q.L i).host).Sub} (few : T.Finite) (one : 1 ∈ T) (ladder : Wide.IsLadder (acting _) T n Y R) (up : Wide.Raises (acting _) T R)
    (far : 3 * d + lead d s ≤ 8 * F.K) (mem : behind (3 * d + s) γ ∈ F.𝒞) (ahead : Ahead (X.self.all.rich (S.h i)) K γ) (full : (Q.L i).host.Full V)
    (large : 𝔤 ((Q.L i).lim (Q.Z i (F.first (behind (3 * d + s) γ)))) V ≤ F.y) (bounds : ∀ x ∈ AddSubmonoid.closure (T ^ n), F.Bounds s γ K w false (F.hem s U N x))
    (fin : 𝔤 (Y 0) ⊥ ≠ ∞) (flat : 𝔤 (Y n) (Y 0) ≤ w) (pos : w ≠ 0) : letI a := lift (dom S i) (((3 * d : ℕ) : ℝ) • Tests.Space.polar (eighth H))
    F.rows s V a ≤ Y 0 ⊓ R 0 → Y n ≤ F.rows s U a → R n ≤ F.rows s N a → ∃ x ∈ AddSubmonoid.closure (T ^ n), ∃ Z ≤ Y, Wide.IsLadder (acting _) T n Z R ∧ Z n ≤ F.hem s U N x a ∧
      𝔤 (Y 0 ⊓ corner (dom S i) 0 (F.part s false) γ a) (Z 0) ≤ ↑(3 * w + 4 * F.e) ∧ ∀ g, (∀ z ∈ T, Commute (acting _ z) g) →
        kernel (f.scene (Q.L i).host) F.p ≤ (kernel (f.scene (Q.L i).host) F.p).comap g → (∀ k, Y k ≤ (Y k).comap g ∧ R k ≤ (R k).comap g) → ∀ k, Z k ≤ (Z k).comap g := fun low top long => by
  obtain ⟨x, o, Z, le, steps, last, gap, keeps⟩ := Wide.exists_second (ParametrisedFamilies.gauge _) (K := kernel (f.scene (Q.L i).host) F.p) few one ladder up top low fin (ENNReal.coe_ne_zero.2 pos)
  have near : 𝔤 (corner (dom S i) 0 (F.part s false) γ (lift (dom S i) (((3 * d : ℕ) : ℝ) • Tests.Space.polar (eighth H))))
      (kernel (f.scene (Q.L i).host) F.p ⊔ F.rows s V (lift (dom S i) (((3 * d : ℕ) : ℝ) • Tests.Space.polar (eighth H)))) ≤ ↑(F.e + F.e) := by
    rw [F.corner_eq, F.rows_eq]; exact (Gauge.mono _ inf_le_right ((sup_comm ..).trans_le (sup_le_sup_right (Gauge.le_closure ..) _))).trans (F.fills false mem far full large)
  have small := via (le_of_eq_of_le (congrArg₂ (fun u z => 𝔤 (F.hem s U N x u) (F.part s false z))
    (show lift (dom S i) (((3 * d : ℕ) : ℝ) • Tests.Space.polar (eighth H)) = _ by simp only [map_smul]; module) (by simp only [map_smul]; module)) ((bounds x o).2 ahead)) near
  exact ⟨x, o, Z, le, steps, last.trans (Wide.envelope_mono le_rfl long), worse (via (f := w + (w + (F.e + F.e)) + w) (via_inf (via_le le_rfl) near)
    (gap.trans (add_le_add (add_le_add flat ((Gauge.mono_left _ (inf_le_right.trans (Wide.envelope_mono le_rfl long))).trans small)) le_rfl))), keeps⟩

end FormsAsCovers.Summit.Far.Slow.First
