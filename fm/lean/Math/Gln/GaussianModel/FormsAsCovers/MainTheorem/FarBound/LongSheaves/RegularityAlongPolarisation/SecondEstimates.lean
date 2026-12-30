import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.AveragingLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.LatticeIntersections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding Native Subquotient₃ LatticeTranslates
open Wide (via via_sup via_inf via_le worse)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {e x y z : ℝ≥0} {D D' : P → ℝ}

section

variable {S : Pairing X} {c : (P → ℝ) → ℝ → B.cone} (𝓢 : S.Scene c) [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] (p : S.Rule) {U V U' V' Y N K K' : Submodule 𝓢.R 𝓢.N} {R T : Words.Pair 𝓢.T.A (valuesOf 𝓢)}

variable (e D U V R) in
def Spotted : Prop := (closedRow 𝓢 D U ≤ R.hi ∧ kernel 𝓢 p ⊔ closedRow 𝓢 D V ≤ R.lo) ∧ 𝓢.G R.hi (closedRow 𝓢 D U ⊔ R.lo) ≤ e ∧ 𝓢.G R.lo (kernel 𝓢 p ⊔ closedRow 𝓢 D V) ≤ e

variable {𝓢 p}

local notation "𝐁" U:max => Pairing.Scene.row 𝓢 D U ⊔ Pairing.Product.whole (Pairing.Scene.T 𝓢) (Pairing.Rule.ker p)

theorem Spotted.mono (s : Spotted e D 𝓢 p U V R) (le : e ≤ x) : Spotted x D 𝓢 p U V R := s.imp_right (.imp (worse · le) (worse · le))

theorem Spotted.lo (s : Spotted e D 𝓢 p U V R) : 𝐁 V ≤ R.lo ∧ 𝓢.G R.lo (𝐁 V) ≤ e := ⟨((sup_comm ..).trans_le (sup_le_sup (Gauge.le_closure ..) (Gauge.le_closure ..))).trans s.1.2,
  (Gauge.closure_right ..).ge.trans ((Gauge.anti_right _ (sup_le (Gauge.closure_mono _ le_sup_right) (Gauge.closure_mono _ le_sup_left))).trans s.2.2)⟩

theorem Spotted.near (s : Spotted e D 𝓢 p U V R) (le : kernel 𝓢 p ≤ R.hi) : Wide.Near 𝓢.G e (𝐁 U) (𝐁 V) R.hi R.lo :=
  ⟨worse (via_le (sup_le ((Gauge.le_closure ..).trans s.1.1) ((Gauge.le_closure ..).trans le))) zero_le, worse (via_le s.lo.1) zero_le,
    worse (via s.2.1 (via_sup ((Gauge.closure_left ..).trans_le (via_le le_sup_left)) (via_le le_rfl))), (Gauge.mono_left _ inf_le_right).trans s.lo.2⟩

set_option maxHeartbeats 600000 in
theorem estimates_of (first : Spotted e D 𝓢 p U V R) (second : Spotted e D 𝓢 p U' V' T) (steady : Wide.Near 𝓢.G e (𝐁 U) (𝐁 V) (𝐁 U') (𝐁 V'))
    (cover : Wide.Near 𝓢.G e (𝐁 Y) (𝐁 N) (𝐁 U) (𝐁 V)) (large : 𝓢.G (𝐁 N) (𝐁 K) ≤ e) (small : 𝓢.G (𝐁 K') (𝐁 V') ≤ e) (same : 𝓢.G = Words.length (valuesOf 𝓢))
    (le : R.hi ≤ T.hi ∧ R.lo ≤ T.lo) (sub : kernel 𝓢 p ≤ R.hi) (fin : 𝓢.G (closedRow 𝓢 D' Y) ⊥ ≠ ∞ ∧ 𝓢.G (closedRow 𝓢 D' K') ⊥ ≠ ∞) (low : D' ≤ D)
    (slack : ∀ W ∈ [Y, K], 𝓢.G (𝓢.row D W) (𝓢.row D' W) ≤ e) : Wide.Estimates (32 * e) 𝓢 D' (kernel 𝓢 p) Y K K' R T := by
  have sheets := ((first.near sub).mono ((le_self_add (b := 3 * e)).trans_eq (by ring))).right (steady.trans (second.near (sub.trans le.1))) (worse (via_le le.1) zero_le) (worse (via_le le.2) zero_le)
  have now := cover.trans (first.near sub)
  have inner (W) : 𝓢.G (closedRow 𝓢 D' W) (𝐁 W) ≤ (0 : ℝ≥0) := (Gauge.closure_left ..).trans_le (via_le (le_sup_of_le_left (𝓢.T.prod_mono (Pairing.lat_mono low) le_rfl)))
  have outer (W) (m : W ∈ [Y, K]) : 𝓢.G (𝐁 W) (closedRow 𝓢 D' W ⊔ kernel 𝓢 p) ≤ ↑(e + 0) := via_sup ((Gauge.closure_right ..).trans_le (slack W m)) (via_le (Gauge.le_closure ..))
  have less {u : ℝ≥0} {w : ℝ≥0∞} (v : ℝ≥0) (k : w ≤ u) (eq : u + v * e = 32 * e := by ring) : w ≤ ↑(32 * e) := worse k (le_self_add.trans eq.le)
  refine ⟨fin, le_sup_left.trans second.1.2, ⟨⟨le.1, le.2⟩, ?_⟩, less 28 (via (inner Y) now.hi),
    less 27 (via (via now.onto (via_sup (outer Y (by simp)) (via_le le_rfl))) (via_le (sup_le (sup_le_sup_left (le_sup_left.trans first.1.2) _) le_sup_right))),
    less 31 (via (via (inner K') small) (via_le second.lo.1)),
    less 25 (via (via (via (via_inf (inner Y) second.lo.2) (cover.trans steady).inj) large) (via (outer K (by simp)) (via_le (sup_comm ..).le)))⟩
  rw [← same, Submodule.map_id]; exact less (u := 4 * (2 * (e + e)) + 4 * (2 * (e + e))) 0 (add_le_add sheets.inj sheets.onto)

end

variable [NeZero d] {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H h : (convex P).Convex} {t : ℝ}
  {c : Numbers P} {f : ScaledKernel κ t} {p : κ.S.Rule} {A : Native X} {L : A.Limit} {dom : H.1 ∈ Deg h} {m : ℝ≥0} {Γ Z Γ' Z' Γ'' Z'' Y : Deg h → A.Sub} {U V U' V' U'' V'' W K K' Δ : L.host.Sub}

namespace Numbers

theorem stands_hull (regular : IsRegular c.N c.δ m e dom Y) (keeps : ∀ D, L.Keeps (Y D)) (a : c.Allow X H h y) (bound : m ≤ c.m) (error : e ≤ c.η) {V}
    (sub : V ≤ Y (lift dom ((3 * d : ℝ) • 𝐩 H))) (large : 𝔤 (Y (lift dom ((3 * d : ℝ) • 𝐩 H))) V ≤ e) (narrow : D ∈ Set.Icc 0 ((c.δ / 2) • h.1)) : c.Stands L dom e Y (L.hull V D) := by
  have pos : 0 < c.δ := a.small.trans_lt' (mul_pos (by positivity) a.pos)
  refine ⟨regular.weaken bound error, keeps, fun b => spanned_keeps (F := X.self.wide) (w := L.w) (Summit.Model.Over.wideSec_mono (sub_self _).ge (wild_const b)),
    by rw [slow, Nat.cast_zero, zero_add]; exact (Gauge.anti_right _ (le_spanned L narrow.1)).trans ((L.gauge ..).trans large),
    (((under_hull (b := (c.δ / 2) • 𝐩 h) (g := c.δ • 𝐩 h) regular.1 (a.large.isBig h.2 a.le) pos sub ((add_assoc ..).trans_le (add_le_add le_rfl ((add_smul (c.δ / 2) _ h.1).ge.trans
      (smul_le_smul_of_nonneg_right (show _ ≤ c.δ by linarith only [pos]) (a.large.nonneg.trans a.le)))))).trans fun n l => ?_).le le_rfl (zero_add e).le).mono (spanned_mono narrow.2)⟩
  exact_mod_cast regular.margin (n + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; have := a.far; omega))

variable (c dom e) in
def Alike (Γ Z Γ' Z' : Deg h → A.Sub) : Prop := ∀ n ≤ c.b, letI a := lift dom ((n + 3 * d : ℝ) • 𝐩 H); Wide.Near 𝔤 e (Γ a) (Z a) (Γ' a) (Z' a)

variable (c dom e m) in
structure IsBlock (Γ Z Y : Deg h → A.Sub) : Prop where
  regular : ∀ N ∈ [Γ, Z, Y], IsRegular c.N c.δ m e dom N
  near : ∀ n ≤ more d c.N + 3 * d, letI a := lift dom ((n : ℝ) • 𝐩 H); 𝔤 (Y a ⊔ Z a) (Γ a) ≤ e ∧ 𝔤 (Γ a) (Y a ⊔ Z a) ≤ e

set_option maxHeartbeats 800000 in
theorem Gauges.four (g : c.Gauges f L dom p y Δ) {n} (low : n ≤ c.b) (mem : D ∈ Set.Icc ((t * (n + 2 * c.θ)) • H.1) ((t * (n + c.δ / 16)) • H.1))
    (faithful : ∀ ⦃Z⦄, A.Full Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥) (main : c.Stands L dom e Y W) (block : c.IsBlock e dom m Γ Z Y) (start : c.Stands L dom e Z V) (bound : m ≤ c.m)
    (error : (2 ^ (d + 2) + 3) * e ≤ c.η) (a : c.Presents L dom y Δ Γ' Z' U' V') (b : c.Presents L dom y Δ Γ'' Z'' U'' V'') (one : c.Alike e dom Γ Z Γ' Z') (two : c.Alike e dom Γ' Z' Γ'' Z'')
    (full : L.host.Full K) (large : 𝔤 (slow L dom (Y ⊓ Z) 0) K ≤ y) (under : c.Under L dom y Z'' K') : letI F := blur f L.host p D
    W ⊔ K' ≤ Δ → Wide.Near 𝔤 (c.loss y) (F U') (F V') (F U'') (F V'') ∧ Wide.Near 𝔤 (c.loss y) (F W) (F (W ⊓ V)) (F U') (F V') ∧
      𝔤 (F (W ⊓ V)) (F K) ≤ c.loss y ∧ 𝔤 (F K') (F V'') ≤ c.loss y := fun top => by
  have cost : 2 * (e + e) ≤ y := (le_of_eq_of_le (by ring) (mul_le_mul_left (add_le_add (one_le_pow₀ one_le_two) (le_refl 3)) e)).trans (error.trans ((le_mul_of_one_le_left' le_add_self).trans g.error))
  have twice : e + e ≤ y := (le_mul_of_one_le_left' one_le_two).trans cost
  obtain ⟨r₁, r₂, r₃⟩ := And.intro (block.regular Γ (by simp)) (And.intro (block.regular Z (by simp)) (block.regular Y (by simp)))
  have both : c.Presents L dom y Δ Y (Y ⊓ Z) _ _ := ⟨main.mono (le_self_add.trans twice), (main.inf faithful start ((Double.isRegular_inf r₃ r₂ r₁ block.near).weaken bound error)).mono twice,
    inf_le_left, sup_inf_self.trans_le (le_sup_left.trans top)⟩
  have first : c.Alike e dom Y (Y ⊓ Z) Γ Z := fun n l => by
    have := block.near (n + 3 * d) (by have := g.far; have : c.N < more d c.N := PartialClassEmbedding.Test.lt_more; omega); push_cast at this
    exact ⟨(Gauge.mono_left _ le_sup_left).trans this.1, worse (via_le inf_le_right) zero_le, this.2, worse (via_le le_rfl) zero_le⟩
  exact ⟨g.akin low mem a b fun n l => (near_lim faithful a.hi.regular.1 b.lo.regular.1 (two n l)).mono (le_self_add.trans twice),
    g.akin low mem both a fun n l => ((near_lim faithful r₃.1 r₂.1 (first n l)).trans (near_lim faithful r₁.1 a.lo.regular.1 (one n l))).mono cost,
    g.fills low mem both.lo (le_sup_right.trans both.top) both.lo.under (le_sup_right.trans both.top) full large,
    g.fills low mem b.lo (le_sup_right.trans b.top) under (le_sup_right.trans top) b.lo.full b.lo.large⟩

end Numbers

variable {l : Filter I} {S : Diagonal.Scales J B H.1 l} {Q : LatticeQuotientFamily S} {N o : ℕ} {θ : ℝ}

def slowSpot (𝓓 : Deep B H.1 l) (o : ℕ) (up : 0 ≤ H.1) (pos : 0 ≤ θ) {n : ℝ} (le : n ∈ Set.Icc 0 (N : ℝ)) (a : I → P → ℝ)
    (base : ∀ i, a i ∈ B.cone ∧ (N : ℝ) • (𝓓.E i).1 - a i ∈ B.cone ∧ a i ≤ (N : ℝ) • (𝓓.E i).1) : Spot 𝓓 N o θ :=
  ⟨n • H.1, (o + n : ℝ) • H.1, a, ⟨Divisors.smul_mem le.1 H.2, sub_smul (N : ℝ) n H.1 ▸ Divisors.smul_mem (sub_nonneg.2 le.2) H.2⟩, base, Divisors.smul_mem (add_nonneg o.cast_nonneg le.1) H.2, 0,
    by rw [← add_smul, Submodule.coe_zero, add_zero]; exact smul_le_smul_of_nonneg_right (by linarith) up, smul_le_smul_of_nonneg_right (by linarith [le.2]) up, smul_le_smul_of_nonneg_right le.2 up⟩

theorem div_eight_mem_Icc {n : ℕ} (le : n ≤ 8 * N) : (n / 8 : ℝ) ∈ Set.Icc 0 (N : ℝ) := ⟨by positivity, (div_le_iff₀' (by simp)).2 (mod_cast le)⟩

omit [NeZero d] in
theorem mem_degrees {𝓓 : Deep B H.1 l} {n : ℝ} {up pos le a base} (late : X.first ≤ (t * (θ / 2)) • H.1) (mem : D ∈ Set.Icc ((t * (o + n + θ / 2)) • H.1) ((t * (o + n + θ)) • H.1)) :
    D ∈ (slowSpot (N := N) (θ := θ) (n := n) 𝓓 o up pos le a base).degrees t :=
  ⟨(add_le_add le_rfl late).trans (le_of_eq_of_le (by dsimp only [slowSpot]; module) mem.1), mem.2.trans_eq (by dsimp only [slowSpot, Submodule.coe_zero]; module)⟩

theorem mem_lengths (o n : ℕ) (up : 0 ≤ (eighth H).1) (t0 : 0 ≤ t) (low : 2 * c.θ ≤ 8 * θ) (high : 8 * θ ≤ c.δ / 16) :
    t • (o + θ + n / 8) • H.1 ∈ Set.Icc ((t * ((8 * o + n : ℕ) + 2 * c.θ)) • (eighth H).1) ((t * ((8 * o + n : ℕ) + c.δ / 16)) • (eighth H).1) := by
  rw [show t • (o + θ + n / 8) • H.1 = (t * ((8 * o + n : ℕ) + 8 * θ)) • (eighth H).1 by rw [val_eighth]; module]
  constructor <;> exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ‹_›) t0) up

omit [NeZero d] in
theorem same_gauge (f : ScaledKernel κ t) (A : MatrixSequenceModule X) : (f.scene A).G = Words.length (valuesOf (f.scene A)) := by
  have eq {M : Type} [AddCommGroup M] [Module A.R M] (U V : Submodule A.R M) : ParametrisedFamilies.gauge A.R U V = Words.length (valuesOf (f.scene A)) U V := by simp only [length_eq]
  change ParametrisedFamilies.gauge A.R = _; generalize Words.length (valuesOf (f.scene A)) = u, ParametrisedFamilies.gauge A.R = v at eq
  cases u; cases v; congr; funext M _ _ U V; exact eq U V

variable (S N) in
def window (i : I) : Set (Deg (S.h i)) := {a | Ahead (X.self.all.rich (S.h i)) N a ∧ a.1 ≤ N • (S.h i).1}

theorem LatticeQuotientFamily.W_le {i j U} (sub : Q.Z i ≤ Q.Γ i) (le : D ≤ D') : Q.W U j i D ≤ Q.W U true i D' := iSup_mono fun k =>
  ((Q.L i).hull_mono (by cases k <;> cases j; exacts [sub _, le_rfl, le_rfl, le_rfl])).trans (spanned_mono (add_le_add (sub_le_sub_right le _) le_rfl))

theorem LatticeQuotientFamily.Stand.presents {i U a Δ} (s : Q.Stand c U N m e i) (error : e ≤ y) (sub : Q.Z i ≤ Q.Γ i) (mem : a ∈ window S N i) (top : Q.W U true i a ≤ Δ) :
    c.Presents (Q.L i) (Slow.dom S i) y Δ (corner (Slow.dom S i) 0 (Q.Γ i) a) (corner (Slow.dom S i) 0 (Q.Z i) a) (Q.W U true i a) (Q.W U false i a) :=
  ⟨(s true mem.1 mem.2).2.mono error, (s false mem.1 mem.2).2.mono error, fun _ => sub _, sup_le top ((LatticeQuotientFamily.W_le sub le_rfl).trans top)⟩

set_option maxHeartbeats 800000 in
theorem LatticeQuotientFamily.estimates {i U γ a b Δ Y n} {W K K' : (Q.L i).host.Sub} (s : Q.Stand c U N m e i) (g : c.Gauges f (Q.L i) (Slow.dom S i) p y Δ) (sub : Q.Z i ≤ Q.Γ i) (low : n ≤ c.b)
    (mem : D ∈ Set.Icc ((t * (n + 2 * c.θ)) • (eighth H).1) ((t * (n + c.δ / 16)) • (eighth H).1)) (faithful : ∀ ⦃Z⦄, (Q.A i).Full Z → 𝔤 Z ⊥ ≠ ∞ → (Q.L i).Keeps Z)
    (bound : m ≤ c.m) (error : (2 ^ (d + 2) + 3) * e ≤ c.η) (inside : γ ∈ window S N i ∧ a ∈ window S N i ∧ b ∈ window S N i) (later : a.1 ≤ b.1) :
    letI Γ := corner (Slow.dom S i) 0 (Q.Γ i); letI Z := corner (Slow.dom S i) 0 (Q.Z i); letI 𝓢 := f.scene (Q.L i).host
    c.IsBlock e (Slow.dom S i) m (Γ γ) (Z γ) Y → c.Stands (Q.L i) (Slow.dom S i) e Y W →
    c.Alike e (Slow.dom S i) (Γ γ) (Z γ) (Γ a) (Z a) → c.Alike e (Slow.dom S i) (Γ a) (Z a) (Γ b) (Z b) → (Q.L i).host.Full K →
    𝔤 (slow (Q.L i) (Slow.dom S i) (Y ⊓ Z γ) 0) K ≤ y → c.Under (Q.L i) (Slow.dom S i) y (Z b) K' → Q.W U true i b ⊔ (W ⊔ K') ≤ Δ → c.loss y ≤ x → ∀ ⦃R T⦄,
    Spotted x D 𝓢 p (Q.W U true i a) (Q.W U false i a) R → Spotted x D 𝓢 p (Q.W U true i b) (Q.W U false i b) T → R.hi ≤ T.hi ∧ R.lo ≤ T.lo → kernel 𝓢 p ≤ R.hi →
    𝓢.G (closedRow 𝓢 D' W) ⊥ ≠ ∞ ∧ 𝓢.G (closedRow 𝓢 D' K') ⊥ ≠ ∞ → D' ≤ D → (∀ V ∈ [W, K], 𝓢.G (𝓢.row D V) (𝓢.row D' V) ≤ x) → Wide.Estimates (32 * x) 𝓢 D' (kernel 𝓢 p) W K K' R T := by
  intro block main one two full large under top loss R T first second
  have small : e ≤ y := (le_mul_of_one_le_left' (le_add_left (by simp))).trans (error.trans ((le_mul_of_one_le_left' le_add_self).trans g.error))
  obtain ⟨u, v, w, z⟩ := g.four low mem (fun _ u v => faithful u v _ le_rfl) main block (s false inside.1.1 inside.1.2).2 bound error
    (s.presents small sub inside.2.1 ((LatticeQuotientFamily.W_le sub later).trans (le_sup_left.trans top))) (s.presents small sub inside.2.2 (le_sup_left.trans top)) one two full large under (le_sup_right.trans top)
  exact estimates_of first second (u.mono loss) (v.mono loss) (worse w loss) (worse z loss) (same_gauge f _)

end FormsAsCovers.Summit.Far.Slow
