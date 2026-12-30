import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.MonomialPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.WideFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.UniformSimplicity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers huge)
open Lift.Wider (widen Under HoldsOnQuotients localRule)
open Lift.Worlds (ruleOf)
open _root_.FormsAsCovers.Summit.Far.Wide (IsGood ActsByAnnihilator Fills)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ κ I E G J V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n N M : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

section
variable {Arr : Type} {g A : Deg H} {F : D.Frame fun v w => sectionsOfDegree X H (centred N g w - centred N g v)} {ρ : Ray N (centred N g) g F} {U W : Wide.Widths Φ}

def _root_.FormsAsCovers.Summit.Far.Wide.Widens.letters (h : Wide.Widens A W ρ) (low : Words.Letters Arr I E D Q) (eq : low.S = F.S ∧ low.ring = F.ring) (rises : ∀ i, Wide.Rises F Fin.val 0 (low.letter i))
    (comm : ∀ i v w, ∀ s ∈ sectionsOfDegree X H (centred N g w - centred N g v), Commute (low.letter i).1 (QuaternionForms.move low.J (F.act v w s))) (arrow : Arr → Φ)
    (cases : ∀ a, (∃ v w, ∃ s ∈ sectionsOfDegree X H (centred N (g + A) w - centred N (g + A) v), arrow a = F.act v w s) ∨ arrow a ∈ regulars D) : Words.Letters Arr I E D Q := { low with
  ring := h.frame.ring
  isRing := eq.1 ▸ h.frame.isRing
  const := h.frame.const
  arrow
  central a := (cases a).imp (fun ⟨_, _, _, m, e⟩ => e ▸ h.frame.mem m) fun m => ⟨m.2, ∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central m.1 γ⟩
  letter i := ⟨low.letter i, Wide.mem_of_rises (eq.2.le (low.letter i).2) (rises i)⟩
  comm i a := by
    have scalar {x} (m : x ∈ Submonoid.center Φ) : Commute (low.letter i).1 (QuaternionForms.move low.J x) := (Wide.move_central m low.J).symm ▸ Submonoid.mem_center_iff.1 m _
    obtain ⟨v, w, s, m, e⟩ | m := cases a
    swap; exact scalar m.1
    rw [e, ← QuaternionForms.moveHom_apply]; replace m := h.spans v w m; clear e
    induction m using AddSubgroup.closure_induction with
    | mem _ m => obtain ⟨s, m, _, -, rfl, _, -, y, c, e⟩ := m; rw [e, map_mul]; exact (comm i v w s m).mul_right (scalar (W.central c))
    | zero => rw [map_zero, map_zero]; exact .zero_right _
    | add _ _ _ _ a b => rw [map_add, map_add]; exact a.add_right b
    | neg _ _ a => rw [map_neg, map_neg]; exact a.neg_right }

theorem extends_times [Algebra ℚ Φ] (ρ : Ray N (centred N g) g F) {𝔠 : Subring Φ} {v} (narrow : ∀ k, U.of k ⊆ D.sec (k * v)) (sub : ∀ k, W.of k ⊆ 𝔠) :
    Cone.Extends D F.ring (Wide.ring F Fin.val (U.times W)) 𝔠 (4 * N * v) :=
  Cone.extends_ring (ht := Fin.val) (Wide.lies_one ρ) (fun k => ⟨k * v, 1, by simp, by simpa using! narrow k⟩) Fin.is_le (narrow _)
    (Wide.ring_mono fun k _ m => ⟨_, m, 1, W.one k, mul_one _⟩) (Wide.ring_le_sup fun k => Set.mul_subset_mul_left fun _ m => ⟨sub k m, W.central m⟩)

end

variable [AddCommGroup G] [Module ℚ G] [Countable G] [Fintype V] [Fintype J] {Λ : Degrees K Φ} {deg : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}
  (σ : Scalars f G F.act) {𝓓 : Set Φ}

namespace Scalars

def IsWall (q : Frac 𝐀) (θ : σ.Ω) : Prop := ∃ w : ι → ℚ, q.IsPencil (σ.ord θ - ∑ i, (w i : ℝ) • f.υ i) (σ.x θ * f.unit w)

theorem isMonomial_wall (θ : σ.Ω) (w : ι → ℚ) : Lift.IsMonomial X'.self.all (σ.ord θ - ∑ i, (w i : ℝ) • f.υ i) (σ.x θ * f.unit w) := by
  obtain ⟨c, m, t, c', m', e⟩ := σ.monomial θ
  refine ⟨mul_mem c (f.lines.central w), by rw [neg_sub', sub_neg_eq_add]; exact X'.self.all.mul m (f.lines.unit_mem w), t * f.unit (-w), mul_mem c' (f.lines.central _),
    by simpa [sub_eq_add_neg] using! X'.self.all.mul m' (f.lines.unit_mem (-w)), ?_⟩
  rw [Commute.mul_mul_mul_comm (Subring.mem_center_iff.1 c' _), e, ← AddChar.map_add_eq_mul]; simp

variable {σ} in
theorem IsWall.dead {q : Frac 𝐀} {θ 𝓒} (h : σ.IsWall q θ) (mem : (σ.χ θ).1 ∈ 𝓒 ∩ 𝓓) : ActsByAnnihilator k F 𝓒 𝓓 (q.1.s q.2) := by
  obtain ⟨w, ⟨pos, -, m, e⟩, -⟩ := h
  refine ⟨_, mem, _, Diagonal.sections_mono₂ (fun p => ?_) (f.lower_mem (f.lines.unit_mem w)), fun _ _ _ _ => ?_⟩
  · rw [q.1.deg]; exact le_of_eq_of_le (by simp [f.lines.υ_zero]) (pos (f.lines.zero p))
  rw [e, Product.low, RingHom.comp_apply, RingHom.comp_apply, Tests.Filtration.value_of m, RingHom.map_mul, RingHom.map_mul, ← mul_assoc, mul_assoc, σ.ratio, mul_assoc]

variable (H' D N 𝓓) in
structure GlobalClass : Type 1 where
  S : Lift.Support 𝐀
  {J J' : Type}
  [first : Fintype J]
  [second : Fintype J']
  frac : J → Frac 𝐀
  wall : J' → Frac 𝐀
  ψ : J → σ.Ω
  charts : S.charts = .range (frac · |>.1)
  pencil (j : J) : (frac j).IsPencil (σ.ord (ψ j)) (σ.x (ψ j)) ∧ σ.IsRegular D (ψ j)
  dead (j : J') : ∃ θ, σ.IsWall (wall j) θ ∧ (σ.χ θ).1 ∈ regulars D ∩ 𝓓
  small (j : J ⊕ J') : Dom 𝐀 ((N : ℝ)⁻¹ • S.h) (j.elim frac wall).1.u.g
  kill (j : J') : (wall j).1.s (wall j).2 ∈ S.kill
  has {𝒱 : FormsAsCovers.Bound.Flat.Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} : Lift.Inv S.charts Y → (∀ j (i : ℕ), (σ.χ (ψ j)).1 ^ i ∈ 𝓓 → Kills ((frac j).1.s (frac j).2 ^ i) (𝟙 Y.obj)) →
    (∀ j, Kills ((wall j).1.s (wall j).2) (𝟙 Y.obj)) → S.Has Y

attribute [instance] GlobalClass.first GlobalClass.second

def _root_.FormsAsCovers.Summit.Far.Lift.PointClass.global {J' : Type} [Fintype J'] {φ : J → σ.Ω} {core s} {h : Deg H'} (c : Lift.PointClass X'.self.all core h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹)
    (big : huge d' ≤ N) {g} (le : g - c.D.h ∈ (𝐀).nef) (regular : ∀ j, σ.IsRegular D ((c.k : ℚ)⁻¹ • φ j : σ.Ω)) (nil : ∀ j ∈ s, ∃ i : ℕ, (σ.χ ((c.k : ℚ)⁻¹ • φ j : σ.Ω)).1 ^ i ∈ 𝓓)
    (wall : J' → Frac 𝐀) (dead : ∀ j, ∃ θ, σ.IsWall (wall j) θ ∧ (σ.χ θ).1 ∈ regulars D ∩ 𝓓) (small : ∀ j, Dom 𝐀 ((N : ℝ)⁻¹ • g) (wall j).1.u.g) : σ.GlobalClass N H' D 𝓓 where
  S := { c.D.raise g le with
    kill := .range fun j => (wall j).1.s (wall j).2
    small := by
      rintro _ (m | ⟨j, rfl⟩)
      exacts [(c.D.raise g le).small _ (.inl m), ((wall j).1.deg _).symm ▸ (small j).of_le (c.D.raise g le).ample.nef (inv_anti₀ Lift.huge_pos big)] }
  frac := c.frac
  wall := wall
  ψ j := (c.k : ℚ)⁻¹ • φ j
  charts := c.charts
  pencil j := ⟨by simpa [σ.ord_smul] using c.pencil j, regular j⟩
  dead := dead
  small | .inl j => ((c.small j).add (.zero ((𝐀).nef.smul_mem (inv_nonneg.2 N.cast_nonneg) le))).congr (by rw [c.eq]; module) (add_zero _) | .inr j => small j
  kill j := ⟨j, rfl⟩
  has _ a b := have k := (c.cuts.raise le).has.2 (c.lies fun j m => (nil j m).imp (a j))
    ⟨k.1, k.2, Set.forall_mem_range.2 fun j => (Category.id_comp _).symm.trans ((Lift.kills_iff (f := 𝟙 _)).1 (b j)), k.4⟩

theorem value_pencil {q : Frac 𝐀} {u} {ψ : σ.Ω} (p : q.IsPencil u (σ.x ψ)) (regular : σ.IsRegular D ψ) (i) : ∃ θ, Frac.RepresentsFunction ⟨q.1, i⟩ (σ.x θ) ∧ σ.value D ⟨q.1, i⟩ = σ.χ θ := by
  obtain rfl | is := p.other i
  · exact ⟨_, p.is, (σ.represents_fraction_of_n_eq_two p.two p.is).value regular⟩
  rw [← σ.one] at is
  exact ⟨_, is, (σ.represents_fraction_of_n_eq_two (q := ⟨_, i⟩) p.two is).value ⟨0, by simpa using D.const 0 1⟩⟩

end Scalars

variable {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} (ρ : Ray N deg (L.fits.mid L.h) F)

theorem Levels.Late.long (l : L.Late z n) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ)) : IsLong N L.fits (L.pol n) (z.period n) (12 * 2 ^ n) :=
  l.isLong (by rw [z.cast_period, ← mul_assoc, mul_comm _ (3 : ℝ)]; gcongr ?_ * _; exact_mod_cast wide)

theorem Sizes.div_le (z : Sizes d d' (Fintype.card ι)) : (16 * 2 ^ n : ℝ) / (z.period n : ℕ) ≤ 1 / 2 ^ n := by
  rw [z.cast_period, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]; grw [← Nat.one_le_cast.2 z.M.pos]; norm_num

theorem Levels.Late.abs_share_le (l : L.Late z n) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ)) {j} (le : j ≤ N) :
    |f.lines.share (z.period n) (j • L.pol n) - (j / (8 * (z.M : ℕ)) : ℝ) ^ Fintype.card ι| ≤ Fintype.card ι * N / 2 ^ n := by
  have w := (l.long wide).within le
  have gap (i) : f.lines.breadth i (j • L.pol n) - f.lines.breadth i (j • (4 ^ n : ℝ) • L.fits.ends) ∈ Set.Icc (0 : ℝ) (N * (16 * 2 ^ n)) := by
    have pos := f.lines.width i L.ample.nef
    rw [← map_sub, ← nsmul_sub, pol, add_sub_cancel_right, map_nsmul, f.lines.breadth_eq, nsmul_eq_mul]
    exact ⟨by positivity, mul_le_mul (mod_cast le) (by linarith only [pow_pos (zero_lt_two' ℝ) n, l.slope (i, true), l.slope (i, false)]) pos N.cast_nonneg⟩
  have k := Line.abs_share_le (h := j • (4 ^ n : ℝ) • L.fits.ends) (fun i => ⟨by simp [L.fits.breadth_ends, mul_nonneg], (sub_nonneg.1 (gap i).1).trans (w i).2⟩) w
    fun i => (abs_of_nonneg (gap i).1).trans_le (gap i).2
  grw [mul_div_assoc, z.div_le] at k
  convert k using 3
  · rw [show ∀ x : ℝ, x ^ Fintype.card ι = ∏ _ : ι, x by simp]
    exact prod_congr rfl fun i _ => by rw [map_nsmul, map_smul, L.fits.breadth_ends, z.cast_period, nsmul_eq_mul, smul_eq_mul]; field_simp; ring
  ring

variable (ι κ d' M N a) in
def relativeErrorConstant : ℝ := 1 + 2 * pencilLiftConstant κ d' M a * (Fintype.card ι * N)

set_option maxHeartbeats 2000000 in
theorem exists_pairing {φ : J → σ.Ω} {core s} (c : Lift.PointClass X'.self.all core L.h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹) (Γ : σ.GlobalClass N H' D 𝓓)
    (sizes : (numbers d').N < M ∧ M ≤ N ∧ huge d' ≤ N ∧ 3 * (N + 2) ≤ 16 * (z.M : ℕ)) (late : L.Late z n) (deep : relativeErrorConstant ι κ d' N M a ≤ 2 ^ n)
    {g : Deg H'} (eq : Γ.S.h = L.pol n + g) (ample : IsAmple 𝐀 (L.h + g)) (slope : ∀ e, f.lines.slope (L.h + g).1 e ≤ 2 ^ n)
    (flat : 0 ≤ g.1 ∧ ∃ m : ℕ, g.1 ≤ m • ∑ j, (Sum.elim c.frac (Sum.elim Γ.frac Γ.wall) j).1.u.g.1) (small : ∀ j, Dom 𝐀 ((N : ℝ)⁻¹ • Γ.S.h) (c.frac j).1.u.g)
    (regular : ∀ j, σ.IsRegular D ((c.k : ℚ)⁻¹ • φ j : σ.Ω)) (central : 𝓓 ⊆ Submonoid.center Φ) (nil : ∀ j ∈ s, ∃ i : ℕ, (σ.χ ((c.k : ℚ)⁻¹ • φ j : σ.Ω)).1 ^ i ∈ 𝓓)
    [Nonempty κ] {near far : κ → Lift.Worlds.Part 𝐀} (parts : ∀ p, (near p).D.charts = c.D.charts ∧ (far p).D = Γ.S) (sums : Sums M (L.pol n) c.D.charts near a (c.frac '' s))
    {u : ℝ} (tiny : u ∈ Set.Icc 0 (huge d')⁻¹ ∧ u ≤ 1 / 2 ^ n) (close : ∀ p 𝒱 Y, (near p).D.Has Y → (far p).D.Has Y → Lift.charge Γ.S.h Y = Lift.charge (L.pol n) Y →
      |(near p).t 𝒱 Y - (far p).t 𝒱 Y| ≤ u * size (L.pol n) Y)
    {Λ' : Degrees K Φ} {deg' : V → Deg H} {F' : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} (ρ' : Ray N deg' (L.fits.mid (L.pol n + g)) F')
    (rays : F'.act = F.act ∧ ρ'.row = ρ.row ∧ ρ'.list = ρ.list) (ne : ρ.row (d' + 1 : ℕ) ≠ ρ.row (numbers d').b) (ring : F'.ring ≤ F'.ring ⊓ F.ring ⊔ .closure (regulars D))
    {ξ} {low top : Words.Letters (Lift.Sym 𝐀) I E D Q} (low_eq : low.ring = F.ring ∧ low.arrow = ρ.arrows z n (σ.value D)) (top_eq : top.ring = F'.ring ∧ top.arrow = ρ'.arrow (z.period n) ξ)
    (same : ∀ q : Frac 𝐀, q.1 ∈ Γ.S.charts → ξ q = σ.value D q) (shared : top.J = low.J ∧ ∀ i, (top.letter i).1 = low.letter i)
    (comm : ∀ i v w, ∀ s ∈ sectionsOfDegree X H (deg w - deg v), Commute (low.letter i).1 (QuaternionForms.move low.J (F.act v w s))) :
    ∃ π : Pairing κ I E N M L.fits D Q a (ρ.const κ M z a) (relativeErrorConstant ι κ d' N M a / 2 ^ n), π.low = low ∧ π.top = top ∧ π.near = near ∧ π.far = far ∧ π.𝓓 = 𝓓 ∧ π.ξ' = ξ ∧
      ActsByAnnihilator L.fits π.F' = ActsByAnnihilator L.fits F' := by
  obtain ⟨lt, le, big, wide⟩ := sizes
  let L' : Levels f.lines H H' := ⟨L.fits, L.h + g, ∅, ample, add_nonneg L.nonneg flat.1, fun A => let ⟨x, l⟩ := L.large A
    ⟨|x|, l.trans (smul_le_smul' (le_abs_self x) (le_add_of_nonneg_right flat.1) (abs_nonneg x) L.nonneg)⟩⟩
  have highIterateCombination_smul : L'.Late z n := ⟨late.pos, slope, nofun⟩
  have pol : L'.pol n = L.pol n + g := add_right_comm ..
  have one := one_le_pencilLiftConstant (K := κ) (r := d') (L := M) a
  have first : 1 / 2 ^ n ≤ relativeErrorConstant ι κ d' N M a / 2 ^ n := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have second : 2 * (pencilLiftConstant κ d' M a * (Fintype.card ι * N / 2 ^ n)) ≤ relativeErrorConstant ι κ d' N M a / 2 ^ n := by simp only [← mul_div_assoc]; gcongr ?_ / _; unfold relativeErrorConstant; linarith only
  have third : (0 : ℝ) ≤ Fintype.card ι * N / 2 ^ n := by positivity
  have fourth := le_mul_of_one_le_left third one
  let all := Sum.elim c.frac (Sum.elim Γ.frac Γ.wall)
  have sub : c.D.charts ∪ Γ.S.charts ⊆ .range (all · |>.1) := by
    rw [c.charts, Γ.charts]; rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [⟨.inl j, rfl⟩, ⟨.inr (.inl j), rfl⟩]
  have narrow : ∀ j, Dom 𝐀 ((N : ℝ)⁻¹ • Γ.S.h) (all j).1.u.g | .inl j => small j | .inr j => Γ.small j
  have value (j) := (σ.represents_fraction_of_n_eq_two (Γ.pencil j).1.two (Γ.pencil j).1.is).value (Γ.pencil j).2
  obtain ⟨p⟩ := ‹Nonempty κ›
  refine ⟨{
    ρ := ρ.level F.isRing.tame n, ρ', ξ := σ.value D, ξ' := ξ, 𝓓, near, far, first := p, low, top, u, 𝒰 := c.D.charts ∪ Γ.S.charts, y := (X'.self.all.cox H').form g
    below := ⟨rays.1, rays.2.1, ne, by have := (numbers d').wide; omega, rfl, flat.1, by rw [Line.form_x flat.1]; exact low_one flat.1⟩
    list := rays.2.2, ring, central, low_eq, top_eq, shared, regular := σ.value_mem, long := ⟨late.long wide, pol ▸ highIterateCombination_smul.long wide⟩
    small := ⟨le_trans (by gcongr; norm_num) (z.div_le.trans first), tiny.2.trans first, ?weight, div_le_one_of_le₀ deep (by simp)⟩
    share := fun j l => ?share, sums := (parts p).1 ▸ sums, under := fun p => ?under, ratio := fun {q} m => ?ratio, has := fun inv x y p => ?has
    narrow := ⟨(parts p).1 ▸ c.charts ▸ Set.forall_mem_range.2 fun j => ?narrow, fun _ m => let ⟨j, e⟩ := sub m; eq ▸ e ▸ narrow j⟩
    nil := Set.forall_mem_image.2 fun j m => ⟨((parts p).1.trans c.charts).ge ⟨j, rfl⟩, by rw [(σ.represents_fraction_of_n_eq_two (c.pencil j).two (c.pencil j).is).value (regular j)]; exact nil j m⟩
    same := fun p q m => same q ((parts p).2 ▸ m), comm := fun i => ?comm }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case weight =>
    rw [show (ρ.const κ M z a : ℝ) = factor κ d' M a (ρ.limit z) from Real.coe_toNNReal _ (le_max_of_le_right (by have := Lift.C_pos (r := d'); unfold Ray.limit; positivity))]
    refine (abs_factor_le (ε := Fintype.card ι * N / 2 ^ n) lt fun j l => ?_).trans (by linarith only [second, third, fourth])
    refine le_of_eq_of_le (congrArg _ (sub_mul ..).symm) ?_
    grw [abs_mul, abs_norm, GaussianFoundations.Laurent.rank_le_one, late.abs_share_le wide (l.trans le), mul_one]
  case share =>
    exact ((abs_sub_le ..).trans (add_le_add (pol ▸ highIterateCombination_smul.abs_share_le wide l :) ((abs_sub_comm ..).trans_le (late.abs_share_le wide l)))).trans (by linarith only [second, fourth])
  case narrow =>
    exact ((c.small j).add (.zero ((𝐀).nef.smul_mem (r := (N : ℝ)⁻¹ * 4 ^ n) (by positivity) L.fits.convex_ends))).congr (by unfold Levels.pol; module) (add_zero _)
  case ratio =>
    obtain ⟨θ, is, e⟩ : ∃ θ, q.RepresentsFunction (σ.x θ) ∧ σ.value D q = σ.χ θ := by
      rw [c.charts, Γ.charts] at m
      obtain ⟨_, i⟩ := q; obtain ⟨j, (rfl : (c.frac j).1 = _)⟩ | ⟨j, (rfl : (Γ.frac j).1 = _)⟩ := m
      exacts [σ.value_pencil (c.pencil j) (regular j) i, σ.value_pencil (Γ.pencil j).1 (Γ.pencil j).2 i]
    rw [e]; exact σ.ratio_of_is is
  case has =>
    refine (parts p).2 ▸ Γ.has (inv.mono Set.subset_union_right) (fun j i m => x (.inr (Γ.charts.ge ⟨j, rfl⟩)) (by rwa [value])) fun j =>
      y ?_ (by rw [(Γ.wall j).1.deg, ← eq]; exact Γ.small (.inr j))
    obtain ⟨θ, w, m⟩ := Γ.dead j
    simpa only [ActsByAnnihilator, rays.1] using w.dead (k := L.fits) m
  case comm =>
    rw [Ray.strips, ← QuaternionForms.moveHom_apply, map_add]
    refine .add_right (comm i _ _ _ ?_) (comm i _ _ _ ?_) <;> exact sub_mem (cellOf_mem f _ _ _) (cellOf_mem f _ _ _)
  suffices h : Under 0 ⟨(near p).D, 0, fun _ => (near p).D.isTest_zero⟩ ⟨(far p).D, 0, fun _ => (far p).D.isTest_zero⟩ ((X'.self.all.cox H').form g) (c.D.charts ∪ Γ.S.charts) from
    { h with tiny := tiny.1, close := fun 𝒱 Y x inv y => sums.deg p ▸ close p 𝒱 Y x y (by
      rw [← (parts p).2, ← sums.deg p]; exact Lift.Wider.Bridge.charge_far (s := (h.localClassOfGlobalPart 𝒱).toLocalClassWithCharts) ((h.localClassOfGlobalPart 𝒱).inv_charts inv y)) }
  refine .of_pencils all ?_ (show (far p).D.h = (near p).D.h + g by rw [(parts p).2, sums.deg, eq]) flat (by simp [parts p]) sub 
    (fun j => by dsimp only; rw [(parts p).2]; exact (narrow j).of_le Γ.S.ample.nef (inv_anti₀ Lift.huge_pos big))
    ⟨le_rfl, (inv_pos.2 Lift.huge_pos).le⟩ (by simp) fun 𝒱 Y inv has => Set.forall_mem_range.2 ?_ <;> rintro (j | j | j)
  · exact ⟨_, σ.unit ((c.k : ℚ)⁻¹ • φ j : σ.Ω), ⟨_, by simpa [σ.ord_smul, all] using c.pencil j⟩, fun k => ⟨_, σ.isMonomial_roots id _ k⟩⟩
  · exact ⟨_, σ.unit _, ⟨_, (Γ.pencil j).1⟩, fun k => ⟨_, σ.isMonomial_roots id _ k⟩⟩
  · obtain ⟨θ, ⟨w, is⟩, -⟩ := Γ.dead j
    obtain ⟨v, x, y⟩ := f.new 0 w
    refine ⟨_, sub_mem (σ.unit _) (by convert X'.unit 0 v; simp [f.val, x, y]), ⟨_, is⟩, fun k => ⟨σ.x ((k : ℚ)⁻¹ • θ) * f.unit ((k : ℚ)⁻¹ • w), ?_⟩⟩
    simpa [σ.ord_smul, smul_sub, smul_sum, mul_smul] using σ.isMonomial_wall ((k : ℚ)⁻¹ • θ) ((k : ℚ)⁻¹ • w)
  · exact inv _ (.inl (c.charts.ge ⟨j, rfl⟩))
  · exact inv _ (.inr (Γ.charts.ge ⟨j, rfl⟩))
  obtain ⟨θ, ⟨w, is⟩, -⟩ := Γ.dead j
  refine Wide.isIso_of_kills (Γ.wall j).1 fun i => (is.other i).symm.imp (fun e => Grand.GradedComplexes.form_ext ((Γ.wall j).1.deg i) ?_) fun e => ?_
  swap; · rw [e]; exact (Lift.kills_iff (f := 𝟙 Y)).2 ((Category.id_comp _).trans (has.kill _ ((parts p).2 ▸ Γ.kill j)))
  exact e.2.2.2.trans ((Line.form_x e.1).symm.trans (congrArg Axes.Form.x e.2.1.symm))

end FormsAsCovers.Summit.Far.Line
