import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.LocalParameters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.LegendreRelation
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open ResidueDiscFormalGroup
open WeilPairingLegendre (der)
variable {J : Type} [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {Y : Set (J → ℂ)} {x v w : J → ℂ} {F G : (J → ℂ) → ℂ} {H : Matrix J J ℂ}

variable (ι L Y) in
def FinMod [Gd ι L] : Prop := ∃ s : Finset Y, ∀ y ∈ Y, ∃ x ∈ s, y - x ∈ conn ι L

theorem glue [Gd ι L] (gd : Model.IsGood ι L) (f : FinMod ι L Y) (P : Chart ι L → Prop) (h : ∀ y ∈ Y, ∃ c, y ∈ c.tube ∧ P c) :
    ∃ d : Chart ι L, Y ⊆ d.tube ∧ (∀ z ∈ d.gen, ∃ c, P c ∧ z ∈ c.gen) ∧ (∀ z ∈ d.tube, ∃ c, P c ∧ z ∈ c.tube) ∧
      ∀ G, (∀ c, P c → Den c G) → Den d G := by
  classical
  obtain ⟨s, hs⟩ := f
  choose c mem hP using fun y : Y => h y y.2
  obtain ⟨c₀, -⟩ := exists_tube ι (zero_tors (L := L))
  have pol (s : Finset Y) : IsPol L (∑ y ∈ s, (c y).H + c₀.H) := by
    induction s using Finset.cons_induction with
    | empty => simpa using c₀.pol
    | cons y s _ ih => rw [Finset.sum_cons, add_assoc]; exact (c y).pol.add ih
  obtain ⟨H, hH⟩ : ∃ H, H = 2 • (∑ y ∈ s, (c y).H + c₀.H) := ⟨_, rfl⟩
  obtain ⟨red, hr⟩ := (Subtype.val_injective (p := (· ∈ complexPadicIntegers ι))).surjective_comp_right (algebraMap (complexPadicIntegers ι) (Model.Res ι))
  replace hr (a : complexPadicIntegers ι) : red a = algebraMap _ _ a := congrFun hr a
  obtain ⟨θ, ⟨i, h1, h2, h3⟩, u⟩ := Model.avoid (ι := ι) (Q := s) (fun θ => IsInt ι L H θ ∧ (∀ z, (∀ c, P c → z ∉ c.gen) → θ z = 0) ∧
      (∀ z ∈ tors L, (∀ c, P c → z ∉ c.tube) → ‖ι (normalisedValue H θ z)‖ < 1) ∧ ∀ G, (∀ c, P c → Den c G) → IsInt ι L H (G * θ))
    (fun y θ => red (normalisedValue H θ y.1.1)) (by simp [Model.isInt_zero, normalisedValue]) (by
      rintro f g a ⟨f0, f1, f2, f3⟩ ⟨g0, g1, g2, g3⟩
      simp only [normalizedValue_add_apply, normalisedValue_smul]
      refine ⟨⟨f0.add (g0.smul a.2), fun z h => by simp [f1 z h, g1 z h], fun z t h => add_lt (f2 z t h) ((mul_le a.2).trans_lt (g2 z t h)),
        fun G h => by rw [mul_add, mul_smul_comm]; exact (f3 G h).add ((g3 G h).smul a.2)⟩, fun y => ?_⟩
      rw [hr ⟨_, f0.le _ (mem y).1⟩, hr ⟨_, g0.le _ (mem y).1⟩, ← map_mul, ← map_add, ← hr]; rfl) fun y => by
      obtain ⟨g, gi, gu⟩ := gd.unit (pol (s.erase y)) (mem y).1
      let d := (cpow (c y) 1).mul ⟨_, g, (pol _).nsmul two_ne_zero, gi⟩
      have m : y.1.1 ∈ d.tube := by rw [Chart.tube_mul, tube_cpow]; exact ⟨mem y, (mem y).1, gu⟩
      rw [show H = d.H by rw [hH, ← s.add_sum_erase _ y.2, add_assoc, smul_add]; rfl]
      refine ⟨d.θ, ⟨d.int, fun z h => by_contra fun n : z ∈ d.gen => h _ (hP y) ?_, fun z t h => (d.int.le z t).lt_of_ne fun e => h _ (hP y) ?_,
        fun G h => ((h _ (hP y)).power 1).left _⟩, (hr ⟨_, m.2.le⟩).trans_ne (Model.res_ne_zero.2 m.2)⟩
      · rw [Chart.gen_mul, gen_cpow] at n; exact n.1
      · have n : z ∈ d.tube := ⟨t, e⟩
        rw [Chart.tube_mul, tube_cpow] at n; exact n.1
  refine ⟨⟨H, θ, hH ▸ (pol s).nsmul two_ne_zero, i⟩, fun y hy => ?_, fun z h => by by_contra! n; exact h (h1 z n),
    fun z h => by by_contra! n; exact (h2 z h.1 n).ne h.2, h3⟩
  obtain ⟨x, hx, e⟩ := hs y hy
  rw [← add_sub_cancel x.1 y]
  exact add_tube ⟨(mem x).1, Model.res_ne_zero.1 ((hr ⟨_, i.le _ (mem x).1⟩).symm.trans_ne (u ⟨x, hx⟩))⟩ e

theorem unit_chart (h : At ι L x G) (u : ‖ι (G x)‖ = 1) : ∃ c : Chart ι L, x ∈ c.tube ∧ (∀ z ∈ c.gen, G z ≠ 0) ∧ ∀ z ∈ c.tube, ‖ι (G z)‖ = 1 := by
  obtain ⟨c, m, d⟩ := h.ex
  use c.mul d.chart
  rw [Chart.tube_mul, Chart.gen_mul]
  exact ⟨⟨m, d.mem_tube m u⟩, fun z h => (d.mem_gen.1 h.2).1, fun z h => by simpa [Den.chart, normalizedValue_fun_mul, h.1.2] using h.2.2⟩

theorem cuts [Gd ι L] (gd : Model.IsGood ι L) (f : FinMod ι L Y) {a : J → (J → ℂ) → ℂ} (h : ∀ j, ∀ y ∈ Y, At ι L y (a j)) (hx : x ∈ Y)
    (tx : x ∈ tors L) (z : ∀ j, a j x = 0) (hj : vol ι L ≤ ‖ι (jac fun j z => a j (z + x))‖) (u : ∀ y ∈ Y, y - x ∉ conn ι L → ∃ j, ‖ι (a j y)‖ = 1) :
    ∃ c : Chart ι L, Y ⊆ c.tube ∧ (∀ z ∈ c.gen, (∀ j, a j z = 0) → z - x ∈ L) ∧ ∀ z ∈ c.tube, (∀ j, ‖ι (a j z)‖ < 1) → z - x ∈ conn ι L := by
  refine (glue gd f (fun c => (∀ z ∈ c.gen, (∀ j, a j z = 0) → z - x ∈ L) ∧ ∀ z ∈ c.tube, (∀ j, ‖ι (a j z)‖ < 1) → z - x ∈ conn ι L) fun y hy => ?_).imp
    fun c ⟨c1, c2, c3, _⟩ => ⟨c1, fun z h => let ⟨_, a, b⟩ := c2 z h; a.1 z b, fun z h => let ⟨_, a, b⟩ := c3 z h; a.2 z b⟩
  by_cases e : y - x ∈ conn ι L; swap
  · obtain ⟨j, u⟩ := u y hy e
    obtain ⟨c, c1, c2, c3⟩ := unit_chart (h j y hy) u
    exact ⟨c, c1, fun z m e => (c2 z m (e j)).elim, fun z m e => ((e j).ne (c3 z m)).elim⟩
  obtain ⟨g, g1, g2, g3⟩ := (par ι L).matrix fun j => (h j x hx).zero
  rw [g3, map_mul, norm_mul] at hj
  obtain ⟨c, c1, c2, c3⟩ := unit_chart (at_det g1) ((at_det g1).le.antisymm ((le_mul_iff_one_le_left vol_pos).1 hj))
  have adj (i j) : At ι L 0 fun z => (g z).adjugate i j := by
    simp only [adjugate_apply]
    refine at_det fun a b => ?_
    simp only [updateRow_apply, Pi.single_apply]; split_ifs
    exacts [at_const zero_tors (by simp), at_const zero_tors (by simp), g1 a b]
  obtain ⟨d, d1, d2⟩ := exists_chart_tube_subset_of_mem_zar zero_tors (eventually_all.2 fun i => eventually_all.2 fun j => (adj i j).ev)
  obtain ⟨b, b1, b2⟩ := (par ι L).disc
  obtain ⟨q, q1, q2, -⟩ := Model.exists_translate (c.mul (d.mul b)) (neg_mem_tors tx)
  simp only [Chart.gen_mul, Chart.tube_mul, ← sub_eq_add_neg] at q1 q2
  have key (y i) : (g (y - x)).det * (par ι L).t i (y - x) = ∑ j, (g (y - x)).adjugate i j * a j y := by
    have := congrArg (fun v => ((g (y - x)).adjugate *ᵥ v) i) (g2 (y - x))
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, sub_add_cancel, zero_add, z, sub_zero] at this
    exact this
  refine ⟨q, add_sub_cancel x y ▸ add_tube ((q2 x).2 (by rw [sub_self]; exact ⟨c1, d1, b1⟩)) e,
    fun y m e => (par ι L).zeros _ fun i => by simpa [e, c2 _ ((q1 y).1 m).1] using key y i, fun y m e => ?_⟩
  rw [q2] at m
  refine b2 _ m.2.2 fun i => ?_
  have := sum_lt (s := .univ) fun j _ => (mul_le (d2 m.2.1 i j).le).trans_lt (e j)
  rwa [← key, map_mul, norm_mul, c3 _ m.1, one_mul] at this

theorem per_der (h : Per L G) (v) : Per L (der v G) := fun z l hl => by
  rw [der, ← fderiv_comp_add_right, funext fun z => h z l hl]

theorem at_der [Gd ι L] (b : ∀ y, At ι L y G → ‖ι (der v G y)‖ ≤ 1) (h : At ι L x G) : At ι L x (der v G) :=
  let ⟨c, m, d⟩ := h.ex
  at_of_fn ((facts ι L).fn c (WeilPairingLegendre.reg_der d.isFn.isReg c.isAff.isOpen v) fun y hy => b y ⟨h.per, c, hy, d⟩) m (per_der h.per v)

def hess (v w : J → ℂ) (F G : (J → ℂ) → ℂ) : (J → ℂ) → ℂ := der w (der v F) * G + F * der w (der v G) - der v F * der w G - der w F * der v G

theorem hess_mem (f : F ∈ theta L H) (g : G ∈ theta L H) : hess v w F G ∈ theta L (H + H) := by
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · have f1 := WeilPairingLegendre.analyticAt_directionalDeriv₃ (f.1 z)
    have g1 := WeilPairingLegendre.analyticAt_directionalDeriv₃ (g.1 z)
    exact ((((WeilPairingLegendre.analyticAt_directionalDeriv₃ (f1 v) w).mul (g.1 z)).add ((f.1 z).mul (WeilPairingLegendre.analyticAt_directionalDeriv₃ (g1 v) w))).sub ((f1 v).mul (g1 w))).sub ((f1 w).mul (g1 v))
  have two {F} (f : F ∈ theta L H) (z) :
      shift H a (der w (der v F)) z = der w (der v F) z + π * herm H v a * der w F z + π * herm H w a * shift H a (der v F) z := by
    rw [← sub_eq_iff_eq_add, ← WeilPairingLegendre.der_shift fun z => WeilPairingLegendre.analyticAt_directionalDeriv₃ (f.1 z) v, WeilPairingLegendre.shift_der f ha]
    exact (WeilPairingLegendre.line ((WeilPairingLegendre.analyticAt_directionalDeriv₃ (f.1 z) v).add (analyticAt_const.mul (f.1 z))) w).unique
      ((WeilPairingLegendre.line (WeilPairingLegendre.analyticAt_directionalDeriv₃ (f.1 z) v) w).add ((WeilPairingLegendre.line (f.1 z) w).const_mul (π * herm H v a)))
  ext z
  simp only [hess, map_add, map_sub, shift_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, two f, two g, f.2 a ha, g.2 a ha, WeilPairingLegendre.shift_der f ha, WeilPairingLegendre.shift_der g ha,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem hess_int (gd : Model.IsGood ι L) (h : IsPol L H) (v w) :
    ∀ᶠ N : ℕ in atTop, ∀ F, IsInt ι L H F → IsInt ι L (H + H) ((p : ℂ) ^ N • hess v w F F) := by
  obtain ⟨r, x, b, tx, ib, e⟩ := gd.basis h
  filter_upwards [eventually_all.2 fun i : _ × _ => gd.scale (h.add h) (hess_mem (v := v) (w := w) (ib i.1).mem (ib i.2).mem)] with N hN F f
  obtain ⟨c, hc, rfl⟩ : ∃ c : Fin r → ℂ, (∀ i, ‖ι (c i)‖ ≤ 1) ∧ F = ∑ i, c i • b i := ⟨_, fun i => f.le _ (tx i), e F f.mem⟩
  have lin {b : Fin r → (J → ℂ) → ℂ} (an : ∀ i z, AnalyticAt ℂ (b i) z) (v) : der v (∑ i, c i • b i) = ∑ i, c i • der v (b i) := by
    ext z; simp [der, (HasFDerivAt.sum (u := .univ) fun i _ => (an i z).differentiableAt.hasFDerivAt.const_smul (c i)).fderiv]
  convert int_sum (s := .univ) fun i _ => int_sum (s := .univ) fun j _ => ((hN (i, j)).smul (hc i)).smul (hc j) using 1
  simp only [hess, lin fun i => (ib i).mem.1, lin fun i z => WeilPairingLegendre.analyticAt_directionalDeriv₃ ((ib i).mem.1 z) v, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.smul_sum, smul_mul_smul_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by module

end ArtinSoluble.Z.K.Katz
