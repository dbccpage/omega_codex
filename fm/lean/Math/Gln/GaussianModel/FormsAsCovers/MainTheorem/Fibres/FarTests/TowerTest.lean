import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CoarseCovers

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Real (exp)
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss IsFinite)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

theorem integral_onto {Y Z : Flow} (p : GaussianFoundations.Motives.Onto Z Y) {Ψ : Y → ℝ} (c : Continuous Ψ) (k : HasCompactSupport Ψ) : ∫ z, Ψ (p.hom z) = ∫ y, Ψ y := by
  obtain ⟨r, h⟩ := exists_ratio p
  let b : ContDiffBump (0 : ℝ) := default
  have one (Y : Flow) : ∫ y, b (Y.pos y) = ∫ t, b t := by
    rw [← Y.measurePreserving_pos.map_eq, integral_map Y.continuous_pos.aemeasurable b.continuous.aestronglyMeasurable]
  have := h (Ψ := fun y => b (Y.pos y)) (b.continuous.comp Y.continuous_pos)
    (.intro (Y.isProperMap_pos.isCompact_preimage b.hasCompactSupport) fun _ => image_eq_zero_of_notMem_tsupport)
  simp only [p.pos_hom, one] at this
  rw [h c k, (right_eq_mul₀ b.integral_pos.ne').1 this, one_mul]

variable {L : Lin} [World L] [Arith L] {n N d : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero d] [IsPrincipalIdealRing (𝓞 (Fld n))]
  [IsGauss (Fld n)] {Z : Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))}
  {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {h : Recurrence (Fld n)}

def _root_.FormsAsCovers.Summit.LieCover.onto (C : LieCover Λ) : GaussianFoundations.Motives.Onto (flow Λ) (flow C.labels) :=
  ⟨C.q, let ⟨p, e⟩ := FormsAsCovers.Cover.Eqns.exists_onto C.restricts; e ▸ p.surjective, C.restricts.pos⟩

variable (Fr S pr) in
structure TowerBands where
  C : ℕ → LieCover Λ
  X (j) : Cover.Bands (n := Graph.base n) (C j).R (C j).labels S ((C j).q ∘ Fr) fun p => (pr p).det
  legs (j) : (X j).legs.Nonempty
  real (j t) : (C j).q ((flow Λ).real t) = Flow.real _ t
  lift {i θ} : Cover.Early (-1) θ → ∀ᶠ j in atTop, ∃ θ', Cover.Early (-1) θ' ∧ θ' ∘ (C j).q = θ ∘ (C i).q ∧
    ∀ (t : ℤ) p, IsFinite (pr p).det → (X j).order p (Flow.shift _ (Flow.real _ t) θ') = (X i).order p (Flow.shift _ (Flow.real _ t) θ)

namespace TowerBands
variable (B : TowerBands Fr S pr) {K : FactorListData P n}

variable (N d φ h K) in
def gives : Submodule ℝ ((ℕ → PolarisedTester P) × (flow Λ → ℝ)) where
  carrier := {x | (Continuous x.2 ∧ HasCompactSupport x.2) ∧ ∀ᶠ j in atTop, ∀ L, ∃ Ψ, (x.1 L, Ψ) ∈ integrals (n := n) N d φ (B.X j).base K.forms K.lines ∧
    ∀ g, h.Holds ((B.C j).q ∘ Fr) g → ∫ z, Ψ z * g z = ∫ z, x.2 z * g ((B.C j).q z)}
  zero_mem' := ⟨⟨continuous_const, .zero⟩, .of_forall fun _ _ => ⟨0, zero_mem _, by simp⟩⟩
  add_mem' a b := ⟨⟨a.1.1.add b.1.1, a.1.2.add b.1.2⟩, (a.2.and b.2).mono fun j k L => by
    obtain ⟨⟨_, p, x⟩, _, q, y⟩ := And.intro (k.1 L) (k.2 L)
    have add {Y : Flow} {u v g : Y → ℝ} (a : Continuous u ∧ HasCompactSupport u) (b : Continuous v ∧ HasCompactSupport v) (c : Continuous g) :
        ∫ z, (u + v) z * g z = (∫ z, u z * g z) + ∫ z, v z * g z := by
      simpa [add_mul] using integral_add ((a.1.mul c).integrable_of_hasCompactSupport (μ := volume) a.2.mul_right) ((b.1.mul c).integrable_of_hasCompactSupport b.2.mul_right)
    exact ⟨_, add_mem p q, fun g s => (add p.1 q.1 s.1).trans ((congrArg₂ _ (x g s) (y g s)).trans (add a.1 b.1 (s.1.comp (B.C j).q.2)).symm)⟩⟩
  smul_mem' c _ a := ⟨⟨a.1.1.const_smul c, compact_smul a.1.2 c⟩, a.2.mono fun _ k L => let ⟨Ψ, p, x⟩ := k L
    ⟨c • Ψ, Submodule.smul_mem _ c p, fun g s => by simpa [mul_assoc, integral_const_mul] using congrArg (c * ·) (x g s)⟩⟩

variable {B}

theorem gives_congr {x ψ} (m : x ∈ B.gives N d φ h K) (c : Continuous ψ) (k : HasCompactSupport ψ) (e : ∀ g, h.Holds Fr g → ∫ z, x.2 z * g z = ∫ z, ψ z * g z) :
    (x.1, ψ) ∈ B.gives N d φ h K :=
  ⟨⟨c, k⟩, m.2.mono fun j a L => (a L).imp fun _ => .imp_right fun b g s => (b g s).trans (e _ ((holds_onto h (B.C j).onto.surjective).2 s))⟩

variable {w : Weights} (recovers : ∀ f, h.Holds Fr f → w.Recovers f)
include recovers

theorem filtered_gives {t : ℕ → PolarisedTester P} {ψ} (each : ∀ᶠ j in atTop, ∃ Ψ, Ψ ∘ (B.C j).q = ψ ∧
    ∀ i : ℕ, (t i, Flow.shift _ (Flow.real _ i) Ψ) ∈ integrals (n := n) N d φ (B.X j).base K.forms K.lines) : (fun L => filtered w t (2 * L), ψ) ∈ B.gives N d φ h K := by
  have zero (Y : Flow) (Ψ : Y → ℝ) : Y.shift (Y.real (0 : ℕ)) Ψ = Ψ := funext fun _ => congrArg Ψ (by simp)
  refine ⟨?_, each.mono fun j ⟨Ψ, e, m⟩ L => ⟨_, filtered_mem m w _, fun g s => ?_⟩⟩
  · obtain ⟨j, Ψ, rfl, m⟩ := each.exists
    have := (m 0).1
    rw [zero] at this
    exact ⟨this.1.comp (B.C j).q.2, compact_comp (B.C j).onto this.2⟩
  have := (m 0).1
  rw [zero] at this
  have r : w.Recovers g := fun L => (B.C j).onto.surjective.forall.2 fun σ => by
    simpa [LieCover.onto, B.real] using recovers _ ((holds_onto h (B.C j).onto.surjective).2 s) L σ
  rw [r.integral_far s.1 this.1 this.2, ← e]
  exact (integral_onto (B.C j).onto (this.1.mul s.1) this.2.mul_right).symm

variable {R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S} (suits : R.Suits N φ K ρ)
include suits

theorem plain_gives (y : ℝ) : (fun L => filtered w (R.plain (K.test d) <| y + ·) (2 * L),
    fun z => (fdeg n : ℝ)⁻¹ * R.window (K.forms.length * ((frank n - 1) / 2) + 1) ((flow Λ).pos z - y)) ∈ B.gives N d φ h K :=
  filtered_gives recovers <| .of_forall fun j => ⟨fun z => (fdeg n : ℝ)⁻¹ * R.window (K.forms.length * ((frank n - 1) / 2) + 1) (Flow.pos _ z - y),
    by simp [Function.comp_def, (B.C j).restricts.pos], fun i => integrals_congr (suits.plain_mem (B.X j) (B.legs j).to_subtype.some (y + i)) fun (z : flow (B.C j).labels) =>
      congrArg (_ * R.window _ ·) (show Flow.pos _ (z * (Flow.real _ i)⁻¹) - y = Flow.pos _ z - (y + i) by simp; ring)⟩

theorem signed_gives {i} {x : (flow (B.C i).labels → ℝ) × (ℤ → P → ℝ)} (early : Cover.Early (-1) x.1)
    (unit : ∀ t : ℤ, x.2 t ∈ units P ∧ ∀ p, IsFinite (pr p).det → (B.X i).order p (Flow.shift _ (Flow.real _ t) x.1) = x.2 t p) (y : ℝ) : ∀ᶠ ε in 𝓝[>] 0,
    (fun L => filtered w (R.signed y x.2 (K.test d) ε) (2 * L), fun z => x.1 ((B.C i).q z) * R.window (K.forms.length * ((frank n - 1) / 2)) ((flow Λ).pos z - y)) ∈
      B.gives N d φ h K := by
  obtain ⟨M, _, le⟩ := mild_bounded early.2
  have : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  filter_upwards [Ioc_mem_nhdsGT (show 0 < exp (-1) / fdeg n / M by positivity)] with ε ⟨pos, small⟩
  refine filtered_gives recovers <| (B.lift early).mono fun j ⟨θ, early, eq, order⟩ => ⟨fun z => θ z * R.window (K.forms.length * ((frank n - 1) / 2)) (Flow.pos _ z - y),
    funext fun z => congrArg₂ (fun a b => a * R.window _ (b - y)) (congrFun eq z) ((B.C j).restricts.pos z), suits.signed_mem (B.X j) (B.legs j).to_subtype.some (x := (θ, x.2)) early
      (fun t => ⟨(unit t).1, fun p f => (order t p f).trans ((unit t).2 p f)⟩) y pos ((B.C j).onto.surjective.forall.2 fun z => ?_)⟩
  exact (mul_le_mul_of_nonneg_left ((congrArg abs (congrFun eq z)).trans_le (le _)) pos.le).trans ((le_div_iff₀ ‹_›).1 small)

omit recovers suits

variable (B R h) in
theorem exists_thetas (frob : AreFrobenius Λ Fr) {y : ℝ} (near : |y| ≤ 1 / 2) (e i) : ∃ (m : ℕ) (x : Fin m → thetas (B.X i).toGraphs), ∀ {ψ : _ → ℝ}, Continuous ψ →
    HasCompactSupport ψ → ∃ a : Fin m → ℝ, ∀ g, h.Holds Fr g → ∑ l, a l * ∫ z, (x l).1.1 ((B.C i).q z) * R.window e ((flow Λ).pos z - y) * g z = ∫ z, ψ ((B.C i).q z) * g z := by
  have cheb := FormsAsCovers.Cover.Eqns.isChebotarev_onto frob.isChebotarev (B.C i).onto
  have lie := lie_flow (B.C i).labels (B.C i).lie
  have : FiniteDimensional ℝ (h.solutions ((B.C i).q ∘ Fr)) := h.finiteDimensional_solutions cheb lie
  let b := Module.finBasis ℝ (h.solutions ((B.C i).q ∘ Fr))
  choose x mem eq using fun l => R.exists_theta (B.X i).toGraphs h cheb lie near e (b.coord l)
  refine ⟨_, fun l => ⟨x l, mem l⟩, fun {ψ} c k => ⟨fun l => ∫ z, ψ z * (b l).1 z, fun g s => ?_⟩⟩
  obtain ⟨f, holds, mean⟩ := exists_mean (B.C i).onto s
  replace mean {Ψ} (c : Continuous Ψ) (k) := (mean c k).trans (integral_onto (B.C i).onto (c.mul holds.1) k.mul_right)
  have each (l) := (mean ((of_thetas (mem l)).1.1.mul ((R.continuous_window e).comp ((Flow.continuous_pos _).sub (continuous_const (y := y)))))
    (R.compact_window e y _)).trans (eq l f holds)
  simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, (B.C i).onto.pos_hom] at each
  refine (Finset.sum_congr rfl fun l _ => congrArg _ (each l)).trans (.trans ?_ (mean c k).symm)
  simp only [← integral_mul_const]
  refine (integral_finsetSum _ fun l _ => ((c.mul (b l).2.1).integrable_of_hasCompactSupport k.mul_right).mul_const _).symm.trans ?_
  refine congrArg _ (funext fun z => .trans ?_ (congrArg (ψ z * ·.1 z) (b.sum_repr ⟨f, holds⟩)))
  simp [-Module.Basis.sum_repr, Finset.mul_sum, mul_assoc, mul_comm ((b _).1 z)]

end TowerBands
end FormsAsCovers.Summit.Fibres
