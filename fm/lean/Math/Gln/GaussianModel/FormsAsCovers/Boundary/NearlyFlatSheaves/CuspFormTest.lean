import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Main

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Global Filter NumberField
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (graph band IsChains)
open scoped ContDiff
variable {n m N : ℕ} {P : Type} [Divisors P] [HasField n] {t : AdelicVector n}

def NearlyVanishesAt (c : P → Chain n) (τ β κ : P → ℝ) (t : AdelicVector n) (test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Prop := ∀ w > 0, ∀ (r n₀ k : ℕ) [NeZero r],
  ∃ s ∈ (allPlaces P).rich, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    {𝔸 : Axes 𝒜 r} [Module ℝ G] (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀), (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], K.sheaves reg R ∈ s) →
    ∀ ε > 0, ∃ m u, Acts K u ∧ (∀ᶠ φ in Tower.bumps (Grand.adelicCoordinates n t), k • halves c w φ ≤ u) ∧
      Nearly (eqn K τ) (K.toTest reg β test).t (eqn K (fibres c m)) ε fun X => Kills (eqn K u) (𝟙 X) ∧ Avoids (eqn K κ) X

theorem OnFormal.fadesAt {Λ ι L : Type} [PseudoMetricSpace Λ] {k c τ β κ H j S f a} {Y : Space P} {A : Atlas Y k Λ ι L} {R : A.Net} (same : Y = allPlaces P)
    (van : OnFormal c τ β t fun T => R.test T f β) (h : Places c τ β κ) (nz : t ≠ 0) (bd : R.Bounded H j) (adm : A.Admits S β a)
    (cv : Y.ConvexOn {p | 0 < β p} (-β)) (rapid : R.Rapid S f) : NearlyVanishesAt c τ β κ t fun T => R.test T f β := by
  subst same
  intro w pos r n₀ k _
  obtain ⟨d, E, le⟩ := R.exists_bound bd (Cox.const r n₀)
  obtain ⟨K, dec⟩ := rapid.decays d
  exact van.nearly h nz pos (isSteady_net R bd adm cv rapid) r n₀ k bd.convex (norm := fun ρ => E * ρ ^ d * K * 1)
    ((le adm cv rapid.1 rapid.2 dec).mono fun T le e ρ χ one nef x => (le e ρ 1 χ one nef x).2)

variable [NeZero n] [NeZero m] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)]
  [IsPrincipalIdealRing (𝓞 (Fld m))] {Ω : Set P} [Divisors Ω] {c : P → Chain n} {d : P → Chain m} {ψ χ : ℝ → ℝ} {ρ : ℝ}

variable (Ω c d) in
structure AreFinite (J : Set ℝ) : Prop where
  same : space Ω = allPlaces Ω
  chains : IsChains fun p : Ω => c p
  dets : IsChains d ∧ IsChains fun p : Ω => d p
  finite : ∀ p ∈ Ω, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)
  tropical : ∀ p ∈ Ω, Tube.Tropical (c p) (graph (d p))
  whole : ∀ p ∈ Ω, Bars.Whole (c p)
  lower : ∃ a : GL (Fin n) ℚ, (∀ i j, Bars.block i ≠ Bars.block j → a i j = 0) ∧ ∀ g, -Change.detPos g ∈ J → ∃ ε > 0, ∃ R, ∀ p ∈ Ω, ∀ x,
    Bars.Long ((Grand.𝔸.ratGL a * Grand.resGL n g) • c p) ε 2 x → x ≤ R * thetaProfileValue d p

theorem cusp_fades (h : AreFinite Ω c d (tsupport χ)) (K : Charts Ω c (fun p => graph (d p)) N) (pos : 0 < ρ) (small : max K.δ K.ε ≤ FinitePlaceVanishing.radius n pos)
    {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} (cusp : Grand.Cusp.IsCusp φ) (tame : Tests.Cusp.IsTame N φ) (lχ : LocallyLipschitz χ) (sχ : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ ψ)
    (sψ : HasCompactSupport ψ) (nonneg : 0 ≤ ψ) (one : ψ ≤ 1) (le : ψ ≤ Graph.GraphBandOrders.profile m)
    (inside : ∀ s ∈ Metric.cthickening (2 * ρ) (tsupport χ), 0 < ψ s ∧ ∀ σ, ψ σ ≠ 0 → |σ - s| < Real.log 2) (nz : t ≠ 0) :
    NearlyVanishesAt (fun p : Ω => c p) (thetaProfileValue (d ·)) (strict N Ω c d ψ) (edge N (c ·) (d ·) ψ) t fun T => K.net.test T (Tests.Cusp.weight N φ (χ ·)) (strict N Ω c d ψ) := by
  have fin (p) (m : p ∈ Ω) : (d p).z = 0 ∨ (d p).mirror.z = 0 := .inl (h.finite p m).2.1
  have pl := places h.chains h.dets.2 (fun p => (h.finite p p.2).1) (fun p => (h.finite p p.2).2) (fun p => h.tropical p p.2) (NeZero.ne N) smooth sψ nonneg le
  refine OnFormal.fadesAt h.same (fun ι F _ S A chain band on => ?_) pl nz K.net_bounded.choose_spec.choose_spec
    (K.admits h.dets.1 fin h.tropical smooth sψ one fun s m => (inside s (Metric.self_subset_cthickening _ m)).2) (strict_concave K.units h.dets.1 fin smooth sψ).2
    (tame.rapid K (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp lχ) (sχ.comp_left rfl) fun _ ne => subset_tsupport _ (by simpa using ne))
  have e (p : Ω) : S.chain p = c p := congrFun chain p
  refine FinitePlaceVanishing.far_vanishes (t := t) h.same K pos small h.dets.1 fin h.tropical cusp tame lχ sχ smooth sψ one inside A e
    ⟨_, S.nonempty.some_mem, 1, 0, .zero, fun p => .inr ⟨_, Multiset.mem_singleton_self _, ?_⟩⟩
    ⟨nz, chain ▸ pl.units, chain ▸ pl.fixed, fun p => e p ▸ h.whole p p.2, fun p => e p ▸ (h.finite p p.2).1, on, h.lower.imp fun a => .imp_right fun low g m => ?_⟩
  · rw [one_smul, add_zero, band]; exact (abs_of_nonneg (pl.strict.2.1 p)).trans_le (pl.strict.2.2 p)
  obtain ⟨ε, q, R, low⟩ := low g m
  exact ⟨ε, q, 2, two_ne_zero, R, 0, .zero, fun p => by simpa only [e, band, Pi.zero_apply, add_zero] using! low p p.2⟩

end FormsAsCovers.Boundary.Flat
