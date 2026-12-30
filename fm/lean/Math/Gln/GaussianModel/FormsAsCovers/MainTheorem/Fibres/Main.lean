import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Density
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs
import Gln.GaussianModel.FormsAsCovers.Cover.Main
import Gln.GaussianModel.FormsAsCovers.Cover.Base.Degrees

noncomputable section
namespace FormsAsCovers.Summit
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField MeasureTheory Fibres
open Grand (HasField Fld frank Arith thetaCode Chain)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)
open GaussianFoundations.Integers (Realisation)

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods Cox in
theorem Fibres.exists_summands (d : ℕ) [NeZero d] : ∃ ρ ≥ 0, ∀ {P : Type} {T : Sheaves P}, IsTrue d T → HasSummands T ρ := by
  obtain ⟨c, pos, h⟩ := exists_mild d 0
  refine ⟨c * c, by positivity, ?_⟩
  rintro P _ ⟨_, _, _, F, H, R, _, _, _, rfl⟩
  obtain ⟨σ, -, le⟩ := h (F.regular H) R
  generalize F.cox H = K
  refine ⟨by positivity, fun {D M} d k => ?_⟩
  induction M using IsomorphismClass.ind with | _ X =>
  obtain ⟨g, p, rfl⟩ := K.of_eff d
  have k : Kills (K.form g) (𝟙 ((tw (-g)).obj X).obj) := kills_twist_obj.2 ((K.killed_ord p).1 k)
  obtain ⟨v, hv⟩ := (RamanujanBound.Descent.tri_cone _).desc (𝟙 _) ((Category.comp_id _).trans (kills_id.1 k))
  let s : Retract ((tw g).obj ((tw (-g)).obj X)) (Mods.res (K.form g) ((tw (-g)).obj X)) :=
    ⟨ObjectProperty.homMk (RamanujanBound.Descent.toCone _), ObjectProperty.homMk v, ObjectProperty.hom_ext _ hv⟩
  rw [Cox.cone_eq]
  change (ob X).mass ≤ c * c * (ob _).mass
  grw [mass_isoClass, mass_isoClass, (le X).2, σ.mass_retract ((twAdd X rfl ≪≫ twZero _ (neg_add_cancel g)).symm.retract.trans s), (le _).1, mul_assoc]

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {P : Type} [Divisors P]

theorem Fibres.isFlat_pole {c : P → Chain n} (f : ∀ p, (c p).IsFixed) (u : ∀ b, (fun p => (c p).fieldAnomaly b) ∈ units P) {r : ℝ} (pos : 0 < r) :
    IsFlat (total P) (fun p => (c p).z / r) fun p => (c p).z / r := by
  obtain ⟨p⟩ := Divisors.nonempty P
  obtain ⟨a, -, b⟩ := Plain.leg_convex f u (c p).prime
  have : (0 : ℝ) < Module.finrank ℚ (Fld n) := mod_cast Module.finrank_pos
  replace a := Submodule.smul_mem _ (Module.finrank ℚ (Fld n) / r) a
  refine ⟨Set.mem_of_eq_of_mem (by ext; simp; field_simp) (Submodule.smul_mem _ (Module.finrank ℚ (Fld n) / r) (Space.mem_div b)), fun p => div_nonneg (c p).z_nonneg pos.le,
    ⟨_, Divisors.unit_mem (neg_mem a), fun p q => ?_⟩, _, Divisors.unit_mem a, fun p q => ?_⟩ <;>
    simp [(c p).zFin_of_z_pos ((div_pos_iff_of_pos_right pos).1 q)] <;> field_simp

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Y Z : Flow} {M : GaussianFoundations.Integers.Cover (thetaCode L) Y}
  {R : Realisation M L'} {Γ : LanglandsGroupTheory.Labels M (Fld n)} {S : Finset (Place (Fld n))} {Fr' : DegOne (Fld n) → flow Γ}

namespace Cover.Bands

instance {c : P → Chain n} (X : Bands R Γ S Fr' c) : Countable X.profiles := X.countable.2

instance {c : P → Chain n} (X : Bands R Γ S Fr' c) : Countable X.legs := X.countable.1

theorem hasDegrees {c : P → Chain n} (X : Bands R Γ S Fr' c) (k : IsChains c) : HasDegrees X.base fun p => (c p).mirror.z :=
  have int {θ} (m : θ ∈ X.base.thetas) := FormsAsCovers.Cover.GraphMeasures.integrable_of_mem (X.orders.thetas m).1 (X.orders.continuous m)
  have sharp {J p} (q : 0 < X.base.fibre J p) : (c p).z = 0 :=
    Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left ((X.base.z_pos q).trans_eq (congrFun₂ X.orders.legs.1 _ _)) Graph.GraphBandOrders.step_pos.le)
  { supply := X.supply
    late := X.orders.thetas.trans inf_le_left
    nonneg p := by rw [X.orders.order]; exact (X.obeys.lifts p).nonneg
    pencil := by
      simpa [Chain.fieldMirror_z] using isFlat_pole (k.fixed · |>.isFixed_fieldMirror)
        (fun b => Set.mem_of_eq_of_mem (funext fun p => (Graph.val_fmirror_anomalyExponent (c p) b).symm) (k.unit _)) one_pos
    fast := funext X.orders.fast ▸ isFlat_pole k.fixed (fun b => Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (c p) b).symm) (k.unit _))
      (mod_cast Module.finrank_pos)
    flat _ _ m := let ⟨H, K, x, y, e⟩ := (X.orders.thetas m).2; by
      rw [X.orders.order]; exact ⟨⟨H, x, fun p q => (e p ⟨sharp q.1, q.2⟩).1⟩, K, y, fun p q => neg_eq_iff_eq_neg.2 (e p ⟨sharp q.1, q.2⟩).2⟩
    slack := by
      refine squeeze_zero (fun j => integral_nonneg (X.base.slack_mem j).2) (fun j => ?_)
        (zero_mul (∫ y, 2 * Real.exp (-|(flow Γ).pos y| / 8)) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
      obtain ⟨W, -, e, l⟩ := X.slack j
      rw [← integral_const_mul]
      exact integral_mono (int (X.base.slack_mem j).1) (((FormsAsCovers.Cover.GraphMeasures.integrable_weight _).const_mul _).const_mul _) fun y => by
        rw [e, two_nsmul]; dsimp; linarith [l ((flow Γ).pos y)]
    integrable := int
    above J θ m nonneg ε pos := by
      obtain ⟨ψ, l, p, -, one⟩ := lipschitzCompactSupport.exists_bump (z := (1 : flow Γ)) univ_mem
      have a := Profile.smul ⟨p, lipschitzCompactSupport.continuous l, l.2⟩ (half_pos pos).le
      obtain ⟨u, unit, x, near, le⟩ := X.above (add_mem (X.orders.thetas m).1 (FormsAsCovers.Cover.GraphMeasures.mem_weightDominated a)) ((X.orders.continuous m).add a.2) _ (half_pos pos)
      simp only [integral_add' (int m) a.integrable, Pi.smul_apply, smul_eq_mul, integral_const_mul, one, abs_le] at near
      refine ⟨u, unit, x, by constructor <;> linarith [integral_nonneg (μ := volume) nonneg], fun p q => (le p (sharp q)).imp_left (le_trans ?_)⟩
      rw [X.orders.order, map_add]
      exact le_add_of_nonneg_right ((X.obeys.lifts p).nonneg (FormsAsCovers.Cover.GraphMeasures.mem_weightDominated a) a.1) }

theorem isFactor {c : P → Chain (Graph.base n)} (X : Bands (n := Graph.base n) R Γ S Fr' c) {pr : P → Pair n} (h : IsFamily pr) (e : ∀ p, (pr p).det = c p)
    (rank : 2 ≤ frank n) (level : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) : IsFactor (n := n) N X.base S pr := by
  obtain rfl := funext e
  refine ⟨h, ⟨places h rank, fun 𝔭 m => exists_good (level 𝔭 m), fun G => ?_, fun {ψ} m => ?_⟩, fun 𝔭 => congr($(X.orders.legs.1) 𝔭 ⊓ $(X.orders.legs.2) 𝔭)⟩
  · rw [X.orders.legs.1, X.orders.legs.2]; exact (on_legs h rank G).imp_right And.left
  refine (X.obeys.exists_graph (pr · |>.det_fixed) (X.supply.1 m)).imp fun C => .imp_right fun k p q => ?_
  have l := X.orders.band m ((Graph.z_eq_of_fieldAnomaly (pr p).first).trans p.2)
  exact (k p (q.trans_le l)).imp fun _ => .imp_right l.trans

end Cover.Bands

namespace Fibres
variable {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {α : Place (Fld n) → Fin (frank n) → ℂ}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem exists_density (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) :
    ∀ᶠ S : Finset (Place (Fld n)) in atTop, (∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) ∧
    ∀ ⦃Y⦄ ⦃M : GaussianFoundations.Integers.Cover (thetaCode L) Y⦄ ⦃Γ : LanglandsGroupTheory.Labels M (Fld n)⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, Fast.IsRestriction q → Y.Lie →
    ∀ ⦃L' : Lin⦄ [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] ⦃R : Realisation M L'⦄ ⦃P : Type⦄ [Divisors P] ⦃Fr' c⦄ (X : Cover.Bands (P := P) (n := Graph.base n) R Γ S Fr' c),
    ∀ ⦃l : List ((P → Pair n) × ℂ)⦄ ⦃m⦄, (∀ x ∈ l, IsFamily x.1 ∧ ∀ p, (x.1 p).det = c p) → l.length ≤ m → ∀ (d : ℕ) [NeZero d], ∀ᶠ T in theories P d, ∀ ⦃a χ V⦄,
      T.IsTest (fun _ => True) a χ → (∀ J, X.base.IsThick T V J) →
        X.legs.Nonempty ∧ ∃ g, IsDensity (n := n) N X.base φ l T χ V g ∧ IsSolution (recurrence ramanujan m) Fr S (g ∘ q) := by
  have few := Ideal.finite_factors (I := .span {(N : 𝓞 (Fld n))}) (by simp [NeZero.ne])
  filter_upwards [FormsAsCovers.Cover.exists_solution (n := Graph.base n) (Fast.isOrdinary (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true)) frob, eventually_ge_atTop few.toFinset]
    with S sol big
  have level : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal := fun 𝔭 => mt fun m => big (by simpa using m)
  refine ⟨level, fun Y M Γ q res lie L' _ _ _ R P _ Fr' c X l m h le d _ => ?_⟩
  have := X.countable.1.to_subtype; have := X.countable.2
  replace h (pr) (k : pr ∈ l) := X.isFactor (h pr k).1 (h pr k).2 rank level
  filter_upwards [(areFibreIndependent_factorTestProduct (d := d) tame h X.supply).rules X.supply (fun J => X.good J J.2) fun v => poly (powers (α v) m)] with T rules a χ V test thick
  replace rules := rules test thick
  obtain ⟨u, loc, extend, density⟩ := FormsAsCovers.Cover.exists_extend rules.1 X.enough
  exact (sol res lie (FormsAsCovers.Cover.group_eq_fixing (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true) res).1 R (recurrence ramanujan m) loc <|
    (Subtype.val_injective.tendsto_cofinite.eventually (S.eventually_cofinite_notMem.and satake)).mono fun v k => extend _ _ (rules.2 v k.1
      ((recurs tame k.1 k.2 h X.supply).of_dvd (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (powers_mono _ le)))))).imp_right (.imp fun f => .imp_left (density f))

theorem exists_bound {Q : Type} [Divisors Q] {pr : Q → Pair n} (h : IsFamily pr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ) : ∃ H : Q → ℝ, IsConvex H ∧
    ∀ (d m : ℕ) [NeZero d] (r : ℝ), ∀ R ≥ (1 : ℝ), ∃ C, ∀ {P ι : Type} [Divisors P] {Y : Flow} {B : Boxes (Fld n) Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} [Countable 𝒯]
      {D : Base B (total P) 𝒯} {slow S J} {l : List ((P → Q) × ℂ)} {A : ℝ}, HasDegrees D slow → B.prime J ∉ S → l.length ≤ m → 
      (∀ π ∈ l, Exact.Pulls π.1 ∧ IsFactor N D S (pr ∘ π.1) ∧ ‖π.2‖ ≤ 1) → 0 < A →
      ∀ᶠ T in theories P d, (∀ π ∈ l, R • T.H - H ∘ π.1 ∈ T.Nef) → T.Dom R (A • slow) → ∀ ⦃a χ V g c σ⦄, T.IsTest (fun _ => True) a χ → D.IsThick T V J →
        IsDensity N D φ (l.map (.map (pr ∘ ·) id)) T χ V g → Light T (D.fibre J) V c → |Y.pos σ| ≤ r → |g σ| ≤ C * a * c / A := by
  obtain ⟨H, cH, norm⟩ := exists_norm_at h rank tame
  refine ⟨H, cH, fun d m _ r R one => ?_⟩
  obtain ⟨⟨q, E, pE, norm⟩, ρ, pρ, sum⟩ := And.intro (norm d) (exists_summands d)
  obtain ⟨K, pK, big⟩ := exists_ge_ge 1 (E * (R * Real.exp (r + 1)) ^ q)
  refine ⟨K ^ m * ρ * growth ((2 * R) ^ Cox.const d 0), fun {P ι _ Y B 𝒯 _ D slow S J l A} deg good len factors pos => ?_⟩
  have all (s : ℚ) := (eventually_all_finite (l := theories P d) l.finite_toSet).2 fun π i => norm (factors π i).1 ((factors π i).2.1.isSpecial good) π.2 s (factors π i).2.2
  simp only [show ∀ a s, weightAt N φ a s = weightAt N (a • φ) 1 s from fun a s => funext fun z => by
    simp only [weightAt, Cusp.weight, Cusp.value, Function.extend]; split_ifs <;> congr 1 <;> dsimp <;> ring] at all
  filter_upwards [eventually_countable_forall.2 all, eventually_true, eventually_theories_of_rich (deg.box_le J pos)] with T all true le nef dom a χ V g c σ test thick dens light range
  obtain ⟨s, near⟩ := exists_rat_near (Y.pos σ) (ε := 1 / 32) (by simp)
  have := test.2
  have t : T.IsTest (T.LiesOn (D.special (B.prime J))) (K ^ l.length * a) (factorTestProduct N φ (l.map (.map (pr ∘ ·) id)) (D.special (B.prime J)) s T χ) := by
    replace all (π) (i : π ∈ l) := all s π i R one (nef π i)
    clear * - all test big near range one pE pK this
    induction l with
    | nil => simpa [factorTestProduct] using test.mono (by simp)
    | cons π l i =>
      refine (all π (by simp) (i fun π m => all π (by simp [m]))).of_le ?_
      grw [show |(s : ℝ)| ≤ r + 1 from abs_le.2 (by constructor <;> linarith [abs_le.1 range, abs_lt.1 near]), big, List.length_cons, pow_succ', mul_assoc]
  have e : T.cost R = (2 * R) ^ Cox.const d 0 := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := true; rfl
  have : 0 ≤ c := light.elim fun b l => le_of_multiples (b := b) fun n => by simpa using (T.mass_nonneg _).trans (l n)
  refine density_le (r := 1 / 32) deg.supply dens.1 (by rw [growth]; positivity) (by simp) fun ψ i w => ?_
  rw [← dens.eq J trivial ψ i s ⟨w.1, fun z => abs_lt.2 (by constructor <;> linarith [abs_lt.1 (w.near z), abs_lt.1 near])⟩]
  exact (le ψ i (sum true) (t.of_le (a := K ^ m * a) (by gcongr)) one dom light thick).trans_eq (by rw [e]; ring)

end Fibres
end FormsAsCovers.Summit
