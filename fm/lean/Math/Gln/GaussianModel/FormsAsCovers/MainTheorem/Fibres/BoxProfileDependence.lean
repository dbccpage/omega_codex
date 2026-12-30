import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.GenericFibreMass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Profile
import Gln.GaussianModel.FormsAsCovers.Cover.Base.GraphMeasures
import Gln.GaussianModel.FormsAsCovers.Period.Measure

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Period Filter Topology MeasureTheory
open Grand.Limit (Divisors units)
open FormsAsCovers.Cover.GraphMeasures (weightDominated mem_weightDominated)

variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} (D : Base B (total P) 𝒯) (slow : P → ℝ)

structure HasDegrees : Prop where
  supply : IsDenseProfileMonoid 𝒯
  late : D.thetas ≤ weightDominated Y 2
  nonneg (p : P) {f : Y → ℝ} : f ∈ weightDominated Y 2 → 0 ≤ f → 0 ≤ D.order p f
  pencil : IsFlat (total P) slow slow
  fast : IsFlat (total P) D.fast D.fast
  flat (J : ι) {θ : Y → ℝ} : θ ∈ D.thetas → (total P).FlatOn {p | 0 < D.fibre J p ∧ slow p = 0} (D.order · θ)
  slack : Tendsto (fun j => ∫ y, D.slack j y) atTop (𝓝 0)
  integrable {θ : Y → ℝ} : θ ∈ D.thetas → Integrable θ
  above (J : ι) {θ : Y → ℝ} : θ ∈ D.thetas → 0 ≤ θ → ∀ ε > 0, ∃ u ∈ units P, ∃ c ∈ Set.Icc 0 ((∫ y, θ y) + ε),
    ∀ p, 0 < D.fibre J p → D.order p θ ≤ u p + c * slow p ∧ (0 < slow p → u p + c * slow p = 0)

structure IsThick (T : Sheaves P) (M : T.Ob) : Prop where
  along {E : P → ℝ} : T.Eff E → Tendsto (fun δ : ℝ => T.mass (T.cone (δ • E) M)) (𝓝[>] 0) (𝓝 0)
  slack (J : ι) : D.IsThick T M J

variable {D slow} {J : ι} {U : P → ℝ} {ψ : Y → ℝ}

theorem HasProfile.smul (h : HasProfile D J U ψ) {c : ℝ} (p : 0 ≤ c) : HasProfile D J (c • U) (c • ψ) :=
  let ⟨_, a, h⟩ := h; ⟨_, a.smul p, fun ε e => let ⟨k, l⟩ := h ε e; ⟨c * k, fun x q => by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]; grw [← mul_sub, abs_mul, abs_of_nonneg p, l x q]; linarith⟩⟩

theorem cuts_smul {𝔭 θ V} (k : D.Cuts 𝔭 θ V) {c : ℝ} (p : 0 ≤ c) : D.Cuts 𝔭 (c • θ) (c • V) :=
  ⟨Submodule.smul_mem _ c k.1, smul_nonneg p k.2, Submodule.smul_mem _ c k.3, smul_nonneg p k.4, fun q => by simp [k.eq q]⟩

theorem mass_pencil (h : IsFlat (total P) slow slow) {A : ℝ} (pos : 0 < A) : ∀ᶠ T in (total P).rich, ∀ R ≥ 1, T.Dom R (A • slow) → ∀ M, ∀ x ≥ (0 : ℝ),
    T.mass (T.twist (-(x • A • slow)) M) ≤ T.cost R * (1 + x * (T.cost 1 * (T.cost R + 1))) * T.mass M := by
  obtain ⟨⟨u, a, e⟩, v, b, e'⟩ := h.flat
  filter_upwards [eventually_flatAt h.1 (Submodule.smul_mem _ A h.1) (smul_nonneg pos.le h.2) ⟨⟨_, (total P).Convex.smul_mem pos.le a, fun p q => by simp [e q]⟩,
    _, (total P).Convex.smul_mem pos.le b, fun p q => by simp [← e' q]⟩] with T f R one dom M x p
  have := T.cost_cut_constant_pos one; have := T.cost_cut_constant_pos le_rfl; have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (A • slow) M)
  have part := (dom.smul (c := x - ⌊x⌋₊) (a := 1) (abs_le.2 (by constructor <;> linarith [Nat.floor_le p, Nat.lt_floor_add_one x]))).neg
  rw [one_mul] at part
  rw [show -(x • A • slow) = -((x - ⌊x⌋₊) • A • slow) + -(⌊x⌋₊ • A • slow) by module, T.twist_add part.div (neg_mem (f.nsmul _).1.1)]
  grw [part.mass_le one, mass_first (T.ext_cone (f.nsmul _).1 M), (f.multiples (isTest_zero _) ((liesOn_cone f.1 M).of_smul pos.le) _).2.2, Nat.floor_le p,
    mass_third (T.ext_cone f.1 M), dom.neg.mass_le one]
  linarith

namespace HasDegrees
variable (h : HasDegrees D slow)
include h

theorem mono (p) {f g : Y → ℝ} (a : f ∈ weightDominated Y 2) (b : g ∈ weightDominated Y 2) (l : f ≤ g) : D.order p f ≤ D.order p g := by
  simpa using h.nonneg p (sub_mem b a) (sub_nonneg.2 l)

theorem exists_theta (a : Profile ψ) : ∃ θ ∈ D.thetas, ψ ≤ θ := by
  obtain ⟨⟨χ, m, l⟩, c, le⟩ := And.intro (h.supply.exists_wide a.3) (a.2.bounded_above_of_compact_support a.3)
  obtain ⟨_, θ, k, u, -⟩ := (D.near m).exists
  have : 0 ≤ c := (norm_nonneg _).trans (le 1)
  refine ⟨_, Submodule.smul_mem _ c k, fun y => .trans ?_ (mul_le_mul_of_nonneg_left (u y) this)⟩
  by_cases i : y ∈ tsupport ψ
  · exact (le_of_abs_le (le y)).trans (le_mul_of_one_le_right this (l y i))
  · exact (image_eq_zero_of_notMem_tsupport i).trans_le (mul_nonneg this ((h.supply.1 m).1 y))

theorem below (k : HasProfile D J U ψ) (a : Profile ψ) (pos : 0 ≤ U) : Below (D.fibre J ⊓ U) (D.special (B.prime J)) := by
  obtain ⟨ω, b, l⟩ := k
  obtain ⟨⟨k, l⟩, θ, m, le⟩ := And.intro (l 1 one_pos) (h.exists_theta (a.add b))
  have v := D.cuts (B.prime J) ⟨m, le_trans (a.add b).1 le⟩
  obtain ⟨c, _, meet⟩ := v.meet
  refine ⟨c + |k|, by positivity, fun p => (abs_of_nonneg (le_min (D.fibre_nonneg J p) (pos p))).trans_le ?_⟩
  have s : 0 ≤ D.special (B.prime J) p := le_min ((D.legs_nonneg _).1 p) ((D.legs_nonneg _).2 p)
  obtain q | q := le_or_gt (D.fibre J p) 0
  · exact min_le_of_left_le (q.trans (by positivity))
  have x := le_of_abs_le (l p q)
  have y := h.mono p (mem_weightDominated (a.add b)) (h.late m) le
  rw [map_add, ← v.eq (D.z_pos q)] at y
  exact min_le_iff.2 ((min_le_iff.1 (le_of_abs_le (meet p))).imp (fun _ => by nlinarith [abs_nonneg k]) fun _ => by nlinarith [le_abs_self k])

theorem approx [Countable 𝒯] (k : HasProfile D J U ψ) (a : Profile ψ) (u : U ∈ (total P).Div) (pos : 0 ≤ U) : ∀ᶠ T in (total P).rich, ∀ ⦃ρ b t M⦄, HasSummands T ρ →
    T.IsTest (T.LiesOn (D.special (B.prime J))) b t → IsThick D T M →
      ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ φ ∈ 𝒯, Period.Under δ φ ψ → |t (D.box T M J φ) - t (T.cone U (T.cone (D.fibre J) M))| ≤ ε := by
  have onU := h.below k a pos
  obtain ⟨⟨ω, b, k⟩, χ, mχ, wide⟩ := And.intro k (h.supply.exists_wide a.3)
  obtain ⟨w, mw, big⟩ := h.exists_theta (b.add (h.supply.1 mχ))
  have W := D.cuts (B.prime J) ⟨mw, le_trans (b.add (h.supply.1 mχ)).1 big⟩
  have s := D.special_div (B.prime J)
  have key {δ : ℝ} (pδ : 0 < δ) (φ : 𝒯) (under : Period.Under δ φ ψ) : ∀ᶠ T in (total P).rich, ∀ ⦃ρ b t M R⦄, HasSummands T ρ →
      T.IsTest (T.LiesOn (D.special (B.prime J))) b t → D.IsThick T M J → 1 ≤ R → T.Dom R U → |t (D.box T M J φ) - t (T.cone U (T.cone (D.fibre J) M))| ≤
        b * ρ * (T.cost 1 + T.cost R) * T.cost 1 * T.mass (T.cone (δ • (12 : ℝ) • D.theta w) (T.cone (D.fibre J) M)) +
          b * T.mass (T.cone (δ • (2 : ℝ) • D.theta w) (T.cone (D.fibre J) M)) := by
    obtain ⟨V, near⟩ := D.exists_near h.supply (B.prime J) φ.2
    have two := cuts_smul (cuts_smul W zero_le_two) pδ.le
    have twelve := cuts_smul (cuts_smul W (c := 12) (by simp)) pδ.le
    have slack (j) := (D.cuts (B.prime J) (D.slack_mem j)).nsmul 4
    obtain ⟨k, l⟩ := k δ pδ
    have on {θ V} (v : D.Cuts (B.prime J) θ V) := (liesOn_box (D.fibre_div J) (D.fibre_nonneg J) v.3 (.self v.3 v.4)).mono fun T o =>
      And.intro o.1 fun M => (o.2 M).of_isBelow v.meet
    have close (j) (x : D.Near (B.prime J) φ 1 j (V j)) := have v := x.choose_spec.1.add two
      (on x.choose_spec.1).and <| box_close s (le_inf (D.legs_nonneg _).1 (D.legs_nonneg _).2) (D.isFlat_fibre _ J) v.isFlat ((slack j).add twelve).isFlat u pos
        ((onU.add v.meet).mono fun p => by
          have : 0 ≤ D.fibre J p := D.fibre_nonneg J p; have : 0 ≤ U p := pos p; have := v.4 p
          simp only [Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; grind only [abs, max_def, min_def])
        ((slack j).add twelve).meet (abs_nonneg k) fun p q => by
          obtain ⟨c, lo, hi⟩ := x.choose_spec
          replace v : D.Cuts _ (x.choose + _) _ := v
          generalize x.choose = θ at v c lo hi
          have up := h.mono p (mem_weightDominated (a.add (b.smul pδ.le))) (h.late v.1) fun y => by
            have x : ω y + χ y ≤ w y := big y
            have : ψ y ≤ φ.1 y + δ * χ y := by
              by_cases i : y ∈ tsupport ψ
              · grw [← wide y i, mul_one, (under y).2]
              · exact (image_eq_zero_of_notMem_tsupport i).trans_le (add_nonneg ((h.supply.1 φ.2).1 y) (mul_nonneg pδ.le ((h.supply.1 mχ).1 y)))
            dsimp; nlinarith [lo y, show 0 ≤ w y from W.2 y]
          have down := h.mono p (h.late c.1) (add_mem (mem_weightDominated a) (h.late (D.slack_mem j).1)) (hi.trans (by simpa using show φ.1 ≤ ψ from fun y => (under y).1))
          have small := h.mono p (mem_weightDominated b) (h.late mw) (le_of_add_le_of_nonneg_left big (h.supply.1 mχ).1)
          have := abs_le.1 ((l p q).trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self k)
            (show 0 ≤ D.special (B.prime J) p from le_min ((D.legs_nonneg _).1 p) ((D.legs_nonneg _).2 p))) _))
          rw [v.eq (D.z_pos q), ((slack j).add twelve).eq (D.z_pos q)]
          simp only [map_add, map_smul, map_nsmul] at up down ⊢
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at up ⊢
          constructor <;> nlinarith
    filter_upwards [eventually_swap (near.mono close), D.tendsto_box φ.2 near, D.tendsto_mass J 4, two.isFlat.eventually s, twelve.isFlat.eventually s, on two,
      eventually_countable_forall.2 fun j => on (slack j)] with T close lim zero f g onW onS ρ b t M R sum test thick one dom
    have := T.cost_cut_constant_pos one; have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2
    have := le_of_tendsto_of_tendsto (((lim sum test thick).add_const (t (T.cone (δ • (2 : ℝ) • D.theta w) (T.cone (D.fibre J) M)))).sub_const
      (t (T.cone U (T.cone (D.fibre J) M)))).abs ((((zero thick).const_mul (T.cost 1)).add_const
        (T.mass (T.cone (δ • (12 : ℝ) • D.theta w) (T.cone (D.fibre J) M)))).const_mul (b * ρ * (T.cost 1 + T.cost R) * T.cost 1)) <| close.mono fun j ⟨onV, l⟩ => by
      have tri := T.cone_add onV.1 f.1 (T.cone (D.fibre J) M)
      have o := (thick_liesOn _).twist (-(δ • (2 : ℝ) • D.theta w)) (onV.2 M)
      dsimp only
      grw [← f.test test (onV.2 M), ← test.1 tri o ((thick_liesOn _).ext₂ tri o (onW.2 M)) (onW.2 M), l sum test one dom, T.mass_ext (T.cone_add (onS j).1 g.1 _),
        g.mass_twist ((onS j).2 M)]
    exact abs_le.2 (by constructor <;> linarith [abs_le.1 this, abs_le.1 (test.le (onW.2 M))])
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × 𝒯 => eventually_imp_distrib_left.2 (key (Nat.one_div_pos_of_nat (n := x.1)) x.2), eventually_div u,
    eventually_div W.3, eventually_div (D.fibre_div J)] with T key u e j ρ b t M sum test thick ε pε
  obtain ⟨⟨R, one, dom⟩, c, _, le⟩ := And.intro (T.exists_dom u) (exists_mass_cone ⟨j, D.fibre_nonneg J⟩)
  have lim (x : ℝ) (p : 0 ≤ x) : Tendsto (fun i : ℕ => T.mass (T.cone ((1 / (i + 1) : ℝ) • x • D.theta w) (T.cone (D.fibre J) M))) atTop (𝓝 0) :=
    have e := eff_smul ⟨e, W.4⟩ p
    squeeze_zero (fun _ => T.mass_nonneg _) (fun i => T.cone_comm ⟨j, D.fibre_nonneg J⟩ (eff_smul e Nat.one_div_pos_of_nat.le) M ▸ le _) <| mul_zero c ▸
      ((thick.along e).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)).const_mul c
  obtain ⟨i, l⟩ := ((((lim 12 (by simp)).const_mul (b * ρ * (T.cost 1 + T.cost R) * T.cost 1)).add ((lim 2 (by simp)).const_mul b)).eventually_le_const (u := ε) (by simpa)).exists
  filter_upwards [eventually_le_nhds (Nat.one_div_pos_of_nat (n := i))] with δ small φ m under
  exact (key (i, ⟨φ, m⟩) (fun y => ⟨(under y).1, by grw [(under y).2, small]⟩) sum test (thick.slack J) one dom).trans l

end HasDegrees
end FormsAsCovers.Summit.Fibres
