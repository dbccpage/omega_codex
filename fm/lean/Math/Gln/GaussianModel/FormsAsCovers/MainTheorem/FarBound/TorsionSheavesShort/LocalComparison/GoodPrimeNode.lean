import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ContractedChart

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Line.PrimeToPointPath

open RamanujanBound Transport Filter Topology NumberField
open Grand (Chain Exponent HasField)
open Grand.Limit (Divisors IsConvex)
open Lift (numbers huge huge_pos lean Frac)
open Wild.Base (surface Fn ConstantUltraPower Pencils)
open QuaternionForms (move moveHom exists_move_eq)
open scoped NNReal Grand.GradedComplexes Grand.GradedComplexes

theorem exists_monomial {Γ B S P : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
    {𝔸 : Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸} {K : Tests.Cox 𝔸 P} {D : Lift.Support A} {f : Frac A} {g} (m : f.1 ∈ D.charts) (p : 0 ≤ K.ord g) (same : Associated (f.1.s f.2) (K.form g)) :
    ∃ u : Wild.Monomial K D, u.V = g ∧ u.poly = .of (.frac f) := ⟨⟨[f], g, List.forall_mem_singleton.2 m, p, by simpa using same⟩, rfl, mul_one _⟩

variable {P P' P₀ ι V E : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' o N : ℕ} [NeZero d'] [AddCommGroup E] [Module ℚ E]
  {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P'} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} [HasField o] [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o]
  [NeZero N] [Graph.IsGauss (Grand.Fld o)] (G : Tests.Hecke.Good o N) (pr : P' → Graph.Pair o) (guides : Finset (Option ℝ))

abbrev needed (s : Option ℝ) : Set (Wild.regular (⊤ : AddSubgroup (Exponent (Graph.base o)))) := letI W := Wild.witness G s; insert W.u (insert W.z (.range W.w))

structure Node {Ω : Submodule ℚ E} {ord : E →+ P' → ℝ} (r : PrimeToPointPath Y Ω ord val x) where
  chain : P₀ → Chain (Graph.base o)
  chains : FormsAsCovers.Graph.IsChains chain
  legs : ℕ → Pencils Y
  holds (j : ℕ) : (legs j).Holds (r.R j)
  above (j : ℕ) : (legs j).Over (Wild.Base.finites chain)
  eq (j : ℕ) : (legs j).u = -Wild.orders chain (Wild.fast G).exponentFieldMirror ∧ (legs j).v = -Wild.orders chain (Wild.fast G)
  poles (j : ℕ) : ∀ s ∈ guides, (Wild.isLayered_witness (G := G) s chains).choose ≤ (legs j).A
  regular (j i) : ∃ c : ℕ, -val (r.φ false i) ≤ c • (legs j).A
  index : Exponent (Graph.base o) → r.I false
  names : ∀ s ∈ guides, ∀ φ ∈ needed G s, ord (r.φ false (index φ)) = Wild.orders (pr · |>.det) φ ∧ val (r.φ false (index φ)) = Wild.orders chain φ

variable {G pr guides} [Countable E] {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex}
  {W : Widths ι d d'} {L : Levels f.lines H H'} {Λ₀ Λ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : V → Deg H} {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {σ : Scalars f E F.act}
  {r : PrimeToPointPath Y σ.Ω σ.ord val x} (c : r.Classes W L σ) (ρ : Ray W.N deg (L.fits.mid L.h) F) {e : Bool}

variable (Λ e) in
abbrev Classes.Regular : Prop := ∀ i, σ.IsRegular Λ (((c e).k : ℚ)⁻¹ • r.φ e i : σ.Ω)

theorem Classes.value_eq (h : c.Regular Λ e) {q : Frac _} (m : q.1 ∈ (c e).D.charts) : σ.value Λ q = σ.χ (σ.exponent q) := by
  obtain ⟨_, j⟩ := q
  obtain ⟨i, rfl : ((c e).frac i).1 = _⟩ := (c e).charts.le m
  obtain rfl | one := ((c e).pencil i).other j
  · exact have k := σ.represents_fraction_of_n_eq_two ((c e).pencil i).two ((c e).pencil i).is; (k.value (h i)).trans k.symm
  · exact have k := σ.represents_fraction_of_n_eq_two (q := ⟨_, j⟩) ((c e).pencil i).two (σ.one.symm ▸ one); (k.value ⟨0, by simpa using Λ.one_mem 0⟩).trans k.symm

set_option maxHeartbeats 800000 in
theorem Classes.names (h : c.Regular Λ e) (n) {i φ} (eq : σ.ord (r.φ e i) = Wild.orders (pr · |>.det) φ) :
    Wild.HasOrderAndValue (X'.self.all.cox H') ((c e).D.raise (L.pol n) (c.le e n)) pr (ρ.arrows W.z n (σ.value Λ)) φ (σ.χ (r.φ e i)).1 := by
  obtain ⟨g, order, same⟩ := ((c e).pencil i).zeros
  have k0 := (c e).pos.ne'
  obtain ⟨u, first, second⟩ : ∃ u : Wild.Monomial (X'.self.all.cox H') ((c e).D.raise (L.pol n) (c.le e n)), u.V = g ∧ u.poly = .of (.frac ((c e).frac i)) :=
    exists_monomial ((c e).charts.ge ⟨i, rfl⟩) (le_sup_right.trans order.ge) same
  refine ⟨u ^ (c e).k, ?_, ?_⟩
  · rw [Wild.Monomial.pow_V, ← eq, first]
    change (c e).k • g.1 = _
    ext p; simp [order, mul_max_of_nonneg, k0]
  rw [MonoidHom.map_pow, RingHom.map_pow, second, FreeRing.lift_of]
  change (σ.value Λ ((c e).frac i) ^ (c e).k).1 = _
  rw [(σ.represents_fraction_of_n_eq_two ((c e).pencil i).two ((c e).pencil i).is).value (h i), ← σ.χ.map_nsmul_eq_pow, Submodule.coe_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k0)]

set_option maxHeartbeats 800000 in
theorem Classes.eventually_near (late : ∀ᶠ n in atTop, L.Late W.z n) (a : ℝ) {η : ℝ} (pos : 0 < η) : ∀ᶠ n in atTop, ∀ ⦃Λ⦄, c.Regular Λ e → Λ.IsTame F.ring →
    ∀ ⦃𝓐 : Set (Subring (Fn Y))⦄, (∀ A ∈ 𝓐, Λ.IsTame A) → ∀ ⦃A : Subring (Fn Y)⦄, A ∈ 𝓐 →
    ∀ (t : Λ.IsTame A) (J), F.ring ≤ A.comap (moveHom J) → ∀ m, ∀ᶠ M : Words.Lat Λ in Words.Lat.deep Λ 𝓐 (c.nil e) m, M.base.space.len ≤ a →
      ∃ Q, Nonempty (((c e).D.raise (L.pol n) (c.le e n)).Near (M.ops t (move J <| ρ.arrows W.z n (σ.value Λ) ·)).spaces.e Q η) := by
  obtain ⟨C, C0, pencils⟩ := W.pencils
  let θ (n : ℕ) : ℝ := 12 * 2 ^ n / (W.z.period n : ℕ)
  have small : Tendsto θ atTop (𝓝 0) := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (12 / (16 * (W.z.M : ℕ)))).congr fun n => by
    simp only [θ, W.z.cast_period, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp
  filter_upwards [late, (((small.mul_const a).add small).const_mul C).eventually_le_const (u := η) (by simpa)] with n late less Λ regular tame 𝓐 each A mem t J le m
  obtain ⟨deep, bound⟩ := (Words.Lat.tendsto_deep each).1 (tendsto_id (x := Words.Lat.deep Λ 𝓐 (c.nil e) m))
  obtain ⟨s, round⟩ := pencils (ρ.level tame n) (late.isLong (n := W.N) (T := W.z.period n) (by rw [W.z.cast_period, ← mul_assoc, mul_comm _ (3 : ℝ)]; gcongr ?_ * _; exact mod_cast W.le.2))
  have charts := Scalars.areLocal (F := F.chart tame) (g := L.pol n) σ (c e) (by simpa only [(c e).eq] using c.le e n) regular
  have fix (x : Submonoid.center (Fn Y)) : moveHom J x.1 = x := (exists_move_eq J x.1).elim fun γ e => e.trans (FormsAsCovers.Near.Lift.fixed_of_central x.2 γ)
  have norm (x : Fn Y) : ‖moveHom J x‖ = ‖x‖ := (exists_move_eq J x).elim fun γ e => by simp [e]
  filter_upwards [s.eventually_all.2 fun x _ => eventually_generic t deep mem (le x.2) (η := θ n) (by positivity), bound] with M all bound short
  obtain ⟨Q, q⟩ := round (𝒰 := (c e).D.charts) (ξ := σ.value Λ) (m := M.base.space.len) (η := θ n) (isWord_pair (F := F.chart tame) t M (moveHom J) le) ENNReal.toReal_nonneg
    (fun x m => by simpa only [IsGeneric, norm, Words.Pair.len_eq] using! all x m) ⟨fun {q} m => by
      have := M.mem_ring t (.inr ⟨charts.mem m, fun a _ => (Submonoid.mem_center_iff.1 (σ.value Λ q).2 a).symm⟩)
      rw [RingHom.comp_apply, fix]; exact ⟨this.1, this.2⟩, charts.ratio⟩ charts.small
  have has := ((c e).cuts.raise (c.le e n)).has.2 <| (c e).lies (E := Q) fun i m => (bound.2 _ ⟨i, m, rfl⟩).imp fun j k => q.nil ((c e).charts.ge ⟨i, rfl⟩) <| by
    rw [RingHom.comp_apply, map_pow (moveHom J), fix, (σ.represents_fraction_of_n_eq_two ((c e).pencil i).two ((c e).pencil i).is).value (regular i)]
    exact kills_pair (x := σ.χ _ ^ j) t k
  have z := (spaces_ops (M.pair t) (fun s => M.φ (move J (ρ.arrows W.z n (σ.value Λ) s))) ▸ q.carries.some).near (D := (c e).D.raise (L.pol n) (c.le e n)) le_rfl has fun j m =>
    le_of_add_le_of_nonneg_left (q.reg j (Finset.Icc_subset_Ico_right W.far.1 m)) (kerLen_nonneg ..)
  have up : C * (θ n * M.base.space.len + θ n) ≤ η := le_trans (by grw [short]) less
  exact ⟨Q, ⟨z.1, z.2, z.3, fun j m => (z.4 j m).trans up, z.5, z.6, z.7, z.8.imp up.trans' up.trans', z.9.trans (add_le_add_right up _)⟩⟩

variable (ν : r.Node G pr guides) (sec : σ.HasOrders (S := surface Y ⊤) val)
include sec

theorem Node.isRegular (j i) {t : ℚ} (p : 0 ≤ t) : σ.IsRegular (ν.legs j).degrees (t • r.φ false i : σ.Ω) := by
  obtain ⟨a, l⟩ := ν.regular j i
  refine ⟨⌈(t * a : ℝ)⌉₊, Wild.Base.sec_mono (fun q => ?_) (sec _).2⟩
  have z : 0 ≤ (ν.legs j).A q := (ν.legs j).chart.2 q
  have := mul_le_mul_of_nonneg_left (l q) (Rat.cast_nonneg.2 p)
  rw [Submodule.coe_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [nsmul_eq_mul] at this ⊢
  grw [← Nat.le_ceil]; linarith

theorem Node.cuts (j) {s} (m : s ∈ guides) : letI W := Wild.witness G s; letI χ φ := (σ.χ (r.φ false (ν.index φ))).1; (ν.legs j).Cuts (χ W.u) (χ W.z) (χ <| W.w ·) := by
  have mono {φ} (i : φ ∈ needed G s) : Wild.Base.IsMonomial Y (-Wild.orders ν.chain φ) (((Submonoid.subtype _).comp σ.χ.toMonoidHom).toHomUnits (.ofAdd (r.φ false (ν.index φ)).1)) :=
    ⟨neg_mem (ν.chains.unit _), fun a => (Submonoid.mem_center_iff.1 (σ.χ _).2 a).symm, (ν.names s m φ i).2 ▸ (sec _).2, by
      rw [← (ν.names s m φ i).2, ← map_neg val]; exact (sec _).2⟩
  exact (Wild.isLayered_witness s ν.chains).choose_spec.2.2 (ν.above j) (ν.eq j).1 (ν.eq j).2 (ν.poles j s m) (mono (.inl rfl)) (mono (.inr (.inl rfl))) fun i => mono (.inr (.inr ⟨i, rfl⟩))

end FormsAsCovers.Summit.Far.Line.PrimeToPointPath
