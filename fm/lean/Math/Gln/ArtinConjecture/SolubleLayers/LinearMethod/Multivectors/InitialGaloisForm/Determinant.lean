import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Chars Blk
variable {p : ℕ} [Fact p.Prime] {C G α : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  {U : Set (Chars G C)} {χ : Chars G C} {f g : Chars G C → C}

variable (U χ f) in
def Reg : Prop := ∃ h : Chars G C → C, Approx U h ∧ h χ ≠ 0 ∧ Approx U fun ψ => h ψ * f ψ

namespace Reg
variable (hU : Affinoid U)
include hU
theorem of_hol (h : Hol f) : Reg U χ f := ⟨_, .const 1, one_ne_zero, by simpa using h U hU⟩
theorem add : Reg U χ f → Reg U χ g → Reg U χ fun ψ => f ψ + g ψ := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
  ⟨_, a'.mul hU a, mul_ne_zero b' b, ((a'.mul hU c).add (a.mul hU c')).congr fun _ _ => by ring⟩
theorem mul : Reg U χ f → Reg U χ g → Reg U χ fun ψ => f ψ * g ψ := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
  ⟨_, a'.mul hU a, mul_ne_zero b' b, (c.mul hU c').congr fun _ _ => by ring⟩
theorem sum (s : Finset α) {f : α → Chars G C → C} (h : ∀ i, Reg U χ (f i)) : Reg U χ fun ψ => ∑ i ∈ s, f i ψ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add hU) (of_hol hU (.const 0)) fun i _ => h i
theorem prod (s : Finset α) {f : α → Chars G C → C} (h : ∀ i, Reg U χ (f i)) : Reg U χ fun ψ => ∏ i ∈ s, f i ψ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul hU) (of_hol hU (.const 1)) fun i _ => h i
end Reg

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Frame K} (hp : p ≠ 2) (B : Bd F) {δ δ' : Kˣ →ₜ* Cˣ} {k : Emb p K → ℕ}
  {φ : Kˣ →ₜ* G} {E : Edge p G}

theorem shift_twist (h : Shift k δ' δ) (φ : Kˣ →ₜ* G) (χ : Chars G C) : Shift k (twist δ' φ χ) (twist δ φ χ) := fun u => by
  rw [twist_apply, twist_apply, h u]; ring

def Gen (δ : Kˣ →ₜ* Cˣ) : Prop := ∀ j : ℤ, (δ (BlockBundleRank.P K) : C) ≠ p ^ j

theorem exists_of_not_off (h : ¬ Off δ) : ∃ b m, δ = BlockBundleRank.X C m * cond b (BlockBundleRank.Abs K C) 1 := by
  contrapose! h
  exact ⟨fun m _ => BlockBundleRank.avoids0.2 fun e => h false m (e.trans (mul_one (BlockBundleRank.X C m)).symm), fun m _ => BlockBundleRank.avoids2.2 (h true m)⟩

variable (p C) in
theorem p_ne : (p : C) ≠ 0 := by simpa using (NeZero.ne (p : PadicAlgCl p)).isUnit.map (algebraMap _ C)

theorem Gen.off (h : Gen δ) : Off δ := by
  by_contra o
  obtain ⟨_ | _, m, rfl⟩ := exists_of_not_off o
  · exact h (∑ σ, m σ) (by rw [BlockBundleRank.mul_val, BlockBundleRank.X_P]; simp)
  · refine h (∑ σ, m σ + -BlockBundleRank.ord (BlockBundleRank.P K)) ?_
    rw [BlockBundleRank.mul_val, BlockBundleRank.X_P, cond_true, BlockBundleRank.Abs_val, absK, map_zpow₀, map_natCast, zpow_add₀ (p_ne p C)]; rfl

theorem Gen.up (h : Gen δ) (s : Shift k δ' δ) : Gen δ' := fun j e => h (j - (∑ σ, k σ : ℕ)) <| by
  rw [zpow_sub₀ (p_ne p C), ← e, BlockBundleRank.shift_P s, zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ (p_ne p C))]

theorem strict_of_near {c} (h : Near c δ) : Strict c δ := by
  have key (y : C) (hy : y = p ∨ ∃ d : Kˣ, ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 ∧ y = δ d - 1) : ‖y‖ ≤ ‖tOf δ‖ ^ c := by
    obtain ⟨x, rfl⟩ := (h.unit.pow c).dvd (a := y)
    rw [norm_mul, norm_pow]
    refine mul_le_of_le_one_right (by positivity) (not_lt.1 fun l => ?_)
    obtain ⟨M, hM⟩ := h.bdd.exists_norm_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M l
    exact hn.not_ge (norm_pow x n ▸ hM _ (pow_mem (Submonoid.subset_closure (by exact hy)) n))
  exact ⟨⟨h.unit, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (StrictBoundaryNorm.nil δ StrictBoundaryNorm.gen_lt), norm_mul _⟩, key _ (.inl rfl),
    fun d a b => key _ (.inr ⟨d, a, b, rfl⟩)⟩

theorem near_twist {A : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra C A] (h : IsLocal E φ) (δ : Kˣ →ₜ* Aˣ) (c) : ∀ᶠ χ in E.near C, Near c (twist δ φ χ) ∧ Off (twist δ φ χ) := by
  have n (c) : ∀ᶠ χ in E.near C, Near c (twist δ φ χ) := (h.near δ c).mono fun χ k => k _ fun u _ => by
    rw [twist_apply, Algebra.smul_def, mul_comm]
  exact (n c).and ((n 2).mono fun χ k => ⟨fun m _ => (k.avoids m).1, fun m _ => (k.avoids m).2⟩)

theorem span_top_iff {g : α → C} : Ideal.span (Set.range g) = ⊤ ↔ ∃ i, g i ≠ 0 :=
  ⟨fun h => by simpa [Ideal.span_eq_bot] using h.trans_ne top_ne_bot,
    fun ⟨i, h⟩ => Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) h.isUnit⟩

theorem vol_basis (o : Off δ) (b : Module.Basis (Emb p K) C (H δ)) : B.vol δ b ≠ 0 := fun e => by
  classical
  obtain ⟨x, h⟩ := span_top_iff.1 (B.span_vol o)
  rw [(B.vol δ).eq_smul_basis_det b, e] at h; simp at h

variable [HasQuad K]
include hp

theorem shift_h (h : IsLocal E φ) (s : Shift k δ' δ) : ∀ᶠ χ in E.near C, ∀ σ,
    F.shift (shift_twist s φ χ) (B.h _ σ) ∈ Submodule.span C (B.h _ '' cmType K (side σ)) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have key (δ : Kˣ →ₜ* Cˣ) : ∀ᶠ χ : Chars G C in E.near C, ∀ t,
      Submodule.span C (B.h (twist δ φ χ) '' cmType K t) = pos _ (StrictBoundaryNorm.ctr (χ.comp φ)) t := by
    obtain ⟨U, a⟩ := StrictBoundaryNorm.near_and_centre_eq_of_strict K hp
    obtain ⟨c, b⟩ := B.span_h U
    obtain ⟨c, a⟩ := a c
    filter_upwards [near_twist h δ c, StrictBoundaryNorm.eventually_lt C E (h.mem StrictBoundaryNorm.gen_lt) h.gen_ne
      (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (StrictBoundaryNorm.nil δ StrictBoundaryNorm.gen_lt)) 1] with χ n l t
    have a := a (strict_of_near n.1)
    have lt : ‖tOf δ * χ (φ (StrictBoundaryNorm.gen K))‖ < ‖tOf (χ.comp φ)‖ := by
      rw [norm_mul, Pow.norm_of_sub_one (E.norm_lt_of_mem χ (h.mem StrictBoundaryNorm.gen_lt)), mul_one]; rwa [pow_one] at l
    rw [(b a.1).2, a.2, StrictBoundaryNorm.ctr, StrictBoundaryNorm.ctr, ← max_eq_right lt.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne]
    congr 3; simp [StrictBoundaryNorm.tOf_eq]; ring
  filter_upwards [key δ, key δ'] with χ a b σ
  rw [a]
  exact IsPeriod.mul_pos _ ((b _).le (Submodule.subset_span ⟨σ, by simp [cmType], rfl⟩))

theorem reg_vol (hU : Affinoid U) (hχ : χ ∈ U) (o : Off (twist δ φ χ)) :
    (∃ g : Chars G C → C, Approx U g ∧ g χ ≠ 0 ∧ ∀ ψ ∈ U, g ψ ≠ 0 → Off (twist δ φ ψ)) ∧
    ∀ s : Emb p K → ∀ ψ, H (twist δ φ ψ), (∀ σ, IsSec (monomials G C) U (s σ)) → Reg U χ fun ψ => B.vol _ (s · ψ) := by
  obtain ⟨n, g, a, b, c⟩ := (isFam_twist hU δ φ).exists_vol hp B
  simp only [span_top_iff] at b
  obtain ⟨i, ne⟩ := (b χ hχ).1 o
  refine ⟨⟨_, (a i).approx, ne, fun ψ m z => (b ψ m).2 ⟨i, z⟩⟩, fun s hs => ?_⟩
  obtain ⟨v, hv, e⟩ := c s hs i
  refine ⟨_, (a i).approx.mul hU (a i).approx, mul_ne_zero ne ne, ((a i).approx.mul hU hv.approx).congr fun ψ m => ?_⟩
  by_cases z : g i ψ = 0
  · simp [z]
  · rw [← e ψ m ((b ψ m).2 ⟨i, z⟩), mul_assoc]
end One

variable [IsAlgClosed C] [IsFiniteZpModule p G] [IsMulTorsionFree G] {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]
  [∀ v, HasQuad (K v)] {φ : ∀ v, (K v)ˣ →ₜ* G} {v : V} {F : Frame (K v)} (hp : p ≠ 2) (B : Bd F) {δ δ' : (K v)ˣ →ₜ* Cˣ} {k : Emb p (K v) → ℕ}
  {E : Edge p G} (full : Full φ) (hE : IsLocal E (φ v))
include full

variable (δ) in
theorem eq_zero_of_gen (hf : Hol f) (h : ∀ ψ, (∀ σ : Emb p (K v), wt (twist δ (φ v) ψ) σ = wt (twist δ (φ v) χ) σ) →
    Gen (twist δ (φ v) ψ) → f ψ = 0) : f χ = 0 := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  by_contra ne
  obtain ⟨ε, e0, e⟩ := tiny_basis.eventually_iff.1
    (((hf.translate χ _ (affinoid_ball (p := p) one_half_lt_one)).tendsto_tiny one_half_pos).eventually_ne (b₂ := 0) (by rwa [mul_one χ]))
  obtain ⟨ν, a, b, c⟩ := Red.exists_unr full (fun _ (_ : Unit) => twist δ (φ v) χ primeUnit₂) e0
  refine e a (h _ (wt_congr ((LocalCharacterWeights.eventually_norm p (K v)).mono fun u hu => Units.ext ?_)) fun j e => c v () j ?_)
  · simp [b v u hu]
  · rw [← e]; exact mul_assoc _ _ _

include hp hE

set_option synthInstance.maxHeartbeats 100000 in
theorem exists_det (s : Shift k δ' δ) : ∃ d : Chars G C → C, Hol d ∧ ∀ χ, Off (twist δ (φ v) χ) → Off (twist δ' (φ v) χ) →
    ∀ x : Emb p (K v) → _, B.vol _ (fun σ => F.shift (shift_twist s (φ v) χ) (x σ)) = d χ * B.vol _ x := by
  classical
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have (χ : Chars G C) (o : Off (twist δ' (φ v) χ)) : ∃ d : C,
      ∀ x : Emb p (K v) → _, B.vol _ (fun σ => F.shift (shift_twist s (φ v) χ) (x σ)) = d * B.vol _ x := by
    obtain ⟨b⟩ := o.nonempty_basis hp
    let w := (B.vol _).compLinearMap (F.shift (shift_twist s (φ v) χ))
    have e (w : _ [⋀^Emb p (K v)]→ₗ[C] C) (x) : w x = w b * b.det x := congr($(w.eq_smul_basis_det b) x)
    exact ⟨w b / B.vol _ b, fun x => (e w x).trans (by rw [e (B.vol _) x, ← mul_assoc, div_mul_cancel₀ _ (vol_basis B o b)])⟩
  choose! d hd using this
  have hol : HolOn {χ : Chars G C | Off (twist δ (φ v) χ) ∧ Off (twist δ' (φ v) χ)} d := fun U hU χ ⟨⟨o, o'⟩, m⟩ => by
    obtain ⟨b⟩ := o'.nonempty_basis hp
    choose x hx e using fun σ => (isFam_twist hU δ' (φ v)).exists_sec hp m o'.2 (b σ)
    obtain ⟨g, g1, g2, g3⟩ := (reg_vol hp B hU m o').2 x hx
    obtain ⟨h, h1, h2, h3⟩ := (reg_vol hp B hU m o).2 _ fun σ => (hx σ).shift F (shift_twist s (φ v))
    refine ⟨_, _, g1.mul hU h3, h1.mul hU g3, mul_ne_zero h2 (mul_ne_zero g2 ?_), fun ψ m => ?_⟩
    · simpa only [e] using vol_basis B o' b
    · simp only [hd ψ m.1.2]; ring
  have ind : Indep p (φ v (BlockBundleRank.P _)) (φ v (StrictBoundaryNorm.gen _)) := by
    let o (v) : (K v)ˣ →* Multiplicative ℚ_[p] := .mk' (fun u => .ofAdd (BlockBundleRank.ord u : ℚ_[p])) fun _ _ => by simp [BlockBundleRank.ord_mul]
    obtain ⟨l, hl⟩ := full fun v => ⟨o v, continuous_of_continuousAt_one (o v) (EventuallyEq.continuousAt (y := 1)
      ((LocalCharacterWeights.eventually_norm p (K v)).mono fun u h => by simp [o, BlockBundleRank.ord_eq_zero.2 h]))⟩
    have e (u) : (l (φ v u)).toAdd = BlockBundleRank.ord u := hl v u
    refine ⟨l, E.ℓ, ?_⟩
    rw [e, e, BlockBundleRank.ord_P, BlockBundleRank.ord_eq_zero.2 (Pow.norm_of_sub_one StrictBoundaryNorm.gen_lt)]
    simp [hE.gen_ne, Module.finrank_pos.ne']
  let Q (b) (χ : Chars G C) := ∃ m, twist δ (φ v) χ = BlockBundleRank.X C m * cond b (BlockBundleRank.Abs (K v) C) 1
  obtain ⟨D, a, b⟩ := hol.hartogs (p := p) fun U _ => ⟨Finset.univ.image fun b => (φ v (BlockBundleRank.P _), φ v (StrictBoundaryNorm.gen _), Classical.epsilon (Q b)),
    fun χ _ n => by
    obtain ⟨b, q⟩ : ∃ b, Q b χ := (not_and_or.1 n).elim exists_of_not_off fun n => by
      obtain ⟨b, m, e⟩ := exists_of_not_off n
      refine ⟨b, m - fun σ => (k σ : ℤ), ?_⟩
      rw [BlockBundleRank.shift_iff.1 (shift_twist s (φ v) χ)] at e
      rw [BlockBundleRank.X_sub]; exact (eq_div_of_mul_eq' (G := Chars _ C) e).trans (mul_div_right_comm (α := Chars _ C) ..)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), ind, ?_⟩
    obtain ⟨m', e'⟩ := Classical.epsilon_spec ⟨χ, q⟩
    generalize Classical.epsilon (Q b) = χ' at e' ⊢
    obtain ⟨m, e⟩ := q
    have key (u) : (χ (φ v u) : C) * BlockBundleRank.X C m' u = χ' (φ v u) * BlockBundleRank.X C m u := mul_left_cancel₀ (δ u).ne_zero <| by
      have a := congr(($e u : C)); have a' := congr(($e' u : C))
      simp only [twist_apply, BlockBundleRank.mul_val, Algebra.algebraMap_self_apply] at a a'
      linear_combination (BlockBundleRank.X C m' u : C) * a - (BlockBundleRank.X C m u : C) * a'
    have sum : ∑ σ, m' σ = ∑ σ, m σ := by
      have := congr(‖$(key (BlockBundleRank.P _))‖)
      simp only [norm_mul, Chars.norm_eq_one (G := G), one_mul, BlockBundleRank.X_P, norm_zpow, Pow.norm_p p C] at this
      exact zpow_right_injective₀ (Pow.inv_p_pos p) (Pow.inv_p_lt p).ne this
    have gen (m) : (BlockBundleRank.X C m (StrictBoundaryNorm.gen (K v)) : C) = algebraMap (PadicAlgCl p) C ((p + 1) ^ ∑ σ, m σ) := by
      rw [BlockBundleRank.X_val, Blk.mono]; congr 1
      simp only [StrictBoundaryNorm.coe_gen, map_add, map_natCast, map_one]
      induction (Finset.univ : Finset (Emb p (K v))) using Finset.cons_induction with
      | empty => simp
      | cons a s h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (Nat.cast_add_one_ne_zero p)]
    constructor <;> refine Units.ext (mul_right_cancel₀ (Units.ne_zero _) ((key _).trans ?_))
    · rw [BlockBundleRank.X_P, BlockBundleRank.X_P, sum]
    · rw [gen, gen, sum]⟩
  exact ⟨D, a, fun χ o o' => b χ ⟨o, o'⟩ ▸ hd χ o'⟩

theorem exists_det_gen (s : Shift k δ' δ) : ∃ u : Chars G C → C, Hol u ∧ ∀ χ, Gen (twist δ (φ v) χ) → ∀ x : Emb p (K v) → _,
    B.vol _ (fun σ => F.shift (shift_twist s (φ v) χ) (x σ)) = wtPoly (twist δ (φ v) χ) k * u χ * B.vol _ x := by
  classical
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have mem : k ∈ AddSubmonoid.closure (.range fun σ : Emb p (K v) => Pi.single σ 1) := by
    rw [pi_eq_sum_univ' k]; exact sum_mem fun σ _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self σ)) _
  induction mem using AddSubmonoid.closure_induction generalizing δ δ' with
  | zero =>
    obtain rfl : δ' = δ := ext_val fun u => by simpa using s u
    exact ⟨_, .const 1, fun χ _ x => by simp [wtPoly, F.shift_self]⟩
  | add a b _ _ ha hb =>
    obtain ⟨η, s₁⟩ := BlockBundleRank.exists_up δ a
    have s₂ : Shift b δ' η := fun u => by simp [s u, s₁ u, pow_add, Finset.prod_mul_distrib, mul_assoc]
    obtain ⟨⟨u, hu, e⟩, u', hu', e'⟩ := And.intro (ha s₁) (hb s₂)
    refine ⟨_, hu.mul hu', fun χ g x => ?_⟩
    have t := shift_twist s₁ (φ v) χ
    simp only [← F.shift_shift t (shift_twist s₂ _ χ) (shift_twist s _ χ)]
    rw [e χ g, e' χ (g.up t)]
    simp only [wtPoly, t.wt_eq, Pi.add_apply, Finset.prod_range_add, Finset.prod_mul_distrib, Nat.cast_add, add_assoc]; ring
  | mem k h =>
    obtain ⟨σ, rfl⟩ := h
    obtain ⟨d, hd, e⟩ := exists_det hp B full hE s
    obtain ⟨c, -, hc⟩ := exists_logForm_wt C univ_mem σ
    have w (χ : Chars G C) : wt (twist δ (φ v) χ) σ = logForm (c.mapDomain (φ v)) χ - -wt δ σ := by
      rw [← logForm_comp, ← hc, sub_neg_eq_add, add_comm, ← BlockBundleRank.wt_mul']; rfl
    obtain ⟨u, hu, q⟩ := hd.logForm_dvd (p := p) (c.mapDomain (φ v)) (-wt δ σ) fun χ z => eq_zero_of_gen δ full hd fun ψ a g => by
      have t := shift_twist s (φ v) ψ
      have o := (g.up t).off
      obtain ⟨b⟩ := o.nonempty_basis hp
      refine (mul_eq_zero.1 ((e ψ g.off o b).symm.trans (AlternatingMap.map_linearDependent _ _ fun i => ?_))).resolve_right (vol_basis B o b)
      have : Nonempty (Emb p (K v)) := ⟨σ⟩
      refine (BlockBundleRank.step_point F hp t g.off o (by rw [a, w, z, sub_self])).2 (top_unique ?_)
      rw [← i.span_eq_top_of_card_eq_finrank (BlockBundleRank.finrank_off hp g.off).symm, Submodule.span_le, Set.range_subset_iff]
      exact fun _ => ⟨_, rfl⟩
    refine ⟨u, hu, fun χ g x => ?_⟩
    rw [e χ g.off (g.up (shift_twist s _ χ)).off, q, ← w, wtPoly, Fintype.prod_eq_single σ fun τ h => by simp [h]]; simp

theorem exists_det_eq (s : Shift k δ' δ) : ∃ u : Chars G C → C, Hol u ∧ ∀ χ, Off (twist δ (φ v) χ) → Off (twist δ' (φ v) χ) →
    (wtPoly (twist δ (φ v) χ) k ≠ 0 → u χ ≠ 0) ∧ ∀ x : Emb p (K v) → _,
    B.vol _ (fun σ => F.shift (shift_twist s (φ v) χ) (x σ)) = wtPoly (twist δ (φ v) χ) k * u χ * B.vol _ x := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨d, hd, e⟩ := exists_det hp B full hE s
  obtain ⟨u, hu, e'⟩ := exists_det_gen hp B full hE s
  have hol : Hol fun χ : Chars G C => wtPoly (twist δ (φ v) χ) k :=
    .prod _ fun σ _ => .prod _ fun _ _ => ((hol_wt σ).affine δ (φ v)).add (.const _)
  refine ⟨u, hu, fun χ o o' => ?_⟩
  have q := sub_eq_zero.1 <| eq_zero_of_gen (χ := χ) δ full (hd.sub (hol.mul hu)) fun ψ _ g => by
    have o := (g.up (shift_twist s (φ v) ψ)).off
    obtain ⟨b⟩ := o.nonempty_basis hp
    exact sub_eq_zero.2 (mul_right_cancel₀ (vol_basis B o b) ((e ψ g.off o b).symm.trans (e' ψ g b)))
  refine ⟨fun n z => ?_, q ▸ e χ o o'⟩
  obtain ⟨b⟩ := o'.nonempty_basis hp
  exact vol_basis B o (b.map (.ofBijective _ (F.shift_bijective hp (shift_twist s _ χ) n.isUnit))) ((e χ o o' b).trans (by simp [q, z]))

end ArtinSoluble.L.Multivectors.SeedGaloisForm
