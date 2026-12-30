import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.EquationAgreement
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.PositiveThetaProfile
import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Main
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Square

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter Topology

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] [NeZero n] {F : CoverField L}

local notation "𝔽" => CoverField.of N

def HaveSameLegs {Ω : Lin} [Tensor Ω] (σ : SitedFieldEmbedding (Sht (matrices L) n) Ω) (τ : SitedFieldEmbedding F.Sq Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι),
  legField L n (F.incl X) → σ (Sht.leg₁ L n (F.incl X)) = τ (F.leg₁ X) ∧ σ (Sht.leg₂ L n (F.incl X)) = τ (F.leg₂ X)

def Shares (𝓗 : Setting L n) (φ : Exponent n) (U : ℕ → InvertibleMatrixClass F.Sq) : Prop := ∃ (a : _) (b : ℕ → Auto F.Sq), 𝓗.isUnits.Agrees φ a ∧
  (∀ h ∈ F.sqSizes, h.matrixSizes.Agree (hyperfilter ℕ) (fun i => matrixClass (b i)) U) ∧
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] ⦃σ : SitedFieldEmbedding _ Ω⦄ ⦃τ⦄, HaveSameLegs σ τ → ∀ i, σ (a i).1.graph = τ (b i).1.graph

theorem isBand_lift [IsGauss (Fld n)] (le : legField L n ≤ N.field) {f} (h : lift (fixing le) f ∈ balanced R.curve.square) : IsBand N n (lift (fixing le) f) f := by
  obtain ⟨θ, θ', m, e⟩ := h
  have i := integrable_of_both (m.1.integrable.sub m.2.1.integrable)
  exact ⟨le, e ▸ m.1.continuous.sub m.2.1.continuous, e ▸ ⟨i.1, i.2.2⟩, fun _ => rfl⟩

section
variable {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) (le : legField L n ≤ N.field) (𝓗 : Setting L n) {χ : ℕ →₀ ℝ}
include h rich

theorem eventually_shares_of_hasProfile [IsGauss (Fld n)] [RankOne n] {L₀ : Lin} [World L₀] [Sheaves L₀] [Places L₀] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y}
    {R₀ : Realisation M L₀} (isRich_base₂ : (consts R₀.curve).Rich) (lie : Z.Lie) (lie₀ : Y.Lie) (field : M.field = legField L n) {f φ}
    (a : lift (fixing le) f ∈ balanced R.curve.square) (a₀ : lift (fixing field.ge) f ∈ balanced R₀.curve.square) (prof : HasProfile φ f)
    (eq : D χ = (lift (fixing le) f, 0, 0)) : ∀ᶠ p in R.ext.copies, Shares 𝓗 φ (u p χ) := by
  have b := isBand_lift le a; have b₀ := isBand_lift field.ge a₀
  obtain ⟨⟨_, _, m, x⟩, _, _, m₀, x₀⟩ := And.intro a a₀
  choose e k _ using fun i : ℕ => exists_equation lie rich m (Nat.one_div_pos_of_nat (n := i))
  choose e₀ k₀ _ using fun i : ℕ => exists_equation lie₀ isRich_base₂ m₀ (Nat.one_div_pos_of_nat (n := i))
  rw [x] at k; rw [x₀] at k₀
  obtain ⟨j, legs, same⟩ := exists_inclusion (F := .of M) (G := 𝔽) (field.le.trans le)
  obtain ⟨γ, o⟩ := exists_onLegs field.le
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [agree_equations k k₀ lie lie₀ b b₀ (same ·), h.agree rich χ (e := fun i => (e i).formula) (X := fun p i => (e i).matrix p)
    (mul_zero (5 : ℝ) ▸ zero.const_mul 5) (.of_forall fun i => ⟨eq ▸ ((k i).isFor.mono (by linarith [(k i).pos])).has,
      ((e i).formula_copy.and ((k i).isFor.1.nearIso 1 1).2).mono fun p c => c.1 ▸ ((e i).completes p).near c.2⟩)] with p far near
  obtain ⟨q, far, sights⟩ := (far.and ((eventually_all_finset 𝓗.sights).2 fun s _ =>
    Base.agrees (s := 0) (t := 0) (φ := φ) k₀ zero lie₀ b₀ field.le s.isFar (by simpa using prof))).exists
  choose v rep using fun i => ((e₀ i).matrix q).exists_rep
  simp only [← rep, InvertibleMatrixClass.emb_matrixClass] at far sights
  refine ⟨fun i => Auto.hom γ.toHom (v i), fun i => Auto.hom j.toHom (v i), FarHeightComposite.forall_heights.2 fun s m =>
    s.agree_of_gap ((sights s m γ o).mono_left Nat.hyperfilter_le_atTop) ((𝓗.agrees m _).mono_left Nat.hyperfilter_le_atTop),
    fun H m => far H m _ ((near H m).symm.comp (f := id) Nat.hyperfilter_le_atTop), fun Ω _ σ τ tie i => ?_⟩
  have key {ι : Type} [Finite ι] (X : (CoverField.of M).lin.Sub ι) :
      σ (γ ((CoverField.of M).leg₁ X)) = τ (j ((CoverField.of M).leg₁ X)) ∧ σ (γ ((CoverField.of M).leg₂ X)) = τ (j ((CoverField.of M).leg₂ X)) := by
    obtain ⟨A, e, x, y⟩ := legs X
    rw [x, y, (o X).1, (o X).2, (closedFlow L).zero ((CoverField.of M).closure_incl X), ← e]
    exact tie A (e ▸ field.le (M.field.incl_mem X))
  rw [Auto.graph_hom, Auto.graph_hom]
  exact CoverField.ext_legs (σ.comp γ) (τ.comp j) (fun _ _ X => (key X).1) (fun _ _ X => (key X).2) _

include le in
theorem shares_number [Subsingleton (NumberField.InfinitePlace (Fld n))] (a : (Fld n)ˣ) :
    (D χ = (0, divOf R a, 0) → ∀ᶠ p in R.ext.copies, Shares 𝓗 (anomalyExponent a) (u p χ)) ∧
      (D χ = (0, 0, divOf R a) → ∀ᶠ p in R.ext.copies, Shares 𝓗 (anomalyExponent a).exponentFieldMirror (u p χ)) := by
  obtain ⟨x, im⟩ := exists_imitates L (isRound a.1)
  obtain ⟨x, rfl⟩ : ∃ y : ℕ → Auto L, (fun i => matrixClass (y i)) = x := ⟨fun i => (x i).rep, by simp⟩
  have m (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (im.1 i)
  obtain ⟨w, e⟩ : ∃ w : ℕ → Auto (𝔽).lin, ∀ i, (𝔽).incl (w i).1.graph = (x i).1.graph :=
    ⟨fun i => Auto.map (𝔽).field.toLin.toPHom (x i), fun i => (congrArg _ (Auto.graph_map (𝔽).field.toLin.toPHom (le (m i)))).trans ((𝔽).field.incl_toLin (le (m i)))⟩
  have k := h.agree_number rich (isRound a.1) (x := fun i => matrixClass (w i)) (by simpa only [InvertibleMatrixClass.emb_eq _ (e _)] using im) χ
  simp only [InvertibleMatrixClass.emb_matrixClass] at k
  obtain ⟨⟨y, s, p⟩, z, t, q⟩ := And.intro (JointVariety.agrees_map 𝓗 m im.isUnitOf_first) (JointVariety.agrees_map 𝓗 m im.isUnitOf_second)
  refine ⟨fun eq => (k.1 eq).mono fun _ k => ⟨y, fun i => Auto.hom (𝔽).leg₁.toHom (w i), s, fun H m => (k H m).symm.comp (f := id) Nat.hyperfilter_le_atTop,
    fun Ω _ σ τ tie i => ?_⟩, fun eq => (k.2 eq).mono fun _ k => ⟨z, fun i => Auto.hom (𝔽).leg₂.toHom (w i), t,
      fun H m => (k H m).symm.comp (f := id) Nat.hyperfilter_le_atTop, fun Ω _ σ τ tie i => ?_⟩⟩
  · rw [p, Auto.graph_hom, ← e]; exact (tie _ (e i ▸ m i)).1
  · rw [q, Auto.graph_hom, ← e]; exact (tie _ (e i ▸ m i)).2

end

open FormsAsCovers.Period.Over Grand.Limit Grand.Place
open scoped Grand.Volume

variable {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {P : Type} [Meets (2 * frank n - 1) P] {x : P → Pair n × (ℕ → ℝ)} {S : Set (Pair n × (ℕ → ℝ))}

theorem ae_nonpos {𝓒 f} (J : Total 𝓖 𝓗 𝓒 f) (r : Realises x J.numbers S) {φ} (m : J.monos.Mono (-φ) 1) : ∀ᶠ p in almost P, |val (x p) φ| ≤ 0 := by
  obtain ⟨M, -, below⟩ := J.exists_below J.holds_third 𝓒.isUnits
  replace below := below (ψ := f 0) (χ := φ) (fun a => by simpa [-map_zero, Prod.mk_zero_zero] using J.monos.mul m (J.mono_third a)) le_rfl fun h m => by
    rw [map_zero]; exact (𝓒.isUnits.agrees_one h m).symm.within (by simpa using Sizes.Within.const h.matrixSizes.one)
  have unit := (r.mem_units _).2 ⟨φ, rfl⟩
  have div : IsDivisor fun p => |val (x p) φ| := (IsConvex.max (Divisors.unit_mem unit) (Divisors.unit_mem (neg_mem unit))).isDivisor
  refine almost_nonpos fun H poly ε e => ⟨_, div, fun _ => abs_nonneg _, fun _ => le_rfl, ?_⟩
  have shape (i) : ∃ Δ, IsPolytope Δ ∧ ∀ p, H i p = Δ (val (x p)) := by
    obtain ⟨s, n, u, e⟩ := poly i
    choose! ψ k using fun v m => (r.mem_units v).1 (u v m)
    exact ⟨_, .fun_finsetSup' n fun v _ => isPolytope_unit (ψ v), fun p => (e p).trans (Finset.sup'_congr n rfl fun v m => (congrFun (k v m) p).symm)⟩
  choose Δ q eq using shape
  have sum : IsPolytope (∑ i, Δ i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => q i
  have c := r.computes (D := Fin.cons (fun G => |G φ|) fun _ : Fin (2 * frank n - 1) => ∑ i, Δ i) (Fin.cases (isToric_abs φ) fun _ => sum.toric)
  have l := below.le sum
  rw [(posPart_eq_self (a := fun G : Val (Wide n) => |G φ|)).2 fun _ => abs_nonneg _, mul_zero, zero_mul] at l
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const, Finset.sum_apply, ← eq] at c
  refine (Graph.prod_le_pow (Graph.deg ∘ₗ .mulLeft ℝ (cl fun p => |val (x p) φ|)) (fun _ n => n.nonneg div fun _ => abs_nonneg _) fun i => (poly i).convex).trans ?_
  rw [Fintype.card_fin]; exact c.trans_le (l.trans e.le)

theorem Shares.ae_eq {𝓜 : F.Moderate} {𝓣 : F.Two} {u : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq} {U cauchy φ χ} (h : Shares 𝓗 φ (u χ))
    (J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..)) (tie : HaveSameLegs (F := F) J.left J.third) (r : Realises x J.numbers S) :
    ∀ᶠ p in almost P, extra (x p).2 χ = (x p).1.det.val φ := by
  obtain ⟨a, b, s, t, e⟩ := h
  replace e := e (σ := J.right) (τ := J.third) fun _ _ X m => by
    rw [legField_base] at m; rw [← (J.legs m).1, ← (J.legs m).2]; exact tie X m
  have k := J.mono_third (χ := χ) (a := b) fun h m => by simpa using (𝓣.isUnits_sq.agrees_one h m).mul (t h m)
  rw [← show JointVariety.ops J.right a = JointVariety.ops J.third b from funext fun i => by rw [← Laurent.Op.graph_inj]; simp only [Laurent.graph_ofFEmb, Volume.graph_ofMap]; exact e i] at k
  obtain ⟨c, m, one, -⟩ := J.monos.inv (J.mono_right s)
  refine (ae_nonpos J r (φ := ((0, -φ), χ)) (by simpa [one] using J.monos.mul k m)).mono fun p z => ?_
  exact (neg_add_eq_zero.1 (by simpa [val, Pair.val] using z)).symm

end FormsAsCovers.Cover.Link
