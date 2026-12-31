import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.LucasCongruence
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.SplitPrimeDivisor
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.CodeFiniteCover
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.WeilGroupAction
import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Powers Powers.Points Real
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)
open Powers.Cover (ConstantUltralimit constantModelUltralimit stay to_stay keeps_stay)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι]

variable (L n) in
abbrev Both : Lin := (coverField n (Kbar L)).lin

variable (L n) in
abbrev Both.one : SitedFieldEmbedding (RankOneShtuka L n) (Both L n) := coverOne n (Kbar L)

variable (L n) in
abbrev Both.sq : SitedFieldEmbedding (Kbar L).Sq (Both L n) := coverSquare n (Kbar L)

theorem rankOne_eq (B) (X : (RankOneShtuka L n).Sub ι) : (rankOne L n B).emb X = ulim B.𝒰 fun i => (Kbar L).field.toLin (value X (B.ξ i)) :=
  ((Kbar L).incl.upow _).eq_iff.1 (by rw [Shtuka.Base.Point.incl_emb, emb_rankOne, ultrapower_ultralimit]; simp only [(Kbar L).field.incl_toLin (closure_value X _)])

theorem Both.incl_sq (A : (Kbar L).Sq.Sub ι) : (coverField n (Kbar L)).incl (sq L n A) = CoverField.toPow (le_bar _) graphs.far A := incl_coverSquare A

@[simp] theorem toBar_bar (Z : (Kbar L).lin.Sub ι) : toBar (Kbar L) Z = Z := SubField.toLin_incl Z

theorem Both.induction {Ω : Lin} [Tensor Ω] (σ : SitedFieldEmbedding (Both L n) Ω) {E : SubField Ω} (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), E (σ (one L n X)))
    (a : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), E (σ (sq L n ((Kbar L).leg₁ X))))
    (b : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), E (σ (sq L n ((Kbar L).leg₂ X)))) (A : Lin.Sub _ ι) : E (σ A) :=
  cover_generated.ge.trans (c := E.preimage σ) (sup_le ((SitedFieldEmbedding.range_le _).2 h) ((SitedFieldEmbedding.range_le _).2 fun _ _ => CoverField.mem_of_legs (G := E.preimage (σ.comp (sq L n))) a b)) trivial

theorem Both.one_leg₁ {Z : (Kbar L).lin.Sub ι} (m : legField L (base n) ((Kbar L).incl Z)) : one L n (Sht.leg₁ L _ ((Kbar L).incl Z)) = sq L n ((Kbar L).leg₁ Z) :=
  cover_ext (by rw [incl_coverOne, incl_sq, Shtuka.Base.Point.emb_leg₁ _ m, CoverField.toPow_leg₁, toBar_bar])

theorem Both.one_leg₂ {Z : (Kbar L).lin.Sub ι} (m : legField L (base n) ((Kbar L).incl Z)) : one L n (Sht.leg₂ L _ ((Kbar L).incl Z)) = sq L n ((Kbar L).leg₂ Z) :=
  cover_ext (by rw [incl_coverOne, incl_sq, Shtuka.Base.Point.emb_leg₂ _ m, CoverField.toPow_leg₂, toBar_bar])

def FlowsBack (j : SitedFieldEmbedding (Both L n) (ConstantUltralimit L)) : Prop := ∀ {ι : Type} [Finite ι] {A} {Y : ℕ → (Kbar L).lin.Sub ι},
  (coverField n (Kbar L)).incl A = ulim graphs.𝒰 Y → (constantModelUltralimit L).To (fun i => frob L (-i) ((Kbar L).incl (Y i))) (j A)

variable (L n) in
theorem exists_flowsBack : ∃ j : SitedFieldEmbedding (Both L n) (ConstantUltralimit L), FlowsBack j := by
  obtain ⟨back, e⟩ : ∃ back : SitedFieldEmbedding (graphs.Field L) (FieldUltrapower (hyperfilter ℕ) L), ∀ {ι : Type} [Finite ι] (Y : ℕ → (Kbar L).lin.Sub ι),
      back (ulim graphs.𝒰 Y) = ulim _ fun i : ℕ => frob L (-i) ((Kbar L).incl (Y i)) :=
    ⟨.uprod (hyperfilter ℕ) fun i => (Kbar L).incl.comp ((Kbar L).flow (-i)), fun Y => (SitedFieldEmbedding.uprod_ultralimit (𝒰 := hyperfilter ℕ) _ Y).trans (by simp only [SitedFieldEmbedding.comp_apply, CoverField.incl_flow])⟩
  suffices coverField n (Kbar L) ≤ (constantModelUltralimit L).toUProd.range.preimage back from
    ((constantModelUltralimit L).toUProd.exists_lift (back.comp (SubField.incl _)) fun _ _ A => this (SubField.incl_mem _ A)).imp fun j h _ _ A Y eq =>
      (constantModelUltralimit L).to_iff.2 (by rw [h, SitedFieldEmbedding.comp_apply, eq, e])
  refine sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ?_) ((SitedFieldEmbedding.range_le _).2 fun _ _ => CoverField.mem_of_legs (G := .preimage (CoverField.toPow (le_bar _) graphs.far)
    ((constantModelUltralimit L).toUProd.range.preimage back)) (fun _ _ X => ?_) fun _ _ X => ?_) <;>
    simp only [SubField.preimage_apply, rankOne_eq, CoverField.toPow_leg₁, CoverField.toPow_leg₂, ← ulim_const_eq_ultrapowerDiagonal, e, (constantModelUltralimit L).range_toUProd]
  · refine fun ε pos => (exists_size X pos).imp fun C h => (graphs.tendsto.eventually h).mono fun i h => (h (-i)).imp fun B ⟨b, low, near⟩ =>
      ⟨b, by beta_reduce; rwa [(Kbar L).field.incl_toLin (closure_value X _)], by simpa [graphs] using low⟩
  · simpa only [CoverField.incl_flow] using ((Kbar L).to_frozen (toBar _ X)).tame
  · simpa only [← CoverField.incl_flow, CoverField.flow_flow, graphs, neg_add_cancel] using (to_stay ((Kbar L).incl ((Kbar L).flow 0 (toBar _ X)))).tame

theorem tendsto_value_shift {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) (c) : Tendsto (fun s => dist (value X (s + Ideles.pos c)) (value (shift L n c X) s)) atTop (𝓝 0) := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le dist_nonneg, fun ε pos => ?_⟩
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (half_pos pos)
  filter_upwards [(tendsto_atTop_add_const_right _ (Ideles.pos (z : IdeleClass₂ n)) tendsto_id).eventually (eventually_gap isCompact_singleton (radial_iff.1 fix) gap),
    (tendsto_gap_shift X z e).eventually_lt_const gap] with s a b
  exact (e.dist_le_gap ..).trans_lt ((add_lt_add (a (onePoint (ideleGL _ z * std n s)) (isLinear_onePoint (mul_mem (ideleGL_mem ..) (shrink_mem _))) (onePoint_ne _)
    (by simp [density_mul, log_mul (density_pos _).ne', log_density_ideleGL, add_comm])) b).trans_eq (add_halves ε))

namespace FlowsBack
variable {j : SitedFieldEmbedding (Both L n) (ConstantUltralimit L)} (h : FlowsBack j)
include h

theorem leg₁ (Z : (Kbar L).lin.Sub ι) : j (Both.sq L n ((Kbar L).leg₁ Z)) = (Kbar L).frozen Z :=
  (h ((Both.incl_sq _).trans ((CoverField.toPow_leg₁ ..).trans (ulim_const_eq_ultrapowerDiagonal _).symm))).unique
    (by simpa only [SubField.incl_inclusion, CoverField.incl_flow] using (Kbar L).to_frozen Z)

theorem leg₂ (Z : (Kbar L).lin.Sub ι) : j (Both.sq L n ((Kbar L).leg₂ Z)) = stay L ((Kbar L).incl Z) :=
  (h ((Both.incl_sq _).trans (CoverField.toPow_leg₂ ..))).unique
    (by simpa only [← CoverField.incl_flow, CoverField.flow_flow, graphs, neg_add_cancel, CoverField.flow_zero, SubField.incl_inclusion] using to_stay ((Kbar L).incl Z))

theorem to_shift {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) (ξ) : (constantModelUltralimit L).To (fun i => frob L (-i) (value X (i + ξ))) (j (Both.one L n (shift L n (Ideles.real _ ξ) X))) :=
  (h ((incl_coverOne _).trans (rankOne_eq ..))).congr_dist <| ((tendsto_value_shift fix (Ideles.real _ ξ)).comp graphs.tendsto).congr fun i => by
    rw [(Kbar L).field.incl_toLin (closure_value ..), (frob L _).dist_eq (closure_value ..) (closure_value ..), Ideles.pos_real]; rfl

theorem precode {M : Lin} [World M] (ψ : Ext (ConstantUltralimit L) M) {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) :
    Precode ((matrices L).map (ψ.comp (stay L))) {p | SplitsIn (Fld (base n)) p} fun ξ => ψ (j (Both.one L n (shift L n (Ideles.real _ ξ) X))) := by
  have far (ξ : ℝ) : Tendsto (fun i : ℕ => i + ξ) (hyperfilter ℕ) atTop := tendsto_atTop_add_const_right _ _ graphs.tendsto
  refine ⟨fun ε pos => (exists_size X pos).imp fun C size ξ => ?_, fun ε pos => (exists_congruent fix pos).imp fun c ⟨c0, cong⟩ => ⟨c0, fun ξ => mostPrimes_le ?_⟩⟩
  · obtain ⟨B, b, low, near⟩ := ModelUltralimit.hasSize_of_eventually (s := C * exp ξ) (δ := ε) (h.to_shift fix ξ) (((far ξ).eventually size).mono fun i h => by simpa using h (-i))
    exact ⟨ψ B, ψ.bdl_iff.2 b, by rwa [Emb.dist_eq], by rwa [ψ.ht_eq b]⟩
  obtain ⟨P, late, Q, large, cong⟩ := eventually_prod_iff.1 cong
  filter_upwards [FPrime.eventually_over large, eventually_distAt_le (ι := ι) (matrices L) (embeddingInAlgebraicClosure₂ (base n))] with p large sum split
  have r0 : 0 < c * exp ξ * (log (p : ℕ) / (p : ℕ)) := mul_pos (by positivity) (Integers.weight_pos p)
  rw [AllFields.splitting_map]
  change distAt (_ • ψ.div ((stay L).div _)) _ _ ≤ _
  rw [← map_smul, ← map_smul, ψ.distAt_eq]
  refine le_of_tendsto ((h.to_shift fix _).tendsto_distAt (h.to_shift fix _) (((stay L).divisorDegree_div _).trans_ne (posDiv_cross c0 ξ p).pos.ne'))
    (((far (ξ - log (p : ℕ))).eventually late).mono fun i late => ?_)
  rw [show (constantModelUltralimit L).term i ((stay L).div _) = _ from (constantModelUltralimit L).exists_ext.choose_spec.2.1 ..]
  refine sum split r0 fun f => le_of_eq_of_le ?_ ((distAt_comm (posDiv_power _ (by positivity)) ..).trans_le (cong late (large f) (-i)))
  simp only [power, neg_add_cancel_left, add_assoc, sub_add_cancel, exp_sub, exp_log (Integers.prime_pos p)]
  congr 2; ring

end FlowsBack

theorem uniformContinuous_shift (X : (RankOneShtuka L n).Sub ι) : UniformContinuous fun ξ => shift L n (Ideles.real _ ξ) X :=
  Metric.uniformContinuous_iff.2 fun ε pos => (Metric.continuous_iff.1 (((shift L n).continuous X).comp Ideles.continuous_real) 0 ε pos).imp fun _ => .imp_right fun h s t near => by
    have := h (s - t) (by rwa [dist_zero_right])
    rwa [← (shift L n (Ideles.real _ t)).dist_eq, Function.comp, Function.comp, ← Action.mul_apply, ← Action.mul_apply, ← Ideles.real_add, ← Ideles.real_add,
      sub_add_cancel, zero_add] at this

variable (L n) in
structure Stage where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  k : SubField Ω
  [exact : Volume.Exact k]
  ρ : Action (absolute L).Z Ω
  j : SitedFieldEmbedding (Both L n) Ω
  const {ι : Type} [Finite ι] (z) {X : Ω.Sub ι} : k X → ρ z X = X
  leg₁ {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : k (j (Both.sq L n ((Kbar L).leg₁ X)))
  leg₂ {ι : Type} [Finite ι] (z) (X : Lin.Sub _ ι) : ρ z (j (Both.sq L n ((Kbar L).leg₂ X))) = j (Both.sq L n ((Kbar L).leg₂ ((absolute L).act z X)))
  top : k ⊔ (j.comp ((Both.sq L n).comp (Kbar L).leg₂)).range = ⊤
  time {ι : Type} [Finite ι] {X : Lin.Sub _ ι} (t) : radial L n X → ρ ((absolute L).time t) (j (Both.one L n X)) = j (Both.one L n (shift L n (Ideles.real _ t) X))
  chebotarev [IsGalois ℚ (Fld (base n))] {ι : Type} [Finite ι] {X : Lin.Sub _ ι} {S : Subgroup (absolute L).Z.ker} [S.Normal] : radial L n X →
    S.index = Module.finrank ℚ (Fld (base n)) → letI Y := j (Both.one L n X); (∀ g : (absolute L).Z.ker, ρ g Y = Y → g ∈ S) → ∀ g ∈ S, ∃ x, ρ (x * g * x⁻¹ : (absolute L).Z.ker) Y = Y

attribute [instance] Stage.tensor Stage.complete Stage.exact

theorem radial_isRich : (radial L n).Rich := rich_of_le (k := Sht.consts _ _) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => Sht.leg₁_const (n := base n) C ▸ radial_leg₁ (legField_const C))

theorem hasRoots_radial {Ω : Lin} [Tensor Ω] [Complete Ω] (σ : SitedFieldEmbedding (RankOneShtuka L n) Ω) {E : SubField Ω} (h : radial L n ≤ E.preimage σ) : E.HasRoots σ.range :=
  (Action.isGalois _).hasRoots radial_isRich σ h

instance : Nonempty (Stage L n) := by
  obtain ⟨j, back⟩ := exists_flowsBack L n
  obtain ⟨M, _, ψ, keeps, _⟩ := Large.exists_large ((stay L).weak.primes (thetaCode L).primes) ((constantModelUltralimit L).hasSwaps fun _ => Integers.Large.swaps)
  let φ := ψ.comp (stay L)
  replace keeps : φ.KeepsSlopes := (keeps.comp (keeps_stay L)).slopes
  let _ := Arith.map φ
  obtain ⟨N, same⟩ := Congruence.Covers.exists_sameCover (absolute L).N φ keeps
  have gen : intClosure M ≤ constants M ⊔ (absolute L).N.field.image φ.toFieldEmbedding := ((Integers.fieldOfIntegers.2 L (thetaCode L)).2.2.2 (absolute L).N.galExt
    ((absolute L).eq ▸ (closedFlow L).isClosure) M φ keeps).1.le (closedFlow M).isClosure.1
  have all : intClosure M ≤ N.field := gen.trans (sup_le N.act.constants_le ((SubField.gc _ _ _).2 fun _ _ _ => same.mem))
  let G : Weil (Kbar M) := ⟨_, N, (exists_act_frob (L := M) N 0).1.antisymm all⟩
  let σ := ψ.toFieldEmbedding.comp (j.comp (Both.one L n))
  have uniform {ι : Type} [Finite ι] (X : (RankOneShtuka L n).Sub ι) := σ.isometry.uniformContinuous.comp (uniformContinuous_shift X)
  have finite {ι : Type} [Finite ι] {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) := exists_finite (L := M) (back.precode ψ fix) (hasPositivePrimeWeight_splitsIn _) (uniform X)
  simp only [Ideles.real_zero, Action.one_apply] at finite
  have consts := (Kbar M).constants_le
  have one : σ.range ≤ intClosure M := le_sup_right.trans <| (Integers.isClosure_of_le (closedFlow M).isClosure (intField_le_closure M) le_rfl).le <|
    (hasRoots_radial σ fun _ _ _ fix => have ⟨_, P, _, m, _⟩ := finite fix; (exists_act_frob P 0).1 m).isGaloisExt (Integers.hasPackings consts)
  have mem ⦃ι : Type⦄ [Finite ι] := Both.induction (ι := ι) (ψ.toFieldEmbedding.comp j) (E := (Kbar M).field) (fun _ _ X => one (σ.range_self X))
    (fun _ _ X => by rw [SitedFieldEmbedding.comp_apply, back.leg₁]; exact consts (ψ.neutral_iff.2 (CoverField.neutral_frozen _ X)))
    fun _ _ X => by rw [SitedFieldEmbedding.comp_apply, back.leg₂]; exact G.eq.le (same.mem ((absolute L).mem X))
  obtain ⟨i, e⟩ : ∃ i : SitedFieldEmbedding (Both L n) (Kbar M).lin, ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), (Kbar M).incl (i X) = ψ (j X) :=
    ⟨(ψ.toFieldEmbedding.comp j).codRestrict _ mem, fun _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  refine ⟨_, (Kbar M).consts, G.act, i, ?_, fun X => ?_, fun z X => ?_, top_unique fun _ _ X _ => ?_, fun {_ _ X} t fix => ?_, fun {_ _ _ X S _} fix index => ?_⟩
  · rintro _ _ z _ ⟨C, -, rfl⟩; exact G.act_const z C
  · rw [CoverField.consts_iff, e, back.leg₁, ψ.neutral_iff]; exact CoverField.neutral_frozen _ X
  · rw [← (Kbar M).incl.eq_iff, G.incl_act, e, e, back.leg₂, back.leg₂, Weil.incl_act]; exact same.act z ((absolute L).mem X)
  · refine (SubField.preimage_image (Kbar M).incl).le (SubField.preimage_apply.2
      (gen.trans (sup_le (fun _ _ C c => ?_) ((SubField.gc _ _ _).2 fun _ _ Y m => ?_)) ((Kbar M).closure_incl X)))
    · obtain ⟨C, rfl⟩ := SubField.exists_incl _ (consts c)
      exact ⟨C, SubField.sup_left ((CoverField.consts_iff _).2 c), rfl⟩
    · obtain ⟨Y, rfl⟩ := SubField.exists_incl _ ((absolute L).eq.le m)
      exact ⟨_, SubField.sup_right (SitedFieldEmbedding.range_self _ Y), (e _).trans (congrArg (ψ ·) (back.leg₂ Y))⟩
  · obtain ⟨Y, P, _, m, flow⟩ := finite fix
    obtain ⟨f, res⟩ := Legs.exists_restricts N P ((exists_act_frob P 0).1.trans all)
    rw [← (Kbar M).incl.eq_iff, G.incl_act, e, e, ← flow, ← eq_real (ζ := (f <| (absolute L).time ·)) (by simp [res.pos_eq]) (by simp [Weil.time_add])]
    exact (res.act_eq _ m).symm
  · have := @exists_conj M _ _ _ _ _ _ _ (back.precode ψ fix) (hasPositivePrimeWeight_splitsIn _) (uniform X) N all S _ (index ▸ hasShare_splits _)
    simp only [Ideles.real_zero, Action.one_apply] at this
    simp only [← (Kbar M).incl.eq_iff, G.incl_act, e]
    exact fun le _ => this le

end FormsAsCovers.Cover.ClassField
