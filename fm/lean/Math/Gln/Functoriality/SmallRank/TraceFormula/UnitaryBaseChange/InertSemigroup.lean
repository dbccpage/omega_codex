import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertHeckeOperators
open AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem kind_comm {v : V E} {J J'} {t t' : LocalInvolutionMatrixUnits n v} (h : Kind J t) (h' : Kind J' t') : Commute t t' := by
  rcases h with ⟨-, rfl⟩ | ⟨τ, e, -⟩
  · exact Commute.one_left _
  rcases h' with ⟨-, rfl⟩ | ⟨τ', e', -⟩
  · exact Commute.one_right _
  refine Units.ext ?_
  show t.val.m * t'.val.m = t'.val.m * t.val.m
  rw [e, e', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [mul_comm]
theorem kind_one (hn : 1 ≤ n) {v : V E} {J} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) (ht : t ∈ IntegralLevelSubgroup n v) : t = 1 := by
  rcases h with ⟨-, rfl⟩ | ⟨τ, e, h⟩
  · rfl
  have k := UnitaryLift.mem_KA'.1 ((Subgroup.closure_le _).2 (fun _ h => h.1) ht)
  have ei : (t⁻¹).val.m = Matrix.diagonal fun a => ((τ a)⁻¹).val := by
    have : t.val.m * Matrix.diagonal (fun a => ((τ a)⁻¹).val) = 1 := by rw [e, Matrix.diagonal_mul_diagonal]; simp
    exact (Units.inv_eq_of_mul_eq_one_right this)
  have o : ‖(1 : SemilocalCompletion v)‖ = 1 := by
    have : Nonempty (Ov v) := ⟨chosenPlaceAbove₂ v⟩
    exact norm_one (α := (w : Ov v) → Fv E w.1)
  have u : ∀ a, ‖(τ a).val‖ = 1 := fun a => by
    have a1 : ‖(τ a).val‖ ≤ 1 := by have := k.1 a a; rwa [show t.val a a = (τ a).val from (congrFun (congrFun e a) a).trans (by simp)] at this
    have a2 : ‖((τ a)⁻¹).val‖ ≤ 1 := by
      exact le_of_eq_of_le (congrArg norm ((congrFun (congrFun ei a) a).trans (Matrix.diagonal_apply_eq _ a)).symm) (k.2 a a)
    have := norm_mul_le (τ a).val ((τ a)⁻¹).val
    rw [Units.mul_inv, o] at this
    nlinarith [norm_nonneg (τ a).val]
  rcases h with ⟨-, h⟩ | ⟨-, -, h, h1, -⟩
  · have := h ((ixE n).symm ⟨0, by omega⟩) ((ixE n).symm ⟨1, by omega⟩) (by simp [Fin.lt_def])
    simp [u] at this
  · refine Units.ext (e.trans ?_)
    have : ∀ a, τ a = 1 := fun a => (h a _ (by rw [u, u])).trans h1
    simp [this]; rfl
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅} {L : FrameLevel₂ Z}
def Ok (L : FrameLevel₂ Z) (x : FiniteAdelicUnits₃ E 𝔅) : Prop := x ∈ TrivialAtSplitPlaces E 𝔅 ∧ ∀ v (hv : ¬ Split v), Kind (L.Jv v) (Z.prI hv x)
theorem _root_.UnitaryBaseChange.Sg.ok {Λ} (h : Sg L Λ) {x} (hx : x ∈ Λ) : Ok L x := ⟨mem_trivialAtSplitPlaces_iff.2 (h.spl x hx), h.kind x hx⟩
theorem Ok.fin (hn : 1 ≤ n) {x} (h : Ok L x) : {v : {v : V E // ¬ Split v} | Z.prI v.2 x ≠ 1}.Finite := by
  refine ((Z.ae x).preimage (f := fun v : {v : V E // ¬ Split v} => (chosenPlaceAbove₂ v.1).1) fun a _ b _ e => Subtype.ext ?_).subset fun v hv k => ?_
  · exact (orb_eq a.2 (chosenPlaceAbove₂ a.1).2).symm.trans ((congrArg _ e).trans (orb_eq b.2 (chosenPlaceAbove₂ b.1).2))
  · exact hv (kind_one hn (h.2 _ v.2) ((K_iff Z v.2 (chosenPlaceAbove₂ v.1).2 x).1 k))
variable (hM : InertHeckeMultiplicativity) (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n)
include hM hE hn
theorem inG_nG {v : V E} (hv : ¬ Split v) {J} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) : inG (nG t) = twistedNorm₂ t := by
  obtain ⟨m, -, -, -, -, k⟩ := hM E n v hE hv hn
  have c := (kind_comm h (k J t t h h).2.1).inv_right
  rw [inv_inv] at c
  refine Classical.epsilon_spec ((m _).1 ?_)
  show star (twistedNorm₂ t) * twistedNorm₂ t = 1
  rw [twistedNorm₂, star_mul, star_inv, star_star, mul_assoc, ← mul_assoc t⁻¹, ← mul_inv_rev, ← c.eq, mul_inv_rev]; group
theorem coe_nF {x} (h : Ok L x) : (nF x).1 = twistedNorm₂ x := by
  have b : twistedNorm₂ x ∈ TrivialAtSplitPlaces E 𝔅 := mul_mem (inv_mem (star_mem_trivialAtSplitPlaces Z h.1)) h.1
  refine Classical.epsilon_spec (p := fun s : FiniteAdelicUnitaryGroup₃ E 𝔅 => s.1 = twistedNorm₂ x) ⟨⟨_, BH_ext_prI Z (mul_mem (star_mem_trivialAtSplitPlaces Z b) b) (one_mem _) fun v hv => ?_⟩, rfl⟩
  rw [map_mul, prI_map_star, prI_nrmT, map_one, ← inG_nG hM hE hn hv (h.2 v hv)]
  exact (mem_unitarySubgroupOfUnits_iff_mem_UG _).2 (nG _).2
theorem pG_nF_eq_nG_prI {x} (h : Ok L x) {v : V E} (hv : ¬ Split v) : pG Z hv (nF x) = nG (Z.prI hv x) :=
  inG_injective (by rw [inG_pG_eq_prI, coe_nF hM hE hn h, prI_nrmT, inG_nG hM hE hn hv (h.2 v hv)])
theorem Ok.mul {x x'} (h : Ok L x) (h' : Ok L x') : Ok L (x * x') := ⟨mul_mem h.1 h'.1, fun v hv => by
  rw [map_mul]; exact ((hM E n v hE hv hn).2.2.2.2.2 _ _ _ (h.2 v hv) (h'.2 v hv)).1⟩
omit hM hE hn in
theorem Ok.comm {x x'} (h : Ok L x) (h' : Ok L x') : Commute x x' := BH_ext_prI Z (mul_mem h.1 h'.1) (mul_mem h'.1 h.1)
  fun v hv => by rw [map_mul, map_mul, (kind_comm (h.2 v hv) (h'.2 v hv)).eq]
theorem nF_mem_trivialAtSplitPlaces {x} (h : Ok L x) : (nF x).1 ∈ TrivialAtSplitPlaces E 𝔅 := by
  rw [coe_nF hM hE hn h]; exact mul_mem (inv_mem (star_mem_trivialAtSplitPlaces Z h.1)) h.1
theorem nF_mul {x x'} (h : Ok L x) (h' : Ok L x') : nF (x * x') = nF x * nF x' := Subtype.ext
  (BH_ext_prI Z (nF_mem_trivialAtSplitPlaces hM hE hn (h.mul hM hE hn h')) (mul_mem (nF_mem_trivialAtSplitPlaces hM hE hn h) (nF_mem_trivialAtSplitPlaces hM hE hn h')) fun v hv => by
    show inG (pG Z hv _) = inG (pG Z hv (nF x * nF x'))
    rw [map_mul (pG Z hv), pG_nF_eq_nG_prI hM hE hn (h.mul hM hE hn h'), pG_nF_eq_nG_prI hM hE hn h, pG_nF_eq_nG_prI hM hE hn h', map_mul (Z.prI hv),
      ((hM E n v hE hv hn).2.2.2.2.2 _ _ _ (h.2 v hv) (h'.2 v hv)).2.2.1])
variable [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [IsTopologicalGroup (FiniteAdelicUnitaryGroup₃ E 𝔅)] (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)))
omit hM hE hn in
theorem finite_dc_level (t) : (dc L.J t).Finite := doubleCoset_cosets_finite (level_isOpen_and_isCompact L).1 (level_isOpen_and_isCompact L).2 t
omit hM hE hn in
include hcl in
theorem finG (t) : (dc L.U t).Finite := doubleCoset_cosets_finite ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (level_isOpen_and_isCompact L).2) t
include hL
omit hM in
theorem finv {v : V E} (hv : ¬ Split v) {J} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) : (∀ s, (dc J s).Finite) ∧ ∀ s, (dc (UnitaryLevelPullback J) s).Finite := by
  obtain ⟨a, b, -⟩ := hL E n v hE hv hn J t h
  have : IsTopologicalGroup (LocalInvolutionMatrixUnits n v) := inferInstanceAs (IsTopologicalGroup (GL (OddUnitaryIndex n) (SemilocalCompletion v)))
  have : IsTopologicalGroup (LocalOddUnitary n v) := inferInstanceAs (IsTopologicalGroup (UnitaryLift.UG (OddFormMatrix n (SemilocalCompletion v))))
  exact ⟨doubleCoset_cosets_finite a b, @doubleCoset_cosets_finite (LocalOddUnitary n v) _ (UnitaryLevelPullback J) _ this (a.preimage continuous_subtype_val) (UnitaryLift.isClosedEmbedding_unitaryGroup_val.isCompact_preimage b)⟩
theorem hecke_units_mul (ρ : Rp (FiniteAdelicUnits₃ E 𝔅)) {x x'} (h : Ok L x) (h' : Ok L x') {y} (hy : y ∈ fx ρ L.J) :
    hk ρ L.J x (hk ρ L.J x' y) = hk ρ L.J (x * x') y :=
  glob_mul ρ (ι := {v : V E // ¬ Split v}) (fun v => placeFactor_units v.2 L) (fun u v s e => cross Z v.2 u.2 (fun c => e (Subtype.ext c)) s)
    (TrivialAtSplitPlaces E 𝔅) (fun v s => iH_mem_trivialAtSplitPlaces v.2 s) (fun x hx e => BH_ext_prI Z hx (one_mem _) fun v hv => by rw [e ⟨v, hv⟩, map_one]) finite_dc_level
    (fun v => (finv hL hE hn v.2 (h.2 _ v.2)).1) ((h.fin hn).union (h'.fin hn)).toFinset x h.1 x' h'.1
    (fun v hv => by simpa [not_or] using hv)
    (fun v _ => ((hM E n v.1 hE v.2 hn).2.2.2.2.2 _ _ _ (h.2 _ v.2) (h'.2 _ v.2)).2.2.2.2.1 _) y hy
include hcl in
theorem hecke_unitary_mul (ρ : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) {x x'} (h : Ok L x) (h' : Ok L x') {y} (hy : y ∈ fx ρ L.U) :
    hk ρ L.U (nF x) (hk ρ L.U (nF x') y) = hk ρ L.U (nF (x * x')) y := by
  have o : ∀ {x}, Ok L x → ∀ v : {v : V E // ¬ Split v}, Z.prI v.2 x = 1 → pG Z v.2 (nF x) = 1 := fun h v e =>
    inG_injective (by rw [inG_pG_eq_prI, coe_nF hM hE hn h, prI_nrmT, e]; simp [twistedNorm₂])
  rw [nF_mul hM hE hn h h']
  exact glob_mul ρ (ι := {v : V E // ¬ Split v}) (fun v => placeFactor_unitary v.2 L)
    (fun u v s e => inG_injective (cross Z v.2 u.2 (fun c => e (Subtype.ext c)) _))
    ((TrivialAtSplitPlaces E 𝔅).subgroupOf _) (fun v s => iH_mem_trivialAtSplitPlaces v.2 _)
    (fun x hx e => Subtype.ext (BH_ext_prI Z hx (one_mem _) fun v hv => (congrArg inG (e ⟨v, hv⟩)).trans (map_one _).symm))
    (finG hcl) (fun v => (finv hL hE hn v.2 (h.2 _ v.2)).2) ((h.fin hn).union (h'.fin hn)).toFinset _ (nF_mem_trivialAtSplitPlaces hM hE hn h)
    _ (nF_mem_trivialAtSplitPlaces hM hE hn h') (fun v hv => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hv
      exact ⟨o h v hv.1, o h' v hv.2⟩)
    (fun v _ => by
      have k := (hM E n v.1 hE v.2 hn).2.2.2.2.2 _ _ _ (h.2 _ v.2) (h'.2 _ v.2)
      rw [pG_nF_eq_nG_prI hM hE hn h, pG_nF_eq_nG_prI hM hE hn h', ← k.2.2.1]; exact k.2.2.2.2.2 _) y hy
end UnitaryBaseChange.InertHeckeOperators
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertHeckeOperators
open AdelicMatching
theorem opR_eq_hecke_opR {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (ρ : Rp G)
    (hs : SymplecticTransfer.Smooth ρ.π) {J : Subgroup G} {t : G} (fin : (dc J t).Finite) {f f₀ : G → ℂ} (h₀ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f₀)
    (h : ∀ g, f g = ∑ c ∈ fin.toFinset, f₀ (c.out⁻¹ * g)) (y) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f ∧ SimpleTraceFormula.opR μ ρ f y = hk ρ J t (SimpleTraceFormula.opR μ ρ f₀ y) := by
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ fin]
  obtain rfl : f = ∑ c ∈ fin.toFinset, fun g => f₀ (c.out⁻¹ * g) := funext fun g => by rw [h, Finset.sum_apply]
  generalize fin.toFinset = S
  induction S using Finset.induction_on with
  | empty => exact ⟨SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero, by simp [SimpleTraceFormula.SmoothConvolutionOperator.op_zero hs]⟩
  | insert c S hc ih =>
    have a := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left h₀ c.out
    have e := SimpleTraceFormula.SmoothConvolutionOperator.op_lin (μ := μ) hs a ih.1 1
    have l := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a ih.1 1
    rw [one_smul] at e l
    rw [Finset.sum_insert hc, Finset.sum_insert hc, e, one_smul, LinearMap.add_apply, ih.2, SimpleTraceFormula.SmoothConvolutionOperator.op_left hs h₀]
    exact ⟨l, rfl⟩
theorem sum_one {X : Type} {S : Finset X} {F : X → ℂ} {P : X → Prop} {a : ℂ} (h : ∀ c ∈ S, F c = if P c then a else 0)
    (u : ∀ c ∈ S, ∀ c' ∈ S, P c → P c' → c = c') : ∑ c ∈ S, F c = if ∃ c ∈ S, P c then a else 0 := by
  rw [Finset.sum_congr rfl h]
  split_ifs with e
  · obtain ⟨c, hc, p⟩ := e
    rw [Finset.sum_eq_single c (fun b hb ne => if_neg fun q => ne (u b hb c hc q p)) (fun n => (n hc).elim), if_pos p]
  · exact Finset.sum_eq_zero fun c hc => if_neg fun q => e ⟨c, hc, q⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅} {L : FrameLevel₂ Z}
  {W : UnitaryTraceComparison.Half E}
theorem J_iff {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ L.J ↔ (∀ w, cP w ≠ w → prW w x ∈ L.Jw w) ∧ ∀ v (hv : ¬ Split v), Z.prI hv x ∈ L.Jv v :=
  ⟨fun h => ⟨fun w _ => (mem_J Z).1 h w, fun v hv => prI_mem_Jv hv h⟩, fun h => (mem_J Z).2 fun w =>
    if e : cP w = w then (L.inert _ (orb_inert e) ⟨w, mem_orb w⟩ x).2 (h.2 _ _) else h.1 w e⟩
theorem exists_mem_level_prI_eq (a : ∀ v, ¬ Split v → LocalInvolutionMatrixUnits n v) (ha : ∀ v hv, a v hv ∈ L.Jv v) :
    ∃ j ∈ L.J, j ∈ TrivialAtSplitPlaces E 𝔅 ∧ ∀ v (hv : ¬ Split v), Z.prI hv j = a v hv := by
  let y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ := fun w => if h : cP w = w then prW w (iH Z (orb_inert h) (a _ (orb_inert h))) else 1
  have hy : ∀ w, y w ∈ L.Jw w := fun w => by
    by_cases h : cP w = w
    · simp only [y, dif_pos h]; exact (mem_J Z).1 ((placeFactor_units (orb_inert h) L).iJ _ (ha _ _)) w
    · simp only [y, dif_neg h]; exact one_mem _
  obtain ⟨j, hj⟩ := Z.glue y (.of_forall fun w => (L.op w).2 (hy w))
  refine ⟨j, (mem_J Z).2 fun w => hj w ▸ hy w, mem_trivialAtSplitPlaces_iff.2 fun w h => by rw [hj]; exact dif_neg h, fun v hv => ?_⟩
  rw [← prI_iH_eq_self Z hv (a v hv)]
  refine pr_eq_of_prW_eq Z _ fun w hw => ?_
  have e := orb_eq hv hw
  subst e
  rw [hj]; exact dif_pos (conjPlace_eq_of_inert hv hw)
theorem out_spec {G : Type} [Group G] {J : Subgroup G} {t : G} {c} (h : c ∈ dc J t) : ∃ a ∈ J, ∃ b ∈ J, c.out = a * t * b := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * t)
  exact ⟨u, hu, k, k.2, hk⟩
theorem W_spl {w : Pl E} (h : w ∈ W.W) : cP w ≠ w := (W.spec w).2 (.inl h)
theorem F_tr (τ : LevelTestFunction L W) {c : FiniteAdelicUnits₃ E 𝔅} (hc : ∀ w, cP w ≠ w → prW w c ∈ L.Jw w) (g) : τ.F (c * g) = τ.F g := by
  let y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ := fun w => if cP w = w then 1 else prW w c
  have hy : ∀ w, y w ∈ L.Jw w := fun w => by
    by_cases h : cP w = w
    · simp only [y, if_pos h]; exact one_mem _
    · simp only [y, if_neg h]; exact hc w h
  obtain ⟨j, hj⟩ := Z.glue y (.of_forall fun w => (L.op w).2 (hy w))
  rw [← (τ.inv j ((mem_J Z).2 fun w => hj w ▸ hy w) g).1]
  exact τ.dep _ _ fun w hw => by rw [map_mul, map_mul, hj]; simp only [y, if_neg (W_spl hw)]
theorem spl_out {x a b : FiniteAdelicUnits₃ E 𝔅} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) (ha : a ∈ L.J) (hb : b ∈ L.J) (w) (h : cP w ≠ w) :
    prW w (a * x * b) ∈ L.Jw w := by
  rw [map_mul, map_mul, mem_trivialAtSplitPlaces_iff.1 hx w h, mul_one]; exact mul_mem ((mem_J Z).1 ha w) ((mem_J Z).1 hb w)
theorem φ_sum (τ : LevelTestFunction L W) {x} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) (ht : ∀ v (hv : ¬ Split v), τ.t v = Z.prI hv x)
    (fin : (dc L.J x).Finite) (g) : τ.φ g = ∑ c ∈ fin.toFinset, τ.φ₀ (c.out⁻¹ * g) := by
  have s : ∀ c ∈ fin.toFinset, ∀ w, cP w ≠ w → prW w c.out ∈ L.Jw w := fun c hc w h => by
    obtain ⟨a, ha, b, hb, e⟩ := out_spec (fin.mem_toFinset.1 hc); rw [e]; exact spl_out hx ha hb w h
  have q : ∀ {y : FiniteAdelicUnits₃ E 𝔅}, (∀ w ∉ W.W, prW w y ∈ L.Jw w) ↔ (∀ v (hv : ¬ Split v), Z.prI hv y ∈ L.Jv v) ∧
      ∀ w, cP w ∈ W.W → prW w y ∈ L.Jw w := ⟨fun h => ⟨fun v hv => (L.inert v hv (chosenPlaceAbove₂ v) _).1 (h _ fun e =>
        W_spl e (conjPlace_eq_of_inert hv (chosenPlaceAbove₂ v).2)), fun w e => h w fun e' => W.disj w e' e⟩, fun h w hw =>
    if e : cP w = w then (L.inert _ (orb_inert e) ⟨w, mem_orb w⟩ _).2 (h.1 _ _) else
      h.2 w (((W.spec w).1 e).resolve_left hw)⟩
  have sp : ∀ w, cP w ∈ W.W → cP w ≠ w := fun w e => (W.spec w).2 (.inr e)
  rw [sum_one (P := fun c => ∀ w ∉ W.W, prW w (c.out⁻¹ * g) ∈ L.Jw w) (a := τ.F g) (fun c hc => by
    rw [LevelTestFunction.φ₀, F_tr τ fun w h => by rw [map_inv]; exact inv_mem (s c hc w h)]) fun c hc c' hc' a b => by
      rw [← c.out_eq, ← c'.out_eq]
      refine QuotientGroup.eq.2 (J_iff.2 ⟨fun w h => ?_, fun v hv => ?_⟩)
      · rw [map_mul, map_inv]; exact mul_mem (inv_mem (s c hc w h)) (s c' hc' w h)
      · simpa using mul_mem ((q.1 a).1 v hv) (inv_mem ((q.1 b).1 v hv)), LevelTestFunction.φ]
  refine if_congr ⟨fun ⟨h, h'⟩ => ?_, fun ⟨c, hc, h⟩ => ⟨fun v hv => ?_, fun w e => ?_⟩⟩ rfl rfl
  · choose a ha b hb e using h
    obtain ⟨j, hj, jB, ej⟩ := exists_mem_level_prI_eq a ha
    refine ⟨_, fin.mem_toFinset.2 ⟨j, hj, rfl⟩, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L.J (j * x)
    refine q.2 ⟨fun v hv => ?_, fun w e' => ?_⟩
    · rw [hk, map_mul, map_inv, map_mul, map_mul, e v hv, ej, ht v hv]
      simpa [mul_assoc] using mul_mem (inv_mem (prI_mem_Jv hv k.2)) (hb v hv)
    · rw [map_mul, map_inv]; exact mul_mem (inv_mem (hk ▸ by simpa using spl_out hx hj k.2 w (sp w e'))) (h' w e')
  · obtain ⟨a, ha, b, hb, e⟩ := out_spec (fin.mem_toFinset.1 hc)
    refine ⟨_, prI_mem_Jv hv ha, _, mul_mem (prI_mem_Jv hv hb) ((q.1 h).1 v hv), ?_⟩
    rw [ht v hv, e]; simp [mul_assoc]
  · simpa using mul_mem (s c hc w (sp w e)) ((q.1 h).2 w e)
theorem f_sum (τ : LevelTestFunction L W) {x : FiniteAdelicUnitaryGroup₃ E 𝔅} (hx : x.1 ∈ TrivialAtSplitPlaces E 𝔅) (ht : ∀ v (hv : ¬ Split v), twistedNorm₂ (τ.t v) = Z.prI hv x.1)
    (fin : (dc L.U x).Finite) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : τ.f g.1 = ∑ c ∈ fin.toFinset, τ.f₀ (c.out⁻¹ * g) := by
  have s : ∀ c ∈ fin.toFinset, ∀ w, cP w ≠ w → prW w c.out.1 ∈ L.Jw w := fun c hc w h => by
    obtain ⟨a, ha, b, hb, e⟩ := out_spec (fin.mem_toFinset.1 hc); rw [e]; exact spl_out hx ha hb w h
  have uu : ∀ (y : FiniteAdelicUnitaryGroup₃ E 𝔅) v (hv : ¬ Split v), Z.prI hv y.1 ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) := fun y v hv => (mem_unitarySubgroupOfUnits_iff_mem_UG _).2 (pG Z hv y).2
  rw [sum_one (P := fun c => ∀ v (hv : ¬ Split v), Z.prI hv (c.out⁻¹ * g).1 ∈ L.Jv v) (a := τ.F g.1) (fun c hc => by
    rw [LevelTestFunction.f₀, Subgroup.coe_mul, F_tr τ fun w h => by
      rw [Subgroup.coe_inv, map_inv]; exact inv_mem (s c hc w h)]) fun c hc c' hc' a b => by
      rw [← c.out_eq, ← c'.out_eq]
      refine QuotientGroup.eq.2 (J_iff.2 ⟨fun w h => ?_, fun v hv => ?_⟩)
      · simpa using mul_mem (inv_mem (s c hc w h)) (s c' hc' w h)
      · simpa using mul_mem (a v hv) (inv_mem (b v hv)), LevelTestFunction.f]
  refine if_congr ⟨fun h => ?_, fun ⟨c, hc, h⟩ v hv => ?_⟩ rfl rfl
  · choose a ha b hb e using h
    obtain ⟨j, hj, jB, ej⟩ := exists_mem_level_prI_eq a fun v hv => (ha v hv).1
    have ju : j ∈ UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) := BH_ext_prI Z (mul_mem (star_mem_trivialAtSplitPlaces Z jB) jB) (one_mem _) fun v hv => by
      rw [map_mul, prI_map_star, ej, map_one]; exact (ha v hv).2
    refine ⟨_, fin.mem_toFinset.2 ⟨⟨j, ju⟩, hj, rfl⟩, fun v hv => ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L.U (⟨j, ju⟩ * x)
    have := mul_mem (inv_mem (prI_mem_Jv hv k.2)) (hb v hv).1
    rw [hk]
    simpa [mul_assoc, e v hv, ej, ht v hv] using this
  · obtain ⟨a, ha, b, hb, e⟩ := out_spec (fin.mem_toFinset.1 hc)
    refine ⟨_, ⟨prI_mem_Jv hv ha, uu a v hv⟩, _, mul_mem ⟨prI_mem_Jv hv hb, uu b v hv⟩ ⟨h v hv, uu _ v hv⟩, ?_⟩
    rw [ht v hv, e]; simp [mul_assoc]
theorem placeFactor_localAlgebra (L : FrameLevel₂ Z) (w : Pl E) : IsLocalProductDecomposition L.J (L.Jw w) (Z.inc w) (prW w) where
  pi := Z.inc_self w
  comm s c hc := Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; simp [hc]
    · simp [Z.inc_ne _ _ _ e]
  iJ s hs := (mem_J Z).2 fun u => by
    by_cases e : u = w
    · subst e; rwa [Z.inc_self]
    · rw [Z.inc_ne _ _ _ e]; exact one_mem _
  pJ g hg := (mem_J Z).1 hg w
variable (Z)
theorem star_inc {w : Pl E} (x) {u} (h : u ≠ cP w) : prW u (star (Z.inc w x)) = 1 := by
  rw [prW_star_congr Z (y := 1) (by rw [Z.inc_ne _ _ _ (fun e => h (by rw [← e, cPP])), map_one]), star_one, map_one]
theorem inc_comm {w : Pl E} (hw : cP w ≠ w) (x y) : Commute (Z.inc w x) (star (Z.inc w y)) := Z.ext _ _ fun u => by
  by_cases e : u = w
  · subst e; simp [star_inc Z y hw.symm]
  · simp [Z.inc_ne _ _ _ e]
def iS {w : Pl E} (hw : cP w ≠ w) : (LocalisedAlgebra 𝔅 w)ˣ →* FiniteAdelicUnitaryGroup₃ E 𝔅 := MonoidHom.mk' (fun x => ⟨Z.inc w x * (star (Z.inc w x))⁻¹, by
    show star _ * _ = 1
    rw [star_mul, star_inv, star_star, mul_assoc, ← mul_assoc (star _), ← (inc_comm Z hw x x).eq]; group⟩)
  fun x y => Subtype.ext (by
    show Z.inc w (x * y) * (star (Z.inc w (x * y)))⁻¹ = Z.inc w x * (star (Z.inc w x))⁻¹ * (Z.inc w y * (star (Z.inc w y))⁻¹)
    rw [map_mul, star_mul, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (star _)⁻¹, ← (inc_comm Z hw y x).inv_right.eq,
      mul_assoc])
theorem prW_iS {w : Pl E} (hw : cP w ≠ w) (x) : prW w (iS Z hw x).1 = x := by
  show prW w (_ * _) = x
  rw [map_mul, map_inv, star_inc Z x hw.symm, Z.inc_self]; simp
theorem prW_iS_of_ne {w : Pl E} (hw : cP w ≠ w) (x) {u} (h : u ≠ w) (h' : u ≠ cP w) : prW u (iS Z hw x).1 = 1 := by
  show prW u (_ * _) = 1
  rw [map_mul, map_inv, star_inc Z x h', Z.inc_ne _ _ _ h]; simp
include Z in
theorem prW_cP_eq_of_prW_eq {w : Pl E} {g g' : FiniteAdelicUnitaryGroup₃ E 𝔅} (h : prW w g.1 = prW w g'.1) : prW (cP w) g.1 = prW (cP w) g'.1 := by
  have a : ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, g.1 = (star g.1)⁻¹ := fun g => eq_inv_of_mul_eq_one_right g.2
  rw [a g, a g', map_inv, map_inv, Z.star_loc w _ _ h]
variable {Z}
theorem placeFactor_splitUnitary (L : FrameLevel₂ Z) {w : Pl E} (hw : cP w ≠ w) : IsLocalProductDecomposition L.U (L.Jw w) (iS Z hw) ((prW w).comp (UnitarySubgroupOfUnits _).subtype) where
  pi := prW_iS Z hw
  comm s c hc := Subtype.ext (Z.ext _ _ fun u => by
    have hc : prW w c.1 = 1 := hc
    by_cases e : u = w
    · subst e; simp [hc]
    by_cases e' : u = cP w
    · subst e'; simp [prW_cP_eq_of_prW_eq Z (g' := 1) (hc.trans (map_one _).symm)]
    · simp [prW_iS_of_ne Z hw _ e e'])
  iJ s hs := by
    have := (placeFactor_localAlgebra L w).iJ s hs
    exact mul_mem this (inv_mem (star_mem_J Z this))
  pJ g hg := (mem_J Z).1 hg w
end UnitaryBaseChange.InertHeckeOperators
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertHeckeOperators
open AdelicMatching
theorem comm_op {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (ρ : Rp G)
    (hs : SymplecticTransfer.Smooth ρ.π) {J : Subgroup G} {t : G} (fin : (dc J t).Finite) {f : G → ℂ} (h₀ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (bi : SimpleTraceFormula.BiInv J f)
    (r : dc J t → G) (hr : ∀ d, (r d : G ⧸ J) = d.1) (h : ∀ g, f g ≠ 0 → ∃ j ∈ J, ∀ d, Commute (g * j⁻¹) (r d))
    {y} (hy : y ∈ fx ρ J) : SimpleTraceFormula.opR μ ρ f (hk ρ J t y) = hk ρ J t (SimpleTraceFormula.opR μ ρ f y) := by
  have := fin.to_subtype; have := Fintype.ofFinite (dc J t)
  have R := fun y (hy : y ∈ fx ρ J) => (hk_eq ρ t r (fun a b h => Subtype.ext (by simpa [hr] using h))
    (by ext; simp [hr]) hy).trans (finsum_eq_sum_of_fintype _)
  refine LocalHarmonicAnalysis.GelfandKazhdan.dual_ext fun l => ?_
  rw [R _ ((mem_fixedVectors_iff₄ ρ).2 fun j hj => (SimpleTraceFormula.SmoothConvolutionOperator.op_fix hs h₀ bi hj y).1), map_sum, SimpleTraceFormula.SmoothConvolutionOperator.isOp hs h₀ l]
  have e : ∀ d, l (ρ.π (r d) (SimpleTraceFormula.opR μ ρ f y)) = ∫ g, f g * (l ∘ₗ ρ.π (r d)) (ρ.π g y) ∂μ :=
    fun d => SimpleTraceFormula.SmoothConvolutionOperator.isOp hs h₀ (l ∘ₗ ρ.π (r d)) y
  rw [Finset.sum_congr rfl fun d _ => e d, ← integral_finsetSum _ fun d _ => SimpleTraceFormula.SmoothConvolutionOperator.intg hs h₀ _ y]
  refine integral_congr_ae (.of_forall fun g => ?_)
  by_cases z : f g = 0
  · simp [z]
  obtain ⟨j, hj, c⟩ := h g z
  have a : ∀ y ∈ fx ρ J, ρ.π g y = ρ.π (g * j⁻¹) y := fun y hy => by
    rw [map_mul, Module.End.mul_apply, (mem_fixedVectors_iff₄ ρ).1 hy _ (inv_mem hj)]
  simp only [← Finset.mul_sum, LinearMap.comp_apply, ← map_sum]
  rw [a _ (hecke_mem_fx ρ hy fin), a _ hy, R _ hy, map_sum]
  congr 2
  exact Finset.sum_congr rfl fun d _ => by rw [← Module.End.mul_apply, ← map_mul, (c d).eq, map_mul, Module.End.mul_apply]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅} {L : FrameLevel₂ Z}
  {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)
theorem commute_of_mem_BH_of_prI_eq_one (Z : Fr E n 𝔅) {a s : FiniteAdelicUnits₃ E 𝔅} (ha : a ∈ TrivialAtSplitPlaces E 𝔅) (hs : ∀ v (hv : ¬ Split v), Z.prI hv s = 1) : Commute s a :=
  Z.ext _ _ fun w => by
    by_cases e : cP w = w
    · have : prW w s = 1 := (prW_eq_of_pr_eq Z _ ((hs _ (orb_inert e)).trans (map_one _).symm) (mem_orb w)).trans (map_one _)
      simp [this]
    · simp [mem_trivialAtSplitPlaces_iff.1 ha w e]
theorem exists_mem_unitary_level_prI_eq (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (h : ∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v) :
    ∃ j ∈ L.U, j.1 ∈ TrivialAtSplitPlaces E 𝔅 ∧ ∀ v (hv : ¬ Split v), Z.prI hv j.1 = Z.prI hv g.1 := by
  obtain ⟨j, hj, jB, ej⟩ := exists_mem_level_prI_eq _ h
  exact ⟨⟨j, BH_ext_prI Z (mul_mem (star_mem_trivialAtSplitPlaces Z jB) jB) (one_mem _) fun v hv => by
    rw [map_mul, prI_map_star, ej, map_one]; exact (mem_unitarySubgroupOfUnits_iff_mem_UG _).2 (pG Z hv g).2⟩, hj, jB, ej⟩
theorem exists_rep_trivialAtSplitPlaces {x} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) (d : dc L.J x) : ∃ r ∈ TrivialAtSplitPlaces E 𝔅, (r : FiniteAdelicUnits₃ E 𝔅 ⧸ L.J) = d.1 := by
  obtain ⟨_, u, hu, rfl⟩ := d
  obtain ⟨j, hj, jB, ej⟩ := exists_mem_level_prI_eq _ fun v hv => prI_mem_Jv hv hu
  refine ⟨j * x, mul_mem jB hx, QuotientGroup.eq.2 ?_⟩
  have := (commute_of_mem_BH_of_prI_eq_one Z hx (s := j⁻¹ * u) fun v hv => by simp [ej]).eq
  rw [mul_inv_rev, mul_assoc, ← mul_assoc j⁻¹, this, inv_mul_cancel_left]
  exact mul_mem (inv_mem hj) hu
theorem exists_unitary_rep_trivialAtSplitPlaces {x : FiniteAdelicUnitaryGroup₃ E 𝔅} (hx : x.1 ∈ TrivialAtSplitPlaces E 𝔅) (d : dc L.U x) : ∃ r : FiniteAdelicUnitaryGroup₃ E 𝔅, r.1 ∈ TrivialAtSplitPlaces E 𝔅 ∧ (r : FiniteAdelicUnitaryGroup₃ E 𝔅 ⧸ L.U) = d.1 := by
  obtain ⟨_, u, hu, rfl⟩ := d
  obtain ⟨j, hj, jB, ej⟩ := exists_mem_unitary_level_prI_eq (L := L) u fun v hv => prI_mem_Jv hv hu
  refine ⟨j * x, mul_mem jB hx, QuotientGroup.eq.2 ?_⟩
  have : j⁻¹ * u * x = x * (j⁻¹ * u) := Subtype.ext (commute_of_mem_BH_of_prI_eq_one Z hx (s := (j⁻¹ * u).1) fun v hv => by simp [ej]).eq
  rw [mul_inv_rev, mul_assoc, ← mul_assoc j⁻¹, this, inv_mul_cancel_left]
  exact mul_mem (inv_mem hj) hu
theorem bi_φ₀ : SimpleTraceFormula.BiInv L.J τ.φ₀ := fun k hk x => by
  have m := (mem_J Z).1 hk
  simp only [LevelTestFunction.φ₀, map_mul, (τ.inv k hk x).1, (τ.inv k hk x).2, Subgroup.mul_mem_cancel_left _ (m _),
    Subgroup.mul_mem_cancel_right _ (m _), and_self]
theorem bi_f₀ : SimpleTraceFormula.BiInv L.U τ.f₀ := fun k hk x => by
  have m : ∀ v (hv : ¬ Split v), Z.prI hv k.1 ∈ L.Jv v := fun v hv => prI_mem_Jv hv hk
  simp only [LevelTestFunction.f₀, Subgroup.coe_mul, map_mul, (τ.inv k hk x).1, (τ.inv k hk x).2, Subgroup.mul_mem_cancel_left _ (m _ _),
    Subgroup.mul_mem_cancel_right _ (m _ _), and_self]
theorem locConstCompact_φ₀ [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ τ.φ₀ := by
  have lc := lc_of_right (level_isOpen_and_isCompact L).1 fun k hk x => (bi_φ₀ τ k hk x).2
  obtain ⟨X, hX⟩ := τ.fin
  choose c c1 c2 using ex_c Z W
  refine ⟨lc, cpt_of_lc lc (X.isCompact_biUnion fun x _ => (level_isOpen_and_isCompact L).2.image (continuous_const_mul (c x))) fun g hg => ?_⟩
  have hg : τ.φ₀ g ≠ 0 := hg
  unfold LevelTestFunction.φ₀ at hg
  split_ifs at hg with h
  · obtain ⟨x, hx, e⟩ := hX g hg
    refine Set.mem_iUnion₂.2 ⟨x, hx, (c x)⁻¹ * g, (mem_J Z).2 fun w => ?_, by simp⟩
    by_cases hw : w ∈ W.W
    · simpa [c1 x w hw] using e w hw
    · simpa [c2 x w hw] using h w hw
  · exact (hg rfl).elim
theorem locConstCompact_f₀ [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [IsTopologicalGroup (FiniteAdelicUnitaryGroup₃ E 𝔅)]
    (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅))) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ τ.f₀ := by
  have lc := lc_of_right (K := L.U) ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val) fun k hk x => (bi_f₀ τ k hk x).2
  obtain ⟨X, hX⟩ := τ.fin
  let P : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnitaryGroup₃ E 𝔅 → Prop := fun x g => (∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v) ∧
    ∀ w ∈ W.W, prW w (x⁻¹ * g.1) ∈ L.Jw w
  refine ⟨lc, cpt_of_lc lc (X.isCompact_biUnion fun x _ => (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage
    (level_isOpen_and_isCompact L).2).image (continuous_const_mul (Classical.epsilon (P x)))) fun g hg => ?_⟩
  have hg : τ.f₀ g ≠ 0 := hg
  unfold LevelTestFunction.f₀ at hg
  split_ifs at hg with h
  · obtain ⟨x, hx, e⟩ := hX g.1 hg
    obtain ⟨a, b⟩ := Classical.epsilon_spec (p := P x) ⟨g, h, e⟩
    refine Set.mem_iUnion₂.2 ⟨x, hx, (Classical.epsilon (P x))⁻¹ * g, ?_, by simp⟩
    generalize Classical.epsilon (P x) = c at a b
    have q : ∀ w ∈ W.W, prW w (c⁻¹ * g).1 ∈ L.Jw w := fun w hw => by simpa using mul_mem (inv_mem (b w hw)) (e w hw)
    refine J_iff.2 ⟨fun w hw => ((W.spec w).1 hw).elim (q w) fun hc => ?_, fun v hv => by
      simpa using mul_mem (inv_mem (a v hv)) (h v hv)⟩
    have := L.st _ _ (q _ hc)
    rw [cPP, eq_inv_of_mul_eq_one_left (c⁻¹ * g).2, map_inv] at this
    exact inv_mem_iff.1 this
  · exact (hg rfl).elim
theorem comm_φ₀ [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅)] (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (ρ : Rp (FiniteAdelicUnits₃ E 𝔅)) (hs : SymplecticTransfer.Smooth ρ.π) {x} (hx : x ∈ TrivialAtSplitPlaces E 𝔅)
    {y} (hy : y ∈ fx ρ L.J) : SimpleTraceFormula.opR μ ρ τ.φ₀ (hk ρ L.J x y) = hk ρ L.J x (SimpleTraceFormula.opR μ ρ τ.φ₀ y) := by
  choose r r1 r2 using exists_rep_trivialAtSplitPlaces (L := L) hx
  refine comm_op μ ρ hs (finite_dc_level x) (locConstCompact_φ₀ τ) (bi_φ₀ τ) r r2 (fun g hg => ?_) hy
  have h : ∀ w ∉ W.W, prW w g ∈ L.Jw w := by_contra fun h => hg (if_neg h)
  obtain ⟨j, hj, -, ej⟩ := exists_mem_level_prI_eq _ fun v hv => (L.inert v hv (chosenPlaceAbove₂ v) g).1 (h _ (notMem_half_of_inert hv (chosenPlaceAbove₂ v).2))
  exact ⟨j, hj, fun d => commute_of_mem_BH_of_prI_eq_one Z (r1 d) fun v hv => by simp [ej]⟩
theorem comm_f₀ [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅)] [SimpleTraceFormula.LG (FiniteAdelicUnitaryGroup₃ E 𝔅)] (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅))) (μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅))
    [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (ρ : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (hs : SymplecticTransfer.Smooth ρ.π) {x : FiniteAdelicUnitaryGroup₃ E 𝔅} (hx : x.1 ∈ TrivialAtSplitPlaces E 𝔅)
    {y} (hy : y ∈ fx ρ L.U) : SimpleTraceFormula.opR μ ρ τ.f₀ (hk ρ L.U x y) = hk ρ L.U x (SimpleTraceFormula.opR μ ρ τ.f₀ y) := by
  choose r r1 r2 using exists_unitary_rep_trivialAtSplitPlaces (L := L) hx
  refine comm_op μ ρ hs (finG hcl x) (locConstCompact_f₀ τ hcl) (bi_f₀ τ) r r2 (fun g hg => ?_) hy
  obtain ⟨j, hj, -, ej⟩ := exists_mem_unitary_level_prI_eq (L := L) g (by_contra fun h => hg (if_neg h))
  exact ⟨j, hj, fun d => Subtype.ext (commute_of_mem_BH_of_prI_eq_one Z (r1 d) (s := (g * j⁻¹).1) fun v hv => by simp [ej]).eq⟩
end UnitaryBaseChange.InertHeckeOperators
end
end
