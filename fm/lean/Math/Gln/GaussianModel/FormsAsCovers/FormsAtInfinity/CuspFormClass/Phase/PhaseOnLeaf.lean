import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.DeterminantCharacter
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.AdelicAction
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.DeterminantPhase

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.𝔸 FormsAsCovers.Graph NumberField Patch Set Filter Topology
open FormsAsCovers.Tube (view reframe)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul isComplex_view)
variable {n k : ℕ} {ε κ : ℝ} {δ₀ : ℂ}

theorem detAt_ne_zero {K : Complexify n k} {c : Chain n} (w : IsWeak c ε) {b : BlurredBall n n} {x} (hb : c.IsSmoothedChain b) (r : Represents K b.toBallForms x) :
    detAt x ≠ 0 := Boundary.Leaf.det_ne_zero r hb ((isWeak_iff r hb).1 w)

variable (k) in
theorem exists_offset (pε : 0 < ε) : ∃ r > 0, ∀ x : Point k, offset x ≤ r → ‖detSigma x‖ ^ 2 ≤ ε ^ 2 * ‖detAt x‖ ^ 2 := by
  let M := Fin k → Fin k → ℂ
  have c₁ : Continuous fun x : M × M => (Matrix.of x.1).det := Continuous.matrix_det continuous_fst
  have c₂ : Continuous fun x : M × M => ∑ b, ∑ a, (Matrix.of x.1).adjugate b a * x.2 a b := continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    ((Continuous.matrix_adjugate continuous_fst).matrix_elem b a).mul (by fun_prop)
  obtain ⟨δ, pδ, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((c₂.norm.pow 2).continuousAt.eventually_lt
    ((c₁.norm.pow 2).const_mul (ε ^ 2)).continuousAt (x₀ := (Matrix.of.symm 1, 0)) (by simp [M]; positivity))
  refine ⟨δ, pδ, fun x near => le_of_eq_of_le ?_ (@small (Patch.matrices x) near).le⟩
  simp only [detSigma, dotProduct, Matrix.mulVec, Finset.mul_sum, Patch.matrices, Pi.pow_apply]
  congr! 4; ring

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify n (frank n)} {K' : Complexify (base n) 1} {p : Pair n}

theorem norm_label (m : p ∈ Pole.good n ε) (w : IsWeak p.chain ε) {b : BlurredBall n n} {b' : BlurredBall (base n) (base n)} {x q} (hb : (view p.chain 1).IsSmoothedChain b)
    (r : Represents K b.toBallForms x) (hb' : (view p.det 1).IsSmoothedChain b') (r' : Represents K' b'.toBallForms q) : ‖q.1 0 0‖ = ‖detAt x‖ := by
  have same (κ) := (isWeak_iff (κ := κ) r' hb').symm.trans (isWeak_smul.trans ((m.2 w κ).trans (isWeak_smul.symm.trans (isWeak_iff r hb))))
  have ne := detAt_ne_zero (w.smul _) hb r
  have ne' := detAt_ne_zero (((m.2 w ε).2 w).smul _) hb' r'
  have a := (same (‖detSigma q‖ / ‖detAt q‖)).1 (le_of_eq (by field_simp))
  have a' := (same (‖detSigma x‖ / ‖detAt x‖)).2 (le_of_eq (by field_simp))
  have e := r.length hb
  have e' := r'.length hb'
  rw [view_one_mirror_z, ← Chain.fieldMirror_z] at e e'
  rw [Tube.view_z] at e e'
  rw [z_eq_of_fieldAnomaly p.first, z_eq_of_fieldAnomaly p.second, ← e] at e'
  simp only [← Complex.sq_norm] at e'
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at a a'
  rw [← show detAt q = q.1 0 0 from Matrix.det_fin_one _, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact mul_left_cancel₀ (show ‖detAt x‖ ^ 2 + ‖detSigma x‖ ^ 2 ≠ 0 by positivity) (by linarith [congrArg (· * ‖detAt x‖ ^ 2) e'])

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two rot'

omit [NeZero n] in
theorem exists_factor_base {ψ} (place : IsPlace i ψ) (g : RamanujanBound.Cusp.GA (frank n) (Fld n)) {c} (hc : IsComplex K' (view c 1))
    (hc' : IsComplex K' (view (Powers.Joint.detGL n g • c) 1)) {b b' : BlurredBall (base n) (base n)} {x x'} (hb : (view c 1).IsSmoothedChain b)
    (hb' : (view (Powers.Joint.detGL n g • c) 1).IsSmoothedChain b') : Represents K' b.toBallForms x → Represents K' b'.toBallForms x' → detAt x ≠ 0 → detAt x' ≠ 0 →
    ∃ u ∈ (GaussianFoundations.Ideles.integral (Fld n)).toSubmonoid.units, g.det / u ∈ (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n))).range.toSubmonoid.units ∧
      detAt x' = ψ u * detAt x := by
  rw [Powers.Joint.detGL_eq, view_resGL] at hc' hb'
  rw [← show (Powers.Joint.detOne n g).det = g.det from (Matrix.GeneralLinearGroup.det_scalar _).trans (pow_one _)]
  exact exists_factor (n := base n) (K := K') hi two ⟨fun r => (congrArg ψ (adeleInclusion_base r)).trans (place.1 r), place.2⟩ rot' hc hc' hb hb'

include rot

theorem inPhase_of_carry (m : p ∈ Pole.good n ε) (w : IsWeak p.chain ε) (g) {b : BlurredBall n n} {x} (hb : (view (carry g p).chain 1).IsSmoothedChain b)
    (r : Represents K b.toBallForms x) (h : ∀ (b' : BlurredBall (base n) (base n)) q, (view (carry g p).det 1).IsSmoothedChain b' → Represents K' b'.toBallForms q →
      detAt x ^ 4 = δ₀ * q.1 0 0 ^ 4) : InPhase K K' δ₀ p := by
  intro b₀ b₀' x₀ q₀ hb₀ r₀ hb₀' r₀'
  have complex {p} (m : p ∈ Pole.good n ε) := isComplex_view hi rot p.fixed m.1.2 (one_mem _)
  have complex' (p : Pair n) := isComplex_view (n := base n) hi rot' p.det_fixed
    ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩ (one_mem _)
  have w' := (m.2 w ε).2 w
  obtain ⟨b', q, hb', r'⟩ := (complex' (carry g p)).exists_point ((w'.smul _).smul _).choose_spec.1
  obtain ⟨ψ, place⟩ := exists_isPlace hi
  have e : view (carry g p).chain 1 = _ := view_resGL g _
  obtain ⟨u, int, rat, eq⟩ := exists_factor hi two place rot (complex m) (e ▸ complex (Pole.mapsTo_good _ _ _ m)) hb₀ (e ▸ hb) r₀ r
    (detAt_ne_zero (w.smul _) hb₀ r₀) (detAt_ne_zero ((w.smul _).smul _) hb r)
  obtain ⟨v, int', rat', eq'⟩ := exists_factor_base hi two rot' place g (complex' p) (complex' (carry g p)) hb₀' hb' r₀' r'
    (detAt_ne_zero (w'.smul _) hb₀' r₀') (detAt_ne_zero ((w'.smul _).smul _) hb' r')
  have four := pow_four_eq hi two (u := u / v) (div_div_div_cancel_left v u g.det ▸ div_mem rat' rat).1 (div_mem int int').1 (div_mem int int').2
  rw [div_pow, div_eq_one] at four
  replace h := h b' q hb' r'
  simp only [show ∀ q : Point 1, detAt q = q.1 0 0 from fun _ => Matrix.det_fin_one _] at eq'
  simp only [eq, eq', mul_pow, ← map_pow ψ, ← Units.val_pow_eq_pow_val, four] at h
  exact ((v ^ 4).isUnit.map ψ).mul_left_cancel (h.trans (mul_left_comm ..))

theorem mapsTo_inPhasePairs (g) : MapsTo (carry g) (inPhasePairs K K' ε δ₀) (inPhasePairs K K' ε δ₀) := fun p m => by
  refine ⟨Pole.mapsTo_good _ _ _ m.1, fun w => ?_⟩
  have w₀ : IsWeak p.chain ε := isWeak_smul.1 w
  obtain ⟨b, x, hb, r⟩ := (isComplex_view hi rot p.fixed m.1.1.2 (one_mem _)).exists_point (w₀.smul _).choose_spec.1
  refine inPhase_of_carry hi two rot rot' (Pole.mapsTo_good _ _ _ m.1) w g⁻¹ ?_ r ?_ <;> rw [carry_inv]
  exacts [hb, fun _ _ => (m.2 w₀ hb r ·)]

theorem almost_inPhase (rank : 2 ≤ frank n) (pε : 0 < ε) : ∃ κ > 0, ∀ (P : Type) [PairPlaces n P] (F : _ → P → P), IsAction F → (∀ p : P, pair p ∈ Pole.good n ε) →
    ∀ δ₀ : Circle, HasPhase P K K' δ₀ → ∀ᶠ p in almost P, IsWeak (pair p).chain κ → InPhase K K' δ₀ (pair p) := by
  obtain ⟨r₀, pr₀, weak⟩ := exists_offset (frank n) pε
  obtain ⟨r, pr, main⟩ := almost_labels hi two rank rot rot' pr₀
  obtain ⟨C, pC, comp⟩ := exists_comparable K
  obtain ⟨η, pη, leaf⟩ := exists_leaf K
  refine (Boundary.Leaf.exists_frames K (δ := min η (min r r₀ / C)) (by positivity)).imp fun κ => .imp_right fun frames P _ F act good δ₀ phase => ?_
  replace main := main P (fun p => ⟨(good p).1.2, fun _ _ x _ hb r near => norm_label (good p) (isWeak_smul.1 ((isWeak_iff r hb).2 (weak x near))) hb r⟩) δ₀ phase
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (reframe (n := n) ⁻¹' (linearGL n : Set (GL (Fin n) 𝔸)))
  choose g eg using fun u : reframe (n := n) ⁻¹' (linearGL n : Set (GL (Fin n) 𝔸)) => exists_restrictScalarsGL_eq u.2
  filter_upwards [(eventually_countable_ball count).2 fun u _ => ((act.scales (g u)).tendsto (act.scales _) (act.inv _)).eventually main] with p all w
  obtain ⟨u, comm, near⟩ := frames _ (isComplex_view hi rot (pair p).fixed (good p).1.2 (one_mem _)) (w.smul _)
  obtain ⟨v, m, b, h⟩ := dense.inter_nhds_nonempty ((continuous_subtype_val.tendsto ⟨u, Boundary.Leaf.reframe_mem hi two (rot ▸ comm)⟩).eventually near)
  rw [← reframe.injective ((reframe_framed _).trans (eg v)), ← view_resGL] at h
  obtain ⟨x, s⟩ := leaf (isComplex_view hi rot (carry (g v) (pair p)).fixed (Pole.isPlanar_smul (good p).1.2 _) (one_mem _)) (h.mono (min_le_left ..))
  obtain ⟨l, l₀⟩ := le_min_iff.1 (((comp s).2.1 _ h).trans ((le_div_iff₀' pC).1 (min_le_right ..)))
  exact inPhase_of_carry hi two rot rot' (good p) (isWeak_smul.1 (isWeak_smul.1 ((isWeak_iff s h.1).2 (weak x l₀)))) (g v) h.1 s
    fun b' q => (act.pair_eq .. ▸ all v m) b b' x q h.1 s l

end FormsAsCovers.Infinity.Phase
