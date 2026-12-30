import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.ExtendedMarkingPrice
import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.WindowCentres
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.Main
import Gln.GaussianModel.FiniteCovers.Shadows.Grading.Main
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal
variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] [Sheaves L] [Places L] [Sheaves L₂] [Places L₂] {𝒰 : Ultrafilter ℕ} {Γ : Passage L L₁ L₂ 𝒰}
  {Z : Flow} {ι : Type} {W : Loads Z ι} {m : ι → Z → L.SubspaceFlag} {B C ε : ℝ} {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} {P : Probe L₂ Z} {z : ℕ → Z}

theorem Follows.exists_continuous (F : Follows Γ T z B P) {r} (h : P.Galois r) (b : BddReal r) (p : 0 < ε) :
    ∃ g : Z → ℝ, Continuous g ∧ HasCompactSupport g ∧ ∫ v, |r v - g (P.ζ v)| ∂P.μ ≤ ε := by
  obtain ⟨f, m, e⟩ := h
  obtain ⟨g, s, l, c, -⟩ := ((integrable_map_measure m.aestronglyMeasurable P.measurable.aemeasurable).2
    (b.integrable.congr e)).exists_hasCompactSupport_integral_sub_le p
  rw [integral_map P.measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at l
  exact ⟨g, c, s, (integral_congr_ae (e.mono fun _ e => by simp [e])).trans_le l⟩

theorem integral_max_le {a b c} (i : BddReal a) (j : BddReal b) (k : BddReal c) :
    ∫ v, max (a v - c v) 0 ∂P.μ ≤ ∫ v, max (a v - b v) 0 ∂P.μ + ∫ v, |b v - c v| ∂P.μ := by
  have p := (i.sub j).max (.const 0); have q := (j.sub k).abs
  rw [← integral_add p.integrable q.integrable]
  exact integral_mono ((i.sub k).max (.const 0)).integrable (p.add q).integrable fun v => by dsimp only; grind

theorem Follows.sub_respond_le (F : Follows Γ T z B P) {κ g : Z → ℝ} {m : Z → L.SubspaceFlag} {A} (k : BddReal κ) (b : BddReal g) (h : BddFlags m)
    (i : ∀ ζ, κ ζ ∈ Icc 0 C) (s : ∀ ζ ∉ zone Z B, κ ζ = 0) (l : ∫ v, |response v (order P.J v) (Γ.up (m (P.ζ v))) A - g (P.ζ v)| ∂P.μ ≤ ε) :
    (∫ ζ, κ ζ * g ζ) - Γ.respond P κ m A ≤ C * ε := by
  have := (i 1).1.trans (i 1).2
  grw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ n => mul_eq_zero_of_left (s ζ n) _, ← F.integral (k.mul b).1, ← l, ← integral_const_mul]
  have k := k.comp P.measurable; have b := b.comp P.measurable
  have r : BddReal fun v => response v (order P.J v) (Γ.up (m (P.ζ v))) A := by fun_prop
  refine (integral_sub (k.mul b).integrable (k.mul r).integrable).ge.trans <|
    integral_mono ((k.mul b).sub (k.mul r)).integrable ((r.sub b).abs.integrable.const_mul _) fun v => le_of_abs_le ?_
  rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (i _).1]; exact mul_le_mul_of_nonneg_right (i _).2 (abs_nonneg _)

omit [Sheaves L] [Places L] in
theorem net_shade {Ω} (o : P.Over Ω) (c : Closure Ω) (h : ConstantMarks C m) {A : L₂.SubspaceFlag} (f : A.height ≠ ∞) :
    Γ.net A W m P + d2 A (shade Ω A) ^ 2 ≤ Γ.net (shade Ω A) W m P := by
  have g := o.gain_le c W.measurable W.nonneg W.leStrengthBoundPrice (fun i => Γ.bddFlags_up (h.bddFlags i)) (fun i ζ => Γ.neutral_up (h.neutral i ζ)) f
  have n : d2 A (shade Ω A) ^ 2 + ‖shade Ω A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    simpa using (isShadow_shade Ω A).nearest (z := 0) (IsLat.zero ⟨Ω.toClass.bot, Ω.toClass.top, Ω.toClass.inf, Ω.toClass.sup⟩)
  simp only [Passage.net, Passage.respond]; linarith

set_option maxHeartbeats 1000000 in
instance principle (S : Stage L Z) : FiniteCoverTheory.Principle S.T := by
  obtain ⟨L₁, L₂, _, _, _, _, ⟨X⟩⟩ := exists_remote S
  have := X.large
  refine ⟨fun C ε pos => ?_⟩
  obtain ⟨η, e, lt⟩ := exists_pos_mul_lt (half_pos pos) (6 * C * (C + 1))
  let M := C * (C * √(C + 1) * (8 * C + 4))
  obtain ⟨δ₀, d₀, spec⟩ := X.closure.specialise Z (max (2 * C + 2) M) e
  obtain ⟨δ, ⟨d₁, d₂⟩, d⟩ := ((((continuous_const_mul (((1 + C ^ 2) * (8 * C + 4) * √(C + 1)) ^ 2 / 4)).tendsto' 0 0 (mul_zero _)).eventually_le_const d₀).and
    (((continuous_const_mul (1 + C ^ 2)).tendsto' 0 0 (mul_zero _)).eventually_le_const one_pos)).and_frequently (frequently_gt_nhds 0) |>.exists
  refine ⟨δ, d, fun ι W s m z V h far v => ?_⟩
  obtain ⟨φ, P, mono, o, F⟩ := exists_follows X far (C + 1)
  generalize passage X = Γ at F
  have c := price_extendedMarking_const_nonneg h; have c₁ : 0 < C + 1 := by positivity
  let y (n) := S.T.mixed (V (φ n)) m (Z.pos (z (φ n))) (z (φ n))
  have low (n) : (y n).height ≤ .ofReal δ₀ := (height_le h S.T (v _) d _).trans (ENNReal.ofReal_le_ofReal d₁)
  obtain ⟨A, t⟩ := Γ.exists_tends (fun n => (S.T.momentLE_mixed _ h.bddFlags _ _ h.moment).trans <| ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.T.burden_nonneg ..) (burden_le h S.T (v _) _) 4) c) low
  have a := t.height_le (.of_forall low)
  have f : A.height ≠ ∞ := ne_top_of_le_ne_top (by simp) a
  have f' := ne_top_of_le_ne_top f (X.closure.height_shade_le A)
  have g := galois_rest h
  have net := F.le_net g t fun n => ne_top_of_le_ne_top (by simp) (low n)
  have rise := net_shade (Γ := Γ) (W := rest W s) o X.closure h.1 f
  have near : d2 A (shade X.Ω A) ≤ M := le_of_sq_le_sq (by
    linarith [F.net_le g f', (net.mono (fun n => le_gain_rest h S.T (v (φ n)) (Z.pos (z (φ n))) (z (φ n))) le_rfl).le ((F.tendsto_remoteBandCoherence g).sub_const (M ^ 2))]) (by positivity)
  let r (i) (A) (v) := response v (order P.J v) (Γ.up (m i (P.ζ v))) A
  have br (i A) : BddReal (r i A) := have := h.bddFlags i; by fun_prop
  have spec (i) : ∫ v, max (r i A v - r i (shade X.Ω A) v) 0 ∂P.μ ≤ η := spec P _ A _ o (le_max_of_le_left (by
      have := F.integral (f := 1) measurable_one
      simp only [Pi.one_apply, integral_const, P.mass, smul_eq_mul, mul_one] at this
      rw [this, measureReal_restrict_apply_univ, Measure.real, volume_zone, ENNReal.toReal_ofReal] <;> linarith))
    (Γ.bddFlags_up (h.bddFlags i)).1 (fun ζ => Γ.neutral_up (h.neutral i ζ))
    (fun ζ => by rw [MomentLE, Γ.law_up]; exact (h.moment i ζ).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (by linarith))))
    a shade_mem (le_max_of_le_right near)
  choose k cont supp close using fun i => F.exists_continuous (r := r i (shade X.Ω A))
    (o.galois_response_order X.closure (Γ.bddFlags_up (h.bddFlags i)).1 (fun ζ => Γ.neutral_up (h.neutral i ζ)) shade_mem) (br i _) e
  have bk (i) := (Confined.of_continuous (cont i) (supp i)).1
  have card : s.card * ((C + 1) * η) ≤ C * ((C + 1) * η) := by grw [h.card]
  refine ⟨Γ.net (shade X.Ω A) (rest W s) m P - 2 * (C * ((C + 1) * η)), fun i ζ => k i ζ * 2, fun i => ⟨by fun_prop, (supp i).mul_right⟩, ?_, fun U u => ?_⟩
  · have few (i) (j : i ∈ s) := (F.respond_sub t (bk i) (h.bddFlags i) (cont i) (h.continuous i (h.subset j)) c₁ (fun n => (V (φ n)).bddReal i)
      (fun n ζ => ⟨(V _).nonneg .., ((v _).le ζ j).trans (lt_add_one _).le⟩) fun n => zero_off ((v _).support j)).mono (fun _ => le_rfl) <|
        mul_le_mul_of_nonneg_left ((integral_max_le (br i A) (br i _) ((bk i).comp P.measurable)).trans (add_le_add (spec i) (close i))) c₁.le
    refine (mono.tendsto_atTop.mono_left X.Λ.le_atTop).frequently ((net.add ((Below.sum few).mul two_pos) _ (half_pos pos)).mono fun n l => ?_).frequently
    have e := (S.T.isAverage (V (φ n)) h.bddFlags (Z.pos (z (φ n))) (z (φ n))).eq
    rw [gain_split h S.T (v _)] at e
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, y] at l
    simp only [← mul_assoc _ _ (2 : ℝ), Frobenius.total_mul_const, ← Finset.sum_mul]
    linarith [sq_nonneg (d2 A (shade X.Ω A))]
  · have l := s.sum_le_card_nsmul _ _ fun i j => F.sub_respond_le (U.bddReal i) (bk i) (h.bddFlags i)
      (fun ζ => ⟨U.nonneg i ζ, (u.le ζ j).trans (lt_add_one _).le⟩) (zero_off (u.support j)) (close i)
    rw [Finset.sum_sub_distrib, nsmul_eq_mul] at l
    simp only [← mul_assoc _ _ (2 : ℝ), integral_mul_const, ← Finset.sum_mul]
    linarith [net_add_le h u F d₂ f']

end FiniteCoverTheory.Shadows.Principle
