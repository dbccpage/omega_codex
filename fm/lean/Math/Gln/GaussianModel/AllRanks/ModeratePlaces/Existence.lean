import Gln.GaussianModel.AllRanks.ModeratePlaces.OperatorField
import Gln.GaussianModel.AllRanks.ModeratePlaces.UnitOrders
import Gln.GaussianModel.AllRanks.ModeratePlaces.SectionMeanPoles
import Gln.GaussianModel.AllRanks.ModeratePlaces.Majorant

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Toric
open QuaternionForms (Pt Entire pole consts)
open Chow (of)
open scoped ENNReal

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β I E C : Type} [Countable I] {h : β → Height k F} {𝒰 : Ultrafilter I} [AddCommGroup E] {m d : ℕ}
  {Y : Numbers E m} {Q : Val E → ℝ}

theorem _root_.Grand.USize.sub {f g : (FieldUltrapower 𝒰 Ω).Map Unit Unit} {s t δ η : ℝ} (a : USize h 𝒰 f.graph s δ) (b : USize h 𝒰 g.graph t η) :
    USize h 𝒰 (f - g).graph (s + t) (δ + η) := by
  convert ((a.comap (.pair (Mat.comp .fst .fst) (Mat.comp .snd .fst + .snd) : Mat ((Unit ⊕ Unit) ⊕ Unit) _)).inf
    (b.comap (.pair (Mat.comp .fst .fst) .snd))).map .fst
  refine rel_ext fun x y => ?_
  rw [Lin.Map.rel_graph, Lin.Sub.Rel, mem_map_fst]
  simp [Lin.Sub.Rel, Lin.Map.mem_graph, sub_eq_iff_eq_add, Pi.add_def]

theorem exists_val [Module ℚ E] {X : Type} [MeasurableSpace X] {μ : Measure X} {f : E → X → ℝ} (add : ∀ φ ψ, ∀ᵐ x ∂μ, f (φ + ψ) x = f φ x + f ψ x) :
    ∃ G : X → Val E, ∀ φ, ∀ᵐ x ∂μ, G x φ = f φ x := by
  let π : (X → ℝ) →ₗ[ℚ] (ae μ).Germ ℝ := (Germ.coeAddHom _).toRatLinearMap
  obtain ⟨G, e⟩ := Module.projective_lifting_property π (AddMonoidHom.mk' (fun φ => π (f φ)) fun φ ψ => Germ.coe_eq.2 (add φ ψ)).toRatLinearMap Quot.exists_rep
  exact ⟨fun x => (Pi.evalAddMonoidHom _ x).comp G.toAddMonoidHom, fun φ => Germ.coe_eq.1 (LinearMap.congr_fun e φ)⟩

variable [Complete Ω] (O : Operators (k.upow 𝒰) (bounded h 𝒰))

theorem exists_moderate (le : k ≤ F) (r : k.HasPackings) (sw : k.Swaps F) (μ : Measure (Pt (Entire O.L))) [IsProbabilityMeasure μ] {δ M : ℝ → ℝ}
    (pos : ∀ ε > 0, 0 < δ ε ∧ 0 < M ε)
    (near : ∀ ε > 0, ∀ a, ∀ s > 0, USize h 𝒰 (O.map a).graph s (δ ε) → ∃ b, ‖a - b‖ ≤ ε ∧ height μ b ≤ .ofReal (M ε * s)) : ∃ S : ModeratePlaces h 𝒰,
      (∀ f s, USize h 𝒰 (Lin.Map.graph f) s 0 → ∫⁻ x, pole ((S.place x).val f) ∂S.μ ≤ .ofReal (2 * M (1 / 4) * s)) ∧
      (∀ a, ∫⁻ x, pole ((S.place x).val (O.map a)) ∂S.μ = height μ a) ∧
      ∀ a, ∀ b ∈ QuaternionForms.entire O.L, ∀ᵐ x ∂S.μ, pole ((S.place x).val (O.map (a * b))) ≤ pole ((S.place x).val (O.map a)) := by
  have fin (a : O.L) : ∀ᵐ y ∂μ, a ∈ (special y).finite := ae_finite_of_closure <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨s, u⟩ := O.mem a _ (pos _ (half_pos p)).1
    obtain ⟨b, d, l⟩ := near _ (half_pos p) a (max s 1) (by simp) (u.mono (by simp) le_rfl)
    exact ⟨b, ne_top_of_le_ne_top (by simp) l, by rw [dist_eq_norm]; linarith⟩
  obtain ⟨x, val, sup⟩ := O.exists_points special
  have cases (f) : (∃ a, O.map a = f) ∨ ∀ y, (ValuedPoint.mk _ (x y)).val f = 0 :=
    (em (bounded h 𝒰 f.graph)).imp O.exists_map fun n _ => ValuedPoint.val_of_not fun f => n f.1
  have mod {ε} (p : 0 < ε) {a s} (u : USize h 𝒰 (O.map a).graph s (δ ε)) : ∫⁻ y, trimPole ε (special y a) ∂μ ≤ .ofReal (M ε * s) := by
    have c : Continuous fun s => ENNReal.ofReal (M ε * s) := ENNReal.continuous_ofReal.comp (by fun_prop)
    refine ge_of_tendsto (x := 𝓝[>] max s 0) ((c.tendsto' _ _ (by simp [ENNReal.ofReal_mul (pos ε p).2.le])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (l : max s 0 < t)
    obtain ⟨b, d, l⟩ := near ε p a t (by order) (u.mono (by order) le_rfl)
    exact (lintegral_trimPole_le fin d).trans l
  obtain ⟨d0, M0⟩ := pos (1 / 4) (by simp)
  have mean (f s) (u : USize h 𝒰 (Lin.Map.graph f) s 0) : ∫⁻ y, pole ((ValuedPoint.mk _ (x y)).val f) ∂μ ≤ .ofReal (2 * M (1 / 4) * s) := by
    obtain ⟨a, rfl⟩ := O.exists_map u.bounded
    simp only [(val _ a).2]
    refine (height_eq (fin a)).ge.trans ((height_le_of_powers fin (l := .ofReal (M (1 / 4) * s)) fun γ n c p => ?_).trans (by
      rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, mul_comm]; simp))
    refine (mod (s := s * n) (by simp) (USize.mono (δ := 0) ?_ le_rfl d0.le)).trans (by rw [← mul_assoc, ENNReal.ofReal_mul' (by simp)]; simp)
    induction p with
    | zero => simpa using USize.const le (O.const.1 (one_mem _))
    | succ g _ _ w =>
      rw [map_mul, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, O.graph_smul, map_sub]
      exact (w.relComp ((u.sub (.const le (O.const.1 γ.mem))).perm g)).mono (by simp [mul_add]) (by simp)
  refine ⟨⟨_, μ, fun y => ⟨_, x y⟩, le, r, sw, fun y f m => ?_, fun m n => ?_, fun f s => ?_, fun {ε} p => ⟨_, (pos ε p).1, _, (pos ε p).2, fun f s u => ?_⟩,
    ⟨_, by positivity, mean⟩⟩, mean, fun a => ?_, fun a b m => (fin a).mono fun y f => ?_⟩
  · obtain ⟨a, rfl⟩ := O.exists_map (le_bounded le m)
    rw [(val y a).1, (val y a).2]
    exact ⟨QuaternionForms.CSubring.const_mem _ (O.const.2 m), special_const (.mk a (O.const.2 m))⟩
  · obtain ⟨A, e⟩ := sup m n
    exact (ae_all_iff.2 fun i => ae_all_iff.2 fun j => fin (A i j)).mono e
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2] using lawMeasurable_special a s
    · simp [e]
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2] using mod p u
    · simp [e, trimPole, ENNReal.ofReal_of_nonpos, p.le]
  · simpa only [(val _ a).2] using (height_eq (fin a)).symm
  · simp only [(val y _).2, (special y).map_mul f ((special y).entire_le m)]
    exact QuaternionForms.Valued.LengthLaw.pole_mul_int (special_coe (y := y) (.mk b m) ▸ QuaternionForms.𝒪.v_nonneg _) _

def HasFractions (A : Ambient O.L d Y) (Q : Val E → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∃ M > 0, ∀ a, ∀ s > 0, USize h 𝒰 (O.map a).graph s δ →
  ∃ (q : ℚ) (b σ : O.L), 0 ≤ q ∧ q ≤ M * s ∧ A.Sec ((q : ℝ) • Q) b ∧ A.Sec ((q : ℝ) • Q) σ ∧ IsUnit σ ∧ ‖a * σ - b‖ ≤ ε

theorem hasPlaces [Module ℚ E] (le : k ≤ F) (r : k.HasPackings) (sw : k.Swaps F) {A : Ambient O.L d Y} (frac : HasFractions O A Q) (q : IsPolytope Q)
    (q0 : 0 ≤ Q) (pos : 0 < Y.num (of Q ^ (d + 1))) {u : E → I → InvertibleMatrixClass Ω} (scalar : ∀ φ, IsBoundedSelfAgreeing h 𝒰 (u φ))
    (add : ∀ φ ψ b, (h b).matrixSizes.Agree 𝒰 (u (φ + ψ)) fun i => u φ i * u ψ i)
    (sec : ∀ φ b, O.map b = ultralimitAuto 𝒰 (fun i => (u φ i).rep) → A.Sec (lin φ) b) {val : C → Val E}
    (values : ∀ (S : ModeratePlaces h 𝒰) (s : Set E), s.Countable → ∀ᵐ x ∂S.μ, ∃ c, ∀ φ ∈ s, val c φ = -S.order (u φ) x) :
    ∃ M > 0, ∀ N : E → ℝ, (∀ φ, 0 ≤ N φ) → (∀ φ b, (h b).matrixSizes.Within 𝒰 (u φ) (N φ / M)) → HasPlaces Y d Q N val := by
  choose! δ d0 M M0 frac using frac
  have M4 := M0 (1 / 4) (by simp)
  refine ⟨8 * M (1 / 4), by positivity, fun N N0 size => ⟨q, fun {H} p H0 l => ?_⟩⟩
  have vol : 0 < Y.num (of H ^ (d + 1)) := pos.trans_le (by simpa using Y.prod_mono (s := .range (d + 1)) (fun _ _ => q) (fun _ _ => p) fun _ _ => l)
  have deg : 0 < Y.num (of Q * of H ^ d) := pos.trans_le <| by
    simpa [Fin.prod_univ_succ, pow_succ'] using Y.prod_mono (s := .univ) (F' := Fin.cons Q fun _ : Fin d => H) (fun _ _ => q)
      (fun i _ => i.cases q fun _ => p) fun i _ => i.cases le_rfl fun _ => l
  have ceil {t : ℚ} (o : 0 ≤ t) : (t : ℝ) • Q ≤ ⌈(t : ℝ)⌉₊ • H := fun G => by
    simpa using mul_le_mul (Nat.le_ceil (t : ℝ)) (l G) (q0 G) (by simp)
  obtain ⟨μ, _, up, low⟩ := A.exists_measure p H0 vol fun a ε e => by
    obtain ⟨s, w⟩ := O.mem a _ (d0 ε e)
    obtain ⟨t, b, σ, o, -, x, y, z⟩ := frac ε e a (max s 1) (by simp) (w.mono (by simp) le_rfl)
    exact ⟨b, σ, ⟨_, x.mono (p.nsmul _) (ceil o)⟩, ⟨_, y.mono (p.nsmul _) (ceil o)⟩, z⟩
  obtain ⟨S, mean, ht, dvd⟩ := exists_moderate O le r sw μ (δ := δ) (M := fun ε => 2 * M ε * (Y.num (of Q * of H ^ d) / Y.num (of H ^ (d + 1))))
    (fun ε e => ⟨d0 ε e, by have := M0 ε e; positivity⟩) fun ε e a s s0 w => by
      obtain ⟨t, b, σ, o, l, x, y, u, z⟩ := frac ε e a s s0 w
      have t0 := smul_nonneg (Rat.cast_nonneg (K := ℝ).2 o) q0
      refine ⟨_, (rank_sub_fraction u).trans_le z, ?_⟩
      grw [height_mul_le, (up x t0 (ceil o)).1, (up y t0 (ceil o)).2 u, Chow.of_ratCast_smul q.toric, smul_mul_assoc, map_smul, smul_eq_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity), l]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  obtain ⟨G, same⟩ := exists_val (μ := S.μ) (f := fun φ x => -S.order (u φ) x) fun φ ψ => by
    filter_upwards [S.order_mul (scalar φ) (scalar ψ), S.order_congr ((scalar φ).mul (scalar ψ)) (scalar _).over (add φ ψ)] with x a b
    linarith
  have abs (φ) : ∫⁻ x, ‖G x φ‖ₑ ∂S.μ ≤ .ofReal (N φ * Y.num (of Q * of H ^ d) / Y.num (of H ^ (d + 1))) := by
    refine (lintegral_congr_ae ((same φ).mono fun x e => by simp [e])).trans_le ((S.lintegral_order_le (scalar φ) (size φ) (mean · _)).trans ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  have int (φ) : Integrable (G · φ) S.μ :=
    ⟨(S.measurable_order _).neg.aestronglyMeasurable.congr (EventuallyEq.symm (same φ)), (abs φ).trans_lt (by simp)⟩
  have real {P} (p : IsPolytope P) (o : 0 ≤ P) := ofReal_integral_eq_lintegral_ofReal (p.toric.integrable int) (.of_forall fun _ => o _)
  have bd (φ) := IsBoundedSelfAgreeing.bounded (h := h) (𝒰 := 𝒰) (a := fun i => (u φ i).rep) (by simpa using scalar φ)
  choose b e using fun φ => O.exists_map (bd φ)
  have poles (φ) : ∀ᵐ x ∂S.μ, pole ((S.place x).val (O.map (b φ))) = .ofReal (G x φ) := by
    filter_upwards [same φ, S.ae_within_rep (scalar φ)] with x s w
    rw [e, s, ← QuaternionForms.Valued.LengthLaw.len_inverse w.unit]
    exact w.inverse.len_le.antisymm (QuaternionForms.le_len w.inv)
  have scale (f : S.Index → ℝ) : ∫ x, f x ∂(ENNReal.ofReal (Y.num (of H ^ (d + 1))) • S.μ) = (∫ x, f x ∂S.μ) * Y.num (of H ^ (d + 1)) := by
    simp [vol.le, mul_comm]
  refine ⟨S.Index, _, .ofReal (Y.num (of H ^ (d + 1))) • S.μ, G, fun φ => ⟨(int φ).smul_measure (by simp), ?_⟩, fun P p' o l => ?_, fun φ l w => ?_, fun s c => ?_⟩
  · rw [scale, ← le_div_iff₀ vol]
    refine (ENNReal.ofReal_le_ofReal_iff (by have := N0 φ; positivity)).1 ((ofReal_integral_norm_eq_lintegral_enorm (int φ)).trans_le (abs φ))
  · obtain ⟨s, x, y⟩ := isPolytope_iff.1 p'
    obtain ⟨c, w, z⟩ := Ambient.Sec.exists_sample p' o fun φ : s => (sec φ _ (e φ)).mono p' (x φ φ.2)
    choose t m z using z
    rw [scale, ← le_div_iff₀ vol, ← ENNReal.ofReal_le_ofReal_iff (div_nonneg (Y.mul_pow_nonneg o p d) vol.le), real p' o]
    refine (lintegral_mono_ae ?_).trans ((ht c).trans_le (up (a := 1) w o (by simpa)).1)
    filter_upwards [ae_all_iff.2 fun φ : s => (poles φ).and (dvd c _ (m φ))] with x w
    obtain ⟨φ, m, e⟩ := y (G x)
    grw [← e, ← (w ⟨φ, m⟩).2, ← z, (w ⟨φ, m⟩).1]
  · obtain ⟨c, i⟩ := O.exists_map (f := ultralimitAuto 𝒰 (fun i => (u φ i).rep)⁻¹) (by rw [graph_ultralimitAuto_inv]; exact Class.comap _ (bd φ))
    rw [scale, ← div_le_iff₀ vol, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => seg_nonneg φ (G x)), real (isPolytope_seg φ) (seg_nonneg φ)]
    grw [low (sec φ _ (e φ)) (.of_mul_eq_one c (O.injective (by rw [map_mul, e, i, ← ultralimitAuto_mul]; simp))) l w, ← ht]
    exact lintegral_mono_ae ((poles φ).mono fun x e => by simp [e, seg])
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [values S s c, (ae_ball_iff c).2 fun φ _ => same φ] with x ⟨c, a⟩ b using ⟨c, fun φ m => (a φ m).trans (b φ m).symm⟩

end Grand.Place
