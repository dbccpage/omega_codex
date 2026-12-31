import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TraceIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.CyclicSubspaceProjection

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h l : G → ℂ}

theorem kt {K : G → Lp ℂ 2 (m.restrict D)} (k3 : ∀ x, Rep j (K x) (ker j h x)) (u) : HasKernelTypes j h (⟪K ·, u⟫_ℂ) := fun κ c hc g => by
  have : K (g * κ) = conj c • K g := Lp.ext (by
    filter_upwards [(k3 (g * κ)).2.2, Lp.coeFn_smul (conj c) (K g), (k3 g).2.2] with y e1 e2 e3
    rw [e1, e2, hc, Pi.smul_apply, e3, smul_eq_mul])
  simp [this, inner_smul_left]

theorem side_ne {H : Type} [Group H] {ι : H →* G} {φ : G → ℂ} {P g : G} {ζ : ℂ} (hs : Side j m D h) (sp : Splits ι φ ι h)
    (hP : ∀ y, h (P * y * P⁻¹) = h y) (hφ : Auto j φ) (hg : ∫ y, h y * φ (g * y) ∂m ≠ 0) (hζ : ζ ≠ 0)
    (hw : ∀ w, Auto j w → HasKernelTypes j h w → Like ι φ ι w → ∀ g, w (g * P) = ζ * w g)
    {ρ : G →* (Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D))} (r2 : ∀ y u f, Rep j u f → Rep j (ρ y u) fun x => f (x * y))
    {K : G → Lp ℂ 2 (m.restrict D)} {C : ℝ} (k1 : Continuous K) (k2 : ∀ x, ‖K x‖ ≤ C) (k3 : ∀ x, Rep j (K x) (ker j h x))
    {E : Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D)} (e2 : ∀ w, E w = w ↔ ∀ B ∈ {B | Kills ι B φ}, (B.sum fun y c => c • ρ.comp ι y w) = 0)
    (e3 : ∀ v, E (E v) = E v) (e4 : ∀ v w, ⟪v, E w⟫_ℂ = ⟪E v, w⟫_ℂ) : ∫ x in D, ⟪ρ P⁻¹ (K x), E (K x)⟫_ℂ ∂m ≠ 0 := fun main => by
  obtain ⟨_, _⟩ := hs.haar
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  have v : ∀ x, ⟪ρ P⁻¹ (K x), E (K x)⟫_ℂ = ζ * ((‖E (K x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
    obtain ⟨c1, -, c3⟩ := hs.coef sp r2 k1 k2 k3 ((e2 _).1 (e3 (K x)))
    have : ρ P⁻¹ (K x) = K (x * P) := by
      refine (r2 _ _ _ (k3 x)).ext ?_
      convert k3 (x * P) using 2 with y
      exact tsum_congr fun γ => by rw [← hP ((x * P)⁻¹ * j γ * y)]; simp [mul_assoc]
    rw [this, hw _ c1 (kt k3 _) c3 x, ← e3, e4, inner_self_eq_norm_sq_to_K, e3]
    simp
  simp only [v, integral_const_mul, integral_complex_ofReal, mul_eq_zero, hζ, false_or, Complex.ofReal_eq_zero] at main
  have cn : Continuous fun x => ‖E (K x)‖ ^ 2 := by fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity) (.of_bound cn.aestronglyMeasurable ((‖E‖ * C) ^ 2) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact E.le_opNorm_of_le (k2 x)))] at main
  have ki : ∀ γ x, K (j γ * x) = K x := fun γ x => (k3 _).ext (by rw [funext (ker_left γ x)]; exact k3 x)
  have z : E (K g) = 0 := by
    simpa using congrFun (Measure.eq_of_ae_eq (hs.exact.unfold.2.2.2 _ (fun γ x => by simp [ki]) main) cn continuous_zero) g
  obtain ⟨p1, ⟨M, p2⟩, p3⟩ := hφ
  have hm : MemLp φ 2 (m.restrict D) := .of_bound p1.aestronglyMeasurable M (.of_forall p2)
  have rφ : Rep j (hm.toLp φ) φ := ⟨p1.measurable, p3, hm.coeFn_toLp⟩
  have eφ : E (hm.toLp φ) = hm.toLp φ := (e2 _).2 fun B hB =>
    Lp.ext ((Rep.sum (fun y => r2 (ι y) _ _ rφ) B).2.2.trans (.trans (.of_forall hB) (Lp.coeFn_zero _ _ _).symm))
  exact hg (by rw [← (hs.pair (k3 g) rφ).2, ← eφ, e4, z, inner_zero_left])

theorem s_spec : St_spec := by
  intro G G' Λ Λ' _ _ _ _ _ _ _ _ _ _ _ _ j j' m D H _ ι ι' τ r n m' D' h h' l' P P' φ ζ c hr hτ cτ hj hs hs' sp sp' com hP hφ ⟨g, hg⟩ hζ hc hw tr
  obtain ⟨_, _⟩ := hs.haar
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨ρ, r1, r2⟩ := hs.exact.rho (m := m)
  obtain ⟨K, C, k1, k2, k3⟩ := hs.vec
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_proj (ρ.comp ι) {B | Kills ι B φ}
  have ne := side_ne hs sp hP hφ hg hζ hw r2 k1 k2 k3 e2 e3 e4
  have t1 := (hs.trace_eq r1 r2 k2 k3 P).1
  have t2 : ∀ y, ∫ x in D, ⟪ρ P⁻¹ (K x), ρ.comp ι y (c • K x)⟫_ℂ ∂m = c * trc j m D id h h (P * ι y) := fun y => by
    rw [(twistedTrace_eq_integral_inner hs hs k2 (fun x => (ρ (P * ι y)).le_opNorm_of_le (k2 x)) k3 continuous_id fun z => r2 _ _ _ (k3 z)).2, ← integral_const_mul]
    simp [← r1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, inner_smul_right]
  have b1 : ∀ C' x, ‖c • K x‖ ≤ max (max (‖c‖ * C) C) C' ∧ ‖ρ P⁻¹ (K x)‖ ≤ max (max (‖c‖ * C) C) C' := fun C' x =>
    ⟨le_max_of_le_left (le_max_of_le_left (by rw [norm_smul]; gcongr; exact k2 x)), le_max_of_le_left (le_max_of_le_right (t1 x))⟩
  by_contra hn
  refine mul_ne_zero hc ne ?_
  simp only [← integral_const_mul, ← inner_smul_right, ← map_smul E]
  rcases n.eq_zero_or_pos with rfl | n0
  · exact (cyclic_subspace_projection _ _ H G G (m.restrict D) (m.restrict D) (ρ.comp ι) (ρ.comp ι) _ _ 0 0 _ _ E E (fun y => by simp [r1])
      (Continuous.aestronglyMeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)) aestronglyMeasurable_const aestronglyMeasurable_const
      (b1 0) (fun x => by simp) e1 e1 e2 e2 fun y => (t2 y).trans ((tr y).symm.trans (by simp))).trans (by simp)
  have h0 := (hs' ⟨0, n0⟩).1
  obtain ⟨_, _⟩ := h0.haar
  have : IsFiniteMeasure (m'.restrict D') := isFiniteMeasure_restrict.2 h0.fin
  obtain ⟨π, p1, p2⟩ := h0.exact.rho (m := m')
  obtain ⟨S, hS⟩ := exists_S (m := m') h0.exact hr hτ cτ hj
  choose A CA a1 a2 a3 using fun i => (hs' i).1.vec
  choose L CL l1 l2 l3 using fun i => (hs' i).2.vec
  let σ := fun a : ℕ => π.comp (MonoidHom.comp (τ ^ a) ι')
  have σ0 : ∀ a y, σ a y = π ((τ ^ a) (ι' y)) := fun _ _ => rfl
  have σ1 : ∀ a y, star (σ a y) = σ a y⁻¹ := fun a y => by simp [σ0, p1]
  choose F f1 f2 f3 f4 using fun a => exists_proj (σ a) {B | Kills ι B φ}
  have it : ∀ a b T, (∀ y, σ a y * T = T * σ b y) → T * F b = F a * T := fun a b T hT =>
    intertwine (σ1 b) (σ1 a) (f1 b) (f1 a) (f2 b) (f2 a) T (.refl H) (fun B hB => ⟨fun x => by simpa using hB x, fun x => by simpa using hB x⟩) hT
  have FF : ∀ a b, a < b → b < r → F a * F b = F b * F a := fun a b hab hb => it b b _ fun y => it a a _ fun y' => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have := (((com d (by omega) y).2 (by omega) y').map (τ ^ a)).map π
    rw [σ0, σ0, pow_add]
    exact this.eq
  replace FF : ∀ a < r, ∀ b < r, Commute (F a) (F b) := fun a ha b hb => by
    rcases lt_trichotomy a b with h | rfl | h
    exacts [FF a b h hb, rfl, (FF b a h ha).symm]
  have Sπ : ∀ y, π y * S = S * π (τ y) := fun y => ContinuousLinearMap.ext fun u => by
    obtain ⟨f, hf⟩ := h0.exact.rep u
    exact (p2 y _ _ (hS u f hf)).ext (by simpa using hS _ _ (p2 (τ y) u f hf))
  have YF : ∀ a, S * π P' * F ((a + 1) % r) = F a * (S * π P') := fun a => it _ _ _ fun y => by
    rw [σ0, σ0, ← mul_assoc, Sπ, mul_assoc, mul_assoc, ((com _ (Nat.mod_lt _ hr) y).1.map π).eq, ← pow_eq_pow_mod _ hτ, pow_succ']
    rfl
  have sup : ∀ a (f : G' → ℂ), Splits ι φ (MonoidHom.comp (τ ^ a) ι') f → ∀ t, f t ≠ 0 → π t * F a = F a * π t := fun a f hf t ht => by
    obtain ⟨b, κ, rfl, hκ, hb⟩ := hf t ht
    have hκ' : ∀ g, φ (g * (ι κ)⁻¹) = φ g := fun g => by simpa using (hκ (g * (ι κ)⁻¹)).symm
    refine intertwine (σ1 a) (σ1 a) (f1 a) (f1 a) (f2 a) (f2 a) _ (MulAut.conj κ⁻¹) (fun B hB => ⟨fun g => ?_, fun g => ?_⟩) fun y => ?_
    · simpa [Finsupp.sum_equivMapDomain, ← mul_assoc, hκ] using hB (g * (ι κ)⁻¹)
    · simpa [Finsupp.sum_equivMapDomain, ← mul_assoc, hκ'] using hB (g * ι κ)
    · have : ∀ ν : H →* G', Commute b (ν y) → π (ν y) * π (b * ν κ) = π (b * ν κ) * π (ν (MulAut.conj κ⁻¹ y)) := fun ν hν => by
        rw [← map_mul, ← map_mul, ← hν.left_comm, mul_assoc, ← map_mul ν, ← map_mul ν]
        simp [mul_assoc]
      exact this _ (hb y)
  have rd : ∀ i, ∀ a < r, ∀ T, ∫ x in D', ⟪A i x, (T * F a) (L i x)⟫_ℂ ∂m' = ∫ x in D', ⟪A i x, (F a * T) (L i x)⟫_ℂ ∂m' := fun i a ha T => by
    obtain ⟨R, q1, q2⟩ := exists_R (hs' i).1 p1 p2 (a1 i) (a2 i) (a3 i) (f4 a) (sup a _ (sp' i a ha).1)
    obtain ⟨Q, s1, s2⟩ := exists_R (hs' i).2 p1 p2 (l1 i) (l2 i) (l3 i) (f4 a) (sup a _ (sp' i a ha).2)
    have e : ∀ u v, ∫ x in D', ⟪A i x, v⟫_ℂ * ⟪u, L i x⟫_ℂ ∂m' = ⟪Q u, R v⟫_ℂ := fun u v => by
      rw [L2.inner_def (Q u)]
      refine integral_congr_ae ?_
      filter_upwards [q1 v, s1 u] with x h1 h2
      simp [h1, h2]
    exact round _ (a1 i).aestronglyMeasurable (l1 i).aestronglyMeasurable (a2 i) (l2 i) _ _ (f4 a) fun u v => by rw [e, e, q2, s2, f4]
  have ind : ∀ a < r, ∃ T, (∀ b < r, Commute T (F b)) ∧ (∀ b ≤ a, F b * T = T) ∧
      ∀ i, ∫ x in D', ⟪A i x, (S * π P' * F 0) (L i x)⟫_ℂ ∂m' = ∫ x in D', ⟪A i x, (S * π P' * T) (L i x)⟫_ℂ ∂m' := fun a => by
    induction a with
    | zero => exact fun _ => ⟨F 0, FF 0 hr, fun b hb => by rw [Nat.le_zero.1 hb, (f1 0).isIdempotentElem.eq], fun _ => rfl⟩
    | succ a ih =>
      intro ha
      obtain ⟨T, u1, u2, u3⟩ := ih (by omega)
      refine ⟨F (a + 1) * T, fun b hb => (FF _ ha b hb).mul_left (u1 b hb), fun b hb => ?_, fun i => ?_⟩
      · rcases hb.eq_or_lt with rfl | hb
        · rw [← mul_assoc, (f1 _).isIdempotentElem.eq]
        · rw [(FF b (by omega) _ ha).left_comm, u2 b (by omega)]
      · have := YF a
        rw [Nat.mod_eq_of_lt ha] at this
        rw [u3, ← mul_assoc _ _ T, this, mul_assoc (F a), ← rd i a (by omega), mul_assoc _ T, (u1 a (by omega)).eq, u2 a le_rfl]
  obtain ⟨T, -, u2, u3⟩ := ind (r - 1) (by omega)
  have z : ∀ i x, ⟪A i x, (S * π P' * T) (L i x)⟫_ℂ = 0 := fun i x => by
    have q := fun a (ha : a < r) => (hs' i).1.coef (sp' i a ha).1 p2 (a1 i) (a2 i) (a3 i) ((f2 a ((S * π P' * T) (L i x))).1 (by
      rw [← mul_apply_eq_comp, ← mul_assoc, ← YF, mul_assoc _ _ T, u2 _ (by have := Nat.mod_lt (a + 1) hr; omega)]))
    by_contra h1
    exact hn ⟨_, fun e => h1 (congrFun e x), (q 0 hr).1, ⟨i, kt (a3 i) _⟩, fun a ha => (q a ha).2.2⟩
  have cA : Continuous fun q : Fin n × G' => A q.1 q.2 := continuous_prod_of_discrete_left.2 a1
  have cL : Continuous fun q : Fin n × G' => L q.1 q.2 := continuous_prod_of_discrete_left.2 l1
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => max (CL i) (‖star (S * π P')‖ * CA i)).bddAbove
  have bd : ∀ q : Fin n × G', ‖L q.1 q.2‖ ≤ M ∧ ‖star (S * π P') (A q.1 q.2)‖ ≤ M := fun q =>
    ⟨(l2 _ _).trans (le_of_max_le_left (hM ⟨q.1, rfl⟩)), (ContinuousLinearMap.le_opNorm_of_le _ (a2 _ _)).trans (le_of_max_le_right (hM ⟨q.1, rfl⟩))⟩
  have sm : ∀ T : _ →L[ℂ] _, ∫ q : Fin n × G', ⟪star (S * π P') (A q.1 q.2), T (L q.1 q.2)⟫_ℂ ∂(Measure.count.prod (m'.restrict D')) =
      ∑ i, ∫ x in D', ⟪A i x, (S * π P' * T) (L i x)⟫_ℂ ∂m' := fun T => by
    rw [integral_prod _ (.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (M * (‖T‖ * M)) (.of_forall fun q => (norm_inner_le_norm _ _).trans
      (mul_le_mul (bd q).2 (T.le_opNorm_of_le (bd q).1) (norm_nonneg _) ((norm_nonneg _).trans (bd q).1)))), integral_count]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  refine (cyclic_subspace_projection _ _ H G (Fin n × G') (m.restrict D) (Measure.count.prod (m'.restrict D')) (ρ.comp ι) (σ 0) _ _ _ _ _ _ E (F 0) (fun y => ⟨by simp [r1], σ1 0 y⟩)
    (Continuous.aestronglyMeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)) cL.aestronglyMeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)) (b1 M) (fun q => (bd q).imp le_max_of_le_right le_max_of_le_right) e1 (f1 0) e2 (f2 0) fun y => ?_).trans
    (by simp only [sm, u3, z, integral_zero, Finset.sum_const_zero])
  have q := fun i => twistedTrace_eq_integral_inner (hs' i).1 (hs' i).2 (a2 i) (fun x => (S * π (P' * ι' y)).le_opNorm_of_le (l2 i x)) (a3 i) cτ fun z => hS _ _ (p2 _ _ _ (l3 i z))
  rw [t2, ← tr, sm, integral_finsetSum _ fun i _ => (q i).1]
  exact Finset.sum_congr rfl fun i _ => (q i).2.trans (by rw [map_mul, ← mul_assoc]; rfl)

end GeneralLinearForms.TwistedTrace
