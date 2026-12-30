import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.CyclicCover
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {E S I : Type} [Field E] [CommRing S] [Algebra E S] [Fintype I]
  {θ : S →ₐ[E] S} {n : ℕ} {tr : S →ₗ[E] E} {β β' : I → S} {κ : S} {R : Subring E} {R' : Subring S}

theorem CyclicCoverData.h90 (D : CyclicCoverData θ n tr β β' κ R R') [IsPrincipalIdealRing R] [Finite (MaximalSpectrum R)]
    (den : ∀ y : S, ∃ d ∈ R, d ≠ 0 ∧ d • y ∈ R') {c : R} (hc : c ∈ (⊥ : Ideal R).jacobson) {ε r : S} (hr : r ∈ R')
    (h : ConstantExtensionBaseChange.nm θ n ε = 1 + c.1 • r) : ∃ u, ∃ r' ∈ R', IsUnit u ∧ ε * θ u = u * (1 + c.1 • r') := by
  obtain ⟨v, hv, e1⟩ := D.unit hc hr
  obtain ⟨ε', e2⟩ : ∃ ε', ε * ε' = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero D.n1.ne'
    exact ⟨θ (ConstantExtensionBaseChange.nm θ m ε) * v, by rw [← mul_assoc, ← partialNorm_succ_left, h, e1]⟩
  have h' : ConstantExtensionBaseChange.nm θ n ε' = 1 + c.1 • (-(r * v)) := by
    have := partialNorm_mul (θ := θ) ε ε' n
    rw [e2, partialNorm_one, h] at this
    simp only [Algebra.smul_def] at *
    linear_combination (1 - ConstantExtensionBaseChange.nm θ n ε') * e1 - v * this
  have hr' := neg_mem (mul_mem hr hv)
  generalize -(r * v) = r' at h' hr'
  obtain ⟨M, hM, d, d0, hd⟩ := D.lat den (h ▸ add_mem (one_mem _) (D.sm c.2 hr))
  obtain ⟨M', hM', d', d0', hd'⟩ := D.lat den (h' ▸ add_mem (one_mem _) (D.sm c.2 hr'))
  let J : Ideal R := Ideal.span {y | ∃ m ∈ M, ∃ m' ∈ M', y.1 = tr (m * m')}
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal J).principal
  have a1 : ∀ m ∈ M, ∀ m' ∈ M', ∃ z ∈ R, tr (m * m') = a.1 * z := fun m hm m' hm' => by
    have : (⟨_, D.t _ (mul_mem (hM m hm).1 (hM' m' hm').1)⟩ : R) ∈ J := Ideal.subset_span ⟨m, hm, m', hm', rfl⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (ha ▸ this :)
    exact ⟨z, z.2, congrArg Subtype.val hz⟩
  have a0 : a.1 ≠ 0 := fun e => by
    obtain ⟨z, -, hz⟩ := a1 _ ((hM _ hd).2.2 _ D.k) _ hd'
    simp [e, D.one, d0, d0'] at hz
  have a2 : ∀ m ∈ M, ∀ m' ∈ M', m * m' ∈ MultiplesSubmodule R' a.1 := fun m hm m' hm' => by
    rw [← D.sum_trace_smul_dual_basis (m * m')]
    refine sum_mem fun j _ => ?_
    obtain ⟨z, h1, h2⟩ := a1 _ ((hM _ hm).2.2 _ (D.b j).2) _ hm'
    exact ⟨_, D.sm h1 (D.b j).1, by rw [← mul_assoc, h2, mul_smul]⟩
  let w : S →ₗ[E] S →ₗ[E] E := ((LinearMap.mul E S).compl₁₂ (CyclicTwistedTrace θ n ε) (CyclicTwistedTrace θ n ε')).compr₂ (a.1⁻¹ • tr ∘ₗ LinearMap.mulLeft E κ)
  have w1 : ∀ b b', tr (κ * (CyclicTwistedTrace θ n ε b * CyclicTwistedTrace θ n ε' b')) = a.1 * w b b' := fun b b' => (mul_inv_cancel_left₀ a0 _).symm
  have w2 : ∀ b ∈ M, ∀ b' ∈ M', w b b' ∈ R := fun b hb b' hb' => by
    obtain ⟨z, h1, h2⟩ := a1 _ ((hM _ (hM b hb).2.1).2.2 _ D.k) _ (hM' b' hb').2.1
    rw [mul_assoc, w1] at h2
    exact mul_left_cancel₀ a0 h2 ▸ h1
  have w3 : ∀ b ∈ M, ∀ b' ∈ M', ∃ q ∈ R', CyclicTwistedTrace θ n ε b * CyclicTwistedTrace θ n ε' b' = a.1 • (w b b' • (1 : S) + c.1 • q) := fun b hb b' hb' => by
    obtain ⟨x1, p1, q1⟩ := a2 _ hb _ (hM' b' hb').2.1
    obtain ⟨x2, p2, q2⟩ := a2 _ (hM b hb).2.1 _ hb'
    obtain ⟨x3, p3, q3⟩ := a2 _ hb _ hb'
    have t1 := D.tw ε b
    have t2 := D.tw ε' b'
    rw [h] at t1; rw [h'] at t2
    obtain ⟨q, hq, e⟩ := D.fix (d := a.1 * c.1) (z := CyclicTwistedTrace θ n ε b * CyclicTwistedTrace θ n ε' b')
      ⟨_, add_mem (add_mem (mul_mem hr p1) (mul_mem hr' p2)) (D.sm c.2 (mul_mem (mul_mem hr hr') p3)), by
        have : θ (CyclicTwistedTrace θ n ε b * CyclicTwistedTrace θ n ε' b') = (ε * θ (CyclicTwistedTrace θ n ε b)) * (ε' * θ (CyclicTwistedTrace θ n ε' b')) := by
          rw [mul_mul_mul_comm, e2, one_mul, map_mul]
        rw [this, t1, t2]
        simp only [Algebra.smul_def, map_mul] at q1 q2 q3 ⊢
        linear_combination algebraMap E S c * r * q1 + algebraMap E S c * r' * q2 + algebraMap E S c ^ 2 * r * r' * q3⟩
    refine ⟨-q, neg_mem hq, ?_⟩
    rw [w1] at e
    simp only [Algebra.smul_def, map_mul] at e ⊢
    linear_combination -e
  let P : MaximalSpectrum R → Submodule R E := fun p => Submodule.map (Algebra.linearMap R E) p.asIdeal
  have P1 : ∀ p, ∀ y ∈ p.asIdeal, ∀ z ∈ R, y • z ∈ P p := fun p y hy z hz => ⟨_, p.asIdeal.mul_mem_right ⟨z, hz⟩ hy, rfl⟩
  obtain ⟨b, hb, k1⟩ := exists_mem_not_mem_forall_maximalSpectrum M (fun p => ⨅ b' : M', (P p).comap ((w.flip b').restrictScalars R))
    (fun p y hy m hm => (Submodule.mem_iInf _).2 fun b' => by
      rw [Submodule.mem_comap, map_smul]; exact P1 p y hy _ (w2 _ hm _ b'.2)) fun p => by
    by_contra! k
    have k : ∀ m ∈ M, ∀ m' ∈ M', w m m' ∈ P p := fun m hm m' hm' => (Submodule.mem_iInf _).1 (k m hm) ⟨m', hm'⟩
    have : J ≤ (P p).comap ((LinearMap.mulLeft E a.1⁻¹).restrictScalars R ∘ₗ Algebra.linearMap R E) := Ideal.span_le.2 (by
      rintro y ⟨m, hm, m', hm', e⟩
      show a.1⁻¹ * y.1 ∈ P p
      rw [e, ← D.rec' ε m, ← D.rec' ε' m', Finset.sum_mul_sum]
      simp only [map_sum, Finset.mul_sum]
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      have m1 := (hM m hm).2.2 _ (D.b i).2
      have m2 := (hM' m' hm').2.2 _ (D.b j).2
      have m3 := mul_mem (D.b i).1 (D.b j).1
      obtain ⟨q, hq, e⟩ := w3 _ m1 _ m2
      rw [mul_mul_mul_comm, e, mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel_left₀ a0, mul_add, map_add, mul_smul_comm, mul_smul_comm,
        map_smul, map_smul, mul_one, smul_eq_mul, mul_comm]
      exact add_mem ((P p).smul_mem ⟨_, D.t _ m3⟩ (k _ m1 _ m2)) (P1 p c (Ideal.mem_sInf.1 hc ⟨bot_le, p.2⟩) _ (D.t _ (mul_mem m3 hq))))
    obtain ⟨z, hz, e⟩ := this (ha ▸ Submodule.mem_span_singleton_self a)
    exact p.2.ne_top ((Ideal.eq_top_iff_one _).2 (by rwa [← show z = 1 from Subtype.ext (e.trans (inv_mul_cancel₀ a0))]))
  obtain ⟨b', hb', k2⟩ := exists_mem_not_mem_forall_maximalSpectrum M' (fun p => (P p).comap ((w b).restrictScalars R))
    (fun p y hy m hm => by rw [Submodule.mem_comap, map_smul]; exact P1 p y hy _ (w2 _ hb _ hm)) fun p => by
    by_contra! k
    exact k1 p ((Submodule.mem_iInf _).2 fun b' => k _ b'.2)
  obtain ⟨o, ho⟩ : ∃ o : R, ⟨_, w2 b hb b' hb'⟩ * o = 1 := IsUnit.exists_right_inv (by
    by_contra k
    obtain ⟨p, hp, k⟩ := exists_max_ideal_of_mem_nonunits k
    exact k2 ⟨p, hp⟩ ⟨_, k, rfl⟩)
  have ho := congrArg (fun y : R => algebraMap E S y.1) ho
  obtain ⟨q, hq, e3⟩ := w3 b hb b' hb'
  obtain ⟨y, hy, e4⟩ := D.unit hc (D.sm o.2 hq)
  obtain ⟨x, hx, e5⟩ := a2 _ hb _ (hM' b' hb').2.1
  have e6 : algebraMap E S a.1 * algebraMap E S a.1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ a0, map_one]
  simp only [Algebra.smul_def, Subring.coe_mul, map_mul, Subring.coe_one, map_one] at ho e3 e4 e5
  have e7 : CyclicTwistedTrace θ n ε b * (CyclicTwistedTrace θ n ε' b' * algebraMap E S a.1⁻¹ * algebraMap E S o * y) = 1 := by
    linear_combination algebraMap E S a.1⁻¹ * algebraMap E S o * y * e3 +
      (algebraMap E S (w b b') + algebraMap E S c * q) * algebraMap E S o * y * e6 + y * ho + e4
  refine ⟨_, _, mul_mem hr (mul_mem (mul_mem hx (D.i _ o.2)) hy), .of_mul_eq_one _ e7, ?_⟩
  rw [D.tw, h]
  simp only [Algebra.smul_def]
  linear_combination algebraMap E S c * r * (-b * e7 + CyclicTwistedTrace θ n ε b * algebraMap E S o * y * (algebraMap E S a.1⁻¹ * e5 + x * e6))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
