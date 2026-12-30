import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.FlatFunctionMeanZero

namespace FormsAsCovers.Infinity.Phase
open Grand.Limit FormsAsCovers.Graph Set Filter Topology Patch Patch.Fn Patch.Region Real
open scoped ContDiff

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P}

structure IsLimitOfFlatFunctions (R : Region A) (x : P → ℝ) : Prop where
  flat : ∀ ε > 0, ∃ f, R.Flat f ∧ ∀ p, R.cut p = 1 → |x p - f p| ≤ ε
  boundary : ∀ ε > 0, ∃ D, IsVertical (fib A) D ∧ ∀ p, R.cut p = 1 → ε ≤ |x p| → -(fib A p * Real.log (R.s p)) ≤ D p

variable {R : Region A} {Ω : Graph.Cycle P} {k : Fn A} {μ : (P → ℝ) →ₗ[ℝ] ℝ} {x : P → ℝ} {O : Set (ℝ × ℝ)} {ρ : ℝ}

omit [DiscreteTopology P] in
theorem IsLimitOfFlatFunctions.bounded (v : IsLimitOfFlatFunctions R x) (k : Fn A) : ∃ B ≥ 0, ∀ p, R.cut p = 1 → |x p * k p| ≤ B := by
  obtain ⟨f, -, l⟩ := v.flat 1 one_pos
  refine ⟨(1 + ‖f‖) * ‖k‖, by positivity, fun p m => ?_⟩
  grw [abs_mul, k.abs_le p]; gcongr; linarith [abs_sub_abs_le_abs_sub (x p) (f p), l p m, f.abs_le p]

theorem IsLimitOfFlatFunctions.axis (vol : R.IsVolume Ω μ) (h : R.Harmonic) (v : IsLimitOfFlatFunctions R x) (hk : k ∈ R.consts Ω) (hO : IsOpen O)
    (inside : ∀ c ∈ O, ∀ p, k p ≠ 0 → sqDist c (R.pt p) ≤ ρ → R.cut p = 1) :
    AxisHarmonic (μ ∘ₗ LinearMap.mulLeft ℝ (x * ⇑k) ∘ₗ LinearMap.funLeft ℝ ℝ R.pt)
      (Icc ((-‖R.a‖, -‖R.b‖), 0) ((‖R.a‖, ‖R.b‖), ‖R.s‖)) O ρ := by
  have mem (p : P) (m : R.cut p = 1) : R.pt p ∈ Icc ((-‖R.a‖, -‖R.b‖), 0) ((‖R.a‖, ‖R.b‖), ‖R.s‖) :=
    have l (f : Fn A) := _root_.abs_le.1 (f.abs_le p)
    ⟨⟨⟨(l _).1, (l _).1⟩, (R.pos (by simp [m])).2.le⟩, ⟨(l _).2, (l _).2⟩, (l _).2⟩
  obtain ⟨B, pB, bd⟩ := v.bounded k
  obtain ⟨K, hK⟩ := vol.bounded
  have bd' (p : P) (m : R.cut p = 1) {a : ℝ} (l : |a| ≤ 1) : |x p * k p * a| ≤ B := by grw [abs_mul, l, bd p m, mul_one]
  refine ⟨isCompact_Icc, hO, fun _ m => m.1.2, ⟨B * K, fun φ l => hK pB fun p m => bd' p m (l _ (mem p m))⟩, fun ε pε => ?_, ?_⟩
  · obtain ⟨K₀, small₀⟩ := vol.small isVertical_fib
    obtain ⟨θ, pθ, lθ⟩ := exists_pos_mul_lt (half_pos pε) (K₀ * ‖k‖)
    obtain ⟨D, vD, le⟩ := v.boundary θ pθ
    obtain ⟨K, small⟩ := vol.small vD
    filter_upwards [Ioo_mem_nhdsGT one_pos, ((tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).const_div_atTop
      (K * B)).eventually_le_const (half_pos pε)] with δ ⟨pδ, o⟩ lim φ l
    have pl := neg_pos.2 (log_neg pδ o)
    have near (p) (m : R.cut p = 1) (ne : x p * k p * φ (R.pt p) ≠ 0) : R.s p ≤ δ := le_of_not_ge (mt (l _ (mem p m)).2 (right_ne_zero_of_mul ne))
    have part (S : Set P) (p) (m : R.cut p = 1) : |S.indicator (fun p => x p * k p * φ (R.pt p)) p| ≤ B :=
      (norm_indicator_le_norm_self (E := ℝ) _ _).trans (bd' p m (l _ (mem p m)).1)
    have a := small₀ (η := θ * ‖k‖) pB (by positivity) pδ fun p m => ⟨part {p | |x p| < θ} p m, fun ne => by
      obtain ⟨lt, ne⟩ := indicator_apply_ne_zero.1 ne
      have := fib_nonneg A p
      refine ⟨near p m ne, ?_⟩
      grw [indicator_of_mem lt, abs_mul, abs_mul, (l _ (mem p m)).1, k.abs_le p, lt.out, mul_one, mul_comm]⟩
    have b := small (η := B / -Real.log δ) pB (by positivity) pδ fun p m => ⟨part {p | |x p| < θ}ᶜ p m, fun ne => by
      obtain ⟨ge, ne⟩ := indicator_apply_ne_zero.1 ne
      obtain ⟨p₁, p₂⟩ := R.pos (p := p) (by simp [m])
      refine ⟨near p m ne, ?_⟩
      grw [part _ p m, ← le p m (not_lt.1 ge), near p m ne]
      exact le_of_eq (by field_simp [(log_neg pδ o).ne])⟩
    refine le_trans (le_of_eq_of_le ?_ (abs_add_le ..)) ((add_le_add a b).trans ?_)
    · rw [← map_add, indicator_self_add_compl]; rfl
    · grw [← add_halves ε, ← add_le_add lθ.le lim]; exact le_of_eq (by simp only [Function.comp_apply]; ring)
  rintro c m F G rF sG ⟨δ, pδ, zG⟩
  obtain ⟨κ, cκ, -, one⟩ := R.exists_cutoff pδ
  obtain ⟨φ, ψ, hφ, hψ, e⟩ := h.exists_lap (Ω := Ω) cκ c rF.1 sG
  have supp (p : P) (ne : k p ≠ 0) : R.cut p = 1 ∧ δ ≤ R.s p ∨ φ p = 0 ∧ ψ p = 0 := by
    have z {F : ℝ → ℝ} {U : Set ℝ} (o : IsOpen U) (z : EqOn F (fun _ => 0) U) {t} (m : t ∈ U) : F t = 0 ∧ deriv F t = 0 ∧ deriv (deriv F) t = 0 := by
      simp [z m, z.deriv o m, (z.deriv o).deriv o m]
    obtain l | l := lt_or_ge ρ (sqDist c (R.pt p))
    · simp [hφ, hψ, axialLaplacian, z isOpen_Ioi (fun t l => rF.2 t (le_of_lt l)) l]
    obtain l' | l' := lt_or_ge (R.s p) δ
    · simp [hφ, hψ, axialLaplacian, z isOpen_Iio (fun t l => zG t (le_of_lt l)) l']
    exact .inl ⟨inside c m p ne l, l'⟩
  have sφ (p : P) (ne : k p * φ p ≠ 0) := (supp p (left_ne_zero_of_mul ne)).resolve_right fun e => ne (by simp [e])
  have sψ (p : P) (ne : k p * ψ p ≠ 0) := (supp p (left_ne_zero_of_mul ne)).resolve_right fun e => ne (by simp [e])
  refine abs_nonpos_iff.1 (le_zero_of_small (C := ‖k * ψ‖ * K) fun ε pε _ => ?_)
  obtain ⟨f, flat, near⟩ := v.flat ε pε
  have zero : μ ⇑(k * ψ * f) = 0 := by
    have := DFunLike.congr_fun (Algebra.mem_iInf.1 hk ⟨κ, cκ⟩ φ) f
    rw [e, smul_smul, Dist.smul_apply, lap_apply, lap_apply,
      meet_congr Ω (g := f) fun p ne => by simp [one p (sφ p ne).1 (sφ p ne).2],
      (flat δ pδ).meet (u := k * φ) Ω fun p ne => ⟨by simp [sφ p ne], (sφ p ne).2⟩] at this
    rw [vol.eq (u := k * ψ * f) pδ fun p ne => sψ p (left_ne_zero_of_mul ne), meet_comm, this]
    congr 1; ext p
    obtain e | ne := eq_or_ne (k p * ψ p) 0
    · simp only [mul_apply, e, zero_mul, mul_zero]
    · simp [one p (sψ p ne).1 (sψ p ne).2]
  have := hK (f := fun p => (x p - f p) * (k * ψ) p) (B := ε * ‖k * ψ‖) (by positivity) fun p m => by
    grw [abs_mul, near p m, Fn.abs_le]
  rw [mul_assoc, ← add_zero (μ _), ← zero, ← map_add] at this
  refine le_of_eq_of_le (congrArg (|μ ·|) (funext fun p => ?_)) this
  simp [hψ, Region.pt]; ring

theorem meet_eq_zero (h : R.Harmonic) (nef : ∀ δ > 0, NefOn A (R.above δ) Ω) {ι : Type} [Fintype ι] {x : ι → P → ℝ}
    (v : ∀ i, IsLimitOfFlatFunctions R (x i)) {q : ι → Fn A} (hq : ∀ i, q i ∈ Algebra.adjoin ℝ ({R.a, R.b, R.s} ∪ R.consts Ω : Set (Fn A)))
    (hk : k ∈ R.consts Ω) (hO : IsOpen O) (pρ : 0 < ρ) (inside : ∀ c ∈ O, ∀ p, k p ≠ 0 → sqDist c (R.pt p) ≤ ρ → R.cut p = 1)
    {c} (m : c ∈ O) {F} (r : Radial ρ F) {u : Fn A} (cu : R.Cutoff u) (sub : ∀ p, u p ≠ 0 → R.cut p = 1)
    (le : ∀ p, R.cut p = 1 → u p ≤ k p * F (sqDist c (R.pt p)) * ∑ i, q i p * x i p) : meet Ω u R.s = 0 := by
  obtain ⟨μ, vol⟩ := h.exists_volume nef
  have zero (i : ι) {q} (hq : q ∈ Algebra.adjoin ℝ ({R.a, R.b, R.s} ∪ R.consts Ω : Set (Fn A))) :
      μ (fun p => x i p * (q p * k p * F (sqDist c (R.pt p)))) = 0 := by
    let Z (e : Fn A) := ∀ k' ∈ R.consts Ω, ∀ Q ∈ Algebra.adjoin ℝ ({(·.1.1), (·.1.2), (·.2)} : Set (Axial → ℝ)),
      μ (⇑e * fun p => x i p * (k' p * k p) * (Q (R.pt p) * F (sqDist c (R.pt p)))) = 0
    suffices ∀ e, Z e → Z (q * e) from Eq.trans (congrArg μ (funext fun p => by simp; ring)) (this 1 (fun k' m' Q hQ =>
      Eq.trans (congrArg μ (one_mul _)) ((IsLimitOfFlatFunctions.axis vol h (v i) (mul_mem m' hk) hO fun c m p ne =>
        inside c m p (right_ne_zero_of_mul ne)).eq_zero pρ hQ m r)) 1 (one_mem _) 1 (one_mem _))
    induction hq using Algebra.adjoin_induction with
    | algebraMap a => exact fun e z k' m Q hQ => .trans (congrArg μ (funext fun p => by simp; ring)) (z _ (Subalgebra.smul_mem _ m a) Q hQ)
    | add _ _ _ _ a b =>
      intro e z k' m Q hQ
      have := congrArg₂ (· + ·) (a e z k' m Q hQ) (b e z k' m Q hQ)
      simp only [← map_add, ← add_mul, add_zero] at this
      rwa [add_mul]
    | mul _ _ _ _ a b => exact fun e z => by simpa only [mul_assoc] using a _ (b e z)
    | mem q hq =>
      intro e z k' m Q hQ
      have by_ (G : Axial → ℝ) (mem) := z k' m (G * Q) (mul_mem (Algebra.subset_adjoin mem) hQ)
      obtain (rfl | rfl | rfl) | hq := hq
      · exact .trans (congrArg μ (funext fun p => by simp [Region.pt]; ring)) (by_ (·.1.1) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp [Region.pt]; ring)) (by_ (·.1.2) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp [Region.pt]; ring)) (by_ (·.2) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp; ring)) (z _ (mul_mem (show q ∈ R.consts Ω from hq) m) Q hQ)
  obtain ⟨δ, pδ, above⟩ := cu.sub
  let g := ((R.a - C c.1) ^ 2 + (R.b - C c.2) ^ 2 + R.s).comp r.1
  choose B _ bd using fun i => (v i).bounded (q i * k * g)
  have := vol.nonneg (f := (∑ i, fun p => x i p * (q i p * k p * F (sqDist c (R.pt p)))) - ⇑u) (B := ∑ i, B i) fun p m => by
    rw [Pi.sub_apply, Finset.sum_apply]
    exact ⟨sub_nonneg.2 ((le p m).trans_eq (by rw [Finset.mul_sum]; congr! 1; ring)),
      (sub_le_self _ (cu.nonneg p)).trans (Finset.sum_le_sum fun i _ => le_of_abs_le (bd i p m))⟩
  rw [map_sub, map_sum, vol.eq pδ fun p ne => ⟨sub p ne, (above p ne).2⟩] at this
  exact le_antisymm (by simpa [zero _ (hq _)] using this) (h.meet_nonneg nef cu)

end FormsAsCovers.Infinity.Phase
