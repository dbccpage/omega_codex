import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Linear

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Relations
open Matrix Family ComplexConjugate

variable {g r n i : ℕ} {S : Set ℂ} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ}

theorem exists_section (hΩ : IsPeriodMatrix Ω) :
    ∃ G : Matrix (Fin (g + g)) (Fin g) ℂ, periods Ω * G = 1 ∧ (periods Ω).map conj * G = 0 := by
  have unit : IsUnit (Ω - Ω.map conj).det := by
    have : Ω - Ω.map conj = (2 * Complex.I) • Complex.ofRealHom.mapMatrix (Ω.map Complex.im) := by
      ext
      simp [Complex.sub_conj, mul_right_comm]
    rw [this, det_smul, ← RingHom.map_det]
    simpa using hΩ.2.det_pos.ne'
  let G : Matrix (Fin (g + g)) (Fin g) ℂ :=
    of (Fin.append (fun a => Pi.single a 1) fun a b => -conj (Ω a b))
  have first : periods Ω * G = Ω - Ω.map conj := by
    ext a b
    simp only [mul_apply, Fin.sum_univ_add, periods, G, of_apply, Fin.append_left, Fin.append_right]
    simp [Pi.single_apply, sub_eq_add_neg]
  have second : (periods Ω).map conj * G = 0 := by
    ext a b
    simp only [mul_apply, map_apply, Fin.sum_univ_add, periods, G, of_apply, Fin.append_left,
      Fin.append_right]
    simp [Pi.single_apply]
  exact ⟨G * (Ω - Ω.map conj)⁻¹, by rw [← Matrix.mul_assoc, first, mul_nonsing_inv _ unit],
    by rw [← Matrix.mul_assoc, second, Matrix.zero_mul]⟩

theorem exists_lie (R : Summand Ω r) :
    ∃ L : Mat g ℂ, periods Ω * (R.incl * R.proj) = L * periods Ω := by
  refine Submodule.span_induction
    (p := fun (X : Mat (g + g) ℂ) _ => ∃ L : Mat g ℂ, periods Ω * X = L * periods Ω)
    ?_ ⟨0, by simp⟩ ?_ ?_ R.mem_span
  · rintro _ ⟨φ, hφ, rfl⟩
    exact hφ
  · rintro X Y - - ⟨L, hL⟩ ⟨L', hL'⟩
    exact ⟨L + L', by rw [Matrix.mul_add, hL, hL', Matrix.add_mul]⟩
  · rintro z X - ⟨L, hL⟩
    exact ⟨z • L, by simp [hL]⟩

theorem rank_add_rank_conj (hΩ : IsPeriodMatrix Ω) (R : Summand Ω r) :
    (periods Ω * R.incl).rank + (periods Ω * (R.conj starRingAut).incl).rank = r := by
  obtain ⟨G, one, zero⟩ := exists_section hΩ
  obtain ⟨L, hL⟩ := exists_lie R
  obtain ⟨L', hL'⟩ := exists_lie (R.conj starRingAut)
  have one' : (periods Ω).map conj * G.map conj = 1 := by
    rw [← Matrix.map_mul, one]
    simp
  have zero' : periods Ω * G.map conj = 0 := by
    simpa [Function.comp_def] using congr(($zero).map conj)
  have conjugate : (periods Ω).map conj * (R.incl * R.proj) = L'.map conj * (periods Ω).map conj := by
    simpa [Function.comp_def] using congr(($hL').map conj)
  have total : G * periods Ω + G.map conj * (periods Ω).map conj = 1 := by
    rw [← fromCols_mul_fromRows, fromCols_mul_fromRows_eq_one_comm finSumFinEquiv.symm,
      fromRows_mul_fromCols, one, zero, one', zero', fromBlocks_one]
  have traces := congr(($total * (R.incl * R.proj)).trace)
  rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hL, conjugate, trace_add, trace_mul_comm G,
    trace_mul_comm (G.map _), Matrix.mul_assoc, Matrix.mul_assoc, one, one', mul_one, mul_one, one_mul,
    trace_mul_comm, R.proj_mul_incl, ← AddMonoidHom.map_trace, trace_quotient R.proj_mul_incl one hL,
    trace_quotient (R.conj _).proj_mul_incl one hL', map_natCast, trace_one, Fintype.card_fin] at traces
  exact_mod_cast traces

theorem rank_firstKind (hΩ : IsPeriodMatrix Ω) (hf : AreFrames S Ω τ n f) (hi : i ≤ n)
    (R : Summand Ω r) :
    (firstKind (f i) * R.incl).rank = (periods Ω * (R.conj (τ ^ i).symm).incl).rank := by
  obtain ⟨unit, frame⟩ := hf i hi
  generalize τ ^ i = c at frame
  obtain ⟨L, L', hL, hL', traces⟩ : ∃ L L' : Mat g ℂ,
      periods Ω * (R.incl * R.proj).map c.symm = L * periods Ω ∧
      firstKind (f i) * (R.incl * R.proj) = L' * firstKind (f i) ∧ L'.trace = c L.trace := by
    have mem := R.mem_span
    generalize R.incl * R.proj = X at mem
    induction mem using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨φ, ⟨L, hL⟩, rfl⟩ := hX
      obtain ⟨L', h⟩ := (frame φ L hL).2
      exact ⟨L, L', by simpa [Function.comp_def] using hL, h⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add X Y _ _ hX hY =>
      obtain ⟨L, L', h⟩ := hX
      obtain ⟨N, N', h'⟩ := hY
      exact ⟨L + N, L' + N', by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul, h, h']⟩
    | smul z X _ hX =>
      obtain ⟨L, L', h⟩ := hX
      exact ⟨c.symm z • L, z • L', by simp [Matrix.map_smul', h]⟩
  obtain ⟨G, one, -⟩ := exists_section hΩ
  have one' : firstKind (f i) * (f i)⁻¹.submatrix id (Fin.castAdd g) = 1 := by
    rw [firstKind, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 unit), submatrix_one _ (Fin.castAdd_injective _ _)]
  rw [Matrix.map_mul] at hL
  rw [trace_quotient R.proj_mul_incl one' hL', trace_quotient (R.conj c.symm).proj_mul_incl one hL,
    map_natCast] at traces
  exact_mod_cast traces

theorem exists_not_keeps (R : Summand Ω r) {f : Mat (g + g) ℂ} (pos : (firstKind f * R.incl).rank ≠ 0)
    (lt : (firstKind f * R.incl).rank ≠ r) : ∃ X, ¬R.Keeps f X := by
  unfold Summand.Keeps
  generalize firstKind f * R.incl = H at pos lt
  obtain ⟨v, hv, ne⟩ : ∃ v, H *ᵥ v = 0 ∧ v ≠ 0 := by
    contrapose! lt
    rw [rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero H.mulVecLin).2 lt)]
    simp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  contrapose! pos
  suffices H = 0 by simp [this]
  ext a b
  have := congrFun (pos (single b c (v c)⁻¹) v hv) a
  rw [← mulVec_mulVec, single_mulVec_eq, inv_mul_cancel₀ hc] at this
  simpa using this

end MainClauses.AnabelianReciprocity.ProP.Count.Relations
