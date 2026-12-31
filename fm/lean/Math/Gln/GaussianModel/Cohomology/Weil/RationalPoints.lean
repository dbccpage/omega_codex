import Gln.GaussianModel.Cohomology.Weil.SmoothEquations
import Gln.GaussianModel.Cohomology.Weil.FixedScheme

noncomputable section

namespace GaussianCohomology.Weil

open RamanujanBound Variety MvPolynomial

variable {F ι : Type} [Field F] [Fintype F] [Fintype ι]

local notation "𝕜" => AlgebraicClosure F

theorem exists_of_pow_card {k : Type} [Field k] (e : F →+* k) {c : k} (h : c ^ Fintype.card F = c) : ∃ a, e a = c :=
  RingHom.mem_range.1 <| (splits_card F F).mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card) (i := e) (x := c) (by simp [h])

theorem exists_pow_eq (c : 𝕜) : ∃ n ≠ 0, c ^ Fintype.card F ^ n = c := by
  let K := IntermediateField.adjoin F {c}
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  have := @Fintype.ofFinite K (Module.finite_of_finite F)
  refine ⟨Module.finrank F K, Module.finrank_pos.ne', ?_⟩
  rw [← Module.card_eq_pow_finrank]
  exact congr(($(FiniteField.pow_card (K := K) (IntermediateField.AdjoinSimple.gen F c))).1)

variable (F ι) in
abbrev spaceFrob : Map (space 𝕜 ι) (space 𝕜 ι) := System.map
  ⟨_, fun i => (X i ^ Fintype.card F : MvPolynomial ι 𝕜), fun i => mem_deg_space (isHomogeneous_X_pow i _),
    irr_le_iff.2 fun i => ⟨Fintype.card F, Ideal.subset_span ⟨i, rfl⟩⟩⟩

theorem spaceFrob_map (f : MvPolynomial ι F) : (spaceFrob F ι).ring (map (algebraMap F 𝕜) f) = map (algebraMap F 𝕜) f ^ Fintype.card F := by
  have : (aeval fun i => (X i ^ Fintype.card F : MvPolynomial ι 𝕜)) =
    (FiniteField.frobeniusAlgHom F _).comp (mapAlgHom (Algebra.ofId F 𝕜)) := algHom_ext (by simp)
  exact (aeval_map_algebraMap 𝕜 (fun i => (X i ^ Fintype.card F : MvPolynomial ι 𝕜)) f).trans congr($this f)

theorem isFrobenius_spaceFrob : (spaceFrob F ι).IsFrobenius (Fintype.card F) where
  linear := inferInstance
  primePow := FiniteField.isPrimePow_card F
  cast_eq := by rw [← map_natCast (algebraMap F 𝕜), FiniteField.cast_card_eq_zero, map_zero]
  deg_eq g := mul_comm (G := ℤ) g _
  le_span g (f : MvPolynomial ι 𝕜) h := f.as_sum ▸ sum_mem fun d m => by
    have := spaceFrob_map (monomial d (1 : F))
    rw [map_monomial, map_one] at this
    rw [← mul_one (f.coeff d), ← smul_eq_mul, ← smul_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨isWeightedHomogeneous_monomial _ _ _ (h (mem_support_iff.1 m)), this⟩)

variable (S : Set (MvPolynomial ι F)) [(space (AlgebraicClosure F) ι).Homog (ideal (AlgebraicClosure F) S)]

abbrev scheme : Variety 𝕜 := (space 𝕜 ι).cut (ideal 𝕜 S)

def schemeFrob : Map (scheme S) (scheme S) :=
  (spaceFrob F ι).restrictSelf (ideal 𝕜 S) (isFrobenius_spaceFrob.span_le (Set.forall_mem_image.2 fun f _ => spaceFrob_map f))

theorem isFrobenius_schemeFrob : (schemeFrob S).IsFrobenius (Fintype.card F) := isFrobenius_spaceFrob.restrictSelf ..

def reduce : MvPolynomial ι 𝕜 →ₐ[𝕜] (scheme S).A := Ideal.Quotient.mkₐ 𝕜 (ideal 𝕜 S)

theorem schemeFrob_X (i : ι) : (schemeFrob S).ring (reduce S (X i)) = reduce S (X i) ^ Fintype.card F :=
  (congrArg (reduce S) (aeval_X (fun i => (X i ^ Fintype.card F : MvPolynomial ι 𝕜)) i)).trans (map_pow ..)

variable {S}

def vector (v : (scheme S).Coords 𝕜) (i : ι) : 𝕜 := v.eval (reduce S (X i))

section

omit [Fintype F]

theorem X_mem (i : ι) : reduce S (X i) ∈ (scheme S).deg (1 : ℤ) := ⟨_, mem_deg_space (isHomogeneous_X 𝕜 i), rfl⟩

theorem eval_reduce (v : (scheme S).Coords 𝕜) (f) : v.eval (reduce S f) = aeval (vector v) f := congr($(aeval_unique (v.eval.comp (reduce S))) f)

theorem reduce_surjective : Function.Surjective (reduce S) := Ideal.Quotient.mk_surjective

theorem exists_vector {z : ι → 𝕜} : (∃ v : (scheme S).Coords 𝕜, vector v = z) ↔ z ≠ 0 ∧ ∀ f ∈ S, aeval z f = 0 := by
  have rel (e : (scheme S).A →ₐ[𝕜] 𝕜) : (scheme S).irr ≤ RingHom.ker e ↔ ∀ i, e (reduce S (X i)) = 0 :=
    Ideal.map_le_iff_le_comap.trans irr_le_iff
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun e => v.relevant ((rel _).2 (congrFun e)), fun f m => ?_⟩
    rw [← aeval_map_algebraMap 𝕜, ← eval_reduce, show reduce S _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨f, m, rfl⟩), map_zero]
  · rintro ⟨n, h⟩
    have : ideal 𝕜 S ≤ RingHom.ker (aeval (R := 𝕜) z) := Ideal.span_le.2 (Set.forall_mem_image.2 fun f m => (aeval_map_algebraMap 𝕜 z f).trans (h f m))
    obtain ⟨e, he⟩ : ∃ e : (scheme S).A →ₐ[𝕜] 𝕜, ∀ f, e (reduce S f) = aeval z f := ⟨Ideal.Quotient.liftₐ (ideal 𝕜 S) (aeval z) this, fun _ => rfl⟩
    exact ⟨⟨e, by simpa [rel, he, funext_iff] using n⟩, funext fun i => (he _).trans (aeval_X z i)⟩

theorem exists_smul (v : (scheme S).Coords 𝕜) {c : 𝕜} (c0 : c ≠ 0) : ∃ u : (scheme S).Coords 𝕜, u.pt = v.pt ∧ vector u = c • vector v := by
  obtain ⟨χ, e⟩ : ∃ χ : AddChar (scheme S).G 𝕜, χ (1 : ℤ) = c := ⟨(⟨(c ^ ·), zpow_zero c, zpow_add₀ c0⟩ : AddChar ℤ 𝕜), zpow_one c⟩
  obtain ⟨u, p, h⟩ := v.exists_scale χ
  exact ⟨u, p, funext fun i => by rw [vector, h _ _ (X_mem i), e, Pi.smul_apply, smul_eq_mul, vector]⟩

theorem pt_eq_iff {v w : (scheme S).Coords 𝕜} : w.pt = v.pt ↔ ∃ c : 𝕜, c • vector v = vector w := by
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => ?_⟩
  · obtain ⟨χ, e⟩ := Coords.pt_eq_iff.1 e
    exact ⟨χ (1 : ℤ), funext fun i => by rw [vector, e _ _ (X_mem i), Pi.smul_apply, smul_eq_mul, vector]⟩
  obtain ⟨u, p, h⟩ := exists_smul v (c := c) fun z => (exists_vector.1 ⟨w, rfl⟩).1 (by simp [← e, z])
  rwa [show w = u from Coords.ext (AlgHom.ext (reduce_surjective.forall.2 fun f => by rw [eval_reduce, eval_reduce, h, e]))]

end

variable (S) in
theorem ncard_fixed (K : Type) [Field K] [Finite K] [Algebra F K] :
    ((schemeFrob S).iter (Module.finrank F K)).fixed.ncard = (points S K).ncard := by
  have := Fintype.ofFinite K
  have h := (isFrobenius_schemeFrob S).iter (Module.finrank_pos (R := F) (M := K)).ne'
  have hX (i : ι) := Map.pow_apply_of_pow (schemeFrob_X S i) (Module.finrank F K)
  simp only [← Module.card_eq_pow_finrank, ← Map.iter_ring] at h hX
  generalize (schemeFrob S).iter _ = Φ at *
  obtain ⟨e⟩ : Nonempty (K →ₐ[F] 𝕜) := ⟨IsAlgClosed.lift⟩
  have ex (x : ι → K) : (∃ v : (scheme S).Coords 𝕜, vector v = fun i => e (x i)) ↔ x ≠ 0 ∧ ∀ f ∈ S, aeval x f = 0 := by
    rw [exists_vector]; simp [← comp_aeval_apply, funext_iff]
  choose v hv using fun x (m : x ∈ points S K) => (ex x.rep).2 ⟨x.rep_nonzero, m⟩
  refine (Set.ncard_congr (fun x m => (v x m).pt) (fun x m => ?_) (fun x y m n p => ?_) fun y m => ?_).symm
  · have := h.linear
    have : (v x m).eval.comp Φ.alg = (v x m).eval := (AlgHom.cancel_right reduce_surjective).1 <| algHom_ext fun i => by
      simp only [AlgHom.comp_apply, Map.alg_apply, hX, map_pow, eval_reduce, hv, aeval_X]
      rw [← map_pow, FiniteField.pow_card]
    have : ∀ a, (v x m).eval (Φ.ring a) = (v x m).eval a := fun a => congr($this a)
    exact le_core.2 (Ideal.span_le.2 (by rintro _ ⟨g, a, -, b, -, rfl⟩; simp [this, mul_comm]))
  · obtain ⟨c, p⟩ := pt_eq_iff.1 p
    obtain ⟨i, i0⟩ := Function.ne_iff.1 y.rep_nonzero
    simp only [hv, funext_iff, Pi.smul_apply, smul_eq_mul] at p
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨x.rep i / y.rep i, funext fun j => e.injective (by simp [← p, mul_div_cancel_right₀ c ((map_ne_zero e).2 i0)])⟩
  obtain ⟨w, rfl⟩ := Point.exists_coords (h.isMax (IsAlgClosed.splits _) m)
  obtain ⟨i, i0 : vector w i ≠ 0⟩ := Function.ne_iff.1 (exists_vector.1 ⟨w, rfl⟩).1
  choose x hx using fun j => exists_of_pow_card (e : K →+* 𝕜) (c := vector w j / vector w i) <| by
    have := w.mem_zeros.1 m _ (Ideal.subset_span ⟨_, _, X_mem i, _, X_mem j, rfl⟩)
    simp only [hX, map_sub, map_mul, map_pow, eval_reduce, aeval_X] at this
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ i0) i0]
    linear_combination this
  have x0 : x ≠ 0 := fun z => by simpa [z, i0] using hx i
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x x0
  obtain ⟨u, p, hu⟩ := exists_smul w (c := e a / vector w i) (by simpa)
  replace hu : vector u = fun j => e ((Projectivization.mk K x x0).rep j) := funext fun j => by
    simp [hu, ← ha, Units.smul_def, show e (x j) = _ from hx j]; ring
  exact ⟨.mk K x x0, ((ex _).1 ⟨u, hu⟩).2, (pt_eq_iff.2 ⟨1, (one_smul ..).trans (hu.trans (hv ..).symm)⟩).trans p⟩

end GaussianCohomology.Weil
