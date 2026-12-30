import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.SelfDuality
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication

set_option autoImplicit false

noncomputable section
open Filter Topology Function Matrix
open ArtinSoluble.C.Rec (Emb rootDisc)
open ArtinSoluble.C.Rec.LF
open scoped Polynomial

namespace ArtinAllFieldsLemmas.CompletionEmbeddings

variable {p : ℕ} [hp : Fact p.Prime]
variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

theorem det_le_of_span (a u : Emb p L → L)
    (h : ∀ τ, ∃ x : Emb p L → ℤ_[p], u τ = ∑ i, (x i : ℚ_[p]) • a i) : ‖(conj u).det‖ ≤ ‖(conj a).det‖ := by
  classical
  choose x hx using h
  let A : Matrix (Emb p L) (Emb p L) ℤ_[p] := .of fun i τ => x τ i
  have : conj u = conj a * A.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) := by
    ext σ τ
    simp [conj, A, hx, Matrix.mul_apply, map_sum, Algebra.smul_def, mul_comm]
    rfl
  rw [this, Matrix.det_mul, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, RingHom.comp_apply, norm_algebraMap']
  exact A.det.2

theorem norm_det (a : Emb p L → L)
    (ha : closure ((AddSubgroup.closure (Set.range a) : AddSubgroup L) : Set L) = {x | ‖x‖ ≤ ‖(p : L)‖}) :
    ‖(conj a).det‖ = ‖(p : ℂ_[p])‖ ^ Module.finrank ℚ_[p] L * rootDisc p L := by
  classical
  obtain ⟨b, hb⟩ := exists_basis p L
  let u (τ : Emb p L) : L := (p : ℚ_[p]) • b τ
  have hu : ‖(conj u).det‖ = ‖(p : ℂ_[p])‖ ^ Module.finrank ℚ_[p] L * rootDisc p L := by
    have : conj u = (p : ℂ_[p]) • conj b := by ext σ τ; simp [conj, u, Algebra.smul_def]
    rw [this, Matrix.det_smul, norm_mul, norm_pow, norm_det_conj b hb, card_emb]
  rw [← hu]
  refine le_antisymm (det_le_of_span u a fun i => ?_) (det_le_of_span a u fun i => ?_)
  · have m : ‖a i‖ ≤ ‖(p : L)‖ := ha.subset (subset_closure (AddSubgroup.subset_closure ⟨i, rfl⟩))
    have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have n1 : ‖(p : ℚ_[p])⁻¹ • a i‖ ≤ 1 := by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 p0), mul_one, Padic.norm_p, ← norm_p p L]
      exact m
    refine ⟨fun τ => ⟨_, (hb _).1 n1 τ⟩, ?_⟩
    show a i = ∑ τ, b.repr ((p : ℚ_[p])⁻¹ • a i) τ • u τ
    calc a i = (p : ℚ_[p]) • ((p : ℚ_[p])⁻¹ • a i) := (smul_inv_smul₀ p0 _).symm
      _ = (p : ℚ_[p]) • ∑ τ, b.repr ((p : ℚ_[p])⁻¹ • a i) τ • b τ := by rw [b.sum_repr]
      _ = _ := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _
  · let F : (Emb p L → ℤ_[p]) →+ L :=
      (Fintype.linearCombination ℚ_[p] a).toAddMonoidHom.comp (PadicInt.Coe.ringHom.toAddMonoidHom.compLeft _)
    have hF (x : Emb p L → ℤ_[p]) : F x = ∑ i, (x i : ℚ_[p]) • a i := rfl
    have cF : Continuous F := by
      rw [show ⇑F = fun x => ∑ i, (x i : ℚ_[p]) • a i from funext hF]
      exact continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const
    have sub : closure ((AddSubgroup.closure (Set.range a) : AddSubgroup L) : Set L) ⊆ Set.range F := by
      refine closure_minimal ?_ (isCompact_range cF).isClosed
      intro x hx
      exact (AddSubgroup.closure_le F.range).2 (Set.range_subset_iff.2 fun i =>
        ⟨Pi.single i 1, by
          rw [hF, Finset.sum_eq_single i (fun j _ ne => by simp [ne]) (by simp)]
          simp⟩) hx
    have : u i ∈ Set.range F := sub (ha.symm.subset (by
      show ‖u i‖ ≤ ‖(p : L)‖
      rw [norm_smul, Padic.norm_p, ← norm_p p L]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hb _).2 fun τ => by
        rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp)))
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx.symm.trans (hF x)⟩

theorem det_sq (a : Emb p L → L) : ∃ r : ℚ_[p], (conj a).det ^ 2 = algebraMap ℚ_[p] ℂ_[p] r := by
  classical
  refine ⟨(Matrix.of fun i j => Algebra.trace ℚ_[p] L (a i * a j)).det, ?_⟩
  have : ((conj a)ᵀ * conj a) = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
      (Matrix.of fun i j => Algebra.trace ℚ_[p] L (a i * a j)) := by
    ext i j
    simp [conj, Matrix.mul_apply, trace_eq_sum_embeddings]
  rw [RingHom.map_det, ← this, Matrix.det_mul, Matrix.det_transpose, sq]

theorem sqrt_mem_witt (odd : p ≠ 2) {x : ℂ_[p]} {r : ℚ_[p]} (hx : x ^ 2 = algebraMap ℚ_[p] ℂ_[p] r)
    (n1 : ‖x‖ = 1) : x ∈ ArtinSoluble.Z.K.Witt p := by
  let f : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have r1 : ‖r‖ = 1 := by rw [← norm_algebraMap' ℂ_[p], ← hx, norm_pow, n1, one_pow]
  let u : ℤ_[p] := ⟨r, r1.le⟩
  have hint (z : ℤ_[p]) : f z ∈ ArtinSoluble.Z.K.Witt p := by
    have c : Continuous f := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
    refine closure_minimal ?_ ((Subring.isClosed_topologicalClosure _).preimage c) (PadicInt.denseRange_intCast z)
    rintro _ ⟨n, rfl⟩
    show f (n : ℤ_[p]) ∈ ArtinSoluble.Z.K.Witt p
    rw [map_intCast]
    exact intCast_mem _ n
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
  have q0 : 0 < q := by have := hp.out.two_le; omega
  have nd : ¬ p ∣ 2 * q := fun d => (hp.out.dvd_mul.1 d).elim
    (fun d => odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 d))
    fun d => absurd (Nat.le_of_dvd q0 d) (by omega)
  let e := 2 * q
  have ne : ‖(e : ℤ_[p])‖ = 1 := by
    refine (PadicInt.norm_le_one _).eq_of_not_lt fun l => nd ?_
    have : ‖((e : ℤ) : ℤ_[p])‖ < 1 := by simpa using l
    exact Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 this)
  let F : Polynomial ℤ_[p] := Polynomial.X ^ e - Polynomial.C (u ^ q)
  have hlt : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, one_pow, Algebra.algebraMap_self,
      RingHom.id_apply, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_pow, map_mul, map_natCast, mul_one, mul_zero, sub_zero]
    rw [ne, one_pow]
    have hu : PadicInt.toZMod u ≠ 0 := by
      rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact (lt_irrefl _) ∘ (lt_of_eq_of_lt r1.symm)
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_one, map_pow, show q = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hu, sub_self]
  obtain ⟨z, hz, -⟩ := hensels_lemma hlt
  have hz' : z ^ e = u ^ q := sub_eq_zero.1 (by simpa [F] using hz)
  have e0 : e ≠ 0 := Nat.mul_ne_zero two_ne_zero q0.ne'
  have z1 : ‖z‖ = 1 := by
    have := congrArg norm hz'
    rw [norm_pow, norm_pow, show ‖u‖ = 1 from r1, one_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) e0).1 this
  have fz : f z ≠ 0 := norm_ne_zero_iff.1 (by
    rw [RingHom.comp_apply, norm_algebraMap']; exact z1.trans_ne one_ne_zero)
  have root : (x / f z) ^ e = 1 := by
    rw [div_pow, ← map_pow, hz', map_pow, pow_mul, hx, show f u = algebraMap ℚ_[p] ℂ_[p] r from rfl, div_self]
    exact pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [norm_algebraMap', r1]; exact one_ne_zero))
  rw [← div_mul_cancel₀ x fz]
  exact mul_mem (subset_closure (Subring.subset_closure ⟨e, nd, root⟩)) (hint z)

end ArtinAllFieldsLemmas.CompletionEmbeddings
