import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.FunctionalEquation
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.EllipticRepresentation
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.IndexTwoSubgroup
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.DihedralSplitting
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

namespace LemniscatePointCount
open Complex
open QuaternionForms (frobTrace)
open scoped ComplexConjugate

def Fits (π : Z →ₜ* Matrix.unitaryGroup (Fin 2) ℂ) (H : OpenSubgroup Z) (p : ℕ) (z : Z) : Prop :=
  (z ∈ H ↔ p % 4 = 1) ∧ tr π.1 z = frobTrace curve p / √p

variable {π : Z →ₜ* Matrix.unitaryGroup (Fin 2) ℂ} {H : OpenSubgroup Z}

theorem Fits.conj {p y z} (f : Fits π H p y) (i : H.toSubgroup.index = 2) (c : IsConj y z) : Fits π H p z := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  exact ⟨((Subgroup.normal_of_index_eq_two i).mem_comm_iff).trans (by rw [inv_mul_cancel_left]; exact f.1), (tr_conj ..).trans f.2⟩

theorem Dihedral.gauss {Λ : Local Z} (h : Dihedral π.1 H) (real : ∀ t, π (Z.real t) = 1) (g : Λ.IsGlobal)
    (f : ∀ᶠ p in cofinite, Fits π H p.1 (Λ.cls p)) : Nonempty Λ.Gauss := by
  have inf : ∀ u, tr π.1 (Λ.ι u) = _ := trace_infinity g h.det (f.mono fun _ => And.right)
  let j := Λ.ι (.mk0 I I_ne_zero)
  have t : tr π.1 j = 0 := (inf _).trans (by simp)
  have m : j ∈ H.toSubgroup := by
    obtain ⟨s, e⟩ := expUnit_surjective (.mk0 I I_ne_zero)
    simpa only [← map_mul, ← expUnit_add, add_halves, e] using Subgroup.mul_self_mem_of_index_two h.index (Λ.ι (expUnit (s / 2)))
  let χ (z : Z) : ℂ := Real.exp (Z.pos z / 2) * half π.1 j z
  have zero {z} (n : z ∉ H) : χ z = 0 := mul_eq_zero_of_right _ (h.half_zero m n)
  have size {z} (n : z ∈ H) : ‖χ z‖ ^ 2 = Z.exp z := by
    rw [norm_mul, mul_pow, h.norm_half t m n, norm_real, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add, add_halves, mul_one, Flow.exp]
  have c : Continuous (tr π.1) := π.continuous.subtype_val.matrix_trace
  refine ⟨⟨H, h.index, χ, by unfold χ half; fun_prop, zero, fun y n => ?_, size, fun s => ?_, fun z n => ?_, f.mono fun p f z c => ?_, fun u => ?_⟩⟩
  · simp only [χ, h.half_mul t m n, Z.pos_mul, add_div, Real.exp_add, ofReal_mul]; ring
  · have : half π.1 j (Z.real s) = half π.1 j 1 := by simp only [half, tr, map_mul, map_one, show π.1 _ = 1 from real s]
    simp only [χ, this]; rw [half, tr_one, mul_one, t, Z.pos_real]; ring
  · simp only [χ, h.half_outer t m n, map_mul, conj_ofReal, Z.pos_mul, Z.pos_inv, add_neg_cancel_comm]
  · obtain ⟨mem, e⟩ := f.conj h.index c
    refine ⟨mem, ?_⟩
    by_cases n : z ∈ H
    swap; · exact ⟨0, by simp [zero n]⟩
    obtain ⟨x, y, a, b⟩ := squares p.2 (mem.1 n)
    have pos : (0 : ℝ) < p := mod_cast p.2.pos
    have exp : Real.exp (Z.pos z) = p := by obtain ⟨g, rfl⟩ := isConj_iff.1 c; simp [Z.pos_mul, Λ.pos_cls, Real.exp_log pos]
    have re : (χ z).re = x := ofReal_injective <| by
      have : (√p : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      rw [re_eq_add_conj]; simp only [χ, map_mul, conj_ofReal, h.conj_half]
      rw [half, e, b, Real.exp_half, exp]; push_cast; field_simp; ring
    have im : (χ z).im ^ 2 = (y : ℝ) ^ 2 := by
      have := (size n).trans exp
      rw [Complex.sq_norm, normSq_apply, re] at this; rify at a; linarith
    obtain im | im := sq_eq_sq_iff_eq_or_eq_neg.1 im
    exacts [⟨⟨x, y⟩, by simp [Complex.ext_iff, re, im]⟩, ⟨⟨x, -y⟩, by simp [Complex.ext_iff, re, im]⟩]
  have n : 0 < ‖u.1‖ := norm_pos_iff.2 u.ne_zero
  have : (‖u.1‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 n.ne'
  simp only [χ, half, j, ← map_mul, inf]
  rw [Real.exp_half, Λ.pos_ι, Real.exp_log (by positivity), Real.sqrt_sq n.le]
  refine .trans ?_ (re_add_im u.1)
  simp [-re_add_im]; field_simp; ring

theorem exists_dihedral (S : Stage L Z) : ∃ (π : Z →ₜ* _) (H : OpenSubgroup Z), Dihedral π.1 H ∧ (∀ t, π (Z.real t) = 1) ∧
    ∀ᶠ p in cofinite, ∀ᵐ v ∂Integers.placesOver S.Θ.primes p, Fits π H p.1 (S.T.θ (p, v)) := by
  obtain ⟨π, real, f⟩ := S.exists_elliptic curve_ne
  obtain ⟨H, i, k⟩ := exists_fixer
  have odd : ∀ᶠ p : Nat.Primes in cofinite, Odd p.1 := (eventually_cofinite_ne ⟨2, Nat.prime_two⟩).mono fun p n => p.2.odd_of_ne_two fun e => n (Subtype.ext e)
  have mem (p : Nat.Primes) (o : Odd p.1) := (SlidingFunctions.Packets.ae_inClass S.T p).mono fun _ h => k o (SlidingFunctions.Packets.isFrobMod_of_inClass h)
  have dense := SlidingFunctions.Consequences.forall_of_places S.T (π.prod S.T.galois) (C := {x | x.1.1.det = 1} ∩ ({x | x.2 ∈ H} ∪ {x | x.1.1.trace = 0}))
    ((isClosed_eq (by fun_prop) continuous_const).inter ((H.isClosed.preimage continuous_snd).union (isClosed_eq (by fun_prop) continuous_const))) (by
      filter_upwards [f, odd] with p f o
      filter_upwards [f, mem p o] with v f m
      have := Fact.mk p.2
      exact ⟨f.1, (Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 o)).imp m.2 fun e => f.2.trans (by simp [trace_inert e])⟩)
  refine ⟨π, H.comap S.T.galois.1 S.T.galois.continuous,
    ⟨(Subgroup.index_comap_of_surjective _ S.T.surjective).trans i, fun z => (dense z).1, (dense _).2.resolve_left⟩, real, ?_⟩
  filter_upwards [f, odd] with p f o using (mem p o).and (f.mono fun _ => And.right)

end LemniscatePointCount

open LemniscatePointCount in
theorem Stage.exists_gauss (S : Stage L Z) : ∃ (d : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), (∀ t, π (Z.real t) = 1) ∧
    ∀ (Z' : Flow) (q : Onto Z Z') (Λ : Local Z'), (∀ z, q z = 1 → π z = 1) → S.HasClasses q Λ → Λ.IsGlobal → Nonempty Λ.Gauss := by
  obtain ⟨π, H, h, real, f⟩ := exists_dihedral S
  refine ⟨2, π, real, fun Z' q Λ ker c g => ?_⟩
  have quot : Topology.IsQuotientMap q.hom := (isProperMap_of_comp_of_t2 q.hom.continuous Z'.continuous_pos
    (by convert Z.isProperMap_pos; exact funext q.pos_hom)).isClosedMap.isQuotientMap q.hom.continuous q.surjective
  obtain ⟨π', e⟩ : ∃ π' : Z' →ₜ* _, ∀ z, π'.1 (q z) = π.1 z :=
    have e := q.hom.1.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv q.surjective) ⟨π.1, ker⟩
    ⟨⟨_, quot.continuous_iff.2 (π.continuous.congr fun z => (e z).symm)⟩, e⟩
  have t (z) : tr π'.1 (q z) = tr π.1 z := congrArg (·.1.trace) (e z)
  have le : q.hom.1.ker ≤ H := fun z m => by_contra fun n => by simpa [tr, ker z m] using h.zero n
  have mem (z) : q z ∈ H.toSubgroup.map q.hom.1 ↔ z ∈ H := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self le) z
  let H' : OpenSubgroup Z' := ⟨H.toSubgroup.map q.hom.1, quot.isOpen_preimage.1 (by convert H.isOpen; exact Set.ext mem)⟩
  have i : H'.toSubgroup.index = 2 := (Subgroup.index_map_eq _ q.surjective le).trans h.index
  refine Dihedral.gauss (π := π') (H := H') ⟨i, q.surjective.forall.2 fun z => (congrArg (·.1.det) (e z)).trans (h.det z),
    @(q.surjective.forall.2 fun z n => (t z).trans (h.zero ((mem z).not.1 n)))⟩ (fun s => c.real s ▸ (e _).trans (real s)) g ?_
  filter_upwards [f, Λ.eventually_good] with p f good
  obtain ⟨v, f, k⟩ := (f.and (SlidingFunctions.Curves.ae_isConj S.T q (c.good p good))).exists
  exact Fits.conj (H := H') ⟨(mem _).trans f.1, (t _).trans f.2⟩ i (k.symm.trans (c.cls p good))

end FiniteCoverTheory
