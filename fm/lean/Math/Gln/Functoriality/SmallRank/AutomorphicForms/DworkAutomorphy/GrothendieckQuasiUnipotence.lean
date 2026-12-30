import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DworkFamily.GrothendieckQuasiUnipotentMonodromy
variable {l a : ℕ} [Fact l.Prime]

def MatrixDivisibleByPow (k : ℕ) (M : Matrix (Fin a) (Fin a) (Ol l)) : Prop :=
  ∃ Y : Matrix (Fin a) (Fin a) (Ol l), M = ((l : Ol l) ^ k) • Y

lemma MatrixDivisibleByPow.add {k : ℕ} {A B : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow k A) (h' : MatrixDivisibleByPow k B) : MatrixDivisibleByPow k (A + B) := by
  obtain ⟨Y, rfl⟩ := h
  obtain ⟨Z, rfl⟩ := h'
  exact ⟨Y + Z, by rw [smul_add]⟩
lemma MatrixDivisibleByPow.zero (k : ℕ) : MatrixDivisibleByPow k (0 : Matrix (Fin a) (Fin a) (Ol l)) := ⟨0, by simp⟩
lemma MatrixDivisibleByPow.sum {k : ℕ} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin a) (Fin a) (Ol l))
    (h : ∀ i ∈ s, MatrixDivisibleByPow k (f i)) : MatrixDivisibleByPow k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MatrixDivisibleByPow.zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma MatrixDivisibleByPow.mul {j k : ℕ} {A B : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow j A) (h' : MatrixDivisibleByPow k B) :
    MatrixDivisibleByPow (j + k) (A * B) := by
  obtain ⟨Y, rfl⟩ := h
  obtain ⟨Z, rfl⟩ := h'
  exact ⟨Y * Z, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]⟩
lemma MatrixDivisibleByPow.mul_left {k : ℕ} {B : Matrix (Fin a) (Fin a) (Ol l)} (A : Matrix (Fin a) (Fin a) (Ol l))
    (h : MatrixDivisibleByPow k B) : MatrixDivisibleByPow k (A * B) := by
  obtain ⟨Z, rfl⟩ := h
  exact ⟨A * Z, by rw [Matrix.mul_smul]⟩
lemma MatrixDivisibleByPow.mono {j k : ℕ} {A : Matrix (Fin a) (Fin a) (Ol l)} (e : j ≤ k) (h : MatrixDivisibleByPow k A) : MatrixDivisibleByPow j A := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨((l : Ol l) ^ (k - j)) • Y, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' e]⟩

lemma matrixDivisibleByPow_pow_sub_one {k : ℕ} {X : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow k (X - 1)) (i : ℕ) : MatrixDivisibleByPow k (X ^ i - 1) := by
  rw [← geom_sum_mul X i]
  exact h.mul_left _

lemma matrixDivisibleByPow_succ_pow_prime {k : ℕ} {X : Matrix (Fin a) (Fin a) (Ol l)} (hk : 1 ≤ k) (h : MatrixDivisibleByPow k (X - 1)) :
    MatrixDivisibleByPow (k + 1) (X ^ l - 1) := by
  have e : ∑ i ∈ Finset.range l, X ^ i =
      ∑ i ∈ Finset.range l, (X ^ i - 1) + ((l : Ol l) ^ 1) • (1 : Matrix (Fin a) (Fin a) (Ol l)) := by
    rw [Finset.sum_sub_distrib]
    simp [Nat.cast_smul_eq_nsmul]
  have d : MatrixDivisibleByPow 1 (∑ i ∈ Finset.range l, X ^ i) := by
    rw [e]
    exact (MatrixDivisibleByPow.sum _ _ fun i _ => (matrixDivisibleByPow_pow_sub_one h i).mono hk).add ⟨1, rfl⟩
  rw [← geom_sum_mul X l, add_comm]
  exact d.mul h

lemma torsion_matrixDivisibleByPow_pow_prime_pow {X : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow 2 (X - 1)) (n : ℕ) :
    MatrixDivisibleByPow (n + 2) (X ^ l ^ n - 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := matrixDivisibleByPow_succ_pow_prime (by omega) ih
    rw [← pow_mul, ← pow_succ] at this
    rwa [show n + 1 + 2 = n + 2 + 1 by omega]

lemma eq_zero_of_forall_matrixDivisibleByPow {M : Matrix (Fin a) (Fin a) (Ol l)} (h : ∀ n, MatrixDivisibleByPow n M) : M = 0 := by
  ext i j
  have b : ∀ n, ‖((M i j : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n := fun n => by
    obtain ⟨Y, hY⟩ := h n
    rw [hY]
    have := mul_le_of_le_one_right (pow_nonneg (norm_nonneg (l : Ql l)) n) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (Y i j).2)
    simpa using this
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l
  have := ge_of_tendsto' t b
  have z : ((M i j : Ol l) : Ql l) = 0 := norm_le_zero_iff.1 this
  simpa using z

def J (l : ℕ) [Fact l.Prime] (n : ℕ) : Ideal (Ol l) := Ideal.span {(l : Ol l) ^ n}
def qm (a n : ℕ) : GL (Fin a) (Ol l) →* GL (Fin a) (Ol l ⧸ J l n) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (J l n))

lemma reductionModPow_eq_iff {n : ℕ} {X Y : GL (Fin a) (Ol l)} : qm a n X = qm a n Y ↔ MatrixDivisibleByPow n (X.val - Y.val) := by
  constructor
  · intro h
    have e : ∀ i j, (l : Ol l) ^ n ∣ (X.val - Y.val) i j := fun i j => by
      have := congrArg (fun Z : GL (Fin a) (Ol l ⧸ J l n) => Z.val i j) h
      have := Ideal.Quotient.eq.1 (by simpa [qm] using this)
      simpa [J, Ideal.mem_span_singleton] using this
    choose c hc using e
    exact ⟨Matrix.of c, by ext i j; simp [hc]⟩
  · rintro ⟨Z, hZ⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    have : (X.val i j - Y.val i j) ∈ J l n := by
      have := congrFun (congrFun hZ i) j
      refine Ideal.mem_span_singleton.2 ⟨Z i j, ?_⟩
      simpa using this
    simpa [qm] using Ideal.Quotient.eq.2 this

lemma reductionModPow_eq_one_iff {n : ℕ} {X : GL (Fin a) (Ol l)} : qm a n X = 1 ↔ MatrixDivisibleByPow n (X.val - 1) := by
  rw [← map_one (qm a n), reductionModPow_eq_iff]; simp

lemma torsion_qm_pow_prime_pow_eq_one {X : GL (Fin a) (Ol l)} (h : qm a 2 X = 1) (n : ℕ) : qm a n X ^ l ^ n = 1 := by
  rw [← map_pow, reductionModPow_eq_one_iff]
  have := (torsion_matrixDivisibleByPow_pow_prime_pow (reductionModPow_eq_one_iff.1 h) n).mono (Nat.le_add_right n 2)
  simpa using this

lemma eq_of_forall_reductionModPow_eq {X Y : GL (Fin a) (Ol l)} (h : ∀ n, qm a n X = qm a n Y) : X = Y :=
  Units.ext (sub_eq_zero.1 (eq_zero_of_forall_matrixDivisibleByPow fun n => reductionModPow_eq_iff.1 (h n)))

end DworkFamily.GrothendieckQuasiUnipotentMonodromy
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DworkFamily.GrothendieckQuasiUnipotentMonodromy
variable {l a : ℕ} [Fact l.Prime]

lemma spec_int {Y : Matrix (Fin a) (Fin a) (Ol l)} {y : Ql l}
    (h : y ∈ spectrum (Ql l) (Y.map (algebraMap (Ol l) (Ql l)))) : y ∈ Ol l := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at h
  have e : (Y.map (algebraMap (Ol l) (Ql l))).charpoly = Y.charpoly.map (algebraMap (Ol l) (Ql l)) := by
    have := Matrix.charpoly_map Y (algebraMap (Ol l) (Ql l))
    simpa using this
  rw [e] at h
  have i : IsIntegral (Ol l) y := ⟨Y.charpoly, Matrix.charpoly_monic Y, by
    rw [← eval_map]; exact h⟩
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
  exact z.2

lemma spec_cong {T : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow 2 (T - 1)) {x : Ql l}
    (hx : x ∈ spectrum (Ql l) (T.map (algebraMap (Ol l) (Ql l)))) :
    ∃ y : Ol l, x = algebraMap (Ol l) (Ql l) (1 + (l : Ol l) ^ 2 * y) := by
  obtain ⟨Y, hY⟩ := h
  have c0 : ((l : Ql l) ^ 2) ≠ 0 := pow_ne_zero _ l_ne
  have eT : T.map (algebraMap (Ol l) (Ql l)) =
      1 + ((l : Ql l) ^ 2) • Y.map (algebraMap (Ol l) (Ql l)) := by
    rw [sub_eq_iff_eq_add'.1 hY]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  have m : (x - 1) / (l : Ql l) ^ 2 ∈ spectrum (Ql l) (Y.map (algebraMap (Ol l) (Ql l))) := by
    rw [spectrum.mem_iff] at hx ⊢
    intro u
    apply hx
    have e : algebraMap (Ql l) (Matrix (Fin a) (Fin a) (Ql l)) x - T.map (algebraMap (Ol l) (Ql l)) =
        algebraMap (Ql l) (Matrix (Fin a) (Fin a) (Ql l)) ((l : Ql l) ^ 2) *
          (algebraMap (Ql l) (Matrix (Fin a) (Fin a) (Ql l)) ((x - 1) / (l : Ql l) ^ 2) -
            Y.map (algebraMap (Ol l) (Ql l))) := by
      rw [eT, mul_sub, ← map_mul, mul_div_cancel₀ _ c0, map_sub, map_one, ← Algebra.smul_def]
      abel
    rw [e]
    exact ((isUnit_iff_ne_zero.2 c0).map _).mul u
  have i := spec_int m
  refine ⟨⟨_, i⟩, ?_⟩
  simp only [map_add, map_one, map_mul, map_pow, map_natCast]
  change x = 1 + (l : Ql l) ^ 2 * ((x - 1) / (l : Ql l) ^ 2)
  rw [mul_div_cancel₀ _ c0]; ring

lemma root_one {x : Ol l} (hx : (l : Ol l) ^ 2 ∣ x - 1) {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) : x = 1 := by
  by_contra c
  have o0 : orderOf x ≠ 0 := (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h⟩)).ne'
  have o1 : orderOf x ≠ 1 := fun e => c (orderOf_eq_one_iff.1 e)
  have rp := Nat.minFac_prime o1
  set r := (orderOf x).minFac with hr
  have oz : orderOf (x ^ (orderOf x / r)) = r := orderOf_pow_orderOf_div o0 (Nat.minFac_dvd _)
  set z := x ^ (orderOf x / r) with hz
  have z1 : z - 1 ≠ 0 := fun e => rp.one_lt.ne' (by rw [← oz, sub_eq_zero.1 e, orderOf_one])
  have d1 : (l : Ol l) ^ 2 ∣ z - 1 := hx.trans (by simpa using sub_dvd_pow_sub_pow x 1 (orderOf x / r))
  have s0 : ∑ i ∈ Finset.range r, z ^ i = 0 := by
    have := geom_sum_mul z r
    rw [← oz, pow_orderOf_eq_one, sub_self, oz] at this
    exact (mul_eq_zero.1 this).resolve_right z1
  have d2 : z - 1 ∣ (r : Ol l) := by
    have : (r : Ol l) = - ∑ i ∈ Finset.range r, (z ^ i - 1) := by
      rw [Finset.sum_sub_distrib, s0]; simp
    rw [this]
    exact (Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow z 1 i).neg_right
  obtain ⟨w, hw⟩ := d1.trans d2
  have n1 : ‖(((r : ℤ)) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ 2 := by
    have := congrArg (fun y : Ol l => (y : Ql l)) hw
    have e : (((r : ℤ)) : Ql l) = (l : Ql l) ^ 2 * (w : Ql l) := by simpa using this
    rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 2) (mem_padicClosureIntegers_iff_norm_le_one₂.1 w.2)
  have d3 : ((l : ℤ)) ^ 2 ∣ (r : ℤ) := norm_intCast_le_iff_pow_dvd.1 n1
  have d4 : l ^ 2 ∣ r := by exact_mod_cast d3
  have lp : l.Prime := Fact.out
  rcases (Nat.dvd_prime rp).1 d4 with e | e
  · have := Nat.one_lt_pow (n := 2) (by omega) lp.one_lt
    omega
  · exact Nat.Prime.not_prime_pow (le_refl 2) (e ▸ rp)

lemma sub_one_pow_eq_zero_of_spectrum_eq_one {K : Type} [Field K] [IsAlgClosed K] {A : Matrix (Fin a) (Fin a) K}
    (h : ∀ x ∈ spectrum K A, x = 1) : (A - 1) ^ a = 0 := by
  have sp := IsAlgClosed.splits A.charpoly
  have mo := Matrix.charpoly_monic A
  have rts : A.charpoly.roots = Multiset.replicate a 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun b hb => h b (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hb))⟩
    rw [← sp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]; simp
  have e : A.charpoly = (X - C 1) ^ a := by
    have := sp.eq_prod_roots_of_monic mo
    rw [this, rts]; simp
  have := Matrix.aeval_self_charpoly A
  rw [e] at this
  simpa using this

theorem unip {T S : GL (Fin a) (Ol l)} {q : ℕ} (hq : 2 ≤ q) (hT : MatrixDivisibleByPow 2 (T.val - 1))
    (e : S * T * S⁻¹ = T ^ q) : (T.val - 1) ^ a = 0 := by
  let gq := Matrix.GeneralLinearGroup.map (n := Fin a) (algebraMap (Ol l) (Ql l))
  have eT : (gq T).val = T.val.map (algebraMap (Ol l) (Ql l)) := rfl
  have stab : ∀ x ∈ spectrum (Ql l) (gq T).val, x ^ q ∈ spectrum (Ql l) (gq T).val := fun x hx => by
    have := spectrum.pow_mem_pow (gq T).val q hx
    have e' : (gq T).val ^ q = (gq S).val * (gq T).val * ((gq S)⁻¹).val := by
      have := congrArg (fun Z => (gq Z).val) e
      simpa [map_mul, map_pow] using this.symm
    rw [e'] at this
    exact spectrum.units_conjugate.subset this
  have fin : (spectrum (Ql l) (gq T).val).Finite := by
    have : spectrum (Ql l) (gq T).val = {x | (gq T).val.charpoly.IsRoot x} := by
      ext x; exact Matrix.mem_spectrum_iff_isRoot_charpoly
    rw [this]
    exact finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  have it : ∀ x ∈ spectrum (Ql l) (gq T).val, ∀ i : ℕ, x ^ q ^ i ∈ spectrum (Ql l) (gq T).val := by
    intro x hx i
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [pow_succ, pow_mul]; exact stab _ ih
  have one : ∀ x ∈ spectrum (Ql l) (gq T).val, x = 1 := fun x hx => by
    have := fin.to_subtype
    obtain ⟨i, j, ne, ej⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨x ^ q ^ i, it x hx i⟩ : spectrum (Ql l) (gq T).val))
    have ej' : x ^ q ^ i = x ^ q ^ j := congrArg Subtype.val ej
    have x0 : x ≠ 0 := fun z => by
      rw [z] at hx
      exact (spectrum.zero_notMem_iff (Ql l)).2 (gq T).isUnit hx
    have key : ∃ m, 0 < m ∧ x ^ m = 1 := by
      wlog ij : i < j generalizing i j
      · exact this j i ne.symm (by simpa using ej.symm) ej'.symm (by omega)
      have lt : q ^ i < q ^ j := Nat.pow_lt_pow_right (by omega) ij
      refine ⟨q ^ j - q ^ i, by omega, ?_⟩
      have : x ^ q ^ i * x ^ (q ^ j - q ^ i) = x ^ q ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' lt.le, mul_one, ej']
      exact mul_left_cancel₀ (pow_ne_zero _ x0) this
    obtain ⟨m, m0, hm⟩ := key
    obtain ⟨y, rfl⟩ := spec_cong hT hx
    have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
    have h1 : (1 + (l : Ol l) ^ 2 * y) ^ m = 1 := inj (by simpa using hm)
    have := root_one (x := 1 + (l : Ol l) ^ 2 * y) ⟨y, by ring⟩ m0 h1
    rw [this, map_one]
  have nil := sub_one_pow_eq_zero_of_spectrum_eq_one one
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have mp : ((T.val - 1) ^ a).map (algebraMap (Ol l) (Ql l)) = 0 := by
    have e1 := map_pow (algebraMap (Ol l) (Ql l)).mapMatrix (T.val - 1) a
    have e2 : (algebraMap (Ol l) (Ql l)).mapMatrix (T.val - 1) = (gq T).val - 1 := by
      rw [map_sub, map_one]; rfl
    rw [e2, nil] at e1
    exact e1
  exact Matrix.map_injective inj (by simp only []; rw [mp]; ext i j; simp)

end DworkFamily.GrothendieckQuasiUnipotentMonodromy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation

structure ChangeOfPrimeHypotheses (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ) (L : Fld) [NumberField L] (c : Qb)
    (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) : Prop where
  par : Par N n u
  prime : N.Prime
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L
  k0 : K0 N n u ≤ L
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L
  dgp : T.Dg' p n L D
  dvl : IsSplitPlaceSetAwayFromEll l L D
  dN : ∀ P ∈ D, (N : Zb) ∉ P
  localType_at_primes : ∀ P ∈ D, TyG ιp L P r N
  tyW : ∀ P ∈ D, TyG ιl L P (Fl.R c 0) N
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps p) (gen r)
  cris : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris n p L P r ∧ PadicHodge.D.dR n p L P r (eta p n)
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (p : Zb) ∉ P → Unram L P r
  im : ∀ K : Fld, L ≤ K → FiniteDimensional ℚ K → (∀ P ∈ D, loc L P ≤ Gal K) →
    ImageBigOrPrimeToEll K (red r) ∧ Irr (Gal K ⊓ Gal (cyc p)) (red r)
  ψrp : IsRep (Gal L) (c1 ψp)
  ψrl : IsRep (Gal L) (c1 ψl)
  ψcd : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps l g ^ (N - n - 1) * (((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  psiConjugateDual : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1
  ψcmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → (p : Zb) ∉ P → (l : Zb) ∉ P →
    Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧ ∀ φ, IsFrob L P φ →
      ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)
  ψD : ∀ P ∈ D, Unram L P (c1 ψp) ∧ Unram L P (c1 ψl)
  ψl1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L P (c1 ψl)
  wtW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR n l L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n)
  lC : C < l
  boundLtPrime : C < p
  pl : p ≠ l
  lN : ¬ l ∣ N
  l1N : l ≡ 1 [MOD N]
  pN : ¬ p ∣ N
  lsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L
  cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c
  split_over_p : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P
  lD : ∀ P ∈ D, ¬ GaloisComparison.qq L P ^ n ≡ 1 [MOD l]
  pD : ∃ P ∈ D, n < orderOf (GaloisComparison.qq L P : ZMod p)

def PrimeSwitch : Prop := ∀ N n : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
  ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl →
  ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), AutOver p n (Lp ⊔ L) ιp r D π

end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

def UnipotentJordanForm : Prop := ∀ (l a : ℕ) [Fact l.Prime] (σ : Matrix (Fin a) (Fin a) (Ql l)), IsNilpotent (σ - 1) →
  ∃ (s : ℕ) (m : Fin s → ℕ), (∀ j, 0 < m j) ∧ ∑ j, m j = a ∧ TameTaylorWilesSystems.JordanTypeEquations m (fun _ => (1 : Ql l)) σ ∧ TameTaylorWilesSystems.Exact m σ

def GrothendieckQuasiUnipotence : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) (P : Ideal Zb) (R : Rep a (Ol l)), FiniteDimensional ℚ K →
  P.IsMaximal → (l : Zb) ∉ P → IsRep (loc K P) R → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧
    ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, IsNilpotent ((gen R g).val - 1)

def WeightZeroCharTwist : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (χ : G → (Ol l)ˣ), Rg π → π.Wt 0 → (∃ P, Spl K P ∧ IsSupercuspidalAt₂ π P ∧ (l : Zb) ∉ P ∧ Unram K P (c1 χ)) →
  IsRep (Gal K) (c1 χ) → Sm (Gal K) χ →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, χ (s * g * s⁻¹) * χ g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Unram K P (c1 χ)) →
  ∃ π₁ : Cusp K (Fin n), Rg π₁ ∧ π₁.Wt 0 ∧ (∀ e R, IsAttachedIntegerExponent π ι e R → IsAttachedIntegerExponent π₁ ι e (TensorProductLifting.tw R χ)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → Unram K P (c1 χ) → (Sph π P → Sph π₁ P) ∧ (IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ π₁ P) ∧
      (HasIwahoriFixedVector π P → HasIwahoriFixedVector π₁ P) ∧ ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π₁ P e ϑ

def DeT : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] (ι : Ql l ≃+* ℂ)
  (π' : Cusp K' (Fin n)) (R : Rep n (Ol l)) (D : Set (Ideal Zb)), FieldTower₃ K K' → Fd K → Rg π' → π'.Wt 0 →
  IsRep (Gal K) R → Pol (kp K) K (eps l) (gen R) → Irr (Gal K') (gen R) → IsAttachedIntegerExponent π' ι (hf n) R →
  IsSplitPlaceSetAwayFromEll l K D → Two D ∅ → (∀ P ∈ D, loc K P ≤ Gal K' ∧ IsSupercuspidalAt₂ π' P) →
  (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ ((l : Zb) ∉ P ∧ Unram K P R)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) →
  ∃ π : Cusp K (Fin n), Rg π ∧ π.Wt 0 ∧ IsAttachedIntegerExponent π ι (hf n) R ∧ (∀ P ∈ D, IsSupercuspidalAt₂ π P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P R → Sph π P

def FermatFibreInducedAutomorphy : Prop := ∀ (N n u l : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (D : Set (Ideal Zb)),
  Par N n u → N.Prime → ¬ l ∣ N → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ →
  (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) χ) N) → IsRep (Gal K) (c1 χ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K ∧
    PadicHodge.D.cris n l K P (TensorProductLifting.tw (Fl.R c 0) χ) ∧ PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) χ) (eta l n)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P (TensorProductLifting.tw (Fl.R c 0) χ)) →
  ∃ π' : Cusp K (Fin n), W0 π' ∧ IsAttachedIntegerExponent π' ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) χ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) ∧ (∀ P ∈ D, IsSupercuspidalAt₂ π' P) ∧ ∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X

def InducedRepIrreducibleAdequate : Prop := ∀ (N n u l : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (D : Set (Ideal Zb)),
  Par N n u → N.Prime → l ≡ 1 [MOD N] → 2 * n + 1 < l → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 →
  IsSplitPlaceSetAwayFromEll l K D → D.Nonempty → (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) χ) N) → IsRep (Gal K) (c1 χ) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) →
  Big K (red (TensorProductLifting.tw (Fl.R c 0) χ))

def CrystallineLiftWeightsConstant : Prop := ∀ n h : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (P : Ideal Zb) (R R' : Rep n (Ol l))
  (μ : HodgeTateWeightFamily l), C < l → LocalLiftingRing.At l K P → Dec P ≤ Gal K → IsRep (loc K P) R → IsRep (loc K P) R' →
  Iso (loc K P) (red R) (red R') → TameTaylorWilesSystems.Box n h K P R → TameTaylorWilesSystems.Box n h K P R' → PadicHodge.D.dR n l K P R' μ →
  PadicHodge.D.dR n l K P R μ

structure AutomorphyOverTowerData (n p : ℕ) [Fact p.Prime] (ιp : Ql p ≃+* ℂ) (L' : Fld) (D : Set (Ideal Zb)) (V : Rep n (Ol p))
    (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (U : Set (Ideal Zb)) : Prop where
  twr : FieldTower₃ L' K
  splD : ∀ P ∈ D, loc L' P ≤ Gal K
  rg : Rg π
  w0 : W0 π
  att : IsAttachedIntegerExponent π ιp (hf n) V
  ty : ∀ P ∈ D, HasLargePrimeOrderType π p P
  sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P
  dvU : IsSplitPlaceSetAwayFromEll p K U
  dj : Disjoint D U
  iwU : ∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc p)
  pl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K P ∧ HasIwahoriFixedVector π P
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → (p : Zb) ∉ P → Sph π P

def DworkFibreAutomorphicOverTower : Prop := ∀ N n : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
  ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl → l ≡ 1 [MOD N] →
  ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  ∃ (K : Fld) (_ : NumberField K) (π : Cusp K (Fin n)) (U : Set (Ideal Zb)),
    AutomorphyOverTowerData n p ιp (Lp ⊔ L) D (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) K π U

def PrimeSwitchAtP : Prop := ∀ N n : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (U : Set (Ideal Zb)),
  ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl →
  ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  AutomorphyOverTowerData n p ιp (Lp ⊔ L) D (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) K π U →
  ∃ (K₃ : Fld) (_ : NumberField K₃) (A : Cusp K₃ (Fin n)), FieldTower₃ K K₃ ∧ (∀ P ∈ D, loc K P ≤ Gal K₃) ∧
    Rg A ∧ W0 A ∧ IsAttachedIntegerExponent A ιp (hf n) r ∧ (∀ P ∈ D, IsSupercuspidalAt₂ A P) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P

end T
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
namespace FieldExtensionAscent
open PolarisedDeformation

theorem sup_mem {A B : Fld} {g : G} (a : g ∈ Gal A) (b : g ∈ Gal B) : g ∈ Gal (A ⊔ B) := by
  have h : A ⊔ B ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [IntermediateField.mem_fixedField_iff]
      rintro f ⟨k, rfl⟩
      have e : g x = x := mem_Gal.1 a x hx
      have := (MulAction.fixedBy_subset_fixedBy_zpow (α := Qb) g k) (show g • x = x from e)
      exact this
    · rw [IntermediateField.mem_fixedField_iff]
      rintro f ⟨k, rfl⟩
      have e : g x = x := mem_Gal.1 b x hx
      have := (MulAction.fixedBy_subset_fixedBy_zpow (α := Qb) g k) (show g • x = x from e)
      exact this
  refine mem_Gal.2 fun x hx => ?_
  exact (IntermediateField.mem_fixedField_iff _ _).1 (h hx) g (Subgroup.mem_zpowers g)

theorem le_maximalRealSubfield_of_totallyReal {Lp K : Fld} (h : TR Lp) (le : Lp ≤ K) : Lp ≤ kp K := by
  refine le_inf le fun x hx => ?_
  have hs : Subgroup.closure {c | GreenbergWilesCohomology.Conj c} ≤ Gal Lp := by
    rw [Subgroup.closure_le]
    rintro c ⟨φ, hc⟩
    refine mem_Gal.2 fun y hy => φ.injective ?_
    have := h.1
    have := h.2
    have : NumberField Lp := { to_charZero := inferInstance, to_finiteDimensional := h.1 }
    rw [hc]
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1
      (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap Lp Qb)))) ⟨y, hy⟩
  rw [IntermediateField.mem_fixedField_iff]
  exact fun f hf => mem_Gal.1 (hs hf) x hx

theorem maximalRealSubfield_mono₃ {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

variable {Lp L : Fld}

theorem gal_of (tr : TR Lp) {s : G} (hs : s ∈ Gal (kp (Lp ⊔ L))) (hL : s ∈ Gal L) :
    s ∈ Gal (Lp ⊔ L) :=
  sup_mem (Gal_anti (le_maximalRealSubfield_of_totallyReal tr le_sup_left) hs) hL

theorem pol_up {p n : ℕ} [Fact p.Prime] {r : Rep n (Ol p)} (tr : TR Lp)
    (h : Pol (kp L) L (eps p) (gen r)) : Pol (kp (Lp ⊔ L)) (Lp ⊔ L) (eps p) (gen r) :=
  fun s hs hn g hg => h s (Gal_anti (maximalRealSubfield_mono₃ le_sup_right) hs) (fun hL => hn (gal_of tr hs hL)) g
    (Gal_anti le_sup_right hg)

theorem spl_up {P : Ideal Zb} (tr : TR Lp) (h : Spl L P) : Spl (Lp ⊔ L) P := fun g hg => by
  obtain ⟨a, b⟩ := Subgroup.mem_inf.1 hg
  exact gal_of tr b (h (Subgroup.mem_inf.2 ⟨a, Gal_anti (maximalRealSubfield_mono₃ le_sup_right) b⟩))

theorem divisionPlaces_sup_totallyReal {p : ℕ} {D : Set (Ideal Zb)} (tr : TR Lp) (h : IsSplitPlaceSetAwayFromEll p L D) : IsSplitPlaceSetAwayFromEll p (Lp ⊔ L) D where
  max := h.max
  spl := fun P hP => spl_up tr (h.spl P hP)
  ne := h.ne
  fin := h.fin
  inv := fun P hP g hg => h.inv P hP g (Gal_anti (maximalRealSubfield_mono₃ le_sup_right) hg)

theorem rep_mono {p n : ℕ} [Fact p.Prime] {H H' : Subgroup G} {r : Rep n (Ol p)} (le : H ≤ H')
    (h : IsRep H' r) : IsRep H r :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

theorem irr_up {A : Type} [Field A] {n : ℕ} {H H' : Subgroup G} {r : Rep n A} (le : H ≤ H')
    (h : Irr H r) : Irr H' r :=
  fun V hV => h V fun g hg => hV g (le hg)

end FieldExtensionAscent
end DworkFamily
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace DworkFamily.FamilyDeRhamWeights
variable {l n : ℕ} [Fact l.Prime]

theorem laws : LocalLiftingRing.Laws PadicHodge.D := PadicHodge.laws PadicHodge.local_admissibility_laws

theorem iso_gen (X : GL (Fin n) (Ol l)) (σ : Rep n (Ol l)) (H : Subgroup G) :
    Iso H (gen σ) (gen (cj X σ)) :=
  ⟨gn X, fun g _ => by
    ext i j
    simp [gen, cj, gn]⟩

theorem iso_gen' (X : GL (Fin n) (Ol l)) (σ : Rep n (Ol l)) (H : Subgroup G) :
    Iso H (gen (cj X σ)) (gen σ) :=
  ⟨(gn X)⁻¹, fun g _ => by
    have : gen (cj X σ) g = gn X * gen σ g * (gn X)⁻¹ := by
      ext i j
      simp [gen, cj, gn]
    rw [this]
    group⟩

theorem red_conj_eq_conj_red₂ (X : GL (Fin n) (Ol l)) (σ : Rep n (Ol l)) (g : G) :
    red (cj X σ) g = rd X * red σ g * (rd X)⁻¹ := by
  ext i j
  simp [red, cj, rd]

theorem box_conj₂ {h : ℕ} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol l)} (t : At l k P)
    (r : IsRep (loc k P) σ) (X : GL (Fin n) (Ol l)) (b : TameTaylorWilesSystems.Box n h k P σ) :
    TameTaylorWilesSystems.Box n h k P (cj X σ) := by
  have e := laws.res n l k k P σ (cj X σ) t t le_rfl r (isRep_conjRep₂ r X) (iso_gen X σ _)
  obtain ⟨c, M, d, w⟩ := b
  exact ⟨e.1 c, M, e.2 M d, w⟩

theorem deRham_of_conj {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol l)} (t : At l k P)
    (r : IsRep (loc k P) σ) (X : GL (Fin n) (Ol l)) {M : HodgeTateWeightFamily l}
    (d : PadicHodge.D.dR n l k P (cj X σ) M) : PadicHodge.D.dR n l k P σ M :=
  (laws.res n l k k P (cj X σ) σ t t le_rfl (isRep_conjRep₂ r X) r (iso_gen' X σ _)).2 M d

theorem deRham_weights_transfer {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol l)} (t : At l k P)
    (r : IsRep (loc k P) σ) (r' : IsRep (loc k P) σ') {M M' : HodgeTateWeightFamily l}
    (d : PadicHodge.D.dR n l k P σ M) (d' : PadicHodge.D.dR n l k P σ' M) (e : PadicHodge.D.dR n l k P σ' M') :
    PadicHodge.D.dR n l k P σ M' :=
  (laws.uniq n l k P σ M M' t r d).2 ((laws.uniq n l k P σ' M M' t r' d').1 e)

end DworkFamily.FamilyDeRhamWeights
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation FieldExtensionAscent

theorem primeSwitch_of_towerDescent (s8 : T.DworkFibreAutomorphicOverTower) (s9 : T.PrimeSwitchAtP) (dT : TowerDescent₂) (ti : PolarisedDeformation.K.TypeIrreducibleModEll) : PrimeSwitch := by
  intro N n
  obtain ⟨C8, h8⟩ := s8 N n
  obtain ⟨C9, h9⟩ := s9 N n
  refine ⟨max C8 C9, ?_⟩
  intro u p l i1 i2 jp jl ιp ιl Jp Jl Fp Fl L iL c D r ψp ψl Lp τ η η' hin ho
  have i8 : ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C8 L c D r ψp ψl :=
    { hin with
      lC := lt_of_le_of_lt (le_max_left _ _) hin.lC
      boundLtPrime := lt_of_le_of_lt (le_max_left _ _) hin.boundLtPrime }
  have i9 : ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C9 L c D r ψp ψl :=
    { hin with
      lC := lt_of_le_of_lt (le_max_right _ _) hin.lC
      boundLtPrime := lt_of_le_of_lt (le_max_right _ _) hin.boundLtPrime }
  obtain ⟨K, iK, π, U, o⟩ := h8 u p l jp jl ιp ιl Jp Jl Fp Fl L c D r ψp ψl Lp τ η η' i8 hin.l1N ho
  obtain ⟨K₃, iK₃, A, tw, sD, rg, w0, att, sc, sph⟩ :=
    h9 u p l jp jl ιp ιl Jp Jl Fp Fl L c D r ψp ψl Lp τ η η' K π U i9 ho o
  have tr := ho.tr
  have f1 : FiniteDimensional ℚ Lp := tr.1
  have f2 : FiniteDimensional ℚ L := inferInstance
  have nL : NumberField (Lp ⊔ L : Fld) :=
    { to_charZero := inferInstance, to_finiteDimensional := IntermediateField.finiteDimensional_sup Lp L }
  have two : Two D ∅ := hin.dgp.2.1
  have dv : IsSplitPlaceSetAwayFromEll p L D := hin.dgp.1
  have irr : Irr (Gal K₃) (gen r) := by
    obtain ⟨P, hP, -⟩ := two
    obtain ⟨-, -, -, hm, -, ϑ, tm, cop, ord, inT⟩ := hin.localType_at_primes P hP
    have hi : Irr (loc L P) (gen r) :=
      (ti p n N L ιp r P ϑ f2 hm (rep_mono inf_le_right hin.rep) tm cop ord inT).1
    refine irr_up (fun g hg => ?_) hi
    obtain ⟨a, b⟩ := Subgroup.mem_inf.1 hg
    have gp : g ∈ Gal Lp := ho.splD P hP (Subgroup.mem_inf.2 ⟨a, Gal_anti inf_le_left b⟩)
    have gL : g ∈ Gal (Lp ⊔ L) := sup_mem gp b
    exact sD P hP (Subgroup.mem_inf.2 ⟨a, o.splD P hP (Subgroup.mem_inf.2 ⟨a, gL⟩)⟩)
  have unr : UnramifiedAtNonsplitPlaces (Lp ⊔ L) p r := by
    intro P hm
    by_cases hD : P ∈ D
    · exact Or.inl (spl_up tr (dv.spl P hD))
    by_cases hp : (p : Zb) ∈ P
    · exact Or.inl (spl_up tr (hin.split_over_p P hm hp))
    · exact Or.inr ⟨hp, fun g hg => hin.unr P hm hD hp g
        (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti le_sup_right (Subgroup.mem_inf.1 hg).2⟩)⟩
  have pp := hin.par
  obtain ⟨π', a, -⟩ := dT p n (Lp ⊔ L) K₃ ιp r D A (pp.np.odd_of_ne_two pp.n2) pp.np.one_lt
    (o.twr.trans tw) (rep_mono (Gal_anti le_sup_right) hin.rep) (pol_up tr hin.pol) irr unr (divisionPlaces_sup_totallyReal tr dv) two
    ⟨rg, w0, att, sc, fun P hm hD _ _ => sph P hm hD⟩
  exact ⟨nL, π', a⟩

end DworkFamily

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace DworkFamily.T

theorem crystallineLiftWeightsConstant_of_fontaineLaffaille (hF : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) : CrystallineLiftWeightsConstant := by
  intro n h
  obtain ⟨C, hC⟩ := hF n h
  refine ⟨C, ?_⟩
  intro l _ K P R R' μ hl t hd r r' iso b b' d'
  obtain ⟨X, hX⟩ := iso
  obtain ⟨Y, rfl⟩ := LiftingRingHypotheses.lift_gl X
  have r2 : IsRep (loc K P) (cj Y R) := isRep_conjRep₂ r Y
  have b2 := FamilyDeRhamWeights.box_conj₂ t r Y b
  have l' : R' ∈ Lifts (loc K P) (red R') := ⟨r', fun _ _ => rfl⟩
  have l2 : cj Y R ∈ Lifts (loc K P) (red R') :=
    ⟨r2, fun g hg => (FamilyDeRhamWeights.red_conj_eq_conj_red₂ Y R g).trans (hX g hg).symm⟩
  have gd : LocalLiftingRing.Good l (loc K P) := goodLoc l K P (Fact.out) t.1 t.2.1
  obtain ⟨E, fd, -, ov⟩ := A.alg.over_lift gd l'
  obtain ⟨Rg, ρ, u⟩ := univEx l n E (loc K P) (red R') fd gd ov
  obtain ⟨x, hx⟩ := A.alg.pt_ex fd gd u l'
  obtain ⟨-, μ₀, -, hμ⟩ := hC l E K P (red R') Rg ρ _ hl t hd fd u rfl ⟨x, R', hx, b'⟩
  exact FamilyDeRhamWeights.deRham_weights_transfer t r r' (FamilyDeRhamWeights.deRham_of_conj t r Y (hμ _ l2 b2)) (hμ _ l' b') d'

end DworkFamily.T

end
section

open Polynomial Module

namespace DworkFamily.UnipotentCharpoly

theorem finrank_split {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) (W : Submodule K V) :
    finrank K (W.map f) + finrank K ↥(W ⊓ LinearMap.ker f) = finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

section ranks
variable {K : Type} [Field K] {a : ℕ}

theorem map_range (N : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    (LinearMap.range (N ^ j).mulVecLin).map N.mulVecLin = LinearMap.range (N ^ (j + 1)).mulVecLin := by
  rw [pow_succ', Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem range_le (N : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    LinearMap.range (N ^ (j + 1)).mulVecLin ≤ LinearMap.range (N ^ j).mulVecLin := by
  rw [pow_succ, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem rank_anti (N : Matrix (Fin a) (Fin a) K) (j : ℕ) : (N ^ (j + 1)).rank ≤ (N ^ j).rank :=
  Submodule.finrank_mono (range_le N j)

theorem rank_convex (N : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    (N ^ (j + 1)).rank + (N ^ (j + 1)).rank ≤ (N ^ j).rank + (N ^ (j + 1 + 1)).rank := by
  have h0 := finrank_split N.mulVecLin (LinearMap.range (N ^ j).mulVecLin)
  have h1 := finrank_split N.mulVecLin (LinearMap.range (N ^ (j + 1)).mulVecLin)
  rw [map_range] at h0 h1
  have h2 : finrank K ↥(LinearMap.range (N ^ (j + 1)).mulVecLin ⊓ LinearMap.ker N.mulVecLin) ≤
      finrank K ↥(LinearMap.range (N ^ j).mulVecLin ⊓ LinearMap.ker N.mulVecLin) :=
    Submodule.finrank_mono (inf_le_inf_right _ (range_le N j))
  simp only [Matrix.rank]
  omega

end ranks

section comb
variable (d : ℕ → ℕ)

theorem sum_le_first (hd : Antitone d) (I : Finset ℕ) :
    ∑ i ∈ I, d i ≤ ∑ i ∈ Finset.range I.card, d i := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert x J hx ih =>
    have hn : x ∉ J := fun h => lt_irrefl _ (hx x h)
    have hc : J.card ≤ x := by
      have : J ⊆ Finset.range x := fun y hy => Finset.mem_range.2 (hx y hy)
      simpa using Finset.card_le_card this
    rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Finset.sum_range_succ]
    have := hd hc
    omega

theorem comb (r : ℕ → ℕ) (hanti : ∀ j, r (j + 1) ≤ r j)
    (hconv : ∀ j, r (j + 1) + r (j + 1) ≤ r j + r (j + 1 + 1)) (hk : ∃ k, r k = 0) :
    ∃ (s : ℕ) (m : Fin s → ℕ), (∀ j, 0 < m j) ∧ ∑ j, m j = r 0 ∧
      (∀ I : Finset (Fin s), r I.card ≤ r 0 - ∑ j ∈ I, m j) ∧
      ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ r 0 ≤ r j + ∑ i ∈ I, m i := by
  classical
  set e : ℕ → ℕ := fun j => r j - r (j + 1) with he
  have hea : Antitone e := antitone_nat_of_succ_le fun j => by
    have h1 := hconv j
    have h2 := hanti j
    have h3 := hanti (j + 1)
    simp only [he]
    omega
  have htel : ∀ k, r k + ∑ i ∈ Finset.range k, e i = r 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h2 := hanti k
      simp only [he] at ih ⊢
      omega
  have hs : r (Nat.find hk) = 0 := Nat.find_spec hk
  have hpos : ∀ j < Nat.find hk, 0 < e j := by
    intro j hj
    by_contra h0
    have h0' : e j = 0 := by omega
    have hc : ∀ t, r (j + t) = r j := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h1 : e (j + t) ≤ e j := hea (by omega)
        have h2 := hanti (j + t)
        have h3 : r (j + (t + 1)) = r (j + t + 1) := rfl
        simp only [he] at h1 h0'
        omega
    have h1 := hc (Nat.find hk - j)
    rw [Nat.add_sub_cancel' hj.le, hs] at h1
    exact Nat.find_min hk hj h1.symm
  have hmap : ∀ I : Finset (Fin (Nat.find hk)),
      ∑ i ∈ I, e i.val = ∑ x ∈ I.map Fin.valEmbedding, e x := by
    intro I
    rw [Finset.sum_map]
    rfl
  refine ⟨Nat.find hk, fun j => e j.val, fun j => hpos _ j.2, ?_, ?_, ?_⟩
  · have := htel (Nat.find hk)
    rw [Fin.sum_univ_eq_sum_range e]
    omega
  · intro I
    show r I.card ≤ r 0 - ∑ j ∈ I, e j.val
    have h1 := sum_le_first e hea (I.map Fin.valEmbedding)
    rw [← hmap, Finset.card_map] at h1
    have h2 := htel I.card
    omega
  · intro j hj
    have hI : (Finset.univ.filter fun i : Fin (Nat.find hk) => i.val < j).map Fin.valEmbedding =
        Finset.range j := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        exact ⟨⟨x, by omega⟩, hx, rfl⟩
    refine ⟨Finset.univ.filter fun i : Fin (Nat.find hk) => i.val < j, ?_, ?_⟩
    · rw [← Finset.card_map Fin.valEmbedding, hI, Finset.card_range]
    · rw [hmap, hI, htel j]

end comb

theorem charpoly_unipotent {K : Type} [Field K] {a : ℕ} (σ : Matrix (Fin a) (Fin a) K)
    (h : IsNilpotent (σ - 1)) : σ.charpoly = (X - C 1) ^ a := by
  have h1 : (σ - 1).charpoly = X ^ a := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    rw [isNilpotent_iff_eq_zero, Fintype.card_fin, sub_eq_zero] at this
    exact this
  have h2 := Matrix.charpoly_sub_scalar (σ - 1) (-1 : K)
  have h3 : σ - 1 - Matrix.scalar (Fin a) (-1 : K) = σ := by
    rw [map_neg, map_one, sub_neg_eq_add, sub_add_cancel]
  rw [h3, h1] at h2
  rw [h2]
  simp [sub_eq_add_neg]

theorem main {K : Type} [Field K] {a : ℕ} (σ : Matrix (Fin a) (Fin a) K)
    (h : IsNilpotent (σ - 1)) :
    ∃ (s : ℕ) (m : Fin s → ℕ), (∀ j, 0 < m j) ∧ ∑ j, m j = a ∧
      TameTaylorWilesSystems.JordanTypeEquations m (fun _ => (1 : K)) σ ∧
      ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ a ≤ ((σ - 1) ^ j).rank + ∑ i ∈ I, m i := by
  have hc := charpoly_unipotent σ h
  obtain ⟨k, hk⟩ := h
  have h0 : ((σ - 1) ^ 0).rank = a := by
    rw [pow_zero, Matrix.rank_one, Fintype.card_fin]
  have hA : ∀ j, ((σ - 1) ^ (j + 1)).rank ≤ ((σ - 1) ^ j).rank := rank_anti _
  have hB : ∀ j, ((σ - 1) ^ (j + 1)).rank + ((σ - 1) ^ (j + 1)).rank ≤
      ((σ - 1) ^ j).rank + ((σ - 1) ^ (j + 1 + 1)).rank := rank_convex _
  have hZ : ∃ k, ((σ - 1) ^ k).rank = 0 := ⟨k, by rw [hk, Matrix.rank_zero]⟩
  obtain ⟨s, m, h1, h2, h3, h4⟩ := comb (fun j => ((σ - 1) ^ j).rank) hA hB hZ
  simp only [h0] at h2 h3 h4
  refine ⟨s, m, h1, h2, ⟨?_, fun I => ?_⟩, h4⟩
  · rw [hc, Finset.prod_pow_eq_pow_sum, h2]
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.rkLe_iff]
    have : aeval σ (∏ j ∈ I, (X - C (1 : K))) = (σ - 1) ^ I.card := by
      rw [Finset.prod_const, map_pow, map_sub, aeval_X, map_one, map_one]
    rw [this]
    exact h3 I

end DworkFamily.UnipotentCharpoly
end
section

namespace DworkFamily.T

theorem ju : DworkFamily.T.UnipotentJordanForm := by
  intro l a _ σ h
  obtain ⟨s, m, h1, h2, h3, h4⟩ := DworkFamily.UnipotentCharpoly.main σ h
  exact ⟨s, m, h1, h2, h3, h4⟩

end DworkFamily.T

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DworkFamily.GrothendieckQuasiUnipotentMonodromy
variable {l a : ℕ} [Fact l.Prime]

lemma matrixDivisibleByPow_of_norm_le {n : ℕ} {M : Matrix (Fin a) (Fin a) (Ol l)}
    (h : ∀ i j, ‖((M i j : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n) : MatrixDivisibleByPow n M := by
  have e : ∀ i j, (l : Ol l) ^ n ∣ M i j := fun i j => by
    have := LocalLiftingRing.A.mem_span_prime_pow_iff_norm_le.2 (h i j)
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  choose c hc using e
  exact ⟨Matrix.of c, by ext i j; simp [hc]⟩

lemma cong_open {H : Subgroup G} {R : Rep a (Ol l)} (hR : IsRep H R) (n : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → qm a n (R g) = 1 := by
  have he : 0 < ‖(l : Ql l)‖ ^ n := pow_pos (norm_pos_iff.2 l_ne) n
  have r1 : R 1 = 1 := AutomorphyLiftingStatement.IsHom.one hR.1
  have g1 : (gen R 1).val = 1 := by simp [gen, r1]
  have ev : ∀ᶠ M : Matrix (Fin a) (Fin a) (Ql l) in nhds (gen R 1).val, ∀ i j,
      M i j ∈ Metric.closedBall (((gen R 1).val : Matrix (Fin a) (Fin a) (Ql l)) i j) (‖(l : Ql l)‖ ^ n) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      ((Continuous.matrix_elem continuous_id i j).tendsto _).eventually
        (Metric.closedBall_mem_nhds _ he)
  obtain ⟨N, a', b⟩ := GaloisComparison.fld_of_nhds (hR.2 1 H.one_mem ev)
  refine ⟨N, a', fun g x y => reductionModPow_eq_one_iff.2 (matrixDivisibleByPow_of_norm_le fun i j => ?_)⟩
  have := b g x y i j
  rw [g1, mem_closedBall_iff_norm] at this
  have e : (((R g).val - 1) i j : Ql l) = (gen R g).val i j - (1 : Matrix (Fin a) (Fin a) (Ql l)) i j := by
    simp only [Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> simp [gen]
  rw [e]; exact this

lemma MatrixDivisibleByPow.mul_right {k : ℕ} {A : Matrix (Fin a) (Fin a) (Ol l)} (B : Matrix (Fin a) (Fin a) (Ol l))
    (h : MatrixDivisibleByPow k A) : MatrixDivisibleByPow k (A * B) := by
  obtain ⟨Z, rfl⟩ := h
  exact ⟨Z * B, by rw [Matrix.smul_mul]⟩

lemma matrixDivisibleByPow_pow_sub_pow {n : ℕ} {A B : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow n (A - B)) (k : ℕ) :
    MatrixDivisibleByPow n (A ^ k - B ^ k) := by
  induction k with
  | zero => simpa using MatrixDivisibleByPow.zero n
  | succ k ih =>
    have e : A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    exact (ih.mul_left A).add (h.mul_right _)

lemma nil_pow {T : Matrix (Fin a) (Fin a) (Ol l)} {e : ℕ} (h : (T - 1) ^ e = 0) (i : ℕ) :
    (T ^ i - 1) ^ e = 0 := by
  have c : Commute (∑ j ∈ Finset.range i, T ^ j) (T - 1) :=
    Commute.sum_left _ _ _ fun j _ => ((Commute.refl T).pow_left j).sub_right (Commute.one_right _)
  rw [← geom_sum_mul T i, c.mul_pow, h, mul_zero]

end DworkFamily.GrothendieckQuasiUnipotentMonodromy

namespace DworkFamily.T
open DworkFamily.GrothendieckQuasiUnipotentMonodromy

theorem grothendieckQuasiUnipotence_holds : GrothendieckQuasiUnipotence := by
  intro l a _ K P R fK hP hl hR
  obtain ⟨N₂, f2, h2⟩ := cong_open hR 2
  have fK1 : FiniteDimensional ℚ (K ⊔ N₂ : Fld) := fd_sup fK f2
  obtain ⟨N, fN, lN, nN⟩ := exists_normal (K ⊔ N₂)
  refine ⟨N, fN, ⟨bot_le, fun g _ h hh => nN g h hh⟩, ?_⟩
  have A : TameTaylorWilesSystems.Away l (K ⊔ N₂) P := ⟨fK1, hP, hl⟩
  obtain ⟨τ, hτ⟩ := exists_inertia_generator A
  have := nf (K ⊔ N₂)
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob (K ⊔ N₂) P
  have φ1 : φ ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P := LocalLiftingRing.B.frob_loc fK1 hP hφ
  have sub : AutomorphyLiftingStatement.loc (K ⊔ N₂) P ≤ AutomorphyLiftingStatement.loc K P := fun g hg => ⟨hg.1, Gal_sup_le_left hg.2⟩
  have c2 : ∀ g ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P, qm a 2 (R g) = 1 :=
    fun g hg => h2 g (sub hg) (Gal_sup_le_right hg.2)
  have il : ∀ {g}, g ∈ Ine P ⊓ Gal (K ⊔ N₂) → g ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P := fun h => LocalLiftingRing.B.mem_loc_of_mem_inertia h
  have fh : ∀ n, IsHom (Ine P ⊓ Gal (K ⊔ N₂)) (fun g => qm a n (R g)) := fun n x hx y hy => by
    simp only []
    rw [hR.1 x (sub (il hx)) y (sub (il hy)), map_mul]
  have fs : ∀ n, Sm (Ine P ⊓ Gal (K ⊔ N₂)) (fun g => qm a n (R g)) := fun n => by
    obtain ⟨M, fM, hM⟩ := cong_open hR n
    exact ⟨M, fM, fun g hg hg' => hM g (sub (il hg)) hg'⟩
  have ft : ∀ n, ∀ g ∈ Ine P ⊓ Gal (K ⊔ N₂), ∃ b : ℕ, qm a n (R g) ^ l ^ b = 1 :=
    fun n g hg => ⟨n, torsion_qm_pow_prime_pow_eq_one (c2 g (il hg)) n⟩
  have rel : ∀ n, qm a n (R (φ * τ * φ⁻¹)) =
      qm a n (R τ) ^ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
        P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := fun n =>
    trel A (fh n) (fs n) φ1 hφ.2 hτ.1 ⟨n, by
      rw [← map_pow, ← map_inv, ← map_mul]
      refine torsion_qm_pow_prime_pow_eq_one ?_ n
      rw [map_mul, map_inv, map_pow, c2 _ (il (cI φ1 hτ.1)), c2 _ (il hτ.1)]
      simp⟩
  have rel' := eq_of_forall_reductionModPow_eq (X := R (φ * τ * φ⁻¹)) fun n => by rw [map_pow]; exact rel n
  have conj : R φ * R τ * (R φ)⁻¹ = R τ ^ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
      P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := by
    rw [← rel']
    have p1 := sub φ1
    have p2 := sub (il hτ.1)
    have p3 := (AutomorphyLiftingStatement.loc K P).inv_mem p1
    rw [hR.1 _ ((AutomorphyLiftingStatement.loc K P).mul_mem p1 p2) _ p3, hR.1 _ p1 _ p2, AutomorphyLiftingStatement.IsHom.inv hR.1 p1]
  have q2 : 2 ≤ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
      P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := TensorProductLifting.ST.two_le_residueCard_of_isMaximal fK1 hP
  have nil := unip q2 (reductionModPow_eq_one_iff.1 (c2 τ (il hτ.1))) conj
  rintro g ⟨⟨gI, gK⟩, gN⟩
  have g1 : g ∈ Ine P ⊓ Gal (K ⊔ N₂) := ⟨gI, Gal_anti lN gN⟩
  have z : ((R g).val - 1) ^ a = 0 := eq_zero_of_forall_matrixDivisibleByPow fun n => by
    have mz := hτ.2 _ (fun g => qm a n (R g)) (fh n) (fs n) (ft n) g g1
    have fo : IsOfFinOrder (qm a n (R τ)) := isOfFinOrder_iff_pow_eq_one.2
      ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, torsion_qm_pow_prime_pow_eq_one (c2 τ (il hτ.1)) n⟩
    obtain ⟨i, hi⟩ := fo.mem_powers_iff_mem_zpowers.2 mz
    have d : MatrixDivisibleByPow n ((R g).val - ((R τ) ^ i).val) := reductionModPow_eq_iff.1 (by rw [map_pow]; exact hi.symm)
    have d' : MatrixDivisibleByPow n (((R g).val - 1) - (((R τ).val ^ i) - 1)) := by
      simpa using d
    have := matrixDivisibleByPow_pow_sub_pow d' a
    rwa [nil_pow nil i, sub_zero] at this
  refine ⟨a, ?_⟩
  have e2 : (gen R g).val - 1 = (algebraMap (Ol l) (Ql l)).mapMatrix ((R g).val - 1) := by
    rw [map_sub, map_one]; rfl
  rw [e2, ← map_pow, z, map_zero]

end DworkFamily.T

end
end
