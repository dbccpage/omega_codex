import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
section

namespace DworkFamily.G.PowerSumsDetermineMultiset

theorem sum_map_eq_count {K : Type} [Field K] [DecidableEq K] (S : Finset K) (A : Multiset K)
    (h : A.toFinset ⊆ S) (g : K → K) : (A.map g).sum = ∑ x ∈ S, (A.count x : K) * g x := by
  rw [Finset.sum_multiset_map_count]
  calc _ = ∑ x ∈ A.toFinset, (A.count x : K) * g x :=
        Finset.sum_congr rfl (fun x _ => by rw [nsmul_eq_mul])
    _ = _ := Finset.sum_subset h (fun x _ hx => by
        rw [Multiset.count_eq_zero_of_notMem (by simpa using hx)]; simp)

theorem eq_of_power_sums {K : Type} [Field K] [CharZero K] (A B : Multiset K)
    (h : ∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum)
    (hA : ∀ x ∈ A, x ≠ 0) (hB : ∀ x ∈ B, x ≠ 0) : A = B := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset K, S = (A + B).toFinset := ⟨_, rfl⟩
  have hSA : A.toFinset ⊆ S := fun x hx => by
    simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inl hx
  have hSB : B.toFinset ⊆ S := fun x hx => by
    simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inr hx
  have key : ∀ r : ℕ, ∑ x ∈ S, ((A.count x : K) - (B.count x : K)) * x ^ (r + 1) = 0 := fun r => by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, ← sum_map_eq_count S A hSA, ← sum_map_eq_count S B hSB,
      h (r + 1) (by omega), sub_self]
  let e := S.equivFin
  let f : Fin S.card → K := fun i => (e.symm i : K)
  let v : Fin S.card → K := fun i => ((A.count (f i) : K) - (B.count (f i) : K)) * f i
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (fun i => by
    have h1 := key i
    rw [← Finset.sum_coe_sort S] at h1
    rw [← Equiv.sum_comp e.symm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [v, f]
    ring)
  refine Multiset.ext.2 (fun x => ?_)
  by_cases hx : x ∈ S
  · have hi : f (e ⟨x, hx⟩) = x := by simp [f]
    have h0 := congrFun hv (e ⟨x, hx⟩)
    simp only [v, Pi.zero_apply, hi] at h0
    have hx0 : x ≠ 0 := by
      simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx
      exact hx.elim (hA x) (hB x)
    have h2 := (mul_eq_zero.1 h0).resolve_right hx0
    exact_mod_cast sub_eq_zero.1 h2
  · have h1 : x ∉ A := fun h' => hx (hSA (by simpa using h'))
    have h2 : x ∉ B := fun h' => hx (hSB (by simpa using h'))
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]

theorem power_sum_bind {K : Type} [Field K] (A B : Multiset K) (r : ℕ) :
    (((A.bind fun x => B.map (x * ·))).map (· ^ r)).sum = (A.map (· ^ r)).sum * (B.map (· ^ r)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, ih, add_mul, Multiset.map_map]
    congr 1
    simp [mul_pow, Multiset.sum_map_mul_left]

theorem card_bind_mul {K : Type} [Field K] (A B : Multiset K) :
    Multiset.card (A.bind fun x => B.map (x * ·)) = Multiset.card A * Multiset.card B := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, ih, add_mul, add_comm]

theorem card_of_power_sum_mul {K : Type} [Field K] [CharZero K] (A B : Multiset K)
    (hA : ∀ x ∈ A, x ≠ 0) (hB : ∀ x ∈ B, x ≠ 0) (γ : K) (hγ : γ ≠ 0)
    (h : ∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) :
    Multiset.card A = 1 ∧ Multiset.card B = 1 := by
  have hC : (A.bind fun x => B.map (x * ·)) = {γ} := by
    refine eq_of_power_sums _ _ (fun r hr => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · rw [power_sum_bind, h r hr]; simp
    · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact mul_ne_zero (hA x hx) (hB y hy)
    · rw [Multiset.mem_singleton.1 hz]; exact hγ
  have hc : Multiset.card A * Multiset.card B = 1 := by
    rw [← card_bind_mul, hC]; simp
  exact ⟨Nat.dvd_one.1 (Dvd.intro _ hc), Nat.dvd_one.1 (Dvd.intro_left _ hc)⟩

end DworkFamily.G.PowerSumsDetermineMultiset
end
section

namespace DworkFamily.G

def PowerSumsDetermineMultiset.PowerSumsDetermineNonzeroMultiset : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : Multiset K),
  ((∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum) → (∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) → A = B) ∧
  ((∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) →
    ∀ γ : K, γ ≠ 0 → (∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) →
      A.card = 1 ∧ B.card = 1)

theorem exp_repaired : PowerSumsDetermineMultiset.PowerSumsDetermineNonzeroMultiset := fun _ _ _ A B =>
  ⟨fun h hA hB => PowerSumsDetermineMultiset.eq_of_power_sums A B h hA hB,
   fun hA hB γ hγ h => PowerSumsDetermineMultiset.card_of_power_sum_mul A B hA hB γ hγ h⟩

theorem not_auxStatement : ¬ T.PowerSumsDetermineMultiset₂ := by
  intro h
  have h1 := ((h ℚ ({0, 1} : Multiset ℚ) ({1} : Multiset ℚ)).2 1 one_ne_zero (fun r hr => by
    have : r ≠ 0 := by omega
    simp [this])).1
  simp at h1

end DworkFamily.G

end
section

noncomputable section
namespace DworkFamily.G.JacobiEigenspaceCharacter

section Abs
variable {K V Γ : Type} [Field K] [AddCommGroup V] [Module K V] [Group Γ] [Fintype Γ]

def eA (ρ : Γ →* Module.End K V) (χ : Γ → K) : Module.End K V :=
  (Fintype.card Γ : K)⁻¹ • ∑ ξ, χ ξ • ρ ξ

def lA (ρ : Γ →* Module.End K V) (χ : Γ → K) : Submodule K V where
  carrier := {v | ∀ ξ, ρ ξ v = (χ ξ)⁻¹ • v}
  add_mem' := fun ha hb ξ => by rw [map_add, ha ξ, hb ξ, smul_add]
  zero_mem' := fun ξ => by simp
  smul_mem' := fun c v h ξ => by rw [map_smul, h ξ, smul_comm]

variable {ρ : Γ →* Module.End K V} {χ : Γ → K}

omit [Fintype Γ] in
lemma mem_eigenspace_character_iff {v : V} : v ∈ lA ρ χ ↔ ∀ ξ, ρ ξ v = (χ ξ)⁻¹ • v := Iff.rfl

lemma characterProjector_apply (v : V) : eA ρ χ v = (Fintype.card Γ : K)⁻¹ • ∑ ξ, χ ξ • ρ ξ v := by
  simp [eA, LinearMap.sum_apply]

lemma characterProjector_mem_eigenspace (hm : ∀ a b, χ (a * b) = χ a * χ b) (h0 : ∀ a, χ a ≠ 0) (v : V) : eA ρ χ v ∈ lA ρ χ := by
  intro η
  rw [characterProjector_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun ξ => ?_
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, Equiv.coe_mulLeft, hm, smul_smul,
    inv_mul_cancel_left₀ (h0 η)]

lemma characterProjector_eq_self_of_mem (h0 : ∀ a, χ a ≠ 0) (hn : (Fintype.card Γ : K) ≠ 0) {v : V} (hv : v ∈ lA ρ χ) :
    eA ρ χ v = v := by
  rw [characterProjector_apply]
  have : ∀ ξ, χ ξ • ρ ξ v = v := fun ξ => by rw [hv ξ, smul_smul, mul_inv_cancel₀ (h0 ξ), one_smul]
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

end Abs

section Tr
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma trace_restr {E T : Module.End K V} {L : Submodule K V} (h1 : ∀ v, E v ∈ L) (h2 : ∀ v ∈ L, E v = v)
    (hT : ∀ v ∈ L, T v ∈ L) :
    LinearMap.trace K L (T.restrict hT) = LinearMap.trace K V (E * T) := by
  let π : V →ₗ[K] L := E.codRestrict L h1
  have e1 : π ∘ₗ L.subtype = LinearMap.id := by
    ext x
    exact h2 x x.2
  have e2 : (L.subtype ∘ₗ T.restrict hT) ∘ₗ π = T * E := by
    ext x
    rfl
  have e3 := LinearMap.trace_comp_comm' (R := K) (L.subtype ∘ₗ T.restrict hT) π
  rw [e2] at e3
  have e4 : π ∘ₗ L.subtype ∘ₗ T.restrict hT = T.restrict hT := by
    rw [← LinearMap.comp_assoc, e1, LinearMap.id_comp]
  rw [e4] at e3
  rw [LinearMap.trace_mul_comm, e3]

variable [IsAlgClosed K]

lemma tr_pow_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : ℕ) :
    (A ^ r).trace = (A.charpoly.roots.map (· ^ r)).sum := by
  have h : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h r, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]

lemma exists_eig (T S : Module.End K V) (h : T * S = 1) : ∃ A : Multiset K,
    A.card = Module.finrank K V ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ r, LinearMap.trace K V (T ^ r) = (A.map (· ^ r)).sum := by
  let b := Module.finBasis K V
  let X := LinearMap.toMatrixAlgEquiv b T
  have hX : X * LinearMap.toMatrixAlgEquiv b S = 1 := by rw [← map_mul, h, map_one]
  refine ⟨X.charpoly.roots, ?_, fun x hx e => ?_, fun r => ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  · have d : X.det = 0 := by
      rw [Matrix.det_eq_prod_roots_charpoly]
      exact Multiset.prod_eq_zero (e ▸ hx)
    have := congrArg Matrix.det hX
    rw [Matrix.det_mul, d, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · rw [← tr_pow_roots, LinearMap.trace_eq_matrix_trace K b]
    show _ = (LinearMap.toMatrixAlgEquiv b T ^ r).trace
    rw [← map_pow]
    rfl

lemma rank_one [CharZero K] {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T S : Module.End K V) (h : T * S = 1) (T' S' : Module.End K W) (h' : T' * S' = 1)
    (γ : K) (hγ : γ ≠ 0)
    (H : ∀ r, 1 ≤ r → LinearMap.trace K V (T ^ r) * LinearMap.trace K W (T' ^ r) = γ ^ r) :
    Module.finrank K V = 1 ∧ Module.finrank K W = 1 := by
  obtain ⟨A, a1, a2, a3⟩ := exists_eig T S h
  obtain ⟨B, b1, b2, b3⟩ := exists_eig T' S' h'
  have := (DworkFamily.G.exp_repaired K A B).2 a2 b2 γ hγ fun r hr => by rw [← a3, ← b3, H r hr]
  rw [← a1, ← b1]
  exact this

end Tr
end DworkFamily.G.JacobiEigenspaceCharacter
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G.TeichmullerCharacterLift

theorem exists_root_of_unity_eq_teichmuller (P : Ideal Zb) [P.IsPrime] {m : ℕ} (hm : 0 < m) {ξ : Zb ⧸ P} (h : ξ ^ m = 1) :
    ∃ z : Zb, z ^ m = 1 ∧ Ideal.Quotient.mk P z = ξ ∧ DworkFamily.tch m P ξ = algebraMap Zb Qb z := by
  have hex := lift_mu P hm ξ h
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  rw [DworkFamily.tch, dif_pos hex]

theorem val_dvd {m : ℕ} [NeZero m] (b : ZMod m) : m ∣ b.val ↔ b = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

theorem fermatTwistedCount_dual_and_vanishing (m s : ℕ) (a : Fin s → ZMod m) (P : Ideal Zb) (Q p r : ℕ) (hm : 0 < m) (hs : 2 ≤ s)
    [P.IsMaximal] (hmP : (m : Zb) ∉ P) (hp : p.Prime) (hpP : (p : Zb) ∈ P) (hr : 0 < r) (hQ : Q = p ^ r)
    (hmod : Q ≡ 1 [MOD m]) (hsum : ∑ i, a i = 0) :
    ((∀ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q * DworkFamily.fermatJacobiTwistedCount m s (-a) P Q = (Q : Qb) ^ (s - 2) ∧
      DworkFamily.fermatJacobiTwistedCount m s a P Q ≠ 0) ∧
    ((∃ i, a i = 0) → (∃ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q = 0) := by
  letI := Ideal.Quotient.field P
  haveI := algClosed_k P
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  have hp0 : (p : Zb ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hpP
    simpa using this
  haveI : CharP (Zb ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  obtain ⟨F, iF, fF, ι, hc, hι⟩ := exists_F (k := Zb ⧸ P) p r hr.ne'
  rw [← hQ] at hc hι
  have hQ2 : 2 ≤ Q := by
    rw [hQ]
    exact (hp.two_le).trans (Nat.le_self_pow hr.ne' p)
  obtain ⟨e, he⟩ : ∃ e, Q = m * e + 1 := by
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Q)).1 hmod.symm
    exact ⟨e, by omega⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at he
      omega
    · exact h
  have hmk : (m : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hmP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  have C : Ctx ι (DworkFamily.tch m P) m Q e :=
    { hm := hm, hmk := hmk, hQ := hc, he := he, he0 := he0, hι := hι
      t1 := fun ζ h => by
        obtain ⟨z, hz, -, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        rw [ht, ← map_pow, hz, map_one]
      t2 := fun ζ ζ' h h' => by
        obtain ⟨z, hz, hz1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        obtain ⟨z', hz', hz1', ht'⟩ := exists_root_of_unity_eq_teichmuller P hm h'
        obtain ⟨w, hw, hw1, htw⟩ := exists_root_of_unity_eq_teichmuller P hm (ξ := ζ * ζ') (by rw [mul_pow, h, h', one_mul])
        have : w = z * z' := lift_uniq P hm hmP hw (by rw [mul_pow, hz, hz', one_mul])
          (by rw [hw1, map_mul, hz1, hz1'])
        rw [htw, ht, ht', this, map_mul]
      t3 := fun ζ h h1 => by
        obtain ⟨z, hz, hz1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        rw [ht] at h1
        have : z = 1 := inj_z (by rw [h1, map_one])
        rw [← hz1, this, map_one] }
  have hf : ∀ b : Fin s → ZMod m, DworkFamily.fermatJacobiTwistedCount m s b P Q = ((Q : Qb) - 1)⁻¹ *
      ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι (DworkFamily.tch m P) m e (b i).val (y i) :=
    fun b => C.formula (L := Qb) (fun i => (b i).val)
  constructor
  · intro hall
    have hdiv : ∀ i, ¬ m ∣ (a i).val := fun i h => hall i ((val_dvd _).1 h)
    have hsum' : m ∣ ∑ i, (a i).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hsum
    have hc' : ∀ i, m ∣ (a i).val + ((-a) i).val := fun i => by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp
    have hmul : DworkFamily.fermatJacobiTwistedCount m s a P Q * DworkFamily.fermatJacobiTwistedCount m s (-a) P Q = (Q : Qb) ^ (s - 2) := by
      rw [hf, hf]
      exact C.jac_mul hs _ _ hdiv hsum' hc'
    refine ⟨hmul, fun h0 => ?_⟩
    rw [h0, zero_mul] at hmul
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)) hmul.symm
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [hf, C.jac_vanish _ ⟨i, (val_dvd _).2 hi⟩ ⟨j, fun h => hj ((val_dvd _).1 h)⟩, mul_zero]

end DworkFamily.G.TeichmullerCharacterLift

theorem DworkFamily.G.jg : DworkFamily.G.T.FermatJacobiSums := by
  intro m s a P Q hm hs hP hmP ⟨p, r, hp, hpP, hr, hQ⟩ hmod hsum
  exact DworkFamily.G.TeichmullerCharacterLift.fermatTwistedCount_dual_and_vanishing m s a P Q p r hm hs hmP hp hpP hr hQ hmod hsum

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily DworkFamily.G.TeichmullerCharacterLift

lemma int_z {x : Qb} (h : IsIntegral ℤ x) : ∃ z : Zb, algebraMap Zb Qb z = x := ⟨⟨x, h⟩, rfl⟩

lemma int_root {x : Qb} {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) : IsIntegral ℤ x :=
  IsIntegral.of_pow hm (h ▸ isIntegral_one)

section
variable {F : Type} [Field F] [Fintype F]

lemma psi_int (ψ : AddChar F Qb) (y : F) : IsIntegral ℤ (ψ y) := by
  refine int_root (m := Fintype.card F) Fintype.card_pos ?_
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem gaussSum_frobenius_congruence (ρ : Zb →+* k) (f : ℕ) (χ : MulChar F Qb) (ψ : AddChar F Qb) (hχ : ∀ y, IsIntegral ℤ (χ y))
    (hq : ∀ y, χ y ^ (p ^ f) = χ y) (ht : ((p ^ f : ℕ) : F) ≠ 0) {g w : Zb}
    (hg : algebraMap Zb Qb g = gaussSum χ ψ) (hw : algebraMap Zb Qb w = χ ((p ^ f : ℕ) : F)) :
    ρ w * ρ g ^ (p ^ f) = ρ g := by
  choose cz hc using fun y => int_z (hχ y)
  choose pz hp using fun y => int_z (psi_int ψ y)
  have e1 : g = ∑ y, cz y * pz y := inj_z (by
    rw [hg, gaussSum, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_mul, hc, hp])
  have c1 : ∀ y, cz y ^ (p ^ f) = cz y := fun y => inj_z (by rw [map_pow, hc, hq])
  have p1 : ∀ y, pz y ^ (p ^ f) = pz (y * ((p ^ f : ℕ) : F)) := fun y => inj_z (by
    rw [map_pow, hp, hp, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm])
  have e2 : ρ g ^ (p ^ f) = ρ (∑ y, cz y * pz (y * ((p ^ f : ℕ) : F))) := by
    rw [e1, map_sum, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, mul_pow, ← map_pow, ← map_pow, c1, p1, map_mul]
  have e3 : w * ∑ y, cz y * pz (y * ((p ^ f : ℕ) : F)) = g := inj_z (by
    rw [map_mul, hw, hg, map_sum, ← mul_sum_shift_eq_gaussSum χ ψ ht]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [map_mul, hc, hp])
  rw [e2, ← map_mul, e3]

def GaussSumOfPower (θ : MulChar F Qb) (ψ : AddChar F Qb) {N : ℕ} (x : ZMod N) : Qb := gaussSum (θ ^ x.val) ψ

variable {N : ℕ} [NeZero N] (θ : MulChar F Qb) (ψ : AddChar F Qb)

lemma Gs_zero_eq_neg_one (hψ : ψ.IsPrimitive) : GaussSumOfPower θ ψ (0 : ZMod N) = -1 := by
  have h0 : ∑ y, ψ y = 0 := by
    have := AddChar.sum_mulShift (R := F) (R' := Qb) (1 : F) hψ
    simpa using this
  have : ∑ y, ψ y = ψ 0 + ∑ y ∈ Finset.univ.erase (0 : F), ψ y := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [GaussSumOfPower, ZMod.val_zero, pow_zero, gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [h0, AddChar.map_zero_eq_one] at this
  have e : ∑ y ∈ Finset.univ.erase (0 : F), (1 : MulChar F Qb) y * ψ y = ∑ y ∈ Finset.univ.erase (0 : F), ψ y :=
    Finset.sum_congr rfl fun y hy => by
      rw [MulChar.one_apply (Ne.isUnit (Finset.ne_of_mem_erase hy)), one_mul]
  rw [e, MulChar.map_zero, zero_mul, zero_add]
  linear_combination -this

lemma Gs_mul_Gs_neg_eq_card_or_neg_card (hψ : ψ.IsPrimitive) (hN : ∀ c : ℕ, θ ^ c = 1 ↔ N ∣ c) {x : ZMod N} (hx : x ≠ 0) :
    GaussSumOfPower θ ψ x * GaussSumOfPower θ ψ (-x) = (Fintype.card F : Qb) ∨ GaussSumOfPower θ ψ x * GaussSumOfPower θ ψ (-x) = -(Fintype.card F : Qb) := by
  have hne : θ ^ x.val ≠ 1 := fun h => hx ((val_dvd x).1 ((hN _).1 h))
  have hinv : θ ^ (-x).val = (θ ^ x.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, hN, ← ZMod.natCast_eq_zero_iff]
    push_cast
    simp
  have h1 := gaussSum_mul_gaussSum_eq_card hne hψ
  set χ := θ ^ x.val with hχ
  have h2 := gaussSum_mulShift χ⁻¹ ψ⁻¹ (-1 : Fˣ)
  have hs : (ψ⁻¹).mulShift ((-1 : Fˣ) : F) = ψ := by
    ext y
    simp [AddChar.mulShift_apply, AddChar.inv_apply]
  rw [hs] at h2
  have h3 : χ⁻¹ (((-1 : Fˣ) : F)) * χ⁻¹ (((-1 : Fˣ) : F)) = 1 := by
    rw [← map_mul]
    simp
  rw [GaussSumOfPower, GaussSumOfPower, hinv, ← hχ]
  rw [← h2] at h1
  rcases mul_self_eq_one_iff.1 h3 with h | h
  · left
    rw [h, one_mul] at h1
    exact h1
  · right
    rw [h] at h1
    linear_combination -h1

end
end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily DworkFamily.G.TeichmullerCharacterLift

variable {N n u : ℕ}

lemma sum_zmod (par : Par N n u) [NeZero N] : ∑ x : ZMod N, x = 0 := by
  have h1 : ∑ x : ZMod N, x = ∑ x : ZMod N, -x := Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ x : ZMod N, x = 0 := by linear_combination h1
  have hu : IsUnit ((2 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 par.odd)
  exact (hu.mul_right_eq_zero).1 (by exact_mod_cast h2)

lemma sum_As (par : Par N n u) : ∑ a ∈ PowersModFinset N n u, a = 0 := by
  have h1 : ∑ a ∈ PowersModFinset N n u, a = ∑ i ∈ Finset.range n, (u : ZMod N) ^ i := by
    rw [PowersModFinset, Finset.sum_image]
    intro i hi j hj h
    have hi' : i < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hi
    have hj' : j < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hj
    exact pow_injOn_Iio_orderOf hi' hj' h
  have h2 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow par, sub_self] at h2
  have hu := par.unit 1 one_pos par.np.one_lt
  rw [pow_one] at hu
  rw [h1]
  exact (hu.mul_right_eq_zero).1 h2

lemma sum_t (par : Par N n u) (t : Fin n → ZMod N) (ht : ∀ i, MemPowersMod N n u (t i)) (hinj : Function.Injective t) :
    ∑ i, t i = 0 := by
  have him : Finset.univ.image t = PowersModFinset N n u := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_As.2 (ht i)
    · rw [Finset.card_image_of_injective _ hinj, card_As par, Finset.card_univ, Fintype.card_fin]
  rw [← sum_As par, ← him, Finset.sum_image fun i _ j _ h => hinj h]

lemma val_sum [NeZero N] {ι : Type} (S : Finset ι) (c : ι → ZMod N) (h : ∑ i ∈ S, c i = 0) : N ∣ ∑ i ∈ S, (c i).val := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simpa [ZMod.natCast_zmod_val] using h

section
variable {F : Type} [Field F] [Fintype F] {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

lemma nat_frob (f c : ℕ) : (c : k) ^ (p ^ f) = c := by
  have := map_natCast (iterateFrobenius k p f) c
  rwa [iterateFrobenius_def] at this

lemma neg_frob (f : ℕ) : (-1 : k) ^ (p ^ f) = -1 := by
  have := map_neg (iterateFrobenius k p f) 1
  rwa [iterateFrobenius_def, map_one] at this

variable [NeZero N] (θ : MulChar F Qb) (ψ : AddChar F Qb)

lemma pow_val {y : F} (hy : y ≠ 0) (c : ℕ) : (θ ^ c) y = θ y ^ c :=
  MulChar.pow_apply_coe θ c (Units.mk0 y hy)

lemma root_q {q : ℕ} (hN : 1 < N) (hq : q ≡ 1 [MOD N]) {z : Qb} (hz : z ^ N = 1) : z ^ q = z := by
  rw [pow_eq_pow_mod q hz, hq, Nat.mod_eq_of_lt hN, pow_one]

theorem core (par : Par N n u) (hψ : ψ.IsPrimitive) (hN : ∀ c : ℕ, θ ^ c = 1 ↔ N ∣ c)
    (hθ : ∀ y : F, y ≠ 0 → θ y ^ N = 1) (ρ : Zb →+* k) (f : ℕ) (hq : p ^ f ≡ 1 [MOD N])
    (ht : ((p ^ f : ℕ) : F) ≠ 0) (hρ : (Fintype.card F : k) ≠ 0) {b : ZMod N} (hb : MemPowersMod N n u (-b))
    (t : Fin n → ZMod N) (hta : ∀ i, MemPowersMod N n u (t i)) (hinj : Function.Injective t) :
    ∃ Num Den : Zb, ρ Den ≠ 0 ∧ ρ Den ^ (p ^ f) = ρ Den ∧ ρ Num ^ (p ^ f) = ρ Num ∧
      (∏ i, (-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
          ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) * algebraMap Zb Qb Den ^ n =
        algebraMap Zb Qb Num ^ n := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := (par.np.odd_of_ne_two par.n2).exists_bit1.imp fun _ h => h
  set Q : Qb := (Fintype.card F : Qb) with hQ
  have hQ0 : Q ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG : ∀ x : ZMod N, GaussSumOfPower θ ψ x ≠ 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx, Gs_zero_eq_neg_one θ ψ hψ]
      simp
    · intro h0
      rcases Gs_mul_Gs_neg_eq_card_or_neg_card θ ψ hψ hN hx with h | h <;> rw [h0, zero_mul] at h
      · exact hQ0 h.symm
      · exact hQ0 (neg_eq_zero.1 h.symm)
  obtain ⟨η, hη, E⟩ := gauss_prod (GaussSumOfPower θ ψ) Q par hG (fun x hx => Gs_mul_Gs_neg_eq_card_or_neg_card θ ψ hψ hN hx) hb t hta hinj m hm
  have hint : ∀ (c : ℕ) (y : F), IsIntegral ℤ ((θ ^ c) y) := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero]
      exact isIntegral_zero
    · refine int_root hN0 ?_
      rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow]
  have hqq : ∀ (c : ℕ) (y : F), (θ ^ c) y ^ (p ^ f) = (θ ^ c) y := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · exact root_q hN1 hq (by rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow])
  have gint : ∀ x : ZMod N, IsIntegral ℤ (GaussSumOfPower θ ψ x) := fun x =>
    IsIntegral.sum _ fun y _ => (hint _ y).mul (psi_int ψ y)
  choose gz hgz using fun x => int_z (gint x)
  obtain ⟨wz, hwz⟩ := int_z (int_root hN0 (hθ _ ht))
  have wN : wz ^ N = 1 := inj_z (by rw [map_pow, hwz, hθ _ ht, map_one])
  have fr : ∀ x : ZMod N, ρ wz ^ x.val * ρ (gz x) ^ (p ^ f) = ρ (gz x) := fun x => by
    have := gaussSum_frobenius_congruence (p := p) ρ f (θ ^ x.val) ψ (hint _) (hqq _) ht (g := gz x) (w := wz ^ x.val) (hgz x)
      (by rw [map_pow, hwz, pow_val θ ht])
    rwa [map_pow] at this
  have pf : ∀ {ι : Type} (S : Finset ι) (c : ι → ZMod N), ∑ i ∈ S, c i = 0 →
      ρ (∏ i ∈ S, gz (c i)) ^ (p ^ f) = ρ (∏ i ∈ S, gz (c i)) := fun S c h => by
    have e := Finset.prod_congr (rfl : S = S) fun i _ => fr (c i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at e
    obtain ⟨d, hd⟩ := val_sum S c h
    have w1 : ρ wz ^ N = 1 := by rw [← map_pow, wN, map_one]
    rw [hd, pow_mul, w1, one_pow, one_mul] at e
    rw [map_prod, e]
  have hT := pf Finset.univ (fun x : ZMod N => x) (sum_zmod par)
  have hB := pf Finset.univ (fun i => t i * b) (by rw [← Finset.sum_mul, sum_t par t hta hinj, zero_mul])
  set Tz := ∏ x : ZMod N, gz x with hTz
  set Bz := ∏ i, gz (t i * b) with hBz
  have tQ : algebraMap Zb Qb Tz = ∏ x : ZMod N, GaussSumOfPower θ ψ x := by simp [hTz, map_prod, hgz]
  have bQ : algebraMap Zb Qb Bz = ∏ i, GaussSumOfPower θ ψ (t i * b) := by simp [hBz, map_prod, hgz]
  have key : ∀ ηz : Zb, algebraMap Zb Qb ηz = η → ρ ηz ^ (p ^ f) = ρ ηz → ∃ Num Den : Zb, ρ Den ≠ 0 ∧
      ρ Den ^ (p ^ f) = ρ Den ∧ ρ Num ^ (p ^ f) = ρ Num ∧
      (∏ i, (-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
          ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) * algebraMap Zb Qb Den ^ n =
        algebraMap Zb Qb Num ^ n := fun ηz h1 h2 => by
    refine ⟨ηz * Tz * Bz, (Fintype.card F : Zb) ^ (m + 1), ?_, ?_, ?_, ?_⟩
    · rw [map_pow, map_natCast]
      exact pow_ne_zero _ hρ
    · rw [map_pow, map_natCast, ← pow_mul, mul_comm, pow_mul, nat_frob]
    · rw [map_mul, map_mul, mul_pow, mul_pow, h2, hT, hB]
    · have no : Odd n := par.np.odd_of_ne_two par.n2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, par.odd.neg_one_pow, map_pow, map_natCast, map_mul, map_mul, h1, tQ, bQ,
        mul_pow, mul_pow]
      rw [Gs_zero_eq_neg_one θ ψ hψ, no.neg_one_pow] at E
      have hηn : η ^ n = η := by
        rcases hη with rfl | rfl
        · simp
        · exact no.neg_one_pow
      rw [hηn, mul_assoc η, ← mul_pow _ (∏ i, GaussSumOfPower θ ψ (t i * b)), ← E, no.neg_one_pow, inv_pow]
      have e1 : (Q ^ (m + 1)) ^ n = Q ^ n * Q ^ (n * m) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [← hQ, e1]
      field_simp
  rcases hη with rfl | rfl
  · exact key 1 (map_one _) (by simp)
  · exact key (-1) (by simp) (by rw [map_neg, map_one]; exact neg_frob f)
end
end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily DworkFamily.G.TeichmullerCharacterLift

theorem fermatTwistedCount_eq_prod_Gs (m s : ℕ) (P : Ideal Zb) (Q p' r : ℕ) (hm : 0 < m) (hs : 0 < s) [P.IsMaximal] (hmP : (m : Zb) ∉ P)
    (hp : p'.Prime) (hpP : (p' : Zb) ∈ P) (hr : 0 < r) (hQ : Q = p' ^ r) (hmod : Q ≡ 1 [MOD m]) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (θ : MulChar F Qb) (ψ : AddChar F Qb), Fintype.card F = Q ∧ ψ.IsPrimitive ∧
      (∀ c : ℕ, θ ^ c = 1 ↔ m ∣ c) ∧ (∀ y : F, y ≠ 0 → θ y ^ m = 1) ∧
      ∀ a : Fin s → ZMod m, (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
        DworkFamily.fermatJacobiTwistedCount m s a P Q = (Q : Qb)⁻¹ * ∏ i, GaussSumOfPower θ ψ (a i) := by
  letI := Ideal.Quotient.field P
  haveI := algClosed_k P
  haveI : Fact p'.Prime := ⟨hp⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  have hp0 : (p' : Zb ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hpP
    simpa using this
  haveI : CharP (Zb ⧸ P) p' := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  obtain ⟨F, iF, fF, ι, hc, hι⟩ := exists_F (k := Zb ⧸ P) p' r hr.ne'
  rw [← hQ] at hc hι
  have hQ2 : 2 ≤ Q := by
    rw [hQ]
    exact (hp.two_le).trans (Nat.le_self_pow hr.ne' p')
  obtain ⟨e, he⟩ : ∃ e, Q = m * e + 1 := by
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Q)).1 hmod.symm
    exact ⟨e, by omega⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at he
      omega
    · exact h
  have hmk : (m : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hmP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  have C : Ctx ι (DworkFamily.tch m P) m Q e :=
    { hm := hm, hmk := hmk, hQ := hc, he := he, he0 := he0, hι := hι
      t1 := fun ζ h => by
        obtain ⟨z, hz, -, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        rw [ht, ← map_pow, hz, map_one]
      t2 := fun ζ ζ' h h' => by
        obtain ⟨z, hz, hz1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        obtain ⟨z', hz', hz1', ht'⟩ := exists_root_of_unity_eq_teichmuller P hm h'
        obtain ⟨w, hw, hw1, htw⟩ := exists_root_of_unity_eq_teichmuller P hm (ξ := ζ * ζ') (by rw [mul_pow, h, h', one_mul])
        have : w = z * z' := lift_uniq P hm hmP hw (by rw [mul_pow, hz, hz', one_mul])
          (by rw [hw1, map_mul, hz1, hz1'])
        rw [htw, ht, ht', this, map_mul]
      t3 := fun ζ h h1 => by
        obtain ⟨z, hz, hz1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
        rw [ht] at h1
        have : z = 1 := inj_z (by rw [h1, map_one])
        rw [← hz1, this, map_one] }
  have hf : ∀ b : Fin s → ZMod m, DworkFamily.fermatJacobiTwistedCount m s b P Q = ((Q : Qb) - 1)⁻¹ *
      ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι (DworkFamily.tch m P) m e (b i).val (y i) :=
    fun b => C.formula (L := Qb) (fun i => (b i).val)
  obtain ⟨ψ, hψ⟩ := exists_prim (F := F) (L := Qb)
  have hQ1 : (Q : Qb) - 1 ≠ 0 := by
    have : (Q : Qb) - 1 = ((Q - 1 : ℕ) : Qb) := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [this]
    exact Nat.cast_ne_zero.2 (by omega)
  have hQ0 : (Q : Qb) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨F, iF, fF, C.theta, ψ, hc, hψ, C.theta_pow_eq_one, fun y hy => ?_, fun a ha hsum => ?_⟩
  · have h1 := (C.theta_pow_eq_one m).2 dvd_rfl
    have h2 := pow_val C.theta hy m
    rw [h1, MulChar.one_apply (Ne.isUnit hy)] at h2
    exact h2.symm
  · have hdiv : ∀ i, ¬ m ∣ (a i).val := fun i h => ha i ((val_dvd _).1 h)
    have hsum' : m ∣ ∑ i, (a i).val := val_sum _ _ hsum
    have g := C.jac_g hs (fun i => (a i).val) hdiv hsum' ψ hψ
    rw [hf]
    simp only [GaussSumOfPower]
    field_simp
    linear_combination g

section tr
variable {P : Ideal Zb} [hP : P.IsMaximal] (τ : G)

def eq (P : Ideal Zb) (τ : G) : (Zb ⧸ P) ≃+* (Zb ⧸ τ • P) :=
  Ideal.quotientEquiv P (τ • P) (MulSemiringAction.toRingEquiv G Zb τ) rfl

lemma eq_mk (z : Zb) : eq P τ (Ideal.Quotient.mk P z) = Ideal.Quotient.mk (τ • P) (τ • z) := rfl

lemma smul_coe (z : Zb) : algebraMap Zb Qb (τ • z) = τ (algebraMap Zb Qb z) := rfl

lemma max_smul : (τ • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb τ)

lemma nat_smul {m : ℕ} (hmP : (m : Zb) ∉ P) : (m : Zb) ∉ τ • P := fun h => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
  have e : τ⁻¹ • (m : Zb) = m := map_natCast (MulSemiringAction.toRingHom G Zb τ⁻¹) m
  exact hmP (e ▸ h)

lemma tch_smul_equivariant {m : ℕ} (hm : 0 < m) (hmP : (m : Zb) ∉ P) {ξ : Zb ⧸ P} (h : ξ ^ m = 1) :
    DworkFamily.tch m (τ • P) (eq P τ ξ) = τ (DworkFamily.tch m P ξ) := by
  haveI := max_smul (P := P) τ
  obtain ⟨z, hz, hz1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm h
  obtain ⟨z', hz', hz1', ht'⟩ := exists_root_of_unity_eq_teichmuller (τ • P) hm (ξ := eq P τ ξ) (by rw [← map_pow, h, map_one])
  have : z' = τ • z := lift_uniq (τ • P) hm (nat_smul τ hmP) hz' (by rw [← smul_pow', hz, smul_one])
    (by rw [hz1', ← eq_mk, hz1])
  rw [ht, ht', this, smul_coe]

theorem fermatJacobiTwistedCount_smul (m s : ℕ) (a : Fin s → ZMod m) (hm : 1 < m) (hmP : (m : Zb) ∉ P) {t : ZMod m} (hτ : ActsOnRootsOfUnityByPow m τ t) (Q : ℕ) :
    DworkFamily.fermatJacobiTwistedCount m s a (τ • P) Q = DworkFamily.fermatJacobiTwistedCount m s (fun i => t * a i) P Q := by
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  let E : (Fin s → Zb ⧸ P) ≃ (Fin s → Zb ⧸ τ • P) := Equiv.piCongrRight fun _ => (eq P τ).toEquiv
  have Ei : ∀ (x : Fin s → Zb ⧸ P) i, E x i = eq P τ (x i) := fun _ _ => rfl
  let H : Set (Fin s → Zb ⧸ P) := {ξ | ∀ i, ξ i ^ m = 1}
  let H' : Set (Fin s → Zb ⧸ τ • P) := {ξ | ∀ i, ξ i ^ m = 1}
  have hH : ∀ ξ, ξ ∈ H ↔ E ξ ∈ H' := fun ξ => forall_congr' fun i => by
    rw [Ei, ← map_pow, map_eq_one_iff _ (eq P τ).injective]
  have c1 : Nat.card H' = Nat.card H := Nat.card_congr (E.subtypeEquiv hH).symm
  have fe : ∀ x : Fin s → Zb ⧸ P, DworkFamily.fer m s (E x) = eq P τ (DworkFamily.fer m s x) := fun x => by
    simp only [DworkFamily.fer, map_sum, map_pow, Ei]
  unfold DworkFamily.fermatJacobiTwistedCount DworkFamily.twistedPointCount
  rw [c1]
  congr 1
  refine (finsum_mem_eq_of_bijOn E ⟨fun ξ h => (hH ξ).1 h, E.injective.injOn, fun ξ' h =>
    ⟨E.symm ξ', (hH _).2 (by simpa using h), by simp⟩⟩ fun ξ hξ => ?_).symm
  have c2 : Nat.card {x : Fin s → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m s x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} =
      Nat.card {x : Fin s → Zb ⧸ τ • P // x ≠ 0 ∧ DworkFamily.fer m s x = 0 ∧ ∀ i, x i ^ Q = E ξ i * x i} := by
    refine Nat.card_congr (E.subtypeEquiv fun x => ?_)
    refine and_congr ?_ (and_congr ?_ (forall_congr' fun i => ?_))
    · refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · rw [h]
        funext i
        simp [Ei]
      · funext i
        have := congrFun h i
        simpa [Ei] using this
    · rw [fe, map_eq_zero_iff _ (eq P τ).injective]
    · rw [Ei, Ei, ← map_pow, ← map_mul]
      exact (eq P τ).injective.eq_iff.symm
  rw [c2]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨z, hz, -, ht⟩ := exists_root_of_unity_eq_teichmuller P hm0 (hξ i)
  have hzQ : (algebraMap Zb Qb z) ^ m = 1 := by rw [← map_pow, hz, map_one]
  rw [Ei, tch_smul_equivariant τ hm0 hmP (hξ i), ht, hτ _ hzQ, ← pow_mul]
  beta_reduce
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hzQ]
end tr

end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement DworkFamily.G.TeichmullerCharacterLift
noncomputable section
namespace DworkFamily.G.JacobiSumCount

theorem mu_pow {m : ℕ} (ξ : rootsOfUnity m Qb) : ((ξ : Qbˣ) : Qb) ^ m = 1 := by
  have h : (ξ : Qbˣ) ^ m = 1 := ξ.2
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

theorem eta_pow {m : ℕ} (ξ : rootsOfUnity m Qb) {z : Zb} (h : (z : Qb) * ((ξ : Qbˣ) : Qb) = 1) : z ^ m = 1 := by
  apply inj_z
  have e : (z : Qb) ^ m * ((ξ : Qbˣ) : Qb) ^ m = 1 := by rw [← mul_pow, h, one_pow]
  rw [mu_pow, mul_one] at e
  rw [map_pow, map_one, ← coe_z, e]

theorem teichmuller_mk_of_isPrime (P : Ideal Zb) [P.IsPrime] {m : ℕ} (hm : 0 < m) (hmP : (m : Zb) ∉ P) {z : Zb} (h : z ^ m = 1) :
    DworkFamily.tch m P (Ideal.Quotient.mk P z) = (z : Qb) := by
  obtain ⟨w, hw, hw1, ht⟩ := exists_root_of_unity_eq_teichmuller P hm (ξ := Ideal.Quotient.mk P z) (by rw [← map_pow, h, map_one])
  rw [ht, lift_uniq P hm hmP hw h hw1, coe_z]

theorem bij (P : Ideal Zb) [P.IsPrime] {m s : ℕ} (hm : 0 < m) (hmP : (m : Zb) ∉ P)
    (η : (Fin s → rootsOfUnity m Qb) → Fin s → Zb)
    (hη : ∀ ξ i, ((η ξ i : Zb) : Qb) * ((ξ i : Qbˣ) : Qb) = 1) :
    Set.BijOn (fun ξ i => Ideal.Quotient.mk P (η ξ i)) Set.univ {x : Fin s → Zb ⧸ P | ∀ i, x i ^ m = 1} := by
  refine ⟨fun ξ _ i => ?_, fun ξ _ ξ' _ h => ?_, fun x hx => ?_⟩
  · show Ideal.Quotient.mk P (η ξ i) ^ m = 1
    rw [← map_pow, eta_pow _ (hη ξ i), map_one]
  · funext i
    have e : η ξ i = η ξ' i := lift_uniq P hm hmP (eta_pow _ (hη ξ i)) (eta_pow _ (hη ξ' i)) (congrFun h i)
    have h1 := hη ξ i
    have h2 := hη ξ' i
    rw [e] at h1
    have h3 : ((ξ i : Qbˣ) : Qb) = ((ξ' i : Qbˣ) : Qb) := by
      rw [← inv_eq_of_mul_eq_one_right h1, ← inv_eq_of_mul_eq_one_right h2]
    exact Subtype.ext (Units.ext h3)
  · choose z hz hz1 using fun i => lift_mu P hm (x i) (hx i)
    have hne : ∀ i, (z i : Qb) ≠ 0 := fun i h0 => by
      have e : (z i : Qb) ^ m = 1 := by
        have := congrArg (algebraMap Zb Qb) (hz i)
        rwa [map_pow, map_one] at this
      rw [h0, zero_pow hm.ne'] at e
      exact zero_ne_one e
    let ξ : Fin s → rootsOfUnity m Qb := fun i => ⟨(Units.mk0 (z i : Qb) (hne i))⁻¹, by
      have e : (z i : Qb) ^ m = 1 := by
        have := congrArg (algebraMap Zb Qb) (hz i)
        rwa [map_pow, map_one] at this
      have e2 : (Units.mk0 (z i : Qb) (hne i)) ^ m = 1 := Units.ext (by simpa using e)
      show ((Units.mk0 (z i : Qb) (hne i))⁻¹) ^ m = 1
      rw [inv_pow, e2, inv_one]⟩
    refine ⟨ξ, Set.mem_univ _, ?_⟩
    funext i
    have h1 := hη ξ i
    have h2 : ((ξ i : Qbˣ) : Qb) = (z i : Qb)⁻¹ := by simp [ξ]
    rw [h2] at h1
    have h3 : η ξ i = z i := by
      apply inj_z
      rw [← coe_z, ← coe_z]
      field_simp [hne i] at h1
      exact h1
    show Ideal.Quotient.mk P (η ξ i) = x i
    rw [h3, hz1]

theorem card_mu (m : ℕ) [NeZero m] : Nat.card (rootsOfUnity m Qb) = m := by
  have : NeZero (m : Qb) := ⟨Nat.cast_ne_zero.2 (NeZero.ne m)⟩
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb m

theorem card_H (P : Ideal Zb) [P.IsPrime] {m s : ℕ} [NeZero m] (hmP : (m : Zb) ∉ P)
    (η : (Fin s → rootsOfUnity m Qb) → Fin s → Zb)
    (hη : ∀ ξ i, ((η ξ i : Zb) : Qb) * ((ξ i : Qbˣ) : Qb) = 1) :
    Nat.card {x : Fin s → Zb ⧸ P | ∀ i, x i ^ m = 1} = m ^ s := by
  have hb := bij P (Nat.pos_of_ne_zero (NeZero.ne m)) hmP η hη
  rw [← Nat.card_congr ((Equiv.Set.univ _).symm.trans (hb.equiv _)), Nat.card_pi]
  simp only [card_mu, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem fermatJacobiTwistedCount_eq {m M : ℕ} [NeZero m] (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) [P.IsPrime] (Q : ℕ)
    (η : (Fin (M + 1) → rootsOfUnity m Qb) → Fin (M + 1) → Zb) (hmP : (m : Zb) ∉ P)
    (hη : ∀ ξ i, ((η ξ i : Zb) : Qb) * ((ξ i : Qbˣ) : Qb) = 1) :
    DworkFamily.fermatJacobiTwistedCount m (M + 1) a P Q = ((m : Qb) ^ (M + 1) * ((Q : Qb) - 1))⁻¹ * ∑ ξ,
      (∏ i, ((ξ i : Qbˣ) : Qb) ^ (a i).val) *
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
        ∀ i, x i ^ Q = Ideal.Quotient.mk P (η ξ i) * x i} : Qb) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hb := bij P hm hmP η hη
  unfold DworkFamily.fermatJacobiTwistedCount DworkFamily.twistedPointCount
  rw [card_H P hmP η hη]
  push_cast
  congr 1
  have key := finsum_mem_eq_of_bijOn
    (f := fun ξ : Fin (M + 1) → rootsOfUnity m Qb => (∏ i, ((ξ i : Qbˣ) : Qb) ^ (a i).val) *
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
        ∀ i, x i ^ Q = Ideal.Quotient.mk P (η ξ i) * x i} : Qb))
    (g := fun ξ : Fin (M + 1) → Zb ⧸ P => (∏ i, DworkFamily.tch m P (ξ i) ^ (a i).val)⁻¹ *
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
        ∀ i, x i ^ Q = ξ i * x i} : Qb)) _ hb (fun ξ _ => by
      congr 1
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [teichmuller_mk_of_isPrime P hm hmP (eta_pow _ (hη ξ i)), ← inv_pow, inv_eq_of_mul_eq_one_right (hη ξ i)])
  rw [← key, finsum_mem_univ, finsum_eq_sum_of_fintype]

end DworkFamily.G.JacobiSumCount

open DworkFamily.G.JacobiSumCount in
theorem DworkFamily.G.js : DworkFamily.G.T.WeightedAffineCountEqJacobiCount := by
  intro l _ j m M _ a P Q η hP hmP hQ hη
  have hm0 : (m : Ql l) ≠ 0 := by
    rw [← map_natCast j m]
    exact (map_ne_zero j).2 (Nat.cast_ne_zero.2 (NeZero.ne m))
  have hQ0 : (Q : Ql l) - 1 ≠ 0 := by
    have : (Q : Qb) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hQ.ne')
    have := (map_ne_zero j).2 this
    rwa [map_sub, map_natCast, map_one] at this
  rw [fermatJacobiTwistedCount_eq a P Q η hmP hη, map_mul, map_inv₀, map_mul, map_pow, map_natCast, map_sub, map_natCast,
    map_one, map_sum, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm0), one_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [map_mul, map_natCast, map_prod, chi, div_eq_mul_inv]
  simp only [map_pow]
  ring

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G.JacobiEigenspaceCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {m M : ℕ} [NeZero m]

instance finV (p : FermatCohomologyData l j m M) : Module.Finite ℚ_[l] p.V := p.fin

abbrev BaseChangedCohomology (p : FermatCohomologyData l j m M) : Type := Ql l ⊗[ℚ_[l]] p.V

abbrev DiagonalRootsOfUnity (m M : ℕ) : Type := Fin (M + 1) → rootsOfUnity m Qb

def bc (p : FermatCohomologyData l j m M) : Module.End ℚ_[l] p.V →* Module.End (Ql l) (BaseChangedCohomology p) :=
  (Module.End.baseChangeHom ℚ_[l] (Ql l) p.V : _ →ₐ[ℚ_[l]] _).toMonoidHom

lemma cohomologyBaseChange_apply (p : FermatCohomologyData l j m M) (f : Module.End ℚ_[l] p.V) : bc p f = f.baseChange (Ql l) := rfl

def rb (p : FermatCohomologyData l j m M) : DiagonalRootsOfUnity m M →* Module.End (Ql l) (BaseChangedCohomology p) := (bc p).comp p.ρ
def gb (p : FermatCohomologyData l j m M) : G →* Module.End (Ql l) (BaseChangedCohomology p) := (bc p).comp p.gal

lemma rootsOfUnityAction_eq_baseChange (p : FermatCohomologyData l j m M) (ξ) : rb p ξ = (p.ρ ξ).baseChange (Ql l) := rfl
lemma galoisAction_eq_baseChange (p : FermatCohomologyData l j m M) (g) : gb p g = (p.gal g).baseChange (Ql l) := rfl

lemma root_eq (ξ : rootsOfUnity m Qb) : ((ξ : Qbˣ) : Qb) ^ m = 1 := by
  have h := congrArg Units.val ((mem_rootsOfUnity _ _).1 ξ.2)
  simpa using h

lemma root_pow_one (ξ : rootsOfUnity m Qb) : j (((ξ : Qbˣ) : Qb)) ^ m = 1 := by
  rw [← map_pow, root_eq, map_one]

lemma chi_mul (a : Fin (M + 1) → ZMod m) (ξ η : DiagonalRootsOfUnity m M) : chi j a (ξ * η) = chi j a ξ * chi j a η := by
  simp [chi, mul_pow, Finset.prod_mul_distrib]

lemma root_ne (ξ : rootsOfUnity m Qb) : j (((ξ : Qbˣ) : Qb)) ≠ 0 :=
  (map_ne_zero j).2 (Units.ne_zero _)

lemma chi_ne (a : Fin (M + 1) → ZMod m) (ξ : DiagonalRootsOfUnity m M) : chi j a ξ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (root_ne _)

lemma chi_neg (a : Fin (M + 1) → ZMod m) (ξ : DiagonalRootsOfUnity m M) : chi j (-a) ξ = (chi j a ξ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  simp only [chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_add]
  have : m ∣ ((-a) i).val + (a i).val := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
  obtain ⟨c, hc⟩ := this
  rw [hc, pow_mul, root_pow_one, one_pow]

lemma card_Mu : (Fintype.card (DiagonalRootsOfUnity m M) : Ql l) = (m : Ql l) ^ (M + 1) := by
  have h : Fintype.card (rootsOfUnity m Qb) = m := by
    rw [← Nat.card_eq_fintype_card]
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb m
  simp [h]

lemma card_ne : (Fintype.card (DiagonalRootsOfUnity m M) : Ql l) ≠ 0 := by
  rw [card_Mu]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne m))

def E (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) : Module.End (Ql l) (BaseChangedCohomology p) := eA (rb p) (chi j a)
def L (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) : Submodule (Ql l) (BaseChangedCohomology p) := lA (rb p) (chi j a)

lemma E_mem (p : FermatCohomologyData l j m M) (a) (v) : E p a v ∈ L p a := characterProjector_mem_eigenspace (chi_mul a) (chi_ne a) v
lemma E_fix (p : FermatCohomologyData l j m M) (a) {v} (h : v ∈ L p a) : E p a v = v := characterProjector_eq_self_of_mem (chi_ne a) card_ne h

lemma fix_root {g : G} (hg : g ∈ Gal (cyc m)) {z : Qb} (hz : z ^ m = 1) : g z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (IntermediateField.subset_adjoin _ _ hz)

lemma galoisAction_comm_rootsOfUnityAction (p : FermatCohomologyData l j m M) {g : G} (hg : g ∈ Gal (cyc m)) (ξ) : gb p g * rb p ξ = rb p ξ * gb p g := by
  have := p.gal_ρ g ξ ξ fun i => fix_root hg (root_eq _)
  simp only [gb, rb, MonoidHom.comp_apply, ← map_mul, this]

lemma L_stable (p : FermatCohomologyData l j m M) (a) {g : G} (hg : g ∈ Gal (cyc m)) : ∀ v ∈ L p a, gb p g v ∈ L p a := by
  intro v hv ξ
  rw [← Module.End.mul_apply, ← galoisAction_comm_rootsOfUnityAction p hg, Module.End.mul_apply, hv ξ, map_smul]

lemma trace_rootsOfUnityAction_mul_galoisAction (p : FermatCohomologyData l j m M) (ξ) (h : G) : LinearMap.trace (Ql l) (BaseChangedCohomology p) (rb p ξ * gb p h) =
    algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] p.V (p.ρ ξ * p.gal h)) := by
  rw [← LinearMap.trace_baseChange]
  simp only [rb, gb, MonoidHom.comp_apply, ← map_mul]
  rfl

lemma tr_E (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P) (hφ : IsFrob (cyc m) P φ) (hr : 1 ≤ r) (ha : ∃ i, a i ≠ 0)
    (hs : ∑ i, a i = 0) : LinearMap.trace (Ql l) (BaseChangedCohomology p) (E p a * gb p (φ⁻¹ ^ r)) =
      (-1) ^ (M - 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r)) := by
  have h := p.tr a P φ r hP hl hm hφ hr ha hs
  have e : LinearMap.trace (Ql l) (BaseChangedCohomology p) (E p a * gb p (φ⁻¹ ^ r)) = (Fintype.card (DiagonalRootsOfUnity m M) : Ql l)⁻¹ *
      ∑ ξ, chi j a ξ * algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] p.V (p.ρ ξ * p.gal (φ⁻¹ ^ r))) := by
    simp only [E, eA, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, ← trace_rootsOfUnityAction_mul_galoisAction, smul_eq_mul]
  rw [e, card_Mu]
  have s2 : ((-1 : Ql l) ^ (M - 1)) * (-1) ^ (M - 1) = 1 := by
    rw [← mul_pow]; simp
  have n0 : (m : Ql l) ^ (M + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne m))
  rw [inv_mul_eq_iff_eq_mul₀ n0, mul_left_comm, ← h, ← mul_assoc, s2, one_mul]

lemma tr_L (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P) (hφ : IsFrob (cyc m) P φ) (hr : 1 ≤ r) (ha : ∃ i, a i ≠ 0)
    (hs : ∑ i, a i = 0) (hT : ∀ v ∈ L p a, gb p φ⁻¹ v ∈ L p a) :
    LinearMap.trace (Ql l) (L p a) ((gb p φ⁻¹).restrict hT ^ r) =
      (-1) ^ (M - 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r)) := by
  rw [Module.End.pow_restrict]
  rw [trace_restr (E_mem p a) (fun v => E_fix p a), ← map_pow]
  exact tr_E p a P φ r hP hl hm hφ hr ha hs

end DworkFamily.G.JacobiEigenspaceCharacter
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G.JacobiEigenspaceCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {m M : ℕ} [NeZero m]

lemma exists_P (l m : ℕ) (hl0 : 0 < l) (hm : 0 < m) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (m : Zb) ∉ P := by
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (l + m + 1)
  haveI : Fact q.Prime := ⟨qp⟩
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hk : RingHom.ker (algebraMap ℤ Zb) ≤ Ideal.span {(q : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ Zb)).1 (RingHom.injective_int (algebraMap ℤ Zb))]
    exact bot_le
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)}) hk
  have key : ∀ n : ℕ, 0 < n → n < q → (n : Zb) ∉ P := fun n h0 hn c => by
    have h1 : (n : ℤ) ∈ Ideal.span {(q : ℤ)} := by
      rw [← e, Ideal.mem_comap]
      simpa using c
    rw [Ideal.mem_span_singleton] at h1
    exact Nat.not_dvd_of_pos_of_lt h0 hn (by exact_mod_cast h1)
  exact ⟨P, hP, key l hl0 (by omega), key m hm (by omega)⟩

lemma residueCard_eq_prime_pow (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] :
    ∃ p r : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ 0 < r ∧ GaloisComparison.qq k P = p ^ r := by
  have hq : 1 < GaloisComparison.qq k P := WeilDeligneTheory.one_lt_residueCard₁₃ k P
  have hq' : 1 < Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := hq
  haveI : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  letI := Ideal.Quotient.field (P.under (𝓞 k))
  have hf : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 k ⧸ P.under (𝓞 k))
  obtain ⟨n, pp, e⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) p
  refine ⟨p, n, pp, ?_, n.pos, ?_⟩
  · have h0 : ((p : 𝓞 k) : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by
      simpa using CharP.cast_eq_zero (𝓞 k ⧸ P.under (𝓞 k)) p
    have h1 := Ideal.Quotient.eq_zero_iff_mem.1 h0
    have h2 : algebraMap (𝓞 k) Zb (p : 𝓞 k) ∈ P := h1
    simpa using h2
  · show Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = _
    rw [Nat.card_eq_fintype_card, e]

lemma residueCard_cyclotomic_modEq_one {P : Ideal Zb} [P.IsMaximal] (hm : (m : Zb) ∉ P) {φ : G} (hφ : IsFrob (cyc m) P φ) :
    GaloisComparison.qq (cyc m) P ≡ 1 [MOD m] := by
  have h1 := ClassFieldsTheory.R.modCyclotomicChar_frobenius (m := m) hm hφ
  rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hφ.1] at h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h1.symm)

def Gd (a : Fin (M + 1) → ZMod m) : Prop := 1 ≤ M ∧ (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0

lemma Gd.neg {a : Fin (M + 1) → ZMod m} (h : Gd a) : Gd (-a) :=
  ⟨h.1, fun i => by simpa using h.2.1 i, by simp [h.2.2]⟩

theorem rank_L (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) :
    Module.finrank (Ql l) (L p a) = 1 := by
  haveI : NumberField (cyc m) := NumberField.mk
  obtain ⟨hM, ha, hs⟩ := h
  have hn := (Gd.neg ⟨hM, ha, hs⟩).2
  have l0 : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨P, hP, hl, hm⟩ := exists_P l m l0 (NeZero.pos m)
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob (cyc m) P
  have hin : φ⁻¹ ∈ Gal (cyc m) := inv_mem hφ.1
  have S : ∀ b, (gb p φ⁻¹).restrict (L_stable p b hin) * (gb p φ).restrict (L_stable p b hφ.1) = 1 := by
    intro b
    ext v
    show gb p φ⁻¹ (gb p φ v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  obtain ⟨p0, f, pp, pP, fpos, qe⟩ := residueCard_eq_prime_pow (cyc m) P
  have hq1 := residueCard_cyclotomic_modEq_one hm hφ
  have q1 : 1 < GaloisComparison.qq (cyc m) P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
  refine (rank_one _ _ (S a) _ _ (S (-a)) ((GaloisComparison.qq (cyc m) P : Ql l) ^ (M - 1))
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) fun r hr => ?_).1
  rw [tr_L p a P φ r hP hl hm hφ hr ⟨⟨0, by omega⟩, ha _⟩ hs,
    tr_L p (-a) P φ r hP hl hm hφ hr ⟨⟨0, by omega⟩, hn.1 _⟩ hn.2]
  obtain ⟨h1, -⟩ := (DworkFamily.G.jg m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r) (NeZero.pos m) (by omega) hP hm
    ⟨p0, f * r, pp, pP, Nat.mul_pos fpos (by omega), by rw [qe, pow_mul]⟩
    (by simpa using hq1.pow r) hs).1 ha
  have s2 : ((-1 : Ql l) ^ (M - 1)) * (-1) ^ (M - 1) = 1 := by
    rw [← mul_pow]; simp
  have e : (M + 1 - 2) = M - 1 := by omega
  calc _ = ((-1 : Ql l) ^ (M - 1) * (-1) ^ (M - 1)) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r) *
        DworkFamily.fermatJacobiTwistedCount m (M + 1) (-a) P (GaloisComparison.qq (cyc m) P ^ r)) := by rw [map_mul]; ring
    _ = _ := by
      rw [s2, one_mul, h1, e]
      simp only [map_pow, map_natCast, Nat.cast_pow]
      rw [← pow_mul, ← pow_mul, mul_comm]

def tq (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) (g : G) : Ql l :=
  if h : ∃ c : Ql l, ∀ v ∈ L p a, gb p g v = c • v then h.choose else 1

lemma ex_scalar (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m)) :
    ∃ c : Ql l, ∀ v ∈ L p a, gb p g v = c • v := by
  obtain ⟨v₀, h0, hs⟩ := finrank_eq_one_iff'.1 (rank_L p h)
  obtain ⟨c₀, e₀⟩ := hs ⟨gb p g v₀, L_stable p a hg _ v₀.2⟩
  have e₀' : c₀ • (v₀ : BaseChangedCohomology p) = gb p g v₀ := congrArg Subtype.val e₀
  refine ⟨c₀, fun v hv => ?_⟩
  obtain ⟨c, e⟩ := hs ⟨v, hv⟩
  have e' : c • (v₀ : BaseChangedCohomology p) = v := congrArg Subtype.val e
  rw [← e', map_smul, ← e₀', smul_comm]

lemma galoisAction_eq_eigenvalue_smul (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m))
    {v : BaseChangedCohomology p} (hv : v ∈ L p a) : gb p g v = tq p a g • v := by
  have e := ex_scalar p h hg
  rw [tq, dif_pos e]
  exact e.choose_spec v hv

lemma exists_v (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) : ∃ v ∈ L p a, v ≠ 0 := by
  obtain ⟨v₀, h0, -⟩ := finrank_eq_one_iff'.1 (rank_L p h)
  exact ⟨v₀, v₀.2, fun e => h0 (Subtype.ext e)⟩

lemma galoisEigenvalue_eq_of_smul (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m))
    {v : BaseChangedCohomology p} (hv : v ∈ L p a) (h0 : v ≠ 0) {c : Ql l} (e : gb p g v = c • v) : tq p a g = c :=
  smul_left_injective _ h0 ((galoisAction_eq_eigenvalue_smul p h hg hv).symm.trans e)

lemma galoisEigenvalue_mul (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g g' : G} (hg : g ∈ Gal (cyc m))
    (hg' : g' ∈ Gal (cyc m)) : tq p a (g * g') = tq p a g * tq p a g' := by
  obtain ⟨v, hv, h0⟩ := exists_v p h
  refine galoisEigenvalue_eq_of_smul p h (mul_mem hg hg') hv h0 ?_
  rw [map_mul, Module.End.mul_apply, galoisAction_eq_eigenvalue_smul p h hg' hv, map_smul, galoisAction_eq_eigenvalue_smul p h hg hv, smul_smul, mul_comm]

lemma galoisEigenvalue_one (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) : tq p a 1 = 1 := by
  obtain ⟨v, hv, h0⟩ := exists_v p h
  exact galoisEigenvalue_eq_of_smul p h (one_mem _) hv h0 (by simp)

lemma galoisEigenvalue_pow (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m)) (n : ℕ) :
    tq p a (g ^ n) = tq p a g ^ n := by
  induction n with
  | zero => simp [galoisEigenvalue_one p h]
  | succ n ih => rw [pow_succ, pow_succ, galoisEigenvalue_mul p h (pow_mem hg n) hg, ih]

lemma expand (p : FermatCohomologyData l j m M) (F : BaseChangedCohomology p →ₗ[Ql l] Ql l) (y : p.V) :
    F ((1 : Ql l) ⊗ₜ[ℚ_[l]] y) = ∑ k, algebraMap ℚ_[l] (Ql l) ((Module.finBasis ℚ_[l] p.V).repr y k) *
      F ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] p.V k)) := by
  conv_lhs => rw [← (Module.finBasis ℚ_[l] p.V).sum_repr y]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, Algebra.smul_def]

lemma cont_F (p : FermatCohomologyData l j m M) (F : BaseChangedCohomology p →ₗ[Ql l] Ql l) (v : BaseChangedCohomology p) :
    ContinuousOn (fun g => F (gb p g v)) (Gal (cyc m)) := by
  induction v using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add x y hx hy => exact (hx.add hy).congr fun g _ => by simp only [map_add, Pi.add_apply]
  | tmul c x =>
    have e : ∀ g, F (gb p g (c ⊗ₜ x)) = c * ∑ k, algebraMap ℚ_[l] (Ql l)
        ((Module.finBasis ℚ_[l] p.V).coord k (p.gal g x)) *
          F ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] p.V k)) := fun g => by
      have e1 : gb p g (c ⊗ₜ x) = c • ((1 : Ql l) ⊗ₜ[ℚ_[l]] p.gal g x) := by
        rw [galoisAction_eq_baseChange, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, map_smul, smul_eq_mul, expand]
      rfl
    simp only [e]
    refine continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => ?_)
    have h1 : ContinuousOn (fun g => algebraMap ℚ_[l] (Ql l)
        ((Module.finBasis ℚ_[l] p.V).coord k (p.gal g x))) (Gal (cyc m)) :=
      (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn (p.cont x _)
    exact (h1.mul continuousOn_const).congr fun _ _ => rfl

lemma continuousOn_galoisEigenvalue (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) :
    ContinuousOn (tq p a) (Gal (cyc m)) := by
  obtain ⟨v, hv, h0⟩ := exists_v p h
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (Ql l) (BaseChangedCohomology p), f v ≠ 0 := by
    by_contra c
    push_neg at c
    exact h0 ((Module.forall_dual_apply_eq_zero_iff (Ql l) v).1 c)
  refine ((cont_F p f v).div_const (f v)).congr fun g hg => ?_
  show tq p a g = f (gb p g v) / f v
  rw [galoisAction_eq_eigenvalue_smul p h hg hv, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hf]

lemma norm_galoisEigenvalue_le_one (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m)) :
    ‖tq p a g‖ ≤ 1 := by
  have hc : IsCompact (Gal (cyc m) : Set G) := (IntermediateField.fixingSubgroup_isClosed (cyc m)).isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuousOn_galoisEigenvalue p h)
  by_contra c
  push_neg at c
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C c
  have := hC _ (pow_mem hg n)
  rw [galoisEigenvalue_pow p h hg, norm_pow] at this
  exact absurd this (not_le.2 hn)

def thU (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) (g : G) : (Ol l)ˣ :=
  if h : Gd a ∧ g ∈ Gal (cyc m) then
    ⟨⟨tq p a g, UnitarySimilitudeShimura.Cl.mem_Ol.2 (norm_galoisEigenvalue_le_one p h.1 h.2)⟩,
     ⟨tq p a g⁻¹, UnitarySimilitudeShimura.Cl.mem_Ol.2 (norm_galoisEigenvalue_le_one p h.1 (inv_mem h.2))⟩,
     Subtype.ext (by
      show tq p a g * tq p a g⁻¹ = 1
      rw [← galoisEigenvalue_mul p h.1 h.2 (inv_mem h.2), mul_inv_cancel, galoisEigenvalue_one p h.1]),
     Subtype.ext (by
      show tq p a g⁻¹ * tq p a g = 1
      rw [← galoisEigenvalue_mul p h.1 (inv_mem h.2) h.2, inv_mul_cancel, galoisEigenvalue_one p h.1])⟩
  else 1

lemma coe_galoisEigenvalueUnit (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m)) :
    ((thU p a g : Ol l) : Ql l) = tq p a g := by
  rw [thU, dif_pos ⟨h, hg⟩]

end DworkFamily.G.JacobiEigenspaceCharacter
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G.JacobiEigenspaceCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {m M : ℕ} [NeZero m]

def bb (p : FermatCohomologyData l j m M) : LinearMap.BilinForm (Ql l) (BaseChangedCohomology p) := LinearMap.BilinForm.baseChange (Ql l) p.b

lemma baseChangedBilinForm_tmul (p : FermatCohomologyData l j m M) (a a' : Ql l) (x y : p.V) :
    bb p (a ⊗ₜ x) (a' ⊗ₜ y) = algebraMap ℚ_[l] (Ql l) (p.b x y) * (a * a') := by
  rw [bb, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

lemma baseChangedBilinForm_nondegenerate (p : FermatCohomologyData l j m M) (v : BaseChangedCohomology p) (h : ∀ y, bb p v y = 0) : v = 0 := by
  let e := Module.finBasis ℚ_[l] p.V
  have inj : Function.Injective p.b :=
    (injective_iff_map_eq_zero _).2 fun x hx => p.b_nondegenerate x fun y => by simp [hx]
  let Φ := LinearMap.linearEquivOfInjective p.b inj Subspace.dual_finrank_eq.symm
  let x := e.dualBasis.map Φ.symm
  have hx : ∀ i y, p.b (x i) y = e.repr y i := fun i y => by
    have h1 : Φ (x i) = e.dualBasis i := by simp [x]
    have h2 : p.b (x i) = e.dualBasis i := h1
    rw [h2, Module.Basis.dualBasis_apply]
  let X := Algebra.TensorProduct.basis (Ql l) x
  refine X.ext_elem fun i => ?_
  have h1 := h ((1 : Ql l) ⊗ₜ e i)
  rw [← X.sum_repr v, map_sum, LinearMap.sum_apply] at h1
  have h2 : ∀ k, bb p (X.repr v k • X k) ((1 : Ql l) ⊗ₜ e i) = if k = i then X.repr v k else 0 := fun k => by
    rw [map_smul, LinearMap.smul_apply, Algebra.TensorProduct.basis_apply, baseChangedBilinForm_tmul, hx, smul_eq_mul]
    by_cases c : k = i
    · simp [c]
    · simp [c, Finsupp.single_apply, Ne.symm c, Module.Basis.repr_self]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simpa using h1

lemma baseChangedBilinForm_rootsOfUnityAction (p : FermatCohomologyData l j m M) (ξ) (x y : BaseChangedCohomology p) : bb p (rb p ξ x) (rb p ξ y) = bb p x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a' y => rw [rootsOfUnityAction_eq_baseChange, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, baseChangedBilinForm_tmul, baseChangedBilinForm_tmul, p.b_ρ]

lemma baseChangedBilinForm_galoisAction (p : FermatCohomologyData l j m M) (g : G) (x y : BaseChangedCohomology p) :
    eps l g ^ (M - 1) * bb p (gb p g x) (gb p g y) = bb p x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul a' y =>
      rw [galoisAction_eq_baseChange, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, baseChangedBilinForm_tmul, baseChangedBilinForm_tmul, ← mul_assoc, p.b_gal]

lemma baseChangedBilinForm_projector_neg (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) {v : BaseChangedCohomology p} (hv : v ∈ L p a) (y : BaseChangedCohomology p) :
    bb p v (E p (-a) y) = bb p v y := by
  have h1 : ∀ ξ, chi j (-a) ξ • bb p v (rb p ξ y) = bb p v y := fun ξ => by
    have e : v = chi j a ξ • rb p ξ v := by
      rw [hv ξ, smul_smul, mul_inv_cancel₀ (chi_ne a ξ), one_smul]
    have e2 : bb p v (rb p ξ y) = chi j a ξ * bb p v y := by
      conv_lhs => rw [e]
      rw [map_smul, LinearMap.smul_apply, baseChangedBilinForm_rootsOfUnityAction, smul_eq_mul]
    rw [e2, chi_neg, smul_eq_mul, inv_mul_cancel_left₀ (chi_ne a ξ)]
  have e3 : E p (-a) y = (Fintype.card (DiagonalRootsOfUnity m M) : Ql l)⁻¹ • ∑ ξ, chi j (-a) ξ • rb p ξ y := characterProjector_apply y
  rw [e3, map_smul, map_sum]
  simp only [map_smul, h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (Ql l), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]

lemma exists_pair (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) :
    ∃ v ∈ L p a, ∃ w ∈ L p (-a), bb p v w ≠ 0 := by
  obtain ⟨v, hv, h0⟩ := exists_v p h
  have : ∃ y, bb p v y ≠ 0 := by
    by_contra c
    push_neg at c
    exact h0 (baseChangedBilinForm_nondegenerate p v c)
  obtain ⟨y, hy⟩ := this
  exact ⟨v, hv, E p (-a) y, E_mem p _ y, by rwa [baseChangedBilinForm_projector_neg p a hv]⟩

theorem galoisEigenvalue_mul_neg_mul_pow_eq_one (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {g : G} (hg : g ∈ Gal (cyc m)) :
    tq p a g * tq p (-a) g * eps l g ^ (M - 1) = 1 := by
  obtain ⟨v, hv, w, hw, hb⟩ := exists_pair p h
  have e := baseChangedBilinForm_galoisAction p g v w
  rw [galoisAction_eq_eigenvalue_smul p h hg hv, galoisAction_eq_eigenvalue_smul p h.neg hg hw, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul] at e
  refine mul_right_cancel₀ hb ?_
  rw [one_mul]
  conv_rhs => rw [← e]
  ring

lemma conj_inv {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {z : Qb} (hz : z ^ m = 1) : c z = z⁻¹ := by
  obtain ⟨φ, h⟩ := hc
  refine φ.injective ?_
  rw [h, map_inv₀]
  have h1 : φ z ^ m = 1 := by rw [← map_pow, hz, map_one]
  have h2 : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 (NeZero.ne m)
  have h3 : φ z ≠ 0 := fun e => by simp [e] at h2
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
  simp

lemma conj_sq {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c⁻¹ = c := by
  obtain ⟨φ, h⟩ := hc
  refine inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun x => φ.injective ?_)
  show φ (c (c x)) = φ x
  rw [h, h]
  simp

lemma galoisAction_conj_mul_rootsOfUnityAction (p : FermatCohomologyData l j m M) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (ξ : DiagonalRootsOfUnity m M) :
    gb p c * rb p ξ = rb p ξ⁻¹ * gb p c := by
  have := p.gal_ρ c ξ ξ⁻¹ fun i => by
    rw [conj_inv hc (root_eq _)]
    simp
  simp only [gb, rb, MonoidHom.comp_apply, ← map_mul, this]

lemma chi_one_inv (a : Fin (M + 1) → ZMod m) (η : DiagonalRootsOfUnity m M) : (chi j a η⁻¹)⁻¹ = chi j a η := by
  have h := chi_mul (j := j) a η η⁻¹
  have h1 : chi j a (1 : DiagonalRootsOfUnity m M) = 1 := by simp [chi]
  rw [mul_inv_cancel, h1] at h
  exact (eq_inv_of_mul_eq_one_left h.symm).symm

lemma conj_L (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {v : BaseChangedCohomology p}
    (hv : v ∈ L p a) : gb p c v ∈ L p (-a) := by
  intro η
  have e := galoisAction_conj_mul_rootsOfUnityAction p hc η⁻¹
  rw [inv_inv] at e
  rw [← Module.End.mul_apply, ← e, Module.End.mul_apply, hv, map_smul, chi_one_inv, chi_neg, inv_inv]

lemma conj_mem {c g : G} (hg : g ∈ Gal (cyc m)) : c * g * c⁻¹ ∈ Gal (cyc m) := by
  refine CharactersWithLocalConditions.mem_Gal.2 ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {z : Qb | z ^ m = 1}) (c * g * c⁻¹)).2 fun z hz => ?_)
  have h1 : (c⁻¹ z) ^ m = 1 := by rw [← map_pow, show z ^ m = 1 from hz, map_one]
  show c (g (c⁻¹ z)) = z
  rw [fix_root hg h1]
  exact AlgEquiv.apply_symm_apply c z

theorem galoisEigenvalue_neg_eq_conj (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m} (h : Gd a) {c g : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c)
    (hg : g ∈ Gal (cyc m)) : tq p (-a) g = tq p a (c * g * c⁻¹) := by
  obtain ⟨v, hv, h0⟩ := exists_v p h
  refine (galoisEigenvalue_eq_of_smul p h (conj_mem hg) hv h0 ?_).symm
  have hw : gb p c⁻¹ v ∈ L p (-a) := by
    rw [conj_sq hc]
    exact conj_L p hc hv
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, galoisAction_eq_eigenvalue_smul p h.neg hg hw, map_smul,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end DworkFamily.G.JacobiEigenspaceCharacter
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G.JacobiEigenspaceCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}

lemma gen_c1 (θ : G → (Ol l)ˣ) (g : G) :
    (gen (PolarisedDeformation.c1 θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
  ext i k
  simp only [gen, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

section P
variable {m M : ℕ} [NeZero m] (p : FermatCohomologyData l j m M) {a : Fin (M + 1) → ZMod m}

lemma galoisEigenvalueUnit_mul (h : Gd a) {g g' : G} (hg : g ∈ Gal (cyc m)) (hg' : g' ∈ Gal (cyc m)) :
    thU p a (g * g') = thU p a g * thU p a g' :=
  Units.ext (Subtype.ext (by
    show ((thU p a (g * g') : Ol l) : Ql l) = ((thU p a g : Ol l) : Ql l) * ((thU p a g' : Ol l) : Ql l)
    rw [coe_galoisEigenvalueUnit p h (mul_mem hg hg'), coe_galoisEigenvalueUnit p h hg, coe_galoisEigenvalueUnit p h hg', galoisEigenvalue_mul p h hg hg']))

lemma rep_p (h : Gd a) : IsRep (Gal (cyc m)) (PolarisedDeformation.c1 (thU p a)) := by
  refine ⟨fun x hx y hy => Units.ext ?_, ?_⟩
  · show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    simp only [galoisEigenvalueUnit_mul p h hx hy, Units.val_mul]
  · have h1 : ContinuousOn (fun g => ((thU p a g : Ol l) : Ql l)) (Gal (cyc m)) :=
      (continuousOn_galoisEigenvalue p h).congr fun g hg => coe_galoisEigenvalueUnit p h hg
    simp only [gen_c1]
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
    by_cases c : i = k
    · simpa [Matrix.diagonal_apply, c] using h1
    · simpa [Matrix.diagonal_apply, c] using continuousOn_const

lemma unr_p (h : Gd a) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P) :
    Unram (cyc m) P (PolarisedDeformation.c1 (thU p a)) := by
  intro g hg
  have e : gb p g = 1 := by
    simp only [gb, MonoidHom.comp_apply, p.unr P hP hl hm g hg, map_one]
  obtain ⟨v, hv, h0⟩ := exists_v p h
  have hG := (Subgroup.mem_inf.1 hg).2
  have t : tq p a g = 1 := galoisEigenvalue_eq_of_smul p h hG hv h0 (by rw [e]; simp)
  have u : thU p a g = 1 := Units.ext (Subtype.ext (by
    show ((thU p a g : Ol l) : Ql l) = 1
    rw [coe_galoisEigenvalueUnit p h hG, t]))
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  simp [u]

lemma frob_p (h : Gd a) (P : Ideal Zb) (φ : G) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P)
    (hφ : IsFrob (cyc m) P φ) : ((thU p a φ⁻¹ : Ol l) : Ql l) =
      (-1) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P)) := by
  have hin : φ⁻¹ ∈ Gal (cyc m) := inv_mem hφ.1
  have hT := L_stable p a hin
  have e := tr_L p a P φ 1 hP hl hm hφ le_rfl ⟨⟨0, by omega⟩, h.2.1 _⟩ h.2.2 hT
  have e1 : (gb p φ⁻¹).restrict hT = tq p a φ⁻¹ • LinearMap.id := by
    ext v
    exact galoisAction_eq_eigenvalue_smul p h hin v.2
  rw [pow_one, pow_one, e1, map_smul, LinearMap.trace_id, rank_L p h, smul_eq_mul] at e
  rw [coe_galoisEigenvalueUnit p h hin]
  obtain ⟨t, rfl⟩ : ∃ t, M = t + 1 := ⟨M - 1, by have := h.1; omega⟩
  have s : ((-1 : Ql l)) ^ (t + 1 + 1) = (-1) ^ (t + 1 - 1) := by
    simp [pow_succ]
  rw [s, ← e]
  simp

lemma cris_p (h : Gd a) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    TameTaylorWilesSystems.Box 1 (M - 1) (cyc m) P (PolarisedDeformation.c1 (thU p a)) := by
  have hr := rep_p p h
  have hsub : loc (cyc m) P ≤ Gal (cyc m) := inf_le_right
  refine p.cris P _ hP hl ⟨fun x hx y hy => hr.1 x (hsub hx) y (hsub hy), hr.2.mono hsub⟩ ?_
  let π : L p a ≃ₗ[Ql l] (Fin 1 → Ql l) := LinearEquiv.ofFinrankEq _ _ (by rw [rank_L p h]; simp)
  refine ⟨L p a, π.toLinearMap, π.surjective, fun g hg x => ?_⟩
  have hG := hsub hg
  have e : (LinearMap.baseChange (Ql l) (p.gal g)) (x : BaseChangedCohomology p) = tq p a g • (x : BaseChangedCohomology p) := galoisAction_eq_eigenvalue_smul p h hG x.2
  have hm' : (LinearMap.baseChange (Ql l) (p.gal g)) (x : BaseChangedCohomology p) ∈ L p a := L_stable p a hG _ x.2
  refine ⟨hm', ?_⟩
  have e2 : (⟨_, hm'⟩ : L p a) = tq p a g • x := Subtype.ext e
  rw [e2]
  show π (tq p a g • x) = _
  rw [map_smul, gen_c1, coe_galoisEigenvalueUnit p h hG]
  ext i
  simp [Matrix.mulVec_diagonal]

end P

def thJ (H : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → Nonempty (FermatCohomologyData l j m M)) (m : ℕ) :
    (s : ℕ) → (Fin s → ZMod m) → G → (Ol l)ˣ
  | 0, _, _ => 1
  | M + 1, a, g =>
    if h : 0 < m ∧ ¬ l ∣ m ∧ 1 ≤ M then
      haveI : NeZero m := ⟨h.1.ne'⟩
      thU (H m M h.2.1 h.2.2).some a g
    else 1

lemma jacobiCharacter_eq_galoisEigenvalueUnit (H : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → Nonempty (FermatCohomologyData l j m M)) {m M : ℕ} [NeZero m]
    (hl : ¬ l ∣ m) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m) :
    thJ H m (M + 1) a = thU (H m M hl hM).some a := by
  funext g
  rw [thJ, dif_pos ⟨NeZero.pos m, hl, hM⟩]

end DworkFamily.G.JacobiEigenspaceCharacter

open DworkFamily.G.JacobiEigenspaceCharacter in
theorem DworkFamily.G.ja : DworkFamily.G.T.JacobiCharactersOfFermatData := by
  intro l _ j H
  refine ⟨{ th := fun m s => thJ H m s, rep := ?_, unr := ?_, frob := ?_, cris := ?_, dual := ?_, conj := ?_ }⟩
  · intro m s a hm hl hs ha hsum
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    exact rep_p _ ⟨hM, ha, hsum⟩
  · intro m s a P hm hl hs ha hsum hP hlP hmP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    exact unr_p _ ⟨hM, ha, hsum⟩ P hP hlP hmP
  · intro m s a P φ hm hl hs ha hsum hP hlP hmP hφ
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    exact frob_p _ ⟨hM, ha, hsum⟩ P φ hP hlP hmP hφ
  · intro m s a P hm hl hs ha hsum hP hlP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e]
    exact cris_p _ ⟨hM, ha, hsum⟩ P hP hlP
  · intro m s a hm hl hs ha hsum g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e, coe_galoisEigenvalueUnit _ h hg, coe_galoisEigenvalueUnit _ h.neg hg]
    exact galoisEigenvalue_mul_neg_mul_pow_eq_one _ h hg
  · intro m s a hm hl hs ha hsum c hc g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [jacobiCharacter_eq_galoisEigenvalueUnit H hl hM]
    refine Units.ext (Subtype.ext ?_)
    rw [coe_galoisEigenvalueUnit _ h.neg hg, coe_galoisEigenvalueUnit _ h (conj_mem hg)]
    exact galoisEigenvalue_neg_eq_conj _ h hc hg

end
end
