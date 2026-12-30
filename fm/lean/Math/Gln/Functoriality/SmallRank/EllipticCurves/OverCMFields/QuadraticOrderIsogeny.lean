import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.AbelianQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Endomorphisms.ResidueRangeIndexDeterminant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.SpecialisationMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.PadicGroups.GL4.GenerationByDoubleCoset
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Polynomial
noncomputable section
namespace ModularityOverCMFields.OrdinaryCMPoints
def qp (a N : ℤ) : ℤ[X] := X ^ 2 - C a * X + C N
theorem natDegree_quadraticPoly₂ (a N : ℤ) : (qp a N).natDegree = 2 := by
  unfold qp; compute_degree!
theorem monic_quadraticPoly₂ (a N : ℤ) : (qp a N).Monic := by
  unfold qp; monicity!
theorem prime_qp_of_sq_lt_four_mul {a N : ℤ} (h : a ^ 2 < 4 * N) : Prime (qp a N) := by
  refine Irreducible.prime ?_
  rw [(monic_quadraticPoly₂ a N).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_quadraticPoly₂]) (by rw [natDegree_quadraticPoly₂]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have h0 := (mem_roots'.1 hr).2
  simp only [qp, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h0
  nlinarith [sq_nonneg (2 * r - a)]
theorem finrank_adjoinRoot_qp (a N : ℤ) : Module.finrank ℤ (AdjoinRoot (qp a N)) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).finrank]
  simp [AdjoinRoot.powerBasis', natDegree_quadraticPoly₂]
theorem norm_root_quadraticPoly {a N : ℤ} (h : a ^ 2 < 4 * N) : Algebra.norm ℤ (AdjoinRoot.root (qp a N)) = N := by
  haveI := AdjoinRoot.isDomain_of_prime (prime_qp_of_sq_lt_four_mul h)
  haveI := (monic_quadraticPoly₂ a N).free_adjoinRoot
  have hdim : (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).dim = 2 := by simp [AdjoinRoot.powerBasis', natDegree_quadraticPoly₂]
  have hg : (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).gen = AdjoinRoot.root (qp a N) := rfl
  have hI := (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).isIntegral_gen
  have hd : minpoly ℤ (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).gen ∣ qp a N :=
    minpoly.isIntegrallyClosed_dvd hI (by rw [hg, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have hm : minpoly ℤ (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).gen = qp a N :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hI) (monic_quadraticPoly₂ a N) hd
      (by rw [(AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N)).natDegree_minpoly, natDegree_quadraticPoly₂, hdim])).symm
  have e := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis' (monic_quadraticPoly₂ a N))
  rw [hm, hdim, hg] at e
  rw [e]
  simp [qp, coeff_X, coeff_C]
def quadraticOrderLift {E : Type} [Ring E] (a N : ℤ) (β : E) (h : β * β - a • β + N • 1 = 0) : AdjoinRoot (qp a N) →+* E :=
  Ideal.Quotient.lift _ (aeval β).toRingHom fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    have : aeval β (qp a N) = 0 := by
      simp only [qp, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_intCast, pow_two]
      rw [← h]; simp [zsmul_eq_mul]
    simp [this]
theorem qmap_root_eq {E : Type} [Ring E] (a N : ℤ) (β : E) (h : β * β - a • β + N • 1 = 0) :
    quadraticOrderLift a N β h (AdjoinRoot.root (qp a N)) = β := by
  show Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ X) = β
  simp
end ModularityOverCMFields.OrdinaryCMPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace ModularityOverCMFields.OrdinaryCMPoints
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
def tor (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A := (nsmulAddMonoidHom m : A →+ A).ker
theorem mem_tor {m : ℕ} {x : A} : x ∈ tor A m ↔ m • x = 0 := by
  simp [tor, AddMonoidHom.mem_ker]
theorem card_tor (m : ℕ) : Nat.card {x : A // m • x = 0} = Nat.card (tor A m) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_tor.symm)
theorem card_ker_range {G H : Type} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker]; exact (AddSubgroup.card_mul_index f.ker).symm
theorem card_sub_le {H K : AddSubgroup A} (h : H ≤ K) (hK : Nat.card K ≠ 0) :
    Nat.card H ≤ Nat.card K ∧ Nat.card H ≠ 0 := by
  haveI := Nat.finite_of_card_ne_zero hK
  haveI : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective h)
  exact ⟨AddSubgroup.card_le_of_le h, Nat.card_pos.ne'⟩
def st (A : Type) [AddCommGroup A] (l k : ℕ) : tor A (l ^ (k + 1)) →+ A :=
  (nsmulAddMonoidHom l).comp (tor A (l ^ (k + 1))).subtype
theorem st_range_le (l k : ℕ) : (st A l k).range ≤ tor A (l ^ k) := by
  rintro _ ⟨x, rfl⟩
  have := mem_tor.1 x.2
  rw [mem_tor]; show l ^ k • l • (x : A) = 0
  rw [smul_smul, ← pow_succ]; exact this
theorem st_ker (l k : ℕ) : Nat.card (st A l k).ker = Nat.card (tor A l) := by
  refine Nat.card_congr ⟨fun x => ⟨x.1.1, mem_tor.2 (AddMonoidHom.mem_ker.1 x.2)⟩, fun x => ⟨⟨x.1, mem_tor.2 ?_⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [pow_succ, mul_smul]; rw [mem_tor.1 x.2, smul_zero]
  · exact AddMonoidHom.mem_ker.2 (mem_tor.1 x.2)
theorem st_card (l k : ℕ) : Nat.card (tor A (l ^ (k + 1))) = Nat.card (tor A l) * Nat.card (st A l k).range := by
  rw [card_ker_range (st A l k), st_ker]
theorem tor_one : Nat.card (tor A (1 : ℕ)) = 1 := by
  have : tor A 1 = ⊥ := by
    ext x; rw [mem_tor, one_smul, AddSubgroup.mem_bot]
  rw [this]; simp
theorem tor_pow_le (l : ℕ) (h1 : Nat.card (tor A l) ≠ 0) (k : ℕ) :
    Nat.card (tor A (l ^ k)) ≠ 0 ∧ Nat.card (tor A (l ^ k)) ≤ Nat.card (tor A l) ^ k := by
  induction k with
  | zero => simp [tor_one]
  | succ k ih =>
    obtain ⟨a, b⟩ := card_sub_le (st_range_le (A := A) l k) ih.1
    rw [st_card, pow_succ (Nat.card (tor A l)) k, mul_comm (_ ^ k)]
    exact ⟨mul_ne_zero h1 b, Nat.mul_le_mul_left _ (a.trans ih.2)⟩
theorem tor_pow_eq (l : ℕ) (h1 : Nat.card (tor A l) ≠ 0) (hs : ∀ x : A, ∃ y : A, l • y = x) (k : ℕ) :
    Nat.card (tor A (l ^ k)) = Nat.card (tor A l) ^ k := by
  induction k with
  | zero => simp [tor_one]
  | succ k ih =>
    have : (st A l k).range = tor A (l ^ k) := by
      refine le_antisymm (st_range_le l k) fun x hx => ?_
      obtain ⟨y, rfl⟩ := hs x
      refine ⟨⟨y, mem_tor.2 ?_⟩, rfl⟩
      rw [pow_succ, mul_smul]; exact mem_tor.1 hx
    rw [st_card, this, ih, pow_succ (Nat.card (tor A l)) k, mul_comm]
theorem kill_coprime {a b : ℕ} (h : a.Coprime b) {y : A} (ha : a • y = 0) (hb : b • y = 0) : y = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))
theorem le_of_pow {a b C : ℕ} (hb : b ≠ 0) (h : ∀ k, a ^ k ≤ C * b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hq : (1 : ℚ) < a / b := by
    rw [one_lt_div (by positivity)]; exact_mod_cast hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C : ℚ) hq
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  have := h k
  have h2 : ((a ^ k : ℕ) : ℚ) ≤ ((C * b ^ k : ℕ) : ℚ) := by exact_mod_cast this
  push_cast at h2
  linarith
theorem tor_le_of {l n : ℕ} (hl : l.Prime) (hn : 0 < n) (ha : Nat.card (tor A l) ≠ 0) (hb : Nat.card (tor B l) ≠ 0)
    (hsA : ∀ x : A, ∃ y : A, l • y = x) (hsB : ∀ x : B, ∃ y : B, l • y = x) (f : A →+ B) (f' : B →+ A)
    (h : ∀ x, f' (f x) = n • x) : Nat.card (tor A l) ≤ Nat.card (tor B l) := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
  refine le_of_pow (C := Nat.card (tor A (l ^ v))) hb fun k => ?_
  let fk : tor A (l ^ k) →+ B := f.comp (tor A (l ^ k)).subtype
  have hr : fk.range ≤ tor B (l ^ k) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_tor]; show l ^ k • f x = 0
    rw [← map_nsmul, mem_tor.1 x.2, map_zero]
  have hv := (tor_pow_le l ha v).1
  haveI := Nat.finite_of_card_ne_zero hv
  have hk : Nat.card fk.ker ≤ Nat.card (tor A (l ^ v)) := by
    have key : ∀ x : fk.ker, (x.1.1 : A) ∈ tor A (l ^ v) := fun x => by
      have h0 : f x.1.1 = 0 := AddMonoidHom.mem_ker.1 x.2
      have h1 : (l ^ v * m) • x.1.1 = 0 := by rw [← h, h0, map_zero]
      rw [mem_tor]
      refine kill_coprime (a := m) (b := l ^ k) ?_ ?_ ?_
      · exact (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hl).2 hm).symm)
      · rw [smul_smul, mul_comm]; exact h1
      · rw [smul_comm, mem_tor.1 x.1.2, smul_zero]
    exact Nat.card_le_card_of_injective (fun x => (⟨x.1.1, key x⟩ : tor A (l ^ v))) fun x y e => by
      have := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext this)
  have hB := tor_pow_le l hb k
  have e1 := card_ker_range fk
  rw [tor_pow_eq l ha hsA k] at e1
  rw [e1]
  exact Nat.mul_le_mul hk ((card_sub_le hr hB.1).1.trans hB.2)
theorem pow_le_of_ker {l v m g : ℕ} (hl : l.Prime) (hm : ¬ l ∣ m) (h1 : Nat.card (tor A l) ≠ 0) (H : AddSubgroup A)
    (hc : Nat.card H = (l ^ v * m) ^ g) (hpos : 0 < m) (hk : ∀ x ∈ H, (l ^ v * m) • x = 0) :
    l ^ (g * v) ≤ Nat.card (tor A l) ^ v := by
  have hHne : Nat.card H ≠ 0 := by
    rw [hc]; exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hl.ne_zero) hpos.ne')
  haveI := Nat.finite_of_card_ne_zero hHne
  let φ : H →+ H := nsmulAddMonoidHom (l ^ v)
  have hcop : Nat.Coprime (Nat.card φ.range) l := by
    refine ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => ?_).symm
    haveI := Fact.mk hl
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := φ.range) l hd
    obtain ⟨⟨z, hz⟩, hzy⟩ := y.2
    have hmy : m • y = 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      have e : (y : H).1 = l ^ v • z := by
        rw [← hzy]; rfl
      show m • (y : H).1 = 0
      rw [e, smul_smul, mul_comm]
      exact hk _ hz
    exact hm (hy ▸ addOrderOf_dvd_of_nsmul_eq_zero hmy)
  have hker : Nat.card φ.ker ≤ Nat.card (tor A (l ^ v)) := by
    haveI := Nat.finite_of_card_ne_zero (tor_pow_le l h1 v).1
    refine Nat.card_le_card_of_injective (fun x => (⟨x.1.1, mem_tor.2 ?_⟩ : tor A (l ^ v))) fun x y e => ?_
    · exact congrArg Subtype.val (AddMonoidHom.mem_ker.1 x.2)
    · have := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext this)
  have e1 := card_ker_range φ
  have hdvd : l ^ (g * v) ∣ Nat.card φ.ker := by
    have : l ^ (g * v) ∣ Nat.card φ.ker * Nat.card φ.range := by
      rw [← e1, hc, mul_pow, ← pow_mul, mul_comm v g]; exact dvd_mul_right _ _
    exact (Nat.Coprime.pow_left _ hcop.symm).dvd_of_dvd_mul_right this
  have hkpos : 0 < Nat.card φ.ker := Nat.card_pos
  exact (Nat.le_of_dvd hkpos hdvd).trans (hker.trans (tor_pow_le l h1 v).2)
section idem
variable {O W : Type} [CommRing O] [Fintype W]
theorem em (f g : AddMonoid.End A) (x : A) : (f * g) x = f (g x) := rfl
theorem ea (f g : AddMonoid.End A) (x : A) : (f + g) x = f x + g x := rfl
theorem es (f g : AddMonoid.End A) (x : A) : (f - g) x = f x - g x := rfl
theorem eo (x : A) : (1 : AddMonoid.End A) x = x := rfl
theorem end_finset_sum_apply (s : Finset W) (f : W → AddMonoid.End A) (x : A) : (∑ w ∈ s, f w) x = ∑ w ∈ s, f w x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ea, ih]
theorem card_decomp (ρ : O →+* AddMonoid.End A) (l : ℕ) (e : W → O) (hs : ∃ b, ∑ w, e w = 1 + (l : O) * b)
    (ho : ∀ w w', w ≠ w' → ∃ b, e w * e w' = (l : O) * b) :
    Nat.card {x : A // l • x = 0} =
      ∏ w, Nat.card {x : A // l • x = 0 ∧ ∃ n : ℕ, l ^ n • x = 0 ∧ ρ ((1 - e w) ^ n) x = 0} := by
  classical
  have hl0 : ∀ (c : O) (x : A), l • x = 0 → ρ ((l : O) * c) x = 0 := fun c x hx => by
    rw [mul_comm, map_mul, em, map_natCast, AddMonoid.End.natCast_apply, hx, map_zero]
  obtain ⟨b, hb⟩ := hs
  have ho' : ∀ w w', ∃ b, w ≠ w' → e w * e w' = (l : O) * b := fun w w' => by
    by_cases h : w = w'
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨b, hb⟩ := ho w w' h; exact ⟨b, fun _ => hb⟩
  choose B hB using ho'
  have sq : ∀ w, ∃ c, e w * e w = e w + (l : O) * c := fun w => by
    have h1 : e w * ∑ u, e u = e w * (1 + (l : O) * b) := by rw [hb]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), mul_add, Finset.mul_sum] at h1
    have h2 : ∑ u ∈ Finset.univ.erase w, e w * e u = (l : O) * ∑ u ∈ Finset.univ.erase w, B w u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => hB w u (Finset.ne_of_mem_erase hu).symm
    rw [h2] at h1
    exact ⟨e w * b - ∑ u ∈ Finset.univ.erase w, B w u, by linear_combination h1⟩
  have pw : ∀ w (n : ℕ), ∃ c, (1 - e w) ^ (n + 1) = (1 - e w) + (l : O) * c := fun w n => by
    obtain ⟨c, hc⟩ := sq w
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨c + d * (1 - e w), ?_⟩
      rw [pow_succ, hd]
      linear_combination hc
  have fix : ∀ w (x : A), l • x = 0 → (∃ n : ℕ, ρ ((1 - e w) ^ n) x = 0) → ρ (e w) x = x := fun w x hx ⟨n, hn⟩ => by
    cases n with
    | zero => simp only [pow_zero, map_one, eo] at hn; rw [hn, map_zero]
    | succ n =>
      obtain ⟨c, hc⟩ := pw w n
      rw [hc, map_add, ea, hl0 c x hx, add_zero, map_sub, map_one, es,
        eo, sub_eq_zero] at hn
      exact hn.symm
  have one : ∀ (x : A), l • x = 0 → ∑ w, ρ (e w) x = x := fun x hx => by
    have h : ρ (∑ w, e w) x = x := by
      rw [hb, map_add, ea, hl0 b x hx, add_zero, map_one, eo]
    rw [map_sum, end_finset_sum_apply] at h
    exact h
  rw [← Nat.card_pi]
  refine Nat.card_congr ⟨fun x w => ⟨ρ (e w) x.1, ?_, 1, ?_, ?_⟩, fun y => ⟨∑ w, (y w).1, ?_⟩, fun x => ?_, fun y => ?_⟩
  · rw [← map_nsmul, x.2, map_zero]
  · rw [pow_one, ← map_nsmul, x.2, map_zero]
  · obtain ⟨c, hc⟩ := sq w
    rw [pow_one, ← em, ← map_mul]
    have : (1 - e w) * e w = (l : O) * (-c) := by linear_combination -hc
    rw [this]; exact hl0 _ _ x.2
  · rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun w _ => (y w).2.1
  · exact Subtype.ext (one x.1 x.2)
  · funext u
    refine Subtype.ext ?_
    show ρ (e u) (∑ w, (y w).1) = (y u).1
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hf : ∀ w, ρ (e w) (y w).1 = (y w).1 := fun w => by
      obtain ⟨_, h1, n, _, h3⟩ := y w
      exact fix w _ h1 ⟨n, h3⟩
    rw [hf u, Finset.sum_eq_zero, add_zero]
    intro w hw
    rw [← hf w, ← em, ← map_mul, hB u w (Finset.ne_of_mem_erase hw).symm]
    exact hl0 _ _ (y w).2.1
end idem
end ModularityOverCMFields.OrdinaryCMPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace ModularityOverCMFields.OrdinaryCMPoints
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing
variable {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
theorem specMap_algebraMap_self₆ : spm (algebraMap κ κ) = 𝟙 (Sp κ) := by
  show Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
  simp
theorem exists_nsmul_eq_point₂ (Y : AbS κ g) {n : ℕ} (hn : n ≠ 0) (x : Y.P κ) : ∃ y : Y.P κ, n • y = x := by
  suffices h : ∀ t : Sp κ ⟶ Sp κ, t = 𝟙 _ → ∀ x : Y.Pt t, ∃ y : Y.Pt t, n • y = x from h _ specMap_algebraMap_self₆ x
  rintro _ rfl x
  exact Crystallinity.AbelianQuotientTangent.exists_div Y hn x
theorem ord_of (Y : AbS κ g) (β ψ : End Y) {n : ℕ} (hn : 0 < n) (h : Hom.comp (End.h ψ) (End.h β) = n • Hom.id Y) :
    Ord Y (fun _ _ _ x => Hom.app (End.h β) _ x = 0) (Y.L.endDegree (End.h β).1) := by
  obtain ⟨a, b, _⟩ := (isogOf_holds κ g Y Y (End.h β) (End.h ψ) n hn h).1
  haveI := a; haveI := b
  exact FiniteSubgroupOrder.ord_ker_deg Y β
theorem tor_fin (K : LocalIsogenyCalculus₂) (Y : AbS κ g) {l : ℕ} (hl : 0 < l) : Nat.card (tor (Y.P κ) l) ≠ 0 := by
  let β : End Y := l • Hom.id Y
  have ho := ord_of Y β 1 hl (Hom.ext' (Category.comp_id _))
  obtain ⟨d⟩ := (_root_.UnitaryShimuraModels.lieEx_holds κ g Y).1
  have hf := (K.fs κ g Y d _ _ ho).2.1
  have e : {x : Y.P κ // Hom.app (End.h β) _ x = 0} ≃ tor (Y.P κ) l :=
    Equiv.subtypeEquivRight fun x => by rw [mem_tor]; show Hom.app (l • Hom.id Y) _ x = 0 ↔ _; rw [Hom.app_nsmul_id]
  haveI : Finite (tor (Y.P κ) l) := Finite.of_equiv _ e
  exact Nat.card_pos.ne'
theorem cl2 (K : LocalIsogenyCalculus₂) {X Y : AbS κ g} (f : Hom X Y) (f' : Hom Y X) {n l : ℕ} (hn : 0 < n) (hl : l.Prime)
    (h : Hom.comp f' f = n • Hom.id X) :
    Nat.card {x : X.P κ // l • x = 0} = Nat.card {x : Y.P κ // l • x = 0} := by
  have h2 := (isogOf_holds κ g X Y f f' n hn h).2
  rw [card_tor, card_tor]
  have ha := tor_fin K X hl.pos
  have hb := tor_fin K Y hl.pos
  refine le_antisymm (tor_le_of hl hn ha hb (exists_nsmul_eq_point₂ X hl.ne_zero) (exists_nsmul_eq_point₂ Y hl.ne_zero) (Hom.app f _) (Hom.app f' _) ?_)
    (tor_le_of hl hn hb ha (exists_nsmul_eq_point₂ Y hl.ne_zero) (exists_nsmul_eq_point₂ X hl.ne_zero) (Hom.app f' _) (Hom.app f _) ?_)
  · intro x; rw [← Hom.comp_app, h, Hom.app_nsmul_id]
  · intro x; rw [← Hom.comp_app, h2, Hom.app_nsmul_id]
section cl
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents₂ O W) (X : AbelianSchemeWithAction₂ O κ g)
theorem card_torsion_eq_prod_card_kernelAt₂ : Nat.card {x : X.X.P κ // L.l • x = 0} = ∏ w, Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} := by
  rw [card_decomp ((GoodReductionCriterion₂.appHom X.X _).comp X.i) L.l L.e L.e_sum L.e_orth]
  refine Finset.prod_congr rfl fun w _ => Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  show _ ↔ Hom.app (L.l ^ 1 • Hom.id X.X) _ x = 0 ∧ L.IsPrimaryPoint₂ X w x
  rw [Hom.app_nsmul_id, pow_one]
  rfl
theorem cl1 (hl : L.l.Prime) (e : W → ℕ) (he : ∀ w, e w ≤ 2) (hc : ∀ w, Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ e w)
    (hg : Fintype.card W * 2 = g) : Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ (∑ w, e w) ∧ ∑ w, e w ≤ g ∧
      ((∀ w, L.IsOrdinaryAt₂ w X) ↔ Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ g) := by
  have h1 : Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ (∑ w, e w) := by
    rw [card_torsion_eq_prod_card_kernelAt₂, Finset.prod_congr rfl fun w _ => hc w, Finset.prod_pow_eq_pow_sum]
  have h2 : ∑ _w : W, 2 = g := by simp [← hg]
  have inj := Nat.pow_right_injective hl.two_le
  refine ⟨h1, h2 ▸ Finset.sum_le_sum fun w _ => he w, ?_⟩
  rw [h1]
  have key := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := e) (g := fun _ => 2) fun w _ => he w
  rw [h2] at key
  constructor
  · intro ho
    refine congrArg _ (key.2 fun w _ => inj ?_)
    show L.l ^ e w = L.l ^ 2
    rw [← hc w]; exact ho w
  · intro h w
    have := key.1 (inj h) w (Finset.mem_univ w)
    show Nat.card _ = _
    rw [hc w, this]
end cl
theorem tan_zero (X : AbS κ g) (β : End X) (d : X.Lie) (μ : κ) (hμ : μ ≠ 0)
    (hD : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) (v : d.V)
    (hv : MiddleDegreeVanishing.TanIn d (fun _ _ _ x => Hom.app (End.h β) _ x = 0) v) : v = 0 := by
  have h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  have h1 : Hom.app (End.h β) (spm (algebraMap κ (DualNumber κ))) (d.τ (DualNumber κ) _ h
      (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v)) = 0 := hv h
  rw [hD] at h1
  let f : DualNumber κ →+ κ := (TrivSqZeroExt.sndHom κ κ).toAddMonoidHom
  have hinj := _root_.UnitaryShimuraModels.FiniteAlgebraDimension.tangentPointHom_injective d _ h ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ f
    (fun c t => by simp [f, Algebra.algebraMap_eq_smul_one]) (by simp [f])
  have h2 : μ • v = 0 := hinj (by
    show d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ (μ • v)) = _
    rw [map_zero]; exact h1)
  exact (smul_eq_zero.1 h2).resolve_left hμ
theorem alg_int_eq {S : Type} [CommRing S] (i j : Algebra ℤ S) : i = j := Algebra.algebra_ext i j fun r => by
  rw [eq_intCast (@algebraMap ℤ S _ _ i) r, eq_intCast (@algebraMap ℤ S _ _ j) r]
theorem norm_eq {S : Type} [CommRing S] (i j : Algebra ℤ S) (z : S) (N : ℤ) (h : @Algebra.norm ℤ S _ _ i z = N) :
    @Algebra.norm ℤ S _ _ j z = N := by
  obtain rfl := alg_int_eq i j; exact h
theorem zero_lt_of (a N : ℤ) (h : a ^ 2 < 4 * N) : 0 < N := by nlinarith [sq_nonneg a]
theorem cl3 (K : LocalIsogenyCalculus₂) (X : AbS κ g) (β : End X) (a N : ℤ) (d : X.Lie) (μ : κ) {l ρ : ℕ} (hl : l.Prime)
    (hq : β * β - a • β + N • 1 = 0) (ha : a ^ 2 < 4 * N) (hlN : (l : ℤ) ∣ N) (hμ : μ ≠ 0)
    (hD : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) (hρ : Nat.card {x : X.P κ // l • x = 0} = l ^ ρ) (hρg : ρ ≤ g) :
    Nat.card {x : X.P κ // l • x = 0} = l ^ g := by
  have hN := zero_lt_of a N ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN.le
  have hn : 0 < n := by exact_mod_cast hN
  let ψ : End X := a • 1 - β
  have hψ : ψ * β = (n : ℤ) • 1 := by
    have e : ψ * β = a • β - β * β := by simp [ψ, sub_mul]
    rw [e]
    calc a • β - β * β = -(β * β - a • β + (n : ℤ) • 1) + (n : ℤ) • 1 := by abel
      _ = (n : ℤ) • 1 := by rw [hq]; simp
  have hc : Hom.comp (End.h ψ) (End.h β) = n • Hom.id X := by
    have : (ψ * β : End X) = n • (1 : End X) := by rw [hψ]; simp
    exact this
  have ho := ord_of X β ψ hn hc
  haveI := AdjoinRoot.isDomain_of_prime (prime_qp_of_sq_lt_four_mul ha)
  haveI := (monic_quadraticPoly₂ a (n : ℤ)).free_adjoinRoot
  haveI := (monic_quadraticPoly₂ a (n : ℤ)).finite_adjoinRoot
  have hdeg := degCen_holds (AdjoinRoot (qp a (n : ℤ))) κ g X (quadraticOrderLift a n β hq) (AdjoinRoot.root _)
  rw [qmap_root_eq, finrank_adjoinRoot_qp, norm_eq _ _ _ _ (norm_root_quadraticPoly ha), Int.natAbs_natCast] at hdeg
  have hdeg' : X.L.endDegree (End.h β).1 = n ^ g := by
    refine Nat.pow_left_injective (n := 2) (by norm_num) ?_
    show _ ^ 2 = (n ^ g) ^ 2
    rw [hdeg, ← pow_mul, mul_comm]
  have hgrp : PointSubfunctor₂.IsGrp (X := X) (fun _ _ _ x => Hom.app (End.h β) _ x = 0) := fun T _ _ =>
    ⟨map_zero _, fun x y hx hy => (map_sub (Hom.app (End.h β) _) x y).trans (by
      rw [show Hom.app (End.h β) _ x = 0 from hx, show Hom.app (End.h β) _ y = 0 from hy, sub_zero])⟩
  have hcard := ((K.fs κ g X d _ _ ho).2.2.2.1 hgrp).2 (tan_zero X β d μ hμ hD)
  rw [hdeg'] at hcard
  let H : AddSubgroup (X.P κ) := (Hom.app (End.h β) (spm (algebraMap κ κ))).ker
  have hH : Nat.card H = n ^ g := by
    rw [← hcard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_ker)
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · exact absurd (by simpa using Int.natCast_dvd_natCast.1 hlN) hm
    · exact h
  have h1 := tor_fin K X hl.pos
  have hk : ∀ x ∈ H, (l ^ v * m) • x = 0 := fun x hx => by
    rw [← Hom.app_nsmul_id, ← hc, Hom.comp_app, AddMonoidHom.mem_ker.1 hx, map_zero]
  have hle := pow_le_of_ker hl hm h1 H hH (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero l)) hk
  rw [← card_tor, hρ, ← pow_mul] at hle
  have h2 := (Nat.pow_le_pow_iff_right hl.one_lt).1 hle
  have h3 : g ≤ ρ := Nat.le_of_mul_le_mul_right h2 hv
  rw [hρ, le_antisymm hρg h3]
end ModularityOverCMFields.OrdinaryCMPoints
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS ModularityOverCMFields.OrdinaryCMPoints
theorem ordCM_of_calculus (K : LocalIsogenyCalculus₂) (nc : NilCalc) : OrdinaryCMPoints₃ := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl X hRk hW
  choose e he hc using fun w => (nc O W L g κ hl w X hRk).2.2.1
  obtain ⟨c1, c2, c3⟩ := cl1 L X L.prime e he hc hW
  exact ⟨c3, fun Y f f' n hn h => cl2 K f f' hn L.prime h, fun β a N d μ hq ha hd hμ hD =>
    c3.2 (cl3 K X.X β a N d μ L.prime hq ha hd hμ hD c1 c2)⟩
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace ModularityOverCMFields.AlgebraicValuationSubring
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.MiddleDegreeVanishing.SG

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem lift_ex {T T₁ S : Type} [CommRing T] [CommRing T₁] [CommRing S] {t : ℕ} {u : PObj D t T} {x : PObj D t T₁}
    {σ : T →+* T₁} {g : x.X.A ⟶ u.X.A} (h : u.IsPolarisedBaseChange₂ σ x g) {W : AbS S D.g} (iW : D.O →+* _root_.UnitaryShimuraModels.AbS.End W)
    {m : W.A ⟶ u.X.A} {κ₀ : T →+* S} (κ : T₁ →+* S) (e : κ.comp σ = κ₀) (hb : IsBC κ₀ u.X W m)
    (lin : ∀ b, Hom.m (End.h (iW b)) ≫ m = m ≫ Hom.m (End.h (u.i b))) :
    ∃ b : W.A ⟶ x.X.A, b ≫ g = m ∧ b ≫ x.X.f = W.f ≫ spm κ ∧ IsBC κ x.X W b ∧
      (∀ c, Hom.m (End.h (iW c)) ≫ b = b ≫ Hom.m (End.h (x.i c))) ∧
      ∀ N, LocallyIsomorphicOnBase W (pb m u.L) N → LocallyIsomorphicOnBase W (pb b x.L) N := by
  subst e
  have w : m ≫ u.X.f = (W.f ≫ spm κ) ≫ spm σ := by
    rw [hb.pb.w, _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc]
  obtain ⟨b, b1, b2⟩ := h.1.pb.exists_lift m (W.f ≫ spm κ) w
  refine ⟨b, b1, b2, _root_.UnitaryShimuraModels.AbelianSchemeRigidity.IsBC.cancel b h.1 hb b1 b2, ?_, ?_⟩
  · intro c
    exact _root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.lift_lin h.1 b1 b2 (h.2.1 c) (lin c)
  · intro N hN
    exact _root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive
      (_root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_symmetric (_root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso b (spm κ) b2 h.2.2)) (_root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.lIso_pb_pb_of_comp_eq b1 hN)

variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* Ω} {T T₁ : Type} [CommRing T] [CommRing T₁]
  {t : ℕ} {p : InfiniteLevelPoint₃ D s}

def push {ρ : T →+* 𝒪} (M : PointIntegralModel ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange₂ σ x g) : PointIntegralModel ρ₁ t p := by
  have e₁ : (𝒪.subtype.comp ρ₁).comp σ = 𝒪.subtype.comp ρ := by rw [← e]; rfl
  have e₂ : ((residue 𝒪).comp ρ₁).comp σ = (residue 𝒪).comp ρ := by rw [← e]; rfl
  have L₁ := lift_ex h p.i (𝒪.subtype.comp ρ₁) e₁ M.bc M.lin
  have L₂ := lift_ex h M.v.i ((residue 𝒪).comp ρ₁) e₂ M.bcv.1 M.bcv.2.1
  exact
  { u := x
    gA := L₁.choose
    bc := L₁.choose_spec.2.2.1
    lin := L₁.choose_spec.2.2.2.1
    pol := L₁.choose_spec.2.2.2.2 _ M.pol
    v := M.v
    gv := L₂.choose
    bcv := ⟨L₂.choose_spec.2.2.1, L₂.choose_spec.2.2.2.1, L₂.choose_spec.2.2.2.2 _ M.bcv.2.2⟩
    sp := M.sp
    specialisation_spec := fun y => by
      obtain ⟨z₀, z1, z2, z3⟩ := M.specialisation_spec y
      have w : z₀ ≫ M.u.X.f = spm ρ₁ ≫ spm σ := by
        rw [z1, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, e]
      obtain ⟨z, y1, y2⟩ := h.1.pb.exists_lift z₀ (spm ρ₁) w
      refine ⟨z, y2, ?_, ?_⟩
      · apply h.1.pb.hom_ext
        · rw [Category.assoc, y1, Category.assoc, L₁.choose_spec.1, z2]
        · rw [Category.assoc, y2, Category.assoc, L₁.choose_spec.2.1, ← Category.assoc,
            (p.μ.η y).2, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉]
      · apply h.1.pb.hom_ext
        · rw [Category.assoc, y1, Category.assoc, L₂.choose_spec.1, z3]
        · rw [Category.assoc, y2, Category.assoc, L₂.choose_spec.2.1, ← Category.assoc,
            (M.sp y).2, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉] }

theorem push_gA_comp {ρ : T →+* 𝒪} (M : PointIntegralModel ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange₂ σ x g) : (push M ρ₁ σ e x g h).gA ≫ g = M.gA :=
  (lift_ex h p.i (𝒪.subtype.comp ρ₁) (by rw [← e]; rfl) M.bc M.lin).choose_spec.1

theorem push_gv_comp {ρ : T →+* 𝒪} (M : PointIntegralModel ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange₂ σ x g) : (push M ρ₁ σ e x g h).gv ≫ g = M.gv :=
  (lift_ex h M.v.i ((residue 𝒪).comp ρ₁) (by rw [← e]; rfl) M.bcv.1 M.bcv.2.1).choose_spec.1

end ModularityOverCMFields.AlgebraicValuationSubring
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace ModularityOverCMFields.AlgebraicValuationSubring
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.MiddleDegreeVanishing.SG

section ring
variable {Ω : Type} [Field Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (F : IntermediateField ℚ Ω)

abbrev ValuationSubringInter : Subring Ω := 𝒪.toSubring ⊓ F.toSubfield.toSubring

def jr : ↥(ValuationSubringInter 𝒪 F) →+* 𝒪 := (ValuationSubringInter 𝒪 F).subtype.codRestrict 𝒪.toSubring (fun x => (Subring.mem_inf.mp x.2).1)

theorem coe_jr (x : ↥(ValuationSubringInter 𝒪 F)) : ((jr 𝒪 F x : 𝒪) : Ω) = x := rfl

instance isLocalHom_interInclusion : IsLocalHom (jr 𝒪 F) := ⟨fun x hx => by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h1 : (x : Ω) * (y : Ω) = 1 := congrArg (Subtype.val) hy
  have hyx : (y : Ω) = (x : Ω)⁻¹ := eq_inv_of_mul_eq_one_right h1
  have hm : (x : Ω)⁻¹ ∈ ValuationSubringInter 𝒪 F := Subring.mem_inf.mpr ⟨hyx ▸ y.2, F.toSubfield.inv_mem (Subring.mem_inf.mp x.2).2⟩
  exact IsUnit.of_mul_eq_one (b := ⟨_, hm⟩) (Subtype.ext (mul_inv_cancel₀ (fun h0 => one_ne_zero (by rw [← h1, h0, zero_mul]))))⟩

theorem isDiscreteValuationRing_Ar [FiniteDimensional ℚ F] (q : ℕ) (hq : q ≠ 0) (hl : (q : ResidueField 𝒪) = 0) :
    IsDiscreteValuationRing ↥(ValuationSubringInter 𝒪 F) := by
  have : NumberField F := { }
  refine _root_.UnitaryShimuraModels.AbelianSchemeRigidity.isDiscreteValuationRing_inf_of_comap 𝒪 F (_root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.isDiscreteValuationRing_of_natCast_mem_nonunits _ q hq ?_)
  rw [ValuationSubring.mem_nonunits_iff_or]
  right
  intro h
  have h' : algebraMap F Ω (q : F)⁻¹ ∈ 𝒪 := h
  rw [map_inv₀, map_natCast] at h'
  have hm : ((q : 𝒪)) ∈ maximalIdeal 𝒪 := by
    rw [← residue_eq_zero_iff, map_natCast, hl]
  refine hm (IsUnit.of_mul_eq_one (b := ⟨_, h'⟩) (Subtype.ext ?_))
  have hq' : (q : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hq
  exact mul_inv_cancel₀ hq'

end ring
end ModularityOverCMFields.AlgebraicValuationSubring
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace ModularityOverCMFields.AlgebraicValuationSubring
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.MiddleDegreeVanishing.SG

theorem isAlgebraic_subring_of_isAlgebraic_rat₂ {Ω : Type} [Field Ω] [CharZero Ω] (A : Subring Ω) (h : Algebra.IsAlgebraic ℚ Ω) : Algebra.IsAlgebraic A Ω := by
  have h₀ : Algebra.IsAlgebraic ℤ Ω := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Ω)).mpr h
  exact Algebra.IsAlgebraic.extendScalars (R := ℤ) (S := A) (A := Ω) (fun _ _ h => by simpa using h)

def corestrictToValuationSubring {Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {F : IntermediateField ℚ Ω} {T : Type} [CommRing T]
    (ρ : T →+* 𝒪) (h : ∀ x, (ρ x : Ω) ∈ F) : T →+* ↥(ValuationSubringInter 𝒪 F) :=
  (𝒪.subtype.comp ρ).codRestrict (ValuationSubringInter 𝒪 F) fun x => Subring.mem_inf.mpr ⟨(ρ x).2, h x⟩

theorem jr_comp_corestrictToValuationSubring {Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {F : IntermediateField ℚ Ω} {T : Type} [CommRing T]
    (ρ : T →+* 𝒪) (h : ∀ x, (ρ x : Ω) ∈ F) : (jr 𝒪 F).comp (corestrictToValuationSubring ρ h) = ρ :=
  RingHom.ext fun _ => Subtype.ext rfl

end ModularityOverCMFields.AlgebraicValuationSubring

theorem MiddleDegreeVanishing.SG.isogM_of_isogT (hO : MiddleDegreeVanishing.SG.IsogenyOfLocalElementCharZero) (hT : MiddleDegreeVanishing.SG.IsogenyReductionSameRing) (_hS : MiddleDegreeVanishing.SG.SpecializationMapOntoTorsion) (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (_K : MiddleDegreeVanishing.LocalIsogenyCalculus₂) : MiddleDegreeVanishing.SG.IsogenyReductionAlgebraicModels₂ := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s 𝒪 T T' _ _ ρ ρ' t p p' M M' δ r halg hl hρ hρ' ht ht0 hrel hbnd
  obtain ⟨⟨φ, -, hφ⟩, -⟩ := hO k D L j E u lw Ω s p p' δ r hrel hbnd
  obtain ⟨K₁, f₁, m₁⟩ := hρ
  obtain ⟨K₂, f₂, m₂⟩ := hρ'
  have fF : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
  obtain ⟨F, fF, n₁, n₂⟩ : ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧ (∀ x, (ρ x : Ω) ∈ F) ∧ ∀ x, (ρ' x : Ω) ∈ F :=
    ⟨K₁ ⊔ K₂, fF, fun x => (le_sup_left : K₁ ≤ K₁ ⊔ K₂) (m₁ x), fun x => (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (m₂ x)⟩
  have hd : IsDiscreteValuationRing ↥(ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) := ModularityOverCMFields.AlgebraicValuationSubring.isDiscreteValuationRing_Ar 𝒪 F L.l L.prime.ne_zero hl
  have hal := ModularityOverCMFields.AlgebraicValuationSubring.isAlgebraic_subring_of_isAlgebraic_rat₂ (ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) halg
  obtain ⟨u₀, g₀, b₀⟩ := (ob k D T _ (ModularityOverCMFields.AlgebraicValuationSubring.corestrictToValuationSubring ρ n₁)).2.1 t M.u
  obtain ⟨u₀', g₀', b₀'⟩ := (ob k D T' _ (ModularityOverCMFields.AlgebraicValuationSubring.corestrictToValuationSubring ρ' n₂)).2.1 t M'.u
  let N := ModularityOverCMFields.AlgebraicValuationSubring.push M (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) _ (ModularityOverCMFields.AlgebraicValuationSubring.jr_comp_corestrictToValuationSubring ρ n₁) u₀ g₀ b₀
  let N' := ModularityOverCMFields.AlgebraicValuationSubring.push M' (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) _ (ModularityOverCMFields.AlgebraicValuationSubring.jr_comp_corestrictToValuationSubring ρ' n₂) u₀' g₀' b₀'
  obtain ⟨O', hdv, ι', hle, hunit, hc, hext⟩ := _root_.UnitaryShimuraModels.homExt_of_bcEx _root_.UnitaryShimuraModels.bcEx_holds ↥(ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) Ω 𝒪 (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) rfl
    D.g D.g N.u.X N'.u.X p.X p'.X N.gA N'.gA N.bc N'.bc φ
  let j₁ : O' →+* 𝒪 := O'.subtype.codRestrict 𝒪.toSubring (fun x => hle x.2)
  have e₁ : j₁.comp ι' = ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F := RingHom.ext fun x => Subtype.ext (congrArg (fun f : _ →+* Ω => f x) hc)
  have hj₁ : Function.Injective j₁ := fun a b h => Subtype.ext (congrArg (fun y : 𝒪 => (y : Ω)) h)
  have : IsLocalHom j₁ := ⟨fun a ha => (hunit a).2 ((ValuationSubring.valuation_eq_one_iff 𝒪 (j₁ a)).mp ha)⟩
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D _ _ ι').2.1 t N.u
  obtain ⟨u₁', g₁', b₁'⟩ := (ob k D _ _ ι').2.1 t N'.u
  let P := ModularityOverCMFields.AlgebraicValuationSubring.push N j₁ ι' e₁ u₁ g₁ b₁
  let P' := ModularityOverCMFields.AlgebraicValuationSubring.push N' j₁ ι' e₁ u₁' g₁' b₁'
  obtain ⟨φ₁, hm⟩ := hext P.u.X P'.u.X g₁ g₁' P.gA P'.gA b₁.1 b₁'.1 P.bc P'.bc
    (ModularityOverCMFields.AlgebraicValuationSubring.push_gA_comp N j₁ ι' e₁ u₁ g₁ b₁) (ModularityOverCMFields.AlgebraicValuationSubring.push_gA_comp N' j₁ ι' e₁ u₁' g₁' b₁')
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds O' _ ((residue 𝒪).comp j₁) D.g D.g P.u.X P.v.X P.gv P'.u.X P'.v.X P'.gv P.bcv.1 P'.bcv.1
  have IT := hT k D L j E u lw Ω s 𝒪 O' j₁ t p p' P P' δ r φ φ₁ (b φ₁) hj₁ ht ht0 hrel hbnd hφ hm (hb φ₁).1
  exact ⟨b φ₁, IT.1, IT.2.2⟩

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.DivisibilityDegreeOnPoints
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)
variable {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction₂ O R g} {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem kill {w : W} {n : ℕ} {x : X.X.Pt t} (h1 : L.l ^ n • x = 0) (h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0)
    {c b' b'' : O} (hc : c = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') : orderActionOnPoints X.i c x = 0 := by
  rw [hc, pt_add, mul_comm _ b', ← Nat.cast_pow, pt_kill _ _ _ _ h1, mul_comm _ b'', pt_mul _ b'', h2, zero_add]
  exact map_zero _

theorem primary_exponent_mono₂ {w : W} {n m : ℕ} (h : n ≤ m) {x : X.X.Pt t} (h1 : L.l ^ n • x = 0)
    (h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) : L.l ^ m • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ m) x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by rw [pow_add, mul_comm, mul_smul, h1, smul_zero], ?_⟩
  rw [pow_add, mul_comm, pt_mul, h2]
  exact map_zero _

theorem primary_zero₂ (w : W) : L.IsPrimaryPoint₂ X w (0 : X.X.Pt t) := ⟨0, by simp, map_zero _⟩

theorem primary_sub {w : W} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) (hy : L.IsPrimaryPoint₂ X w y) : L.IsPrimaryPoint₂ X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨m, h3, h4⟩ := hy
  obtain ⟨a1, a2⟩ := primary_exponent_mono₂ L (Nat.le_add_right n m) h1 h2
  obtain ⟨a3, a4⟩ := primary_exponent_mono₂ L (Nat.le_add_left m n) h3 h4
  refine ⟨n + m, by rw [smul_sub, a1, a3, sub_zero], ?_⟩
  show Hom.app _ _ _ = 0
  rw [map_sub]
  exact sub_eq_zero.2 (a2.trans a4.symm)

theorem primary_actP_of_primary {w : W} {x : X.X.Pt t} (b : O) (hx : L.IsPrimaryPoint₂ X w x) : L.IsPrimaryPoint₂ X w (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, ?_, ?_⟩
  · rw [← pt_nat X.i, ← pt_mul, mul_comm, pt_mul, pt_nat, h1]
    exact map_zero _
  · rw [← pt_mul, mul_comm, pt_mul, h2]
    exact map_zero _

theorem eq_zero_of_primary_add_add_eq_zero {w w' w'' : W} (h' : w' ≠ w) (h'' : w'' ≠ w) {x y z : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) (hy : L.IsPrimaryPoint₂ X w' y)
    (hz : L.IsPrimaryPoint₂ X w'' z) (e : x + y + z = 0) : x = 0 := by
  obtain ⟨n₁, h1, h2⟩ := hx
  obtain ⟨n₂, h3, h4⟩ := hy
  obtain ⟨n₃, h5, h6⟩ := hz
  let n := n₁ + n₂ + n₃
  obtain ⟨a1, a2⟩ := primary_exponent_mono₂ L (show n₁ ≤ n by omega) h1 h2
  obtain ⟨a3, a4⟩ := primary_exponent_mono₂ L (show n₂ ≤ n by omega) h3 h4
  obtain ⟨a5, a6⟩ := primary_exponent_mono₂ L (show n₃ ≤ n by omega) h5 h6
  obtain ⟨b, -, ⟨c₁, c₂, hc⟩, ho⟩ := (ring_clause L w).2.2.2.2.2.2 n
  obtain ⟨d₁, d₂, hd⟩ := ho w' h'
  obtain ⟨e₁, e₂, he⟩ := ho w'' h''
  have k1 : orderActionOnPoints X.i b x = x := by
    have := kill L a1 a2 hc
    rw [show b - 1 = b + (-1) by ring, pt_add] at this
    have e1 : orderActionOnPoints X.i (-1 : O) x = -x := by
      have := pt_add X.i (-1 : O) 1 x
      rw [neg_add_cancel, pt_one] at this
      have h0 : orderActionOnPoints X.i (0 : O) x = 0 := by
        have := pt_nat X.i 0 x
        simpa using this
      rw [h0] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [e1] at this
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)
  have k2 := kill L a3 a4 hd
  have k3 := kill L a5 a6 he
  have := congrArg (orderActionOnPoints X.i b) e
  simp only [orderActionOnPoints, map_add, map_zero] at this k1 k2 k3
  rw [k1, k2, k3] at this
  simpa using this

theorem primary_eq_zero_of_unitAt_actP {w : W} {b : O} (hU : L.IsUnitAtPlace₂ w b) {x : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) (h : orderActionOnPoints X.i b x = 0) : x = 0 := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨b', a, c, hb⟩ := exists_inv_mod_pow_of_unitAt L hU n
  have h3 : orderActionOnPoints X.i (b * b') x = x := by
    rw [hb, pt_add, pt_add, pt_one, mul_comm _ a, ← Nat.cast_pow, pt_kill _ _ _ _ h1, mul_comm _ c, pt_mul _ c, h2]
    simp only [add_zero]
    exact (add_eq_left).2 (map_zero _)
  rw [← h3, mul_comm, pt_mul, h]
  exact map_zero _

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem dividesAt_of_kernel_points [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O Ω g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (hq : IsLinearWithQuasiInverse f₁) (h : ∀ x : X.X.P Ω, L.KernelAtPlace₂ w f₁ Ω x → Hom.app f₂ _ x = 0) : L.DividesAtPlace₂ w f₁ f₂ := by
  obtain ⟨lin, ψ, N, hN, hψ⟩ := hq
  have hfl := (q_flip hN lin hψ).2
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  obtain ⟨b₀, hU, -, ⟨z, hz⟩, -⟩ := core L w n
  let h₀ : Hom X.X X.X := End.h (X.i (b₀ * m))
  obtain ⟨ρ, hρ, -⟩ := HeckeRelationCalculus.hfac isogOf_holds factor_holds (Hom.comp f₂ (Hom.comp h₀ ψ)) _ hN fun y hy => by
    rw [Hom.comp_app, Hom.comp_app]
    have hk : (L.l ^ n * m) • Hom.app ψ _ y = 0 := by rw [← map_nsmul, hy]; exact map_zero _
    refine h _ ⟨?_, n + 1, ?_, ?_⟩
    · have := congrArg (fun φ => Hom.app φ _ (Hom.app ψ _ y)) (lin (b₀ * m))
      simp only [Hom.comp_app] at this
      have h2 : Hom.app f₁ _ (Hom.app ψ _ y) = 0 := by
        have := congrArg (fun φ => Hom.app φ _ y) hfl
        simp only [Hom.comp_app] at this
        rw [this, Hom.app_nsmul]
        refine Eq.trans ?_ hy
        exact congrArg _ (Subtype.ext (Category.comp_id _))
      rw [this, h2]
      exact map_zero _
    · show _ • orderActionOnPoints X.i _ _ = 0
      rw [← pt_nat X.i, ← pt_mul]
      have : (((L.l ^ (n + 1) : ℕ) : O)) * (b₀ * m) = (L.l * b₀) * ((L.l ^ n * m : ℕ) : O) := by push_cast; ring
      rw [this]
      exact pt_kill _ _ _ _ hk
    · show orderActionOnPoints X.i _ (orderActionOnPoints X.i _ _) = 0
      rw [← pt_mul]
      have : (1 - L.e w) ^ (n + 1) * (b₀ * m) = (L.l * z) * ((L.l ^ n * m : ℕ) : O) := by
        rw [← mul_assoc, hz]; push_cast; ring
      rw [this]
      exact pt_kill _ _ _ _ hk
  refine ⟨b₀ * m, ρ, unitAt_mul₃ L w hU (unitAt_natCast_of_not_dvd₂ L w hm), ?_⟩
  refine (tors_free hN ?_)
  rw [← Hom.comp_nsmul_id, ← Hom.comp_nsmul_id (Hom.comp ρ f₁)]
  have e1 : Hom.comp (Hom.comp ρ f₁) ((L.l ^ n * m) • Hom.id X.X) = Hom.comp (Hom.comp ρ ((L.l ^ n * m) • Hom.id Y₁.X)) f₁ := by
    rw [Hom.comp_assoc, Hom.comp_assoc, Hom.comp_nsmul_id, Hom.nsmul_id_comp]
  rw [e1, hρ]
  show Hom.comp (Hom.comp f₂ h₀) _ = _
  rw [Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc, hψ]

theorem kernelAt_sub {w : W} {X : AbelianSchemeWithAction₂ O R g} {Y : AbS R g} (f : Hom X.X Y) (T : Type) [CommRing T] [Algebra R T] (x y : X.X.P T)
    (hx : L.KernelAtPlace₂ w f T x) (hy : L.KernelAtPlace₂ w f T y) : L.KernelAtPlace₂ w f T (x - y) :=
  ⟨by rw [map_sub, hx.1, hy.1, sub_zero], primary_sub L hx.2 hy.2⟩

theorem degreeAt_of_card_kernel_points [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (hD : DegreeAtPlaceCalculus) {w : W} {X Y : AbelianSchemeWithAction₂ O Ω g} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) {d : ℕ}
    (h : Nat.card {x : X.X.P Ω // L.KernelAtPlace₂ w f Ω x} = L.l ^ d) : L.HasDegreeAtPlace w f d := by
  obtain ⟨d', hd⟩ := (hD O W L g Ω w X Y Y f hq).1
  obtain ⟨-, ψ, N, hN, hψ⟩ := hq
  have hc := FiniteSubgroupOrder.card_of_ord X.X (L.KernelAtPlace₂ w f) (L.l ^ d') N (Nat.cast_ne_zero.2 hN.ne') (kernelAt_sub L f) (fun T _ _ x hx => by
    have := congrArg (fun φ => Hom.app φ _ x) hψ
    simp only [Hom.comp_app] at this
    rw [hx.1, map_zero] at this
    refine Eq.trans ?_ this.symm
    rw [Hom.app_nsmul]
    exact congrArg _ (Subtype.ext (Category.comp_id _)).symm) hd
  rw [h] at hc
  rwa [Nat.pow_right_injective L.prime.two_le hc]

end MiddleDegreeVanishing.DivisibilityDegreeOnPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing.DivisibilityDegreeOnPoints
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints) 
open MiddleDegreeVanishing.DivisibilityDegreeOnPoints MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : LocalDataAtPlace₂ D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (p : InfiniteLevelPoint₃ D s)

theorem primary_marking_of_mem_lattice {w : D.I} {y : D.V} (h : ∃ n : ℕ, L.l ^ n • y ∈ D.Λ ∧ (1 - L.e w) ^ n • y ∈ D.Λ) :
    L.IsPrimaryPoint₂ p.toPObj.ob w (p.μ.η y) := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by rw [← map_nsmul, p.μ.ker]; exact h1, by rw [← p.μ.lin, p.μ.ker]; exact h2⟩

theorem primary_marking_iota_one (a : VLf u) : L.IsPrimaryPoint₂ p.toPObj.ob j (p.μ.η (lw.ι₁ a)) := primary_marking_of_mem_lattice p (lw.pr₁ a)
theorem primary_conj_marking_iota_two (a : VLf u) : L.IsPrimaryPoint₂ p.toPObj.ob (L.c j) (p.μ.η (lw.ι₂ a)) := primary_marking_of_mem_lattice p (lw.pr₂ a)

theorem int_zero : IsIntegralVector₄ (0 : VLf u) := fun i => by simp

theorem eta_one (a : VLf u) : p.μ.η (lw.ι₁ a) = 0 ↔ IsIntegralVector₄ a := by
  have h := lw.mem a 0 0 (zero_mem _)
  rw [map_zero, add_zero, add_zero] at h
  rw [p.μ.ker, h]
  exact ⟨fun h => h.1, fun h => ⟨h, int_zero, zero_mem _⟩⟩

theorem eta_two (a : VLf u) : p.μ.η (lw.ι₂ a) = 0 ↔ IsIntegralVector₄ a := by
  have h := lw.mem 0 a 0 (zero_mem _)
  rw [map_zero, zero_add, add_zero] at h
  rw [p.μ.ker, h]
  exact ⟨fun h => h.2.1, fun h => ⟨int_zero, h, zero_mem _⟩⟩

theorem act_add' (b : D.O) (x y : p.X.P Ω) : orderActionOnPoints p.i b (x + y) = orderActionOnPoints p.i b x + orderActionOnPoints p.i b y := map_add _ _ _
theorem act_zero' (b : D.O) : orderActionOnPoints p.i b (0 : p.X.P Ω) = 0 := map_zero _
theorem act_sub' (b : D.O) (x y : p.X.P Ω) : orderActionOnPoints p.i b (x - y) = orderActionOnPoints p.i b x - orderActionOnPoints p.i b y := map_sub _ _ _

theorem sep_pts {w w' : D.I} (hne : w' ≠ w) {b : D.O} (hU : L.IsUnitAtPlace₂ w b) (hU' : L.IsUnitAtPlace₂ w' b) {t y z : p.X.P Ω}
    (ht : L.IsPrimaryPoint₂ p.toPObj.ob w t) (hy : L.IsPrimaryPoint₂ p.toPObj.ob w' y) (hz : orderActionOnPoints p.i b z = 0) (e : t = y + z) : t = 0 ∧ y = 0 := by
  have h1 : orderActionOnPoints p.i b t = orderActionOnPoints p.i b y := by rw [e, act_add', hz, add_zero]
  have h2 : orderActionOnPoints p.i b y = 0 := by
    refine eq_zero_of_primary_add_add_eq_zero L (Ne.symm hne) (Ne.symm hne) (primary_actP_of_primary L b hy) (primary_sub L (primary_zero₂ L w) (primary_actP_of_primary L b ht)) (primary_zero₂ L w) ?_
    rw [h1, zero_sub, add_zero, add_neg_cancel]
  have h3 := primary_eq_zero_of_unitAt_actP L hU' hy h2
  exact ⟨primary_eq_zero_of_unitAt_actP L hU ht (h1.trans h2), h3⟩

theorem split {x : p.X.P Ω} {n : ℕ} (hn : 0 < n) (hx : n • x = 0) : ∃ a b z, z ∈ lw.Vo ∧
    x = p.μ.η (lw.ι₁ a) + p.μ.η (lw.ι₂ b) + p.μ.η z := by
  obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  exact ⟨a, b, z, hz, by rw [map_add, map_add]⟩

theorem torsion_of_primary {w : D.I} {x : p.X.P Ω} (h : L.IsPrimaryPoint₂ p.toPObj.ob w x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n, h1, -⟩ := h
  exact ⟨L.l ^ n, pow_pos L.prime.pos n, h1⟩

theorem ker_act {b : D.O} {z : D.V} (h : b • z ∈ D.Λ) : orderActionOnPoints p.i b (p.μ.η z) = 0 := by
  rw [← p.μ.lin, p.μ.ker]; exact h

theorem char_one {x : p.X.P Ω} (h : L.IsPrimaryPoint₂ p.toPObj.ob j x) : ∃ a, x = p.μ.η (lw.ι₁ a) := by
  obtain ⟨n, hn, hx⟩ := torsion_of_primary p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  refine ⟨a, ?_⟩
  have := (sep_pts p (L.c_ne j) h1 h2 (primary_sub L h (primary_marking_iota_one lw p a)) (primary_conj_marking_iota_two lw p b) (ker_act p h3)
    (by rw [e]; abel)).1
  exact sub_eq_zero.1 this

theorem char_two {x : p.X.P Ω} (h : L.IsPrimaryPoint₂ p.toPObj.ob (L.c j) x) : ∃ a, x = p.μ.η (lw.ι₂ a) := by
  obtain ⟨n, hn, hx⟩ := torsion_of_primary p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  refine ⟨b, ?_⟩
  have := (sep_pts p (L.c_ne j).symm h2 h1 (primary_sub L h (primary_conj_marking_iota_two lw p b)) (primary_marking_iota_one lw p a) (ker_act p h3)
    (by rw [e]; abel)).1
  exact sub_eq_zero.1 this

theorem char_off {w : D.I} (h₁ : w ≠ j) (h₂ : w ≠ L.c j) {x : p.X.P Ω} (h : L.IsPrimaryPoint₂ p.toPObj.ob w x) :
    ∃ z ∈ lw.Vo, x = p.μ.η z := by
  obtain ⟨n, hn, hx⟩ := torsion_of_primary p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  have e1 : orderActionOnPoints p.i c x = orderActionOnPoints p.i c (p.μ.η (lw.ι₁ a)) + orderActionOnPoints p.i c (p.μ.η (lw.ι₂ b)) := by
    rw [e, act_add', act_add', ker_act p h3, add_zero]
  have hw := primary_sub L (primary_zero₂ L w) (primary_actP_of_primary L c h)
  have k1 : p.μ.η (lw.ι₁ a) = 0 := primary_eq_zero_of_unitAt_actP L h1 (primary_marking_iota_one lw p a)
    (eq_zero_of_primary_add_add_eq_zero L (L.c_ne j) h₁ (primary_actP_of_primary L c (primary_marking_iota_one lw p a)) (primary_actP_of_primary L c (primary_conj_marking_iota_two lw p b)) hw (by rw [e1]; abel))
  have k2 : p.μ.η (lw.ι₂ b) = 0 := primary_eq_zero_of_unitAt_actP L h2 (primary_conj_marking_iota_two lw p b)
    (eq_zero_of_primary_add_add_eq_zero L (L.c_ne j).symm h₂ (primary_actP_of_primary L c (primary_conj_marking_iota_two lw p b)) (primary_actP_of_primary L c (primary_marking_iota_one lw p a)) hw (by rw [e1]; abel))
  exact ⟨z, hz, by rw [e, k1, k2, zero_add, zero_add]⟩

end MiddleDegreeVanishing.DivisibilityDegreeOnPoints
end
end
end
section
open IsDedekindDomain NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.ValuationRingMatrices
open UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem irr_of_v {ϖ : LocalIntegerRing u} (h : Valued.v (co u ϖ) = WithZero.exp (-1 : ℤ)) : Irreducible ϖ := by
  have ne1 : Valued.v (co u ϖ) ≠ 1 := by
    rw [h]; intro e
    have := WithZero.exp_injective (e.trans WithZero.exp_zero.symm)
    omega
  refine ⟨fun hu => ne1 ((isUnit_iff_v _).1 hu), fun a b e => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have lt : ∀ y : LocalIntegerRing u, ¬ IsUnit y → Valued.v (co u y) ≤ WithZero.exp (-1 : ℤ) := fun y hy =>
    le_exp_neg_one (lt_of_le_of_ne (int_co y) fun e => hy ((isUnit_iff_v _).2 e))
  have h2 : Valued.v (co u ϖ) = Valued.v (co u a) * Valued.v (co u b) := by rw [e, map_mul, map_mul]
  have h3 : Valued.v (co u ϖ) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := by
    rw [h2]
    exact mul_le_mul' (lt a hc.1) (lt b hc.2)
  rw [h, ← WithZero.exp_add, WithZero.exp_le_exp] at h3
  omega

theorem assoc_of_v {a ϖ : LocalIntegerRing u} (hϖ : Valued.v (co u ϖ) = WithZero.exp (-1 : ℤ)) (n : ℕ)
    (h : Valued.v (co u a) = WithZero.exp (-(n : ℤ))) : Associated a (ϖ ^ n) := by
  have ha : a ≠ 0 := fun e => by
    rw [e, map_zero, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  obtain ⟨m, c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha (irr_of_v hϖ)
  have hc1 : Valued.v (co u ((c : (LocalIntegerRing u)ˣ) : LocalIntegerRing u)) = 1 := (isUnit_iff_v _).1 c.isUnit
  have h2 : Valued.v (co u a) * Valued.v (co u ((c : (LocalIntegerRing u)ˣ) : LocalIntegerRing u)) = Valued.v (co u ϖ) ^ m := by
    rw [← map_mul, ← map_mul, hc, map_pow, map_pow]
  rw [hc1, mul_one, h, hϖ, ← WithZero.exp_nsmul] at h2
  have h3 := WithZero.exp_injective h2
  have h4 : n = m := by simp at h3; omega
  rw [h4]
  exact ⟨c, hc⟩

theorem count {Q : Type} [AddCommGroup Q] {l : ℕ} (hd : DegOne u l) (sg : VLf u →+ Q) (hs : ∀ y, sg y = 0 ↔ IsIntegralVector₄ y)
    (A B : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)) (hA : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ A) (hAB : A * B = 1) (hBA : B * A = 1) (n : ℕ)
    (hv : Valued.v A.det = WithZero.exp (-(n : ℤ))) (S₁ : Q → Prop) (h1 : ∀ y, IsIntegralVector₄ (A *ᵥ y) → S₁ (sg y))
    (h2 : ∀ x, S₁ x → ∃ y, IsIntegralVector₄ (A *ᵥ y) ∧ sg y = x) : Nat.card {x // S₁ x} = l ^ n := by
  let AO := integralLiftMatrix A
  have hAO : AO.map (co u) = A := co_integralLiftMatrix hA
  have hdet : co u AO.det = A.det := by
    have := RingHom.map_det (co u) AO
    rw [RingHom.mapMatrix_apply, hAO] at this
    exact this
  have hd0 : AO.det ≠ 0 := fun e => by
    rw [e, map_zero] at hdet
    rw [← hdet, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have hlin : ∀ z : Fin 4 → LocalIntegerRing u, co u ∘ (AO *ᵥ z) = A *ᵥ (co u ∘ z) := fun z => by
    rw [← mulVec_co, hAO]
  let F := Fin 4 → LocalIntegerRing u
  let Rg : AddSubgroup F := (LinearMap.range (Matrix.toLin' AO)).toAddSubgroup
  let G' : F →+ Q := AddMonoidHom.mk' (fun Z => sg (B *ᵥ (co u ∘ Z))) fun a b => by
    rw [← map_add, ← Matrix.mulVec_add]
    congr 2
  have hcoI : ∀ Z : F, IsIntegralVector₄ (co u ∘ Z) := fun Z i => int_co (Z i)
  have hker : G'.ker = Rg := by
    ext Z
    rw [AddMonoidHom.mem_ker]
    show sg (B *ᵥ (co u ∘ Z)) = 0 ↔ _
    rw [hs]
    constructor
    · intro hi
      refine ⟨integralLiftVector (B *ᵥ (co u ∘ Z)), ?_⟩
      have k : co u ∘ (AO *ᵥ integralLiftVector (B *ᵥ (co u ∘ Z))) = co u ∘ Z := by
        rw [hlin, co_comp_toOv hi, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      funext i
      exact Subtype.ext (congrFun k i)
    · rintro ⟨z, rfl⟩
      have k : co u ∘ (Matrix.toLin' AO z) = A *ᵥ (co u ∘ z) := hlin z
      rw [k, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      exact hcoI z
  have hrange : ∀ x, x ∈ G'.range ↔ S₁ x := fun x => by
    constructor
    · rintro ⟨Z, rfl⟩
      refine h1 _ ?_
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      exact hcoI Z
    · intro hx
      obtain ⟨y, hy, rfl⟩ := h2 x hx
      refine ⟨integralLiftVector (A *ᵥ y), ?_⟩
      show sg (B *ᵥ (co u ∘ integralLiftVector (A *ᵥ y))) = _
      rw [co_comp_toOv hy, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hinj : Function.Injective (Matrix.toLin' AO) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Matrix.eq_zero_of_mulVec_eq_zero hd0 hz
  have hlv : Valued.v (co u ((l : LocalIntegerRing u))) = WithZero.exp (-1 : ℤ) := by
    rw [map_natCast]; exact hd.2
  have hidx := LinearMap.index_range_eq_card_residueField_pow_of_associated_det_pow (LocalIntegerRing u) F (Matrix.toLin' AO) hinj
    (l : LocalIntegerRing u) (irr_of_v hlv) n (by
      rw [LinearMap.det_toLin']
      exact assoc_of_v hlv n (by rw [hdet]; exact hv))
  have hk : Nat.card (kw u) = l := by rw [Nat.card_eq_fintype_card, card_residueField_eq]; exact hd.1
  have e1 : Nat.card {x // S₁ x} = Nat.card G'.range := Nat.card_congr (Equiv.subtypeEquivRight fun x => (hrange x).symm)
  have e2 : Nat.card G'.range = Nat.card (F ⧸ G'.ker) := (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange G').toEquiv).symm
  rw [e1, e2, hker]
  rw [← hk]
  exact hidx

end MiddleDegreeVanishing.ValuationRingMatrices

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.ValuationRingMatrices
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS (Hom)
open MiddleDegreeVanishing.DivisibilityDegreeOnPoints MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : LocalDataAtPlace₂ D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

def matOne (l r : ℕ) (δ : LocalGL4 u) : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u) := ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • δ⁻¹.val
def matTwo (l r : ℕ) (δ : LocalGL4 u) : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u) := ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • (δ.val)ᵀ

theorem nat_smul (l r : ℕ) (a : VLf u) : (l ^ r) • a = ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • a := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u)]
  push_cast
  rfl

theorem inv_t (δ : LocalGL4 u) : (δ⁻¹.val)ᵀ * (δ.val)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
theorem inv_t' (δ : LocalGL4 u) : (δ.val)ᵀ * (δ⁻¹.val)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

variable {r : ℕ} {δ : LocalGL4 u} {p p' : InfiniteLevelPoint₃ D s} {φ : Hom p.X p'.X}

theorem app_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (v : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₁ v)) = p'.μ.η (lw.ι₁ (matOne L.l r δ *ᵥ v)) := by
  have h := hφ (lw.ι₁ (δ⁻¹.val *ᵥ v))
  rw [lw.inc₁, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, ← map_nsmul, nat_smul] at h
  rw [h, matOne, Matrix.smul_mulVec]

theorem app_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (v : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₂ v)) = p'.μ.η (lw.ι₂ (matTwo L.l r δ *ᵥ v)) := by
  have h := hφ (lw.ι₂ ((δ.val)ᵀ *ᵥ v))
  rw [lw.inc₂, Matrix.mulVec_mulVec, inv_t, Matrix.one_mulVec, ← map_nsmul, nat_smul] at h
  rw [h, matTwo, Matrix.smul_mulVec]

theorem app_off (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) {z : D.V} (hz : z ∈ lw.Vo) :
    Hom.app φ _ (p.μ.η z) = p'.μ.η (L.l ^ r • z) := by
  have h := hφ z
  rwa [lw.inc₀ δ z hz] at h

theorem int_one {l : ℕ} (h : IsBoundedDenominator₂ l r δ) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (matOne l r δ) := fun a b => h.2 a b
theorem int_two {l : ℕ} (h : IsBoundedDenominator₂ l r δ) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (matTwo l r δ) := fun a b => h.1 b a

theorem isBoundedDenominator_inv₂ {l : ℕ} (h : IsBoundedDenominator₂ l r δ) : IsBoundedDenominator₂ l r δ⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem pow_smul_inv_smul_mem_lattice₂ (hb : IsBoundedDenominator₂ L.l r δ) {y : D.V} (hy : y ∈ D.Λ) : L.l ^ r • (lw.inc δ)⁻¹ • y ∈ D.Λ := by
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  obtain ⟨ha, hb', hz'⟩ := (lw.mem a b z hz).1 hy
  have e : lw.inc δ⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (δ⁻¹.val *ᵥ a) + lw.ι₂ ((δ.val)ᵀ *ᵥ b) + z := by
    rw [smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ _ z hz, inv_inv]
  rw [← map_inv, e, smul_add, smul_add, ← map_nsmul, ← map_nsmul, nat_smul, nat_smul, ← Matrix.smul_mulVec,
    ← Matrix.smul_mulVec]
  exact (lw.mem _ _ _ (nsmul_mem hz _)).2 ⟨UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (int_one hb) ha |>.1, UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (int_two hb) hb' |>.1,
    nsmul_mem hz' _⟩

theorem mat_inv {M M' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {c : DefiniteUnitaryGroup.Ew E u} (hc : c ≠ 0) (h : M * M' = 1) :
    (c • M) * (c⁻¹ • M') = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem mat_inv' {M M' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {c : DefiniteUnitaryGroup.Ew E u} (hc : c ≠ 0) (h : M * M' = 1) :
    (c⁻¹ • M) * (c • M') = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem l_ne {l : ℕ} (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ^ r ≠ 0 := by
  refine pow_ne_zero _ fun e => ?_
  have := hd.2
  rw [e, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem det_le (M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)) (hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M) : Valued.v M.det ≤ 1 := by
  have := RingHom.map_det (UnitarySimilitudeShimura.CC.co u) (UnitarySimilitudeShimura.CC.integralLiftMatrix M)
  rw [RingHom.mapMatrix_apply, UnitarySimilitudeShimura.CC.co_integralLiftMatrix hM] at this
  rw [← this]
  exact UnitarySimilitudeShimura.CC.int_co _

theorem pts_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (a : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₁ a)) = 0 ↔ IsIntegralVector₄ (matOne L.l r δ *ᵥ a) := by
  rw [app_one lw hφ, eta_one]
theorem pts_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (a : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₂ a)) = 0 ↔ IsIntegralVector₄ (matTwo L.l r δ *ᵥ a) := by
  rw [app_two lw hφ, eta_two]

theorem card_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (hb : IsBoundedDenominator₂ L.l r δ) {a : ℕ}
    (ha : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    Nat.card {x : p.X.P Ω // L.KernelAtPlace₂ j (X := p.toPObj.ob) φ Ω x} = L.l ^ a := by
  refine ValuationRingMatrices.count lw.deg (p.μ.η.comp lw.ι₁) (eta_one lw p) (matOne L.l r δ) _ (int_one hb)
    (mat_inv (l_ne lw.deg) (Units.inv_mul δ)) (mat_inv' (l_ne lw.deg) (Units.mul_inv δ)) a ?_ _
    (fun y hy => ⟨(pts_one lw hφ y).2 hy, primary_marking_iota_one lw p y⟩) fun x hx => ?_
  · rw [matOne, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r 4]; exact ha
  · obtain ⟨b, rfl⟩ := char_one lw p hx.2
    exact ⟨b, (pts_one lw hφ b).1 hx.1, rfl⟩

theorem card_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (hb : IsBoundedDenominator₂ L.l r δ) {a : ℕ}
    (ha : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    Nat.card {x : p.X.P Ω // L.KernelAtPlace₂ (L.c j) (X := p.toPObj.ob) φ Ω x} = L.l ^ (8 * r - a) := by
  have hdet : Valued.v (matTwo L.l r δ).det * WithZero.exp (-(a : ℤ)) = WithZero.exp (-(8 * r : ℤ)) := by
    have h1 : δ.val.det * δ⁻¹.val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    rw [← ha, matTwo, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, ← map_mul, ← pow_mul]
    have h2 : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (r * 4) * δ.val.det * ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ⁻¹.val.det)) =
        (L.l : DefiniteUnitaryGroup.Ew E u) ^ (8 * r) := by
      rw [show 8 * r = r * 4 + 4 * r by ring, pow_add]
      linear_combination ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (r * 4) * (L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r)) * h1
    rw [h2, map_pow, lw.deg.2, ← WithZero.exp_nsmul]
    congr 1
    simp
  have hle := det_le _ (int_two hb)
  have hz : Valued.v (matTwo L.l r δ).det ≠ 0 := fun e => by
    rw [e, zero_mul] at hdet
    exact WithZero.exp_ne_zero hdet.symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (matTwo L.l r δ).det = WithZero.exp m := ⟨_, (WithZero.exp_log hz).symm⟩
  rw [hm, ← WithZero.exp_add] at hdet
  have h3 := WithZero.exp_injective hdet
  rw [hm, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  have h4 : ((8 * r - a : ℕ) : ℤ) = -m := by omega
  refine ValuationRingMatrices.count lw.deg (p.μ.η.comp lw.ι₂) (eta_two lw p) (matTwo L.l r δ) _ (int_two hb)
    (mat_inv (l_ne lw.deg) (inv_t' δ)) (mat_inv' (l_ne lw.deg) (inv_t δ)) _ ?_ _
    (fun y hy => ⟨(pts_two lw hφ y).2 hy, primary_conj_marking_iota_two lw p y⟩) fun x hx => ?_
  · rw [h4, hm, neg_neg]
  · obtain ⟨b, rfl⟩ := char_two lw p hx.2
    exact ⟨b, (pts_two lw hφ b).1 hx.1, rfl⟩

end MiddleDegreeVanishing.ValuationRingMatrices
end
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.ReductionTwistIsomorphism
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS (Hom)
open MiddleDegreeVanishing.DivisibilityDegreeOnPoints MiddleDegreeVanishing.ValuationRingMatrices MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : LocalDataAtPlace₂ D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem app_mul' {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction₂ D.O R g) (r : ℕ) {S : _root_.UnitaryShimuraModels.SmallScheme₄} {t : S ⟶ _root_.UnitaryShimuraModels.Sp R} (x : X.X.Pt t) :
    Hom.app (L.mul X r) _ x = L.l ^ r • x := by
  rw [Hom.app_nsmul]
  exact congrArg _ (Subtype.ext (Category.comp_id _))

theorem smul_nat (a : D.G) (n : ℕ) (y : D.V) : a • n • y = n • a • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V a) n y

variable [IsAlgClosed Ω] [CharZero Ω] {r : ℕ} {δ : LocalGL4 u} {p p' : InfiniteLevelPoint₃ D s} {φ : Hom p.X p'.X}

theorem hom_eq {g' : ℕ} {Y : AbS Ω g'} (a : D.G) {f f' : Hom p.X Y} (h : ∀ y, Hom.app f _ (p.μ.η (a • y)) = Hom.app f' _ (p.μ.η (a • y))) :
    f = f' :=
  _root_.UnitaryShimuraModels.HeckeRelationCalculus.ptDet _root_.UnitaryShimuraModels.rigid_holds₂ f f' fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have := h (a⁻¹ • y)
    rwa [smul_inv_smul] at this

theorem red_of (K : LocalIsogenyCalculus₂) (rc : RelCalc) (hrel : Rel (lw.inc δ) p p') (hb : IsBoundedDenominator₂ L.l r δ)
    (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) :
    IsRed L j r δ (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl (p.μ.η.comp lw.ι₁) (p.μ.η.comp lw.ι₂)
      (p'.μ.η.comp lw.ι₁) (p'.μ.η.comp lw.ι₂) φ := by
  obtain ⟨-, -, r3, -, r5, -⟩ := rc k D Ω s
  have hl : 0 < L.l ^ r := pow_pos L.prime.pos r
  obtain ⟨φ₀, l₀, q₀, e₀, c₀⟩ := r5 (lw.inc δ) p p' (L.l ^ r) hrel hl fun y hy => pow_smul_inv_smul_mem_lattice₂ lw hb hy
  obtain rfl : φ₀ = φ := hom_eq (lw.inc δ) fun y => by rw [e₀, hφ]
  obtain ⟨φ₁, -, -, e₁, -⟩ := r5 (lw.inc δ)⁻¹ p' p (L.l ^ r) (r3 _ p p' hrel) hl fun y hy => by
    have := pow_smul_inv_smul_mem_lattice₂ lw (isBoundedDenominator_inv₂ hb) hy
    rwa [map_inv] at this
  have hq : IsLinearWithQuasiInverse (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ₀ := ⟨l₀, q₀⟩
  have hmq : ∀ t, IsLinearWithQuasiInverse (X := p.toPObj.ob) (Y := p.toPObj.ob) (L.mul p.toPObj.ob t) := fun t =>
    ⟨IsogenyAtPlaceCancellation.mul_lin L _ t, OrderActionQuasiInverse.quasiInverse_nsmul_id (pow_pos L.prime.pos t)⟩
  have qi : Hom.comp φ₁ φ₀ = L.mul p.toPObj.ob (2 * r) := hom_eq (lw.inc δ) fun y => by
    rw [Hom.comp_app, e₀]
    have h := e₁ (lw.inc δ • L.l ^ r • y)
    rw [inv_smul_smul] at h
    rw [h, app_mul', smul_nat, ← mul_smul, ← pow_add, ← two_mul, map_nsmul]
  have hm : Mult p.toPObj.cl p'.toPObj.cl φ₀ (L.l ^ (2 * r)) := by
    have h := c₀ 1 (L.l ^ (2 * r)) 1 ⟨AddEquiv.refl _, fun y y' => by rw [lw.sim, one_smul]; rfl⟩ one_pos one_pos
      (by push_cast; ring)
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₀ p'.inv p.inv] at h
    intro T t x y
    have := h T t x y
    rwa [one_smul] at this
  refine ⟨⟨l₀, ⟨φ₁, qi⟩, hm, fun w h₁ h₂ => ?_⟩, fun y => ?_, fun y => ?_, fun hi => ?_, fun hi => ?_, fun a ha => ?_⟩
  · have o1 : ∀ x : p.X.P Ω, L.IsPrimaryPoint₂ p.toPObj.ob w x → (Hom.app φ₀ _ x = 0 ↔ L.l ^ r • x = 0) := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := char_off lw p h₁ h₂ hx
      rw [app_off lw e₀ hz, p'.μ.ker, ← map_nsmul, p.μ.ker]
    exact ⟨dividesAt_of_kernel_points L hq fun x hx => by rw [app_mul']; exact (o1 x hx.2).1 hx.1,
      dividesAt_of_kernel_points L (hmq r) fun x hx => (o1 x hx.2).2 (by rw [← app_mul' (L := L)]; exact hx.1)⟩
  · show Hom.app φ₀ _ (p.μ.η (lw.ι₁ (δ.val *ᵥ y))) = L.l ^ r • p'.μ.η (lw.ι₁ y)
    rw [← lw.inc₁, e₀, map_nsmul]
  · show Hom.app φ₀ _ (p.μ.η (lw.ι₂ ((δ⁻¹.val)ᵀ *ᵥ y))) = L.l ^ r • p'.μ.η (lw.ι₂ y)
    rw [← lw.inc₂, e₀, map_nsmul]
  · refine dividesAt_of_kernel_points L hq fun x hx => ?_
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    have hi' := (pts_one lw e₀ a).1 hx.1
    have e : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ r) • a = δ.val *ᵥ (matOne L.l r δ *ᵥ a) := by
      rw [matOne, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [app_mul', ← map_nsmul, ← map_nsmul, nat_smul, eta_one, e]
    exact (UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (fun a b => hi a b) hi').1
  · refine dividesAt_of_kernel_points L hq fun x hx => ?_
    obtain ⟨a, rfl⟩ := char_two lw p hx.2
    have hi' := (pts_two lw e₀ a).1 hx.1
    have e : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ r) • a = (δ⁻¹.val)ᵀ *ᵥ (matTwo L.l r δ *ᵥ a) := by
      rw [matTwo, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, inv_t, Matrix.one_mulVec]
    rw [app_mul', ← map_nsmul, ← map_nsmul, nat_smul, eta_two, e]
    exact (UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (fun a b => hi b a) hi').1
  · exact ⟨degreeAt_of_card_kernel_points L K.dg hq (card_one lw e₀ hb ha), degreeAt_of_card_kernel_points L K.dg hq (card_two lw e₀ hb ha)⟩

end MiddleDegreeVanishing.ReductionTwistIsomorphism
namespace MiddleDegreeVanishing.SG

theorem isogO_of_calculus (K : LocalIsogenyCalculus₂) (rc : RelCalc) : IsogenyOfLocalElementCharZero := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s p p' δ r hrel hb
  obtain ⟨φ₀, l₀, -, e₀, -⟩ := (rc k D Ω s).2.2.2.2.1 (lw.inc δ) p p' (L.l ^ r) hrel (pow_pos L.prime.pos r)
    fun y hy => ValuationRingMatrices.pow_smul_inv_smul_mem_lattice₂ lw hb hy
  exact ⟨⟨φ₀, l₀, e₀⟩, fun φ hφ => ReductionTwistIsomorphism.red_of lw K rc hrel hb hφ⟩

end MiddleDegreeVanishing.SG

set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
namespace SG.ReductionTwistIsomorphism
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
open MiddleDegreeVanishing.SG.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}
variable [IsAlgClosed Ω] [CharZero Ω]

theorem twist_of_iso (po : PolOf) {p p' : InfiniteLevelPoint₃ D s} (α : Hom p.X p'.X) [hi : IsIso (Hom.m α)] (l : IsOrderLinearHom p.i p'.i α)
    (hc : Mult p.toPObj.cl p'.toPObj.cl α 1) :
    ∃ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  have q : pbc (Hom.m α) (cl p'.L p'.inv) = cl p.L p.inv :=
    (lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 ((po k D 1 Ω).2.2.1 p.toPObj p'.toPObj α hi l hc).2.2
  have q' : cl _ (invertible_tensorPower p.inv 1) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) 1) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, MiddleDegreeVanishing.SG.Lvc.eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, MiddleDegreeVanishing.SG.Lvc.eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm one_pos ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  exact ⟨δ, d1, fun y => (hA _ _).1 (d2 y).symm⟩

end SG.ReductionTwistIsomorphism
end
end MiddleDegreeVanishing
end
end
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.IntegralLatticeExistence
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS (Hom)
open MiddleDegreeVanishing.DivisibilityDegreeOnPoints MiddleDegreeVanishing.ValuationRingMatrices MiddleDegreeVanishing.SG UnitarySimilitudeShimura.CC
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E}

theorem toIntegralVector_add₂ {x y : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : integralLiftVector (x + y) = integralLiftVector x + integralLiftVector y := by
  have e : x + y = co u ∘ (integralLiftVector x + integralLiftVector y) := by
    funext i
    have h1 := congrFun (co_comp_toOv hx) i
    have h2 := congrFun (co_comp_toOv hy) i
    simp only [Function.comp, Pi.add_apply, map_add] at h1 h2 ⊢
    rw [h1, h2]
  rw [e, toOv_co_comp]

theorem int_add {x y : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : MiddleDegreeVanishing.IsIntegralVector₄ (x + y) := fun i =>
  (Valued.v.map_add _ _).trans (max_le (hx i) (hy i))

theorem redV_add {x y : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : residueVector₂ (x + y) = residueVector₂ x + residueVector₂ y := by
  funext i
  simp only [residueVector₂, toIntegralVector_add₂ hx hy, Pi.add_apply, map_add]

theorem int_neg {x : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) : MiddleDegreeVanishing.IsIntegralVector₄ (-x) := fun i => by
  rw [Pi.neg_apply, Valuation.map_neg]; exact hx i

theorem int_nsmul {x : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (n : ℕ) : MiddleDegreeVanishing.IsIntegralVector₄ (n • x) := by
  induction n with
  | zero => rw [zero_nsmul]; exact int_zero
  | succ n ih => rw [succ_nsmul]; exact int_add ih hx

theorem redV_zero : residueVector₂ (0 : VLf u) = 0 := by
  have := redV_add (int_zero (u := u)) int_zero
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem redV_nsmul {x : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (n : ℕ) : residueVector₂ (n • x) = n • residueVector₂ x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact redV_zero
  | succ n ih => rw [succ_nsmul, succ_nsmul, redV_add (int_nsmul hx n) hx, ih]

theorem int_sub {x y : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : MiddleDegreeVanishing.IsIntegralVector₄ (x - y) := by
  rw [sub_eq_add_neg]; exact int_add hx (int_neg hy)

theorem redV_sub {x y : VLf u} (hx : MiddleDegreeVanishing.IsIntegralVector₄ x) (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : residueVector₂ (x - y) = residueVector₂ x - residueVector₂ y := by
  have e := redV_add (int_sub hx hy) hy
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem card_fib {T A B : Type*} (f : T → A) (g : T → B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Nat.card A = Nat.card B := by
  have e : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine Nat.card_congr (Equiv.ofBijective (fun a => g (Function.surjInv hf a)) ⟨fun a b hab => ?_, fun b => ?_⟩)
  · rw [← e a, ← e b]; exact (h _ _).2 hab
  · obtain ⟨t, rfl⟩ := hg b
    exact ⟨f t, (h _ _).1 (e _)⟩

variable (lw : LocalDataAtPlace₂ D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint₃ D s} (φ : Hom p.X p'.X)

def DivPrimeMemKernel (y : VLf u) : Prop := Hom.app φ _ (p.μ.η (lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y))) = 0

include lw in
theorem l_ne' : (L.l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by
  have := l_ne (r := 1) lw.deg
  rwa [pow_one] at this

include lw in
theorem nat_inv (y : VLf u) : L.l • ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), smul_smul, mul_inv_cancel₀ (l_ne' lw), one_smul]

include lw in
theorem inv_nat (y : VLf u) : (L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • L.l • y = y := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), smul_smul, inv_mul_cancel₀ (l_ne' lw), one_smul]

theorem ker_add {a b : VLf u} (ha : DivPrimeMemKernel lw φ a) (hb : DivPrimeMemKernel lw φ b) : DivPrimeMemKernel lw φ (a + b) := by
  unfold DivPrimeMemKernel at *
  rw [smul_add, map_add, map_add, map_add, ha, hb, add_zero]

theorem ker_nsmul {a : VLf u} (ha : DivPrimeMemKernel lw φ a) (n : ℕ) : DivPrimeMemKernel lw φ (n • a) := by
  unfold DivPrimeMemKernel at *
  rw [smul_comm, map_nsmul, map_nsmul, map_nsmul, ha, smul_zero]

theorem ker_of_int {y : VLf u} (h : MiddleDegreeVanishing.IsIntegralVector₄ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) : DivPrimeMemKernel lw φ y := by
  unfold DivPrimeMemKernel
  rw [(eta_one lw p _).2 h]
  exact map_zero _

include lw in
theorem inv_int_iff {y : VLf u} (hy : MiddleDegreeVanishing.IsIntegralVector₄ y) : MiddleDegreeVanishing.IsIntegralVector₄ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) ↔ residueVector₂ y = 0 := by
  have h2 : ∀ i, y i = (L.l : DefiniteUnitaryGroup.Ew E u) * ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (l_ne' lw)]
  have hv : ∀ i, Valued.v (y i) = WithZero.exp (-1 : ℤ) * Valued.v (((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) i) := fun i => by
    conv_lhs => rw [h2 i]
    rw [map_mul, lw.deg.2]
  have h1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  constructor
  · intro h
    funext i
    refine (residueVector_apply_eq_zero_iff hy i).2 ?_
    rw [hv]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (h i)) h1
  · intro h i
    have h3 := le_exp_neg_one ((residueVector_apply_eq_zero_iff hy i).1 (congrFun h i))
    rw [hv] at h3
    refine le_of_mul_le_mul_left (a := WithZero.exp (-1 : ℤ)) ?_ (zero_lt_iff.2 WithZero.exp_ne_zero)
    rwa [mul_one]

include lw in
theorem exists_nat (c : kw u) : ∃ n : ℕ, (n : kw u) = c := by
  have hk : Fintype.card (kw u) = L.l := by rw [card_residueField_eq]; exact lw.deg.1
  let e := ZMod.ringEquivOfPrime (kw u) L.prime hk
  have : NeZero L.l := ⟨L.prime.ne_zero⟩
  exact ⟨(e.symm c).val, by rw [← map_natCast e, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]⟩

theorem exists_lat {i : ℕ} (hi : i ≤ 4) (hd : ∀ x : p.X.P Ω, L.KernelAtPlace₂ j (X := p.toPObj.ob) φ Ω x → L.l • x = 0)
    (hc : Nat.card {x : p.X.P Ω // L.KernelAtPlace₂ j (X := p.toPObj.ob) φ Ω x} = L.l ^ (4 - i)) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u 4 i, ∀ y, y ∈ UnitarySimilitudeShimura.lat u 4 δ ↔ DivPrimeMemKernel lw φ y := by
  have hint : ∀ y, DivPrimeMemKernel lw φ y → MiddleDegreeVanishing.IsIntegralVector₄ y := fun y hy => by
    have := hd _ ⟨hy, primary_marking_iota_one lw p _⟩
    rwa [← map_nsmul, ← map_nsmul, nat_inv lw, eta_one] at this
  let S : Submodule (kw u) (Fin 4 → kw u) :=
    { carrier := {t | ∃ y, DivPrimeMemKernel lw φ y ∧ residueVector₂ y = t}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, ker_add lw φ ha hb, redV_add (hint a ha) (hint b hb)⟩
      zero_mem' := ⟨0, ker_of_int lw φ (by rw [smul_zero]; exact int_zero), redV_zero⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        obtain ⟨n, rfl⟩ := exists_nat lw c
        exact ⟨n • a, ker_nsmul lw φ ha n, by rw [redV_nsmul (hint a ha), Nat.cast_smul_eq_nsmul]⟩ }
  have hcard : Nat.card {x : p.X.P Ω // L.KernelAtPlace₂ j (X := p.toPObj.ob) φ Ω x} = Nat.card S := by
    refine card_fib (T := {y // DivPrimeMemKernel lw φ y})
      (fun y => ⟨p.μ.η (lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y.1)), y.2, primary_marking_iota_one lw p _⟩) (fun y => ⟨residueVector₂ y.1, y.1, y.2, rfl⟩)
      (fun x => ?_) (fun t => ?_) fun a b => ?_
    · obtain ⟨a, ha⟩ := char_one lw p x.2.2
      refine ⟨⟨L.l • a, ?_⟩, Subtype.ext ?_⟩
      · unfold DivPrimeMemKernel
        rw [inv_nat lw, ← ha]
        exact x.2.1
      · simp only
        rw [inv_nat lw, ← ha]
    · obtain ⟨t, y, hy, rfl⟩ := t
      exact ⟨⟨y, hy⟩, rfl⟩
    · rw [Subtype.mk.injEq, Subtype.mk.injEq, ← sub_eq_zero, ← map_sub, ← map_sub, ← smul_sub, eta_one,
        inv_int_iff lw (int_sub (hint _ a.2) (hint _ b.2)), redV_sub (hint _ a.2) (hint _ b.2), sub_eq_zero]
  have hk : Nat.card (kw u) = L.l := by rw [Nat.card_eq_fintype_card, card_residueField_eq]; exact lw.deg.1
  have hS : Module.finrank (kw u) S = 4 - i := by
    have := Module.natCard_eq_pow_finrank (K := kw u) (V := S)
    rw [← hcard, hc, hk] at this
    exact (Nat.pow_right_injective L.prime.two_le this).symm
  obtain ⟨δ, hδ, hl⟩ := exists_mem_Tset_lat_eq_Lam hi S hS
  refine ⟨δ, hδ, fun y => ?_⟩
  rw [hl]
  constructor
  · rintro ⟨hy, y₀, h₀, e⟩
    have h1 := int_sub hy (hint y₀ h₀)
    have h2 := (inv_int_iff lw h1).2 (by rw [redV_sub hy (hint y₀ h₀), e, sub_self])
    have h3 := ker_add lw φ (ker_of_int lw φ h2) h₀
    rwa [sub_add_cancel] at h3
  · exact fun h => ⟨hint y h, y, h, rfl⟩

end MiddleDegreeVanishing.IntegralLatticeExistence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS (Hom)
open MiddleDegreeVanishing.DivisibilityDegreeOnPoints MiddleDegreeVanishing.ValuationRingMatrices MiddleDegreeVanishing.ReductionTwistIsomorphism MiddleDegreeVanishing.IntegralLatticeExistence

theorem typeIsogenyFromLattice_of_calculus (K : LocalIsogenyCalculus₂) (po : PolOf) (rc : RelCalc) (ac : Act) (lt : HeckeTypeLattices) : TypeIsogenyFromLattice := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s p p' φ i hdis hi hat hdv hcard
  have hq : IsLinearWithQuasiInverse (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ := IsogenyAtPlaceCancellation.quasiInverse_of_isogenyAtPlace hat
  have hd : ∀ x : p.X.P Ω, L.KernelAtPlace₂ j (X := p.toPObj.ob) φ Ω x → L.l • x = 0 := fun x hx => by
    have := (OrderActionQuasiInverse.kernelAt_le_of_dividesAt₂ L (IsogenyAtPlaceCancellation.mul_lin L p.toPObj.ob 1) hdv Ω x hx).1
    rwa [app_mul', pow_one] at this
  obtain ⟨δ, hδ, hlat⟩ := exists_lat lw φ hi hd hcard
  obtain ⟨hb, -, hdet⟩ := (lt E u L.l lw.deg).2.1 i hi δ hδ
  obtain ⟨p'', hp''⟩ := ac k D Ω s p (lw.inc δ) hdis
  obtain ⟨⟨φ'', -, e''⟩, hred⟩ := isogO_of_calculus K rc k D L j E u lw Ω s p p'' δ 1 hp'' hb
  have hR := hred φ'' e''
  have hq'' : IsLinearWithQuasiInverse (X := p.toPObj.ob) (Y := p''.toPObj.ob) φ'' := IsogenyAtPlaceCancellation.quasiInverse_of_isogenyAtPlace hR.atPlace₃
  have hmat : ∀ a : VLf u, ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1) • a = δ.val *ᵥ (matOne L.l 1 δ *ᵥ a) := fun a => by
    rw [matOne, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hnat : ∀ a : VLf u, L.l • a = ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1) • a := fun a => by
    have := nat_smul (u := u) L.l 1 a
    rwa [pow_one] at this
  have d1 : L.DividesAtPlace₂ j (X := p.toPObj.ob) (Y₁ := p''.toPObj.ob) (Y₂ := p'.toPObj.ob) φ'' φ := dividesAt_of_kernel_points L hq'' fun x hx => by
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    have h1 := (pts_one lw e'' a).1 hx.1
    have h2 := (hlat (L.l • a)).1 ⟨_, h1, by rw [hnat, hmat]⟩
    unfold DivPrimeMemKernel at h2
    rwa [inv_nat lw] at h2
  have d2 : L.DividesAtPlace₂ j (X := p.toPObj.ob) (Y₁ := p'.toPObj.ob) (Y₂ := p''.toPObj.ob) φ φ'' := dividesAt_of_kernel_points L hq fun x hx => by
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    obtain ⟨v, hv, e⟩ := (hlat (L.l • a)).2 (by unfold DivPrimeMemKernel; rw [inv_nat lw]; exact hx.1)
    refine (pts_one lw e'' a).2 ?_
    have e2 : matOne L.l 1 δ *ᵥ a = v := by
      rw [matOne, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← hnat, e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [e2]
    exact hv
  have pol : ∀ q : InfiniteLevelPoint₃ D s, IsPol q.toPObj.ob q.toPObj.cl 1 := fun q => (po k D 1 Ω).1 q.toPObj
  have hl1 : ¬ L.l ∣ 1 := fun h => L.prime.one_lt.ne' (Nat.dvd_one.1 h)
  obtain ⟨θ, iθ, lθ, mθ, eθ⟩ := (K.fw D.O D.I L D.g Ω j 1 1 p.toPObj.ob p''.toPObj.ob p'.toPObj.ob p.toPObj.cl p''.toPObj.cl
    p'.toPObj.cl φ'' φ hl1 (pol p'') (pol p')).2 hR.atPlace₃ hat (Or.inl ⟨d1, d2⟩)
  obtain ⟨a, ha, hta⟩ := ReductionTwistIsomorphism.twist_of_iso po θ lθ mθ
  have eq : ∀ y, Hom.app φ _ (p.μ.η ((lw.inc δ * a) • y)) = p'.μ.η (L.l • y) := fun y => by
    rw [mul_smul, ← eθ, Hom.comp_app, e'', pow_one, ← smul_nat, hta]
  have hcl : Nat.card {x : p.X.P Ω // L.KernelAtPlace₂ (L.c j) (X := p.toPObj.ob) φ Ω x} = L.l ^ (4 + i) := by
    have h1 := card_two lw e'' hb hdet
    rw [show 8 * 1 - (4 - i) = 4 + i by omega] at h1
    rw [← h1]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_left fun _ => ?_)
    rw [← eθ, Hom.comp_app]
    exact map_eq_zero_iff _ (_root_.UnitaryShimuraModels.Lvc.app_inj θ _)
  refine ⟨δ, hδ, a, ha, ⟨L.l, L.l ^ (2 * 1), 1, φ, L.prime.pos, pow_pos L.prime.pos _, one_pos, hat.lin, ?_, eq⟩, eq,
    hlat, ⟨hat, hdv, degreeAt_of_card_kernel_points L K.dg hq hcard, degreeAt_of_card_kernel_points L K.dg hq hcl⟩⟩
  refine (_root_.UnitaryShimuraModels.HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).2 fun T t x y => ?_
  rw [one_smul]
  exact hat.mult T t x y

end MiddleDegreeVanishing.SG
end
end
end
section
namespace MiddleDegreeVanishing.LocDone
theorem ordCM_holds : OrdinaryCMPoints₃ := ordCM_of_calculus localIsogenyCalculus_holds nilCalc
theorem isogO_holds : SG.IsogenyOfLocalElementCharZero := SG.isogO_of_calculus localIsogenyCalculus_holds SG.Done.relCalc
theorem typeIsogenyFromLattice_holds₂ : SG.TypeIsogenyFromLattice := SG.typeIsogenyFromLattice_of_calculus localIsogenyCalculus_holds polOf SG.Done.relCalc SG.Done.act latT
theorem specializationMapSurjective_holds₄ : SG.SpecializationMapOntoTorsion := SG.specializationMapSurjective_holds₂
theorem isogT_holds : SG.IsogenyReductionSameRing := SG.isogT_of_localIsogenyCalculus localIsogenyCalculus_holds polOf isogO_holds
theorem isogM_holds : SG.IsogenyReductionAlgebraicModels₂ := SG.isogM_of_isogT isogO_holds isogT_holds specializationMapSurjective_holds₄ SG.Done.object_baseChange_holds₂ localIsogenyCalculus_holds
end MiddleDegreeVanishing.LocDone
end
