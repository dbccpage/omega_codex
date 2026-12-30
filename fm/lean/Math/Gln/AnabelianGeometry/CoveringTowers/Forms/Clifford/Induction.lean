import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Expansion
import Gln.AnabelianGeometry.CoveringTowers.Forms.TypeSteps
import Gln.AnabelianGeometry.CoveringTowers.Traces.Stabilizer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix Forms

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G} {N U : Subgroup X.group}
  {θ : ArtinType p X} {x : X.group}

def inflation (A : OpenRep p θ.base) (e : X.group) : PadicAlgCl p := A.character (X.proj e)

theorem inflation_of_mem (A : OpenRep p θ.base) (hx : x ∈ θ.domain) :
    inflation A x = (A.rep ⟨X.proj x, hx⟩).trace :=
  Subtype.val_injective.extend_apply (fun γ => (A.rep γ).trace) 0 ⟨X.proj x, hx⟩

theorem inflation_eq_trace (A : OpenRep p θ.base) (e : X.group) :
    inflation A e = (extendRep A.rep.toMonoidHom (X.proj e)).trace :=
  extend_trace A.rep.toMonoidHom _

@[simp]
theorem inflation_one (A : OpenRep p θ.base) : inflation A 1 = A.dim := by simp [inflation_eq_trace]

theorem isClassFunction_inflation (A : OpenRep p θ.base) :
    IsClassFunction θ.domain X.kernel (inflation A) where
  conj h hh e := by
    simp only [inflation_eq_trace, map_mul, map_inv]
    exact trace_extendRep_conj _ (show X.proj h ∈ _ from hh) _
  mul n (hn : X.proj n = 1) e := by simp [inflation, hn]

theorem isCharacter_induced [N.Normal] (A : OpenRep p θ.base) (hN : N ≤ X.kernel)
    (hθ : θ.IsTrivialOn N) : IsCharacter ⊤ N (θ.induced (inflation A)) := by
  have : IsCharacter θ.base.toSubgroup ⊥ A.character :=
    isCharacter_extend θ.base.isOpen A.rep.toMonoidHom A.rep.continuous (by simp)
  exact (hθ.isCharacter.mul (this.comp X.proj (fun _ h => h) fun _ h => hN h)).induce θ.isOpen_domain
    (hN.trans θ.kernel_le_domain) fun e he => by rw [θ.character_of_notMem he, zero_mul]

theorem coefficient_of_mem_kernel (f : X.group → PadicAlgCl p) (hx : x ∈ X.kernel) :
    θ.coefficient f x = mean fun y : X.kernel => θ.character (y : X.group)⁻¹ * f y :=
  mean_comp_mul_right (fun y : X.kernel => θ.character (y : X.group)⁻¹ * f y) ⟨x, hx⟩

theorem character_eq_dim (hθ : θ.IsTrivialOn N) (hN : N ≤ X.kernel) (hx : x ∈ N) :
    θ.character x = θ.dim := by
  simpa using hθ.le_periods hN hx 1

variable (Θ : ArtinSystem p X) (R : ∀ i, OpenRep p (Θ.type i).base) {i : Θ.index}

theorem inducedFamily_eq_expansion (N : Subgroup X.group) :
    inducedFamily Θ R N = Θ.expansion N fun i => inflation (R i) := by
  ext e
  simp only [inducedFamily, ArtinSystem.sum, ArtinSystem.expansion, ArtinType.induced, induce, inflation,
    map_mul, map_inv]

variable (N) in
open Classical in
def deckCharacter (e : X.group) : PadicAlgCl p :=
  2 + if e ∈ N then (2 * g - 2 : PadicAlgCl p) * N.relIndex X.kernel else 0

theorem eq_deckCharacter_iff {c : PadicAlgCl p} : c = deckCharacter N x ↔
    (x ∈ N → c = 2 + (2 * g - 2) * N.relIndex X.kernel) ∧ (x ∉ N → c = 2) := by
  by_cases h : x ∈ N <;> simp [deckCharacter, h]

theorem coefficient_deckCharacter (hN : IsOpenIn N X.kernel) (hθ : θ.IsTrivialOn N) (hx : x ∈ X.kernel) :
    θ.coefficient (deckCharacter N) x =
      mean (fun y : X.kernel => θ.character (y : X.group)⁻¹) * 2 + (2 * g - 2) * θ.dim := by
  classical
  have := hN.finiteIndex X.isClosed_kernel
  rw [coefficient_of_mem_kernel _ hx, ← mean_mul_const,
    ← mean_indicator (N := N.subgroupOf X.kernel) ((2 * g - 2 : PadicAlgCl p) * θ.dim), ← mean_add]
  · refine mean_congr fun y => ?_
    by_cases hy : y.1 ∈ N <;> simp only [deckCharacter, Subgroup.mem_subgroupOf, hy, ↓reduceIte, add_zero]
    rw [character_eq_dim hθ hN.le (inv_mem hy), Subgroup.relIndex]
    ring
  · exact (θ.isLocallyConstant_character (by fun_prop)).mul (.const _)
  · exact isLocallyConstant_of_le_periods hN.isOpen fun n hn y => by simp only [mul_mem_cancel_right hn]

theorem coefficient_deckCharacter_of_nontrivial (hg : 1 ≤ g) (hN : IsOpenIn N X.kernel)
    (hθ : (Θ.type i).IsTrivialOn N) (hi : ¬ (Θ.type i).IsTrivialOn X.kernel) (hx : x ∈ X.kernel) :
    (Θ.type i).coefficient (deckCharacter N) x = ((2 * g - 2) * (Θ.type i).dim : ℕ) := by
  have := Θ.mean_character_mul_eq_zero (.refl _) (f := 1) (e := 1) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    fun h => (hi h).elim
  simp only [Pi.one_apply, one_mul, Subgroup.coe_inv] at this
  simp [coefficient_deckCharacter hN hθ hx, this, Nat.cast_sub (by omega : 2 ≤ 2 * g)]

section

variable [N.Normal] (hN : IsOpenIn N X.kernel)

include hN

theorem isClassFunction_inducedFamily : IsClassFunction ⊤ N (inducedFamily Θ R N) :=
  inducedFamily_eq_expansion Θ R N ▸ Θ.isClassFunction_expansion hN fun _ => isClassFunction_inflation _

theorem coefficient_inducedFamily (hi : (Θ.type i).IsTrivialOn N) (hx : x ∈ (Θ.type i).domain) :
    (Θ.type i).coefficient (inducedFamily Θ R N) x = inflation (R i) x := by
  rw [inducedFamily_eq_expansion, Θ.coefficient_expansion hN (fun _ => isClassFunction_inflation _) hi hx]

theorem mean_inducedFamily [U.Normal] (hle : N ≤ U) (hU : U ≤ X.kernel) (e : X.group) :
    mean (fun u : U => inducedFamily Θ R N (u * e)) = inducedFamily Θ R U e := by
  simp only [inducedFamily_eq_expansion]
  exact Θ.mean_expansion hN (fun _ => isClassFunction_inflation _) hle hU e

theorem isCharacter_inducedFamily : IsCharacter ⊤ N (inducedFamily Θ R N) := by
  rw [inducedFamily_eq_expansion, funext (Θ.expansion_eq_sum hN _)]
  exact .sum fun i hi => isCharacter_induced _ hN.le (by simpa using hi)

theorem inducedFamily_eq_deckCharacter (hg : 1 ≤ g) (hR : HasDimensions Θ R)
    (h1 : inducedFamily Θ R X.kernel 1 = 2 * g) (hx : x ∈ X.kernel) :
    inducedFamily Θ R N x = deckCharacter N x := by
  classical
  refine Θ.eq_of_coefficient_eq hN le_rfl (isClassFunction_inducedFamily Θ R hN)
    ⟨fun h _ e => ?_, fun n hn e => ?_⟩ (fun i y hy hi hd => ?_) hx
  · simp only [deckCharacter, Subgroup.Normal.mem_comm_iff ‹_› (b := h), mul_inv_cancel_left]
  · simp only [deckCharacter, N.mul_mem_cancel_left hn]
  by_cases h : (Θ.type i).IsTrivialOn X.kernel
  · have := mean_inducedFamily Θ R hN hN.le le_rfl 1
    simp only [mul_one] at this
    rw [coefficient_deckCharacter hN hi hy, coefficient_of_mem_kernel _ hy]
    simp only [fun z : X.kernel => character_eq_dim h le_rfl (inv_mem z.2), mean_const, mean_const_mul,
      this, h1]
    ring
  · rw [coefficient_deckCharacter_of_nontrivial Θ hg hN hi h hy, coefficient_inducedFamily Θ R hN hi hd,
      ← hR i h, ← inflation_one, ← (isClassFunction_inflation _).mul y hy 1, mul_one]

end

theorem exists_multiplicity_induced [CompactSpace U] (hU : U ≤ X.kernel) {χ : U →* PadicAlgCl p}
    (hχ : IsLocallyConstant χ) (hθ : θ.Contains χ) (A : OpenRep p θ.base) (hA : 0 < A.dim) :
    ∃ n : ℕ, n ≠ 0 ∧ mean (fun u : U => χ u⁻¹ * θ.induced (inflation A) (u * 1)) = n := by
  choose n hn h0 using fun h : X.group => exists_multiplicity hχ
    (m := fun u : U => extendRep θ.rep (h⁻¹ * u * h))
    (θ.isLocallyConstant_extendRep.comp_continuous (by fun_prop))
    fun a b => θ.extendRep_conj_mul (hU a.2) h b
  simp only [← θ.character_eq_trace] at hn
  obtain ⟨h, v, hv, hh⟩ := hθ
  refine ⟨∑ c : X.group ⧸ θ.domain, n c.out * A.dim, fun hs => hv (h0 h v (fun u => ?_) ?_), ?_⟩
  · obtain ⟨hu, hv⟩ := hh u
    rwa [extendRep_of_mem _ hu]
  · have := (mul_eq_zero_iff_right hA.ne').1 (Finset.sum_eq_zero_iff.1 hs h (Finset.mem_univ _))
    rw [← Nat.cast_eq_zero (R := PadicAlgCl p), ← hn] at this ⊢
    simpa only [apply_conj_out fun _ => θ.character_conj] using this
  · rw [θ.mean_mul_induced (φ := fun u => χ u⁻¹) (isClassFunction_inflation A) hU
      (hχ.comp_continuous continuous_inv)]
    simp only [mul_one, hn, inv_mul_cancel, inflation_one, Nat.cast_sum, Nat.cast_mul]

theorem not_isReducible (hU : IsOpenIn U X.kernel) {χ : U →* PadicAlgCl p} {n : ℕ}
    (hχ : IsOpen (χ.ker : Set U))
    (h : IsIrreducibleCharacter (characterStabilizer χ) n ((inducedFamily Θ R).member χ))
    (hi : (Θ.type i).Contains χ) : ¬ (R i).IsReducible := by
  classical
  rintro ⟨A, B, hA, hB, hAB⟩
  obtain ⟨r, hr, ht⟩ := h
  have := compactSpace_of_isOpenIn hU
  have hl := isLocallyConstant_of_isOpen_ker hχ
  have hφ : IsLocallyConstant fun u => χ u⁻¹ := hl.comp_continuous continuous_inv
  let N := (χ.ker.map U.subtype).normalCore
  have hN : IsOpenIn N X.kernel := ((IsOpenIn.map_subtype hχ).trans hU).normalCore
  have hNU := hN.of_le ((Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le _)) hU.le
  have hker (u : U) (hu : u.1 ∈ N) : χ u = 1 := by simpa using Subgroup.normalCore_le _ hu
  have hiN : (Θ.type i).IsTrivialOn N := by
    obtain ⟨h, v, hv, hh⟩ := hi
    refine Θ.isTrivialOn_of_mulVec hN.le h hv fun u hu => ?_
    obtain ⟨hd, hv⟩ := hh ⟨u, hNU.le hu⟩
    rw [extendRep_of_mem _ hd, hv, hker _ hu, one_smul]
  have hc {j} (hj : (Θ.type j).IsTrivialOn N) (A : OpenRep p (Θ.type j).base) :=
    (isCharacter_induced A hN.le hj).eigenspace (S := characterStabilizer χ) le_top le_top hNU.isOpen hl
      fun e he u => by
        obtain ⟨_, h⟩ := mem_characterStabilizer_iff.1 (inv_mem he)
        exact ⟨_, by simp [mul_assoc], h u⟩
  have rest := IsCharacter.sum (s := (Θ.finite_isTrivialOn hN).toFinset.erase i) fun j hj =>
    hc (by simpa using Finset.mem_of_mem_erase hj) (R j)
  have key := (hc hiN A).eq_zero_or_eq_zero ((hc hiN B).add rest) r.toMonoidHom hr fun e => by
    refine .trans ?_ (ht e)
    rw [Family.member, (isClassFunction_inducedFamily Θ R hN).eigenspaceTrace_eq hNU hker,
      inducedFamily_eq_expansion, Θ.mean_mul_expansion hN (fun _ => isClassFunction_inflation _) hNU hφ,
      ← Finset.add_sum_erase _ _ ((Θ.finite_isTrivialOn hN).mem_toFinset.2 hiN), Pi.add_apply, ← add_assoc,
      add_left_inj]
    simp only [(Θ.type i).mean_mul_induced (isClassFunction_inflation _) hU.le hφ]
    simp only [inflation, hAB, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  obtain ⟨a, ha, ha'⟩ := exists_multiplicity_induced hU.le hl hi A hA
  obtain ⟨b, hb, hb'⟩ := exists_multiplicity_induced hU.le hl hi B hB
  obtain ⟨c, C, -, hC⟩ := rest.exists_rep
  have hc' := hC 1
  rw [map_one, trace_one, Subgroup.coe_one] at hc'
  rw [Pi.add_apply, ha', hb', hc'] at key
  norm_cast at key
  omega

end MainClauses.AnabelianReciprocity.Tower.Clifford
