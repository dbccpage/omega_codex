import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.CohomologyCounts.Counts
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Generators.Half
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
open ArtinSoluble ArtinSoluble.CA Filter Topology Module CMFieldCohomologyBounds
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

def cj (D : Setting p) (a : ↥(D.k : Subgroup (𝔾 p))) : ↥(D.k : Subgroup (𝔾 p)) :=
  ⟨complexConjugation p * a * (complexConjugation p)⁻¹, D.galois_k.conj_mem _ D.c_mem _ a.2⟩

@[simp] theorem coe_conjByComplexConjugation (a : ↥(D.k : Subgroup (𝔾 p))) : (cj D a : 𝔾 p) = complexConjugation p * a * (complexConjugation p)⁻¹ := rfl

omit [Fact p.Prime] in
theorem complexConjugation_inv_eq_self : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_right complexConjugation_sq₂

theorem conjByComplexConjugation_involutive (a : ↥(D.k : Subgroup (𝔾 p))) : cj D (cj D a) = a := Subtype.ext <| by
  simp only [coe_conjByComplexConjugation, complexConjugation_inv_eq_self]
  rw [← mul_assoc, ← mul_assoc, complexConjugation_sq₂, one_mul, mul_assoc, complexConjugation_sq₂, mul_one]

theorem conjByComplexConjugation_mul (a b : ↥(D.k : Subgroup (𝔾 p))) : cj D (a * b) = cj D a * cj D b := Subtype.ext <| by
  simp only [coe_conjByComplexConjugation, Subgroup.coe_mul]; group

theorem continuous_conjByComplexConjugation : Continuous (cj D) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem two_ne_zero' (odd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this
  exact odd h2

theorem homs_map_one {T : Set (Place p)} {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} (h : η ∈ Homs D T) : η 1 = 0 := by
  have := h.1 1 1
  rw [mul_one] at this
  linear_combination -this

theorem homs_map_inv {T : Set (Place p)} {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} (h : η ∈ Homs D T) (a) : η a⁻¹ = -η a := by
  have := h.1 a a⁻¹
  rw [mul_inv_cancel, homs_map_one h] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem comp_conjByComplexConjugation_mem_homs {T : Set (Place p)} (st : IsStable D.F T) {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} (h : η ∈ Homs D T) :
    η ∘ cj D ∈ Homs D T := by
  refine ⟨fun a b => by simp only [Function.comp, conjByComplexConjugation_mul, h.1], h.2.1.comp_continuous continuous_conjByComplexConjugation, fun w hw a ha => ?_⟩
  refine h.2.2 (complexConjugation p • w) (fun m => hw ?_) _ (by simpa using ha)
  have := st _ D.c_mem _ m
  rwa [smul_smul, complexConjugation_sq₂, one_smul] at this

def Even (D : Setting p) : Submodule (ZMod p) (↥(D.k : Subgroup (𝔾 p)) → ZMod p) where
  carrier := {η | ∀ a b : ↥(D.k : Subgroup (𝔾 p)), (b : 𝔾 p) = complexConjugation p * a * (complexConjugation p)⁻¹ → η b = η a}
  add_mem' := fun {x y} hx hy a b e => by simp only [Pi.add_apply, hx a b e, hy a b e]
  zero_mem' := fun _ _ _ => by simp
  smul_mem' := fun c {x} hx a b e => by simp [hx a b e]

def Plus (D : Setting p) (T : Set (Place p)) : Submodule (ZMod p) (↥(D.k : Subgroup (𝔾 p)) → ZMod p) := Homs D T ⊓ Even D

theorem mem_even {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} : η ∈ Even D ↔ ∀ a, η (cj D a) = η a :=
  ⟨fun h a => h a _ rfl, fun h a b e => (congrArg η (Subtype.ext e)).trans (h a)⟩

theorem mem_odd {η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p} : η ∈ Odd D ↔ ∀ a, η (cj D a) = -η a :=
  ⟨fun h a => h a _ rfl, fun h a b e => (congrArg η (Subtype.ext e)).trans (h a)⟩

theorem disjoint_plus_minus (T : Set (Place p)) : Disjoint (Plus D T) (Minus D T) := by
  rw [Submodule.disjoint_def]
  intro η h1 h2
  funext a
  have e1 := (mem_even.1 h1.2) a
  have e2 := (mem_odd.1 h2.2) a
  rw [e1] at e2
  have : (2 : ZMod p) * η a = 0 := by linear_combination e2
  exact (mul_eq_zero.1 this).resolve_left (two_ne_zero' D.K.odd)

theorem le_plus_sup_minus {T : Set (Place p)} (st : IsStable D.F T) : Homs D T ≤ Plus D T ⊔ Minus D T := by
  intro η h
  have h' := comp_conjByComplexConjugation_mem_homs st h
  have two : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ (two_ne_zero' D.K.odd)
  refine Submodule.mem_sup.2 ⟨(2 : ZMod p)⁻¹ • (η + η ∘ cj D), ⟨(Homs D T).smul_mem _ ((Homs D T).add_mem h h'), ?_⟩,
    (2 : ZMod p)⁻¹ • (η - η ∘ cj D), ⟨(Homs D T).smul_mem _ ((Homs D T).sub_mem h h'), ?_⟩, ?_⟩
  · refine mem_even.2 fun a => ?_
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp, conjByComplexConjugation_involutive, smul_eq_mul]; ring
  · refine mem_odd.2 fun a => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp, conjByComplexConjugation_involutive, smul_eq_mul]; ring
  · funext a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp, smul_eq_mul]
    linear_combination η a * two

theorem exists_values {ι : Type} [Fintype ι] {T : Set (Place p)} (e : ι → ↥(D.k : Subgroup (𝔾 p)) → ZMod p)
    (he : ∀ i, e i ∈ Homs D T) (li : LinearIndependent (ZMod p) e) (t : ι → ZMod p) :
    ∃ a : ↥(D.k : Subgroup (𝔾 p)), ∀ i, e i a = t i := by
  classical
  let W : AddSubgroup (ι → ZMod p) :=
    { carrier := Set.range fun a i => e i a
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, funext fun i => (he i).1 a b⟩
      zero_mem' := ⟨1, funext fun i => homs_map_one (he i)⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, funext fun i => homs_map_inv (he i) a⟩ }
  suffices hW : AddSubgroup.toZModSubmodule p W = ⊤ by
    have : t ∈ AddSubgroup.toZModSubmodule p W := hW ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (AddSubgroup.mem_toZModSubmodule p).1 this
    exact ⟨a, fun i => congrFun ha i⟩
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  set c : ι → ZMod p := fun i => f fun j => if i = j then 1 else 0 with hc
  have key : ∑ i, c i • e i = 0 := by
    funext a
    have h0 := hle ((AddSubgroup.mem_toZModSubmodule p).2 ⟨a, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h0
    simpa [Finset.sum_apply, mul_comm, hc] using h0
  have c0 := Fintype.linearIndependent_iff.1 li _ key
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ f]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_eq_mul, show (f fun j => if i = j then 1 else 0) = c i from rfl, c0 i, mul_zero]

theorem exists_ofSeq_values {ι : Type} [Finite ι] {T : Set (Place p)} (e : ι → ↥(D.k : Subgroup (𝔾 p)) → ZMod p)
    (he : ∀ i, e i ∈ Homs D T) (a : ↥(D.k : Subgroup (𝔾 p))) :
    ∃ s : ℕ → GQ, ∃ h : ofSeq p s ∈ D.k, ∀ i, e i ⟨ofSeq p s, h⟩ = e i a := by
  have hO : IsOpen (Subtype.val '' ⋂ i, {b : ↥(D.k : Subgroup (𝔾 p)) | e i b = 0}) :=
    D.k.isOpen.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun i => (he i).2.1.isOpen_fiber 0)
  let N : LimitField p :=
    { carrier := {x | ∃ h : x ∈ D.k, ∀ i, e i ⟨x, h⟩ = 0}
      mul_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        exact ⟨mul_mem hx hy, fun i => by have := (he i).1 ⟨x, hx⟩ ⟨y, hy⟩; rw [ex, ey, add_zero] at this; exact this⟩
      one_mem' := ⟨one_mem _, fun i => homs_map_one (he i)⟩
      inv_mem' := by
        rintro x ⟨hx, ex⟩
        exact ⟨inv_mem hx, fun i => by have := homs_map_inv (he i) ⟨x, hx⟩; rw [ex, neg_zero] at this; exact this⟩
      isOpen' := by
        convert hO using 1
        ext x
        simp only [Set.mem_image, Set.mem_iInter, Subtype.exists, exists_and_right, exists_eq_right]
        exact Iff.rfl }
  obtain ⟨s, hx, hs⟩ := N.exists_ofSeq (a : 𝔾 p)
  have hm : ofSeq p s ∈ D.k := by simpa using mul_mem a.2 hx
  refine ⟨s, hm, fun i => ?_⟩
  have := (he i).1 a ⟨_, hx⟩
  rw [hs i, add_zero] at this
  rw [← this]; congr 1; ext; simp

end ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
