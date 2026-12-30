import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.GaloisAction

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable {K : Type} [Field K]

namespace In

variable (I : In K)

def levelImage₂ (_h3 : I.O3) (n : ℕ) : Subring I.UnionResidueField where
  carrier := {x | ∃ ta ∈ I.DF n, ∃ hta : ta ∈ I.UnionSubring, Ideal.Quotient.mk I.mm ⟨ta, hta⟩ = x}
  one_mem' := ⟨1, (I.DF n).one_mem, I.UnionSubring.one_mem, rfl⟩
  zero_mem' := ⟨0, (I.DF n).zero_mem, I.UnionSubring.zero_mem, map_zero (Ideal.Quotient.mk I.mm)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, ha', rfl⟩ ⟨b, hb, hb', rfl⟩
    exact ⟨a + b, (I.DF n).add_mem ha hb, I.UnionSubring.add_mem ha' hb', by rw [← map_add]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, ha', rfl⟩ ⟨b, hb, hb', rfl⟩
    exact ⟨a * b, (I.DF n).mul_mem ha hb, I.UnionSubring.mul_mem ha' hb', by rw [← map_mul]; rfl⟩
  neg_mem' := by
    rintro _ ⟨a, ha, ha', rfl⟩
    exact ⟨-a, (I.DF n).neg_mem ha, I.UnionSubring.neg_mem ha', by rw [← map_neg]; rfl⟩

theorem inv_mem_levelImage (h2 : I.O2) (h3 : I.O3) (h : I.mm.IsMaximal) (n : ℕ) :
    letI := I.residueFieldStructure h
    ∀ x ∈ I.levelImage₂ h3 n, x⁻¹ ∈ I.levelImage₂ h3 n := by
  let _ := I.residueFieldStructure h
  rintro _ ⟨a, ha, ha', rfl⟩
  have hi : (fun u => (a u)⁻¹) ∈ I.DF n := h3.2.1 n a ha
  have hi' : (fun u => (a u)⁻¹) ∈ I.UnionSubring := (I.mem_unionSubring h3).2 ⟨n, hi⟩
  refine ⟨_, hi, hi', ?_⟩
  by_cases hx : Ideal.Quotient.mk I.mm ⟨a, ha'⟩ = 0
  · have h0 : Ideal.Quotient.mk I.mm ⟨fun u => (a u)⁻¹, hi'⟩ = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨S, hS, hz⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hx
      exact ⟨S, hS, fun u hu => by simpa using hz u hu⟩
    rw [h0, hx]
    exact inv_zero.symm
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    refine (Ideal.Quotient.eq.2 ?_).trans (map_one (Ideal.Quotient.mk I.mm))
    rcases h2 n a ha with h0 | ⟨S, hS, hf⟩
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.2 h0) hx
    · refine ⟨S, hS, fun u hu => ?_⟩
      have hne : a u ≠ 0 := fun h0 => hu (hf u h0)
      simp [hne]

def levelImageSubfield (h2 : I.O2) (h3 : I.O3) (h : I.mm.IsMaximal) (n : ℕ) :
    letI := I.residueFieldStructure h; Subfield I.UnionResidueField :=
  letI := I.residueFieldStructure h
  { I.levelImage₂ h3 n with inv_mem' := I.inv_mem_levelImage h2 h3 h n }

theorem mem_levelImageSubfield (h2 : I.O2) (h3 : I.O3) (h : I.mm.IsMaximal) (n : ℕ) (x : I.UnionResidueField) :
    (letI := I.residueFieldStructure h; x ∈ I.levelImageSubfield h2 h3 h n) ↔ x ∈ I.levelImage₂ h3 n := Iff.rfl

theorem levelImage_mono (h3 : I.O3) {n n' : ℕ} (hn : n ≤ n') : I.levelImage₂ h3 n ≤ I.levelImage₂ h3 n' := by
  rintro _ ⟨a, ha, ha', rfl⟩
  exact ⟨a, h3.1 hn ha, ha', rfl⟩

theorem exists_level_forall_mem_finset (h3 : I.O3) (s : Finset I.UnionSubring) : ∃ n, ∀ a ∈ s, (a : I.U → Cl K) ∈ I.DF n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := (I.mem_unionSubring h3).1 a.2
    refine ⟨max n m, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact h3.1 (le_max_right _ _) hm
    · exact h3.1 (le_max_left _ _) (hn b hb)

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable {K : Type} [Field K]

namespace In

variable (I : In K)

theorem finite_range_unionTransport (h3 : I.O3) {l : ℕ} {Km : ℕ → IntermediateField K (Cl K)}
    (hk : I.IsFixingGaloisTower l Km) (a : I.UnionSubring) : (Set.range fun g : GK K => I.unionTransport h3 g a).Finite := by
  classical
  obtain ⟨m, hm⟩ := (I.mem_unionSubring h3).1 a.2
  have : FiniteDimensional K (Km m) := (hk.2.1 m).1
  let res : GK K → (Km m →ₐ[K] Cl K) := fun g => (g : Cl K →ₐ[K] Cl K).comp (Km m).val
  have key : ∀ g g' : GK K, res g = res g' → I.unionTransport h3 g a = I.unionTransport h3 g' a := by
    intro g g' hgg
    have hfix : g'⁻¹ * g ∈ (Km m).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := congrArg (fun f => f ⟨x, hx⟩) hgg
      simp only [res, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom] at this
      simp [AlgEquiv.mul_apply, this]
    have hg : g = g' * (g'⁻¹ * g) := by group
    rw [hg, unionTransport_mul]
    congr 1
    apply Subtype.ext
    simpa using hk.2.2.2 m _ hfix a hm
  let F : (Km m →ₐ[K] Cl K) → I.UnionSubring := fun σ =>
    if h : ∃ g, res g = σ then I.unionTransport h3 (Classical.choose h) a else a
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨res g, ?_⟩
  have h : ∃ g', res g' = res g := ⟨g, rfl⟩
  simp only [F, dif_pos h]
  exact key _ _ (Classical.choose_spec h)

theorem exists_finite_forall_kernel_vanishes_off {A : Type} [CommRing A] [IsNoetherianRing A] (ψ : A →+* I.UnionSubring) :
    ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ a, Ideal.Quotient.mk I.mm (ψ a) = 0 →
      ∀ u, below (I.pl u) ∉ S → (ψ a : I.U → Cl K) u = 0 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker ((Ideal.Quotient.mk I.mm).comp ψ))
  have hq : ∀ q ∈ s, ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u, below (I.pl u) ∉ S → (ψ q : I.U → Cl K) u = 0 := by
    intro q hq
    have : q ∈ RingHom.ker ((Ideal.Quotient.mk I.mm).comp ψ) := hs ▸ Submodule.subset_span hq
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  choose! Sf hSf using hq
  refine ⟨⋃ q ∈ (s : Set A), Sf q, (s.finite_toSet.biUnion fun q hq => (hSf q hq).1), ?_⟩
  intro a ha u hu
  let Z : Ideal A := ⨅ (v : I.U) (_ : below (I.pl v) ∉ ⋃ q ∈ (s : Set A), Sf q),
    RingHom.ker ((Pi.evalRingHom (fun _ : I.U => Cl K) v).comp (I.UnionSubring.subtype.comp ψ))
  have hle : RingHom.ker ((Ideal.Quotient.mk I.mm).comp ψ) ≤ Z := by
    rw [← hs]
    refine Ideal.span_le.2 fun q hq => ?_
    simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, RingHom.mem_ker]
    intro v hv
    simp only [Set.mem_iUnion, not_exists] at hv
    exact (hSf q hq).2 v (hv q hq)
  have haZ : a ∈ Z := hle (by rw [RingHom.mem_ker, RingHom.comp_apply]; exact ha)
  simp only [Z, Submodule.mem_iInf, RingHom.mem_ker] at haZ
  exact haZ u hu

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections
