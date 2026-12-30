import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.ResidualBasis
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.Conjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Flag
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}

omit [IsCMField k] in
theorem mem_gal_adjoinPthRootsOfUnity {g : 𝔾 p} (hg : g ∈ LimitField.ofField p k) (he : (p : ℤ_[p]) ∣ eps p g - 1) :
    toAbsoluteGalois p g ∈ DworkFamily.St.Gal (adjoinPthRootsOfUnity p k) := by
  have hk : ∀ x ∈ k, toAbsoluteGalois p g x = x := (IntermediateField.mem_fixingSubgroup_iff k _).1 hg
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_
  let F := IntermediateField.fixedField (Subgroup.zpowers (toAbsoluteGalois p g))
  suffices h : adjoinPthRootsOfUnity p k ≤ F from fun x hx => h hx ⟨toAbsoluteGalois p g, Subgroup.mem_zpowers _⟩
  have fx : ∀ x : Qb, toAbsoluteGalois p g x = x → x ∈ F := by
    intro x hx
    have h : Subgroup.zpowers (toAbsoluteGalois p g) ≤ MulAction.stabilizer (DworkFamily.St.Qb ≃ₐ[ℚ] DworkFamily.St.Qb) x :=
      Subgroup.zpowers_le.2 hx
    exact fun s => h s.2
  refine sup_le (fun x hx => fx x (hk x hx)) (IntermediateField.adjoin_le_iff.2 fun z hz => fx z ?_)
  have hz' : z ^ p ^ 1 = 1 := by rw [pow_one]; exact hz
  have e := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut GQ Qb (toAbsoluteGalois p g)) z hz'
  have e1 : PadicInt.toZModPow 1 (eps p g : ℤ_[p]) = 1 := by
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) 1), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton, pow_one]
    exact he
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : p.Prime).one_lt⟩
  refine e.trans ?_
  change z ^ (PadicInt.toZModPow 1 (eps p g : ℤ_[p])).val = z
  rw [e1, ZMod.val_one, pow_one]

theorem exists_flag {r r₁ : DworkFamily.St.Rep p C.N} (h : Twisted C k w r r₁) :
    ∃ A : GL (Fin C.N) (PadicAlgCl p), Twisted C k w r (conjugateRep₄ A r₁) ∧
      ∀ g ∈ LimitField.ofField p k, (p : ℤ_[p]) ∣ eps p g - 1 →
        ∀ i j, ‖((conjugateRep₄ A r₁ (toAbsoluteGalois p g)).val - 1) i j‖ < 1 := by
  let S : Subgroup GQ := DworkFamily.St.Gal (adjoinPthRootsOfUnity p k)
  have hle : S ≤ DworkFamily.St.Gal k := IntermediateField.fixingSubgroup_le (le_sup_left : k ≤ adjoinPthRootsOfUnity p k)
  have hcl : IsClosed (S : Set GQ) := InfiniteGalois.fixingSubgroup_isClosed _
  have : CompactSpace S := isCompact_iff_compactSpace.1 hcl.isCompact
  let f : S →* GL (Fin C.N) (PadicAlgCl p) :=
    MonoidHom.mk' (fun g => r₁ g.1) fun a b => h.rep.1 a.1 (hle a.2) b.1 (hle b.2)
  have hc : Continuous fun g => (f g).val := (h.rep.2.mono hle).domRestrict
  obtain ⟨A, hA⟩ := basis f hc fun g i => (h.red g.1 g.2 i).2
  exact ⟨A, twisted_conj A h, fun g hg he => hA ⟨toAbsoluteGalois p g, mem_gal_adjoinPthRootsOfUnity hg he⟩⟩

end ArtinAllFieldsProofs.UnipotentResidualBasis.Flag
