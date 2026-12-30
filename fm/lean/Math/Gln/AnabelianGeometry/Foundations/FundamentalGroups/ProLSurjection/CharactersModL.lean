import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace HR

section
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def padicCharModL (c : G →* Multiplicative ℤ_[l]) : G →* Multiplicative (ZMod l) :=
  (AddMonoidHom.toMultiplicative (PadicInt.toZMod : ℤ_[l] →+* ZMod l).toAddMonoidHom).comp c

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem padicCharModL_apply (c : G →* Multiplicative ℤ_[l]) (σ : G) :
    Multiplicative.toAdd (padicCharModL c σ) = PadicInt.toZMod (Multiplicative.toAdd (c σ)) := rfl

noncomputable def padicCharCombinationModL {I : Type} [Fintype I] (ch : I → G →* Multiplicative ℤ_[l])
    (v : I → ZMod l) : G →* Multiplicative (ZMod l) where
  toFun σ := Multiplicative.ofAdd (∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i σ)))
  map_one' := by simp
  map_mul' σ τ := by
    rw [← ofAdd_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, toAdd_mul, map_add, mul_add]

theorem card_characters_of_reduced_basis {I : Type} [Fintype I] (ch : I → G →* Multiplicative ℤ_[l])
    (hopen : ∀ i, IsOpen (((padicCharModL (ch i)).ker : Subgroup G) : Set G))
    (hsurj : Function.Surjective
      (fun σ : G => fun i => PadicInt.toZMod (Multiplicative.toAdd (ch i σ))))
    (hcomb : ∀ χ : G →* Multiplicative (ZMod l), IsOpen ((χ.ker : Subgroup G) : Set G) →
      ∃ v : I → ZMod l, ∀ σ,
        Multiplicative.toAdd (χ σ) = ∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i σ))) :
    CgD l (⊤ : Subgroup G) (Fintype.card I) := by
  classical
  have hl : l.Prime := Fact.out
  let K : Subgroup G := ⨅ i, (padicCharModL (ch i)).ker
  have hK : IsOpen (K : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hopen
  have hKle : ∀ v, K ≤ (padicCharCombinationModL ch v).ker := by
    intro v σ hσ
    rw [MonoidHom.mem_ker]
    have hσi : ∀ i, PadicInt.toZMod (Multiplicative.toAdd (ch i σ)) = 0 := by
      intro i
      have := (Subgroup.mem_iInf.mp hσ) i
      rw [MonoidHom.mem_ker] at this
      rw [← padicCharModL_apply, this, toAdd_one]
    show Multiplicative.ofAdd _ = 1
    simp [hσi]
  let ι : G → (⊤ : Subgroup G) := fun σ => ⟨σ, Subgroup.mem_top σ⟩
  have hι : Continuous ι := continuous_id.subtype_mk _
  let Φ : (I → ZMod l) → CgChar l (⊤ : Subgroup G) := fun v =>
    ⟨(padicCharCombinationModL ch v).comp (⊤ : Subgroup G).subtype, by
      have : (((padicCharCombinationModL ch v).comp (⊤ : Subgroup G).subtype).ker : Set (⊤ : Subgroup G)) =
          Subtype.val ⁻¹' ((padicCharCombinationModL ch v).ker : Set G) := by
        ext x; simp [MonoidHom.mem_ker]
      rw [this]
      exact (Subgroup.isOpen_mono (hKle v) hK).preimage continuous_subtype_val⟩
  have hΦi : Function.Injective Φ := by
    intro v w hvw
    funext j
    obtain ⟨σ, hσ⟩ := hsurj (Pi.single j (1 : ZMod l))
    have h1 := congrArg (fun χ : CgChar l (⊤ : Subgroup G) => Multiplicative.toAdd (χ.1 (ι σ))) hvw
    simp only [Φ, MonoidHom.comp_apply, Subgroup.subtype_apply, padicCharCombinationModL,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ι] at h1
    have hs : ∀ i, PadicInt.toZMod (Multiplicative.toAdd (ch i σ)) = (Pi.single j (1 : ZMod l) : I → ZMod l) i :=
      fun i => congrFun hσ i
    simp only [hs] at h1
    simpa [Pi.single_apply] using h1
  have hΦs : Function.Surjective Φ := by
    intro χ
    let χ' : G →* Multiplicative (ZMod l) := χ.1.comp
      { toFun := ι, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hχ' : IsOpen ((χ'.ker : Subgroup G) : Set G) := by
      have : ((χ'.ker : Subgroup G) : Set G) = ι ⁻¹' ((χ.1.ker : Subgroup _) : Set (⊤ : Subgroup G)) := by
        ext x; simp [χ', MonoidHom.mem_ker]
      rw [this]
      exact χ.2.preimage hι
    obtain ⟨v, hv⟩ := hcomb χ' hχ'
    refine ⟨v, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    simp only [Φ, MonoidHom.comp_apply, Subgroup.subtype_apply, padicCharCombinationModL,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hv x.1]
    rfl
  unfold CgD
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hΦi, hΦs⟩), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card]

end

end HR
end G
end PadicSections
