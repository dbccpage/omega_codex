import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.ContinuousCharacters

namespace PadicSections
namespace G

variable {l c : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

noncomputable def characterReduceModPrime (hd : l ∣ l ^ (c + 1)) (f : continuousZModChar H (l ^ (c + 1))) :
    CgChar l H :=
  ⟨(ZMod.castHom hd (ZMod l)).toAddMonoidHom.toMultiplicative.comp f.1,
    Subgroup.isOpen_mono (ker_le_ker_comp₂ _ f.1) f.2⟩

theorem characterReduceModPrime_eq_iff (hd : l ∣ l ^ (c + 1)) (f : continuousZModChar H (l ^ (c + 1)))
    (χ : CgChar l H) : characterReduceModPrime hd f = χ ↔
      ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (f.1 x)) = Multiplicative.toAdd (χ.1 x) := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    exact Subtype.ext (MonoidHom.ext fun x => Multiplicative.toAdd.injective (h x))

noncomputable def characterTranslate (ψ : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (hψo : IsOpen ((ψ.ker : Subgroup H) : Set H)) (g : continuousZModChar H (l ^ c)) :
    continuousZModChar H (l ^ (c + 1)) :=
  ⟨ψ * (zmodMulPrime l c).toMultiplicative.comp g.1,
    Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ g.1.ker) (by
      intro x hx
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hx ⊢
      simp [hx.1, hx.2]) (by rw [Subgroup.coe_inf]; exact hψo.inter g.2)⟩

theorem toAdd_zmodMulPrime_toMultiplicative (y : Multiplicative (ZMod (l ^ c))) :
    Multiplicative.toAdd ((zmodMulPrime l c).toMultiplicative y) =
      zmodMulPrime l c (Multiplicative.toAdd y) := rfl

noncomputable def characterReductionFiberEquiv (hl : l.Prime) (hd : l ∣ l ^ (c + 1)) (χ : CgChar l H)
    (ψ : H →* Multiplicative (ZMod (l ^ (c + 1)))) (hψo : IsOpen ((ψ.ker : Subgroup H) : Set H))
    (hψ : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (ψ x)) = Multiplicative.toAdd (χ.1 x)) :
    continuousZModChar H (l ^ c) ≃ {f // characterReduceModPrime hd f = χ} :=
  Equiv.ofBijective (fun g => ⟨characterTranslate ψ hψo g, by
      rw [characterReduceModPrime_eq_iff]
      intro x
      show ZMod.castHom hd (ZMod l) (Multiplicative.toAdd
        (ψ x * (zmodMulPrime l c).toMultiplicative (g.1 x))) = _
      rw [toAdd_mul, map_add, hψ x, toAdd_zmodMulPrime_toMultiplicative,
        (zmodMulPrime_range c hd _).mpr ⟨_, rfl⟩, add_zero]⟩) (by
    constructor
    · intro g1 g2 h
      have h1 : ψ * (zmodMulPrime l c).toMultiplicative.comp g1.1 =
          ψ * (zmodMulPrime l c).toMultiplicative.comp g2.1 :=
        congrArg (fun f => f.1.1) h
      have h2 := mul_left_cancel h1
      refine Subtype.ext (MonoidHom.ext fun x => Multiplicative.toAdd.injective ?_)
      apply zmodMulPrime_inj hl c
      have := congrArg (fun φ : H →* Multiplicative (ZMod (l ^ (c + 1))) =>
        Multiplicative.toAdd (φ x)) h2
      simpa only [MonoidHom.comp_apply, toAdd_zmodMulPrime_toMultiplicative] using this
    · rintro ⟨f, hf⟩
      rw [characterReduceModPrime_eq_iff] at hf
      have he : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd ((f.1 * ψ⁻¹) x)) = 0 := by
        intro x
        show ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (f.1 x * (ψ x)⁻¹)) = 0
        rw [toAdd_mul, toAdd_inv, map_add, map_neg, hf x, hψ x, add_neg_cancel]
      refine ⟨⟨characterDivPrime hl hd _ he, Subgroup.isOpen_mono (H₁ := f.1.ker ⊓ ψ.ker) (by
          intro x hx
          simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hx ⊢
          apply Multiplicative.toAdd.injective
          apply zmodMulPrime_inj hl c
          rw [characterDivPrime_spec, toAdd_one, map_zero]
          show Multiplicative.toAdd (f.1 x * (ψ x)⁻¹) = 0
          rw [hx.1, hx.2]
          simp) (by rw [Subgroup.coe_inf]; exact f.2.inter hψo)⟩, ?_⟩
      refine Subtype.ext (Subtype.ext (MonoidHom.ext fun x => Multiplicative.toAdd.injective ?_))
      show Multiplicative.toAdd (ψ x * (zmodMulPrime l c).toMultiplicative
        (characterDivPrime hl hd _ he x)) = _
      rw [toAdd_mul, toAdd_zmodMulPrime_toMultiplicative, characterDivPrime_spec]
      show _ + Multiplicative.toAdd (f.1 x * (ψ x)⁻¹) = _
      rw [toAdd_mul, toAdd_inv]
      abel)

theorem card_continuousZModChar_pow_succ (hl : l.Prime) (hL : CgLift l G)
    (hH : IsOpen (H : Set G)) (c : ℕ) :
    Nat.card (continuousZModChar H (l ^ (c + 1))) =
      Nat.card (CgChar l H) * Nat.card (continuousZModChar H (l ^ c)) := by
  have hd : l ∣ l ^ (c + 1) := dvd_pow_self l (by omega)
  have hlift := fun χ => hL H hH χ (c + 1) (by omega)
  choose ψ hψo hψ using hlift
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact (Equiv.sigmaFiberEquiv (characterReduceModPrime hd)).symm.trans
    ((Equiv.sigmaCongrRight fun χ => (characterReductionFiberEquiv hl hd χ (ψ χ) (hψo χ) (hψ χ)).symm).trans
      (Equiv.sigmaEquivProd _ _))

end G
end PadicSections
