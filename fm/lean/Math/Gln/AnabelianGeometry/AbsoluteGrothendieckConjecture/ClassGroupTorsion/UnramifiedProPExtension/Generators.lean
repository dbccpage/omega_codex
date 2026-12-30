import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.KummerClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

theorem exists_characters_card_eq_pow (p : ℕ) [Fact p.Prime] {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]
    {n : ℕ} (b : Fin n → (⊤ : Subgroup F)) (π : G →* F) (hb : FreeSys p ⊤ n b) (hπ : Continuous π)
    (hs : Function.Surjective π) : ∃ T : Finset (G →* Multiplicative (ZMod p)), T.card = p ^ n ∧
      ∀ χ ∈ T, IsOpen (χ.ker : Set G) ∧ ∀ δ : G, π δ = 1 → χ δ = 1 := by
  classical
  choose g hg using fun i : Fin n => hs (b i : F)
  have hM : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])
  choose t ht using fun α : Fin n → Multiplicative (ZMod p) => (hb _ hM α).exists
  let L : (Fin n → Multiplicative (ZMod p)) → G →* Multiplicative (ZMod p) := fun α =>
    ((t α).comp (Subgroup.topEquiv.symm.toMonoidHom)).comp π
  have hLg : ∀ α i, L α (g i) = α i := by
    intro α i
    show t α (Subgroup.topEquiv.symm (π (g i))) = α i
    rw [hg i, ← (ht α).2 i]
    rfl
  have hinj : Function.Injective L := by
    intro α β h
    funext i
    rw [← hLg α, ← hLg β, h]
  refine ⟨Finset.univ.image L, ?_, fun χ hχ => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hχ
    refine ⟨ge_open π hπ _ (ht α).1, fun δ hδ => ?_⟩
    show t α (Subgroup.topEquiv.symm (π δ)) = 1
    rw [hδ, map_one, map_one]

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem gg (h : KummerStatement p k M) : QuotientBoundByGenus p k M := by
  intro S m F _ _ _ _ _ _ b π hS _ hb hπ hs hM
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M (AlgebraicClosure M) := inferInstance
  let I : Set (GaM M) := {δ | ∃ V ∉ S, ∃ O : ValuationSubring (AlgebraicClosure M),
    O.comap (algebraMap M (AlgebraicClosure M)) = V.1 ∧ ∀ z : AlgebraicClosure M, z ∈ O ↔ δ z ∈ O}
  have hI : ∀ δ ∈ I, π δ = 1 := by
    rintro δ ⟨V, hV, O, hO, hδ⟩
    exact hM δ fun N _ _ _ hN => hN V O hV hO δ hδ
  have hk : ∀ T : Finset (GaM M →* Multiplicative (ZMod p)),
      (∀ χ ∈ T, IsOpen (χ.ker : Set (GaM M)) ∧ ∀ δ ∈ I, χ δ = 1) →
      ∃ d : ℕ, d + 1 ≤ 2 * gen k M + S.card ∧ T.card ≤ p ^ d := fun T hT =>
    card_unramified_characters_le_pow h S hS T fun χ hχ => ⟨(hT χ hχ).1, fun V hV O hO δ hδ => (hT χ hχ).2 δ ⟨V, hV, O, hO, hδ⟩⟩
  constructor
  · obtain ⟨T, hc, hT⟩ := exists_characters_card_eq_pow p b π hb hπ hs
    obtain ⟨d, hd, hle⟩ := hk T fun χ hχ => ⟨(hT χ hχ).1, fun δ hδ => (hT χ hχ).2 δ (hI δ hδ)⟩
    rw [hc] at hle
    have := (Nat.pow_le_pow_iff_right hp1).1 hle
    omega
  · intro hm γ hγ N hN hNo he hIN
    obtain ⟨e, he⟩ := he
    refine ge_abs p I b π hb hπ hs hI (fun T hT => ?_) N hNo e he ?_ γ hγ
    · obtain ⟨d, hd, hle⟩ := hk T hT
      exact hle.trans (Nat.pow_le_pow_right hp1.le (by omega))
    · rintro δ ⟨V, hV, O, hO, hδ⟩
      exact hIN V O hV hO δ hδ

end
end AbsoluteGrothendieck.ClassGroupPTorsion
