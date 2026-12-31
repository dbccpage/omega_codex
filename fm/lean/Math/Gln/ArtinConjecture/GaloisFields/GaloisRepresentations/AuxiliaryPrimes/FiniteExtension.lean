import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups

set_option autoImplicit false

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.B3full

theorem hermite : AutomorphyLiftingStatement.Hermite := ArtinSoluble.FrobeniusInertiaGalois₂.hermite

theorem gal_sup (a b : CharactersWithLocalConditions.Fld) : CharactersWithLocalConditions.Gal (a ⊔ b) = CharactersWithLocalConditions.Gal a ⊓ CharactersWithLocalConditions.Gal b :=
  IntermediateField.fixingSubgroup_sup

theorem gal_anti {a b : CharactersWithLocalConditions.Fld} (h : a ≤ b) : CharactersWithLocalConditions.Gal b ≤ CharactersWithLocalConditions.Gal a :=
  IntermediateField.fixingSubgroup_antitone h

theorem gal_open (a : CharactersWithLocalConditions.Fld) (h : FiniteDimensional ℚ a) : IsOpen (CharactersWithLocalConditions.Gal a : Set CharactersWithLocalConditions.G) :=
  IntermediateField.fixingSubgroup_isOpen a

theorem fin_adjoin (T : Set CharactersWithLocalConditions.Qb) (hT : T.Finite) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := by
  have := hT.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem fin_cyc (n : ℕ) (hn : 0 < n) : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc n) := by
  refine fin_adjoin _ ((Polynomial.nthRoots n (1 : CharactersWithLocalConditions.Qb)).toFinset.finite_toSet.subset ?_)
  intro z hz
  simpa [Polynomial.mem_nthRoots hn] using hz

theorem fin_sup {a b : CharactersWithLocalConditions.Fld} (ha : FiniteDimensional ℚ a) (hb : FiniteDimensional ℚ b) :
    FiniteDimensional ℚ (a ⊔ b : CharactersWithLocalConditions.Fld) := IntermediateField.finiteDimensional_sup a b

theorem triv {p n : ℕ} {A : Type} [CommRing A] (H : Subgroup CharactersWithLocalConditions.G) (ρ : AutomorphyLiftingStatement.Rep n A) (hc : IsCompleteNoetherianLocal₅ p A)
    (hρ : LocalLiftingRing.Cont H (Ring.jacobson A) ρ) (hf : (ρ '' H).Finite) :
    ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ CharactersWithLocalConditions.Gal N, g ∈ H → ρ g = 1 := by
  have h1 : ∀ x : GL (Fin n) A, ∃ M : ℕ, x ≠ 1 → ∃ i j, (x.val - 1) i j ∉ Ring.jacobson A ^ M := by
    intro x
    by_cases hx : x = 1
    · exact ⟨0, fun h => (h hx).elim⟩
    by_contra hn
    push Not at hn
    refine hx (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_)))
    have := hc.isAdicComplete₂
    refine IsHausdorff.haus (I := Ring.jacobson A) (inferInstance) _ fun M => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact (hn M).2 i j
  choose M hM using h1
  obtain ⟨U, hU, hU'⟩ := hρ (hf.toFinset.sup M)
  obtain ⟨N, hN, hNU⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb U).1 hU
  refine ⟨N, hN, fun g hg hgH => ?_⟩
  by_contra hne
  obtain ⟨i, j, hij⟩ := hM _ hne
  refine hij (Ideal.pow_le_pow_right (Finset.le_sup (hf.mem_toFinset.2 ⟨g, hgH, rfl⟩)) ?_)
  exact hU' g (hNU hg) hgH i j

def ker {q : ℕ} (F₁ : CharactersWithLocalConditions.Fld) (χ : CharactersWithLocalConditions.G → ZMod q)
    (h : ∀ a ∈ CharactersWithLocalConditions.Gal F₁, ∀ b ∈ CharactersWithLocalConditions.Gal F₁, χ (a * b) = χ a + χ b) : Subgroup CharactersWithLocalConditions.G where
  carrier := {g | g ∈ CharactersWithLocalConditions.Gal F₁ ∧ χ g = 0}
  one_mem' := ⟨one_mem _, by
    have e := h 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at e
    exact add_eq_left.1 e.symm⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [h a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have e := h a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, ha.2, zero_add] at e
    have e1 := h 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at e1
    rw [← e]
    exact add_eq_left.1 e1.symm⟩

theorem ker_relIndex {q : ℕ} [NeZero q] (F₁ : CharactersWithLocalConditions.Fld) (χ : CharactersWithLocalConditions.G → ZMod q)
    (h : ∀ a ∈ CharactersWithLocalConditions.Gal F₁, ∀ b ∈ CharactersWithLocalConditions.Gal F₁, χ (a * b) = χ a + χ b) :
    (ker F₁ χ h).relIndex (CharactersWithLocalConditions.Gal F₁) ≤ q := by
  let f : CharactersWithLocalConditions.Gal F₁ →* Multiplicative (ZMod q) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) fun a b => by
      simp [h a a.2 b b.2]
  have e : (ker F₁ χ h).subgroupOf (CharactersWithLocalConditions.Gal F₁) = f.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact ⟨fun hg => congrArg Multiplicative.ofAdd hg.2, fun hg => ⟨g.2, Multiplicative.ofAdd.injective hg⟩⟩
  rw [Subgroup.relIndex, e, Subgroup.index_ker]
  calc Nat.card f.range ≤ Nat.card (Multiplicative (ZMod q)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = q := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem exists_finite_field_gal_subset {p : ℕ} [Fact p.Prime] {m n : ℕ} {A : Type} [CommRing A] {δ s : CharactersWithLocalConditions.Qb} {F : CharactersWithLocalConditions.Fld}
    (hF : FiniteDimensional ℚ F) (ρ : AutomorphyLiftingStatement.Rep n A) (hc : IsCompleteNoetherianLocal₅ p A) (hl : ArtinGalois.Lift.IsLift δ s F ρ)
    (hf : (ρ '' CharactersWithLocalConditions.Gal F).Finite) :
    ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ CharactersWithLocalConditions.Gal N, ArtinGalois.Newton.InMaxAbelianExponentGroup p m δ s F ρ g := by
  obtain ⟨N₁, hN₁, h1⟩ := triv _ ρ hc hl.cont hf
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let F₁ : CharactersWithLocalConditions.Fld := compositumField δ s F ⊔ AutomorphyLiftingStatement.cyc (p ^ m) ⊔ N₁
  have hF₁ : FiniteDimensional ℚ F₁ := fin_sup (fin_sup (fin_sup hF (fin_adjoin _ (Set.toFinite _)))
    (fin_cyc _ (NeZero.pos _))) hN₁
  have hin : ∀ g ∈ CharactersWithLocalConditions.Gal F₁, ArtinGalois.Newton.InTrivialisingFieldGroup p m δ s F ρ g := by
    intro g hg
    have a := gal_anti (le_sup_left.trans le_sup_left : compositumField δ s F ≤ F₁) hg
    exact ⟨a, gal_anti (le_sup_right.trans le_sup_left : AutomorphyLiftingStatement.cyc (p ^ m) ≤ F₁) hg,
      h1 g (gal_anti (le_sup_right : N₁ ≤ F₁) hg) (gal_anti (le_sup_left : F ≤ compositumField δ s F) a)⟩
  obtain ⟨N, hN, H⟩ := hermite F₁ {p} (p ^ m) hF₁
  refine ⟨F₁ ⊔ N, fin_sup hF₁ hN, fun g hg => ⟨hin g (gal_anti le_sup_left hg), fun χ hadd hker hur => ?_⟩⟩
  obtain ⟨N₀, hN₀, h0⟩ := hker
  have hadd' : ∀ a ∈ CharactersWithLocalConditions.Gal F₁, ∀ b ∈ CharactersWithLocalConditions.Gal F₁, χ (a * b) = χ a + χ b := fun a ha b hb =>
    hadd a b (hin a ha) (hin b hb)
  let K := ker F₁ χ hadd'
  have hK : CharactersWithLocalConditions.Gal (F₁ ⊔ N₀) ≤ K := fun a ha =>
    ⟨gal_anti le_sup_left ha, h0 a (gal_anti le_sup_right ha) (hin a (gal_anti le_sup_left ha))⟩
  have hKc : IsClosed (K : Set CharactersWithLocalConditions.G) :=
    (⟨K, Subgroup.isOpen_mono hK (gal_open _ (fin_sup hF₁ hN₀))⟩ : OpenSubgroup CharactersWithLocalConditions.G).isClosed
  let Ω : CharactersWithLocalConditions.Fld := IntermediateField.fixedField K
  have hΩ : CharactersWithLocalConditions.Gal Ω = K := InfiniteGalois.fixingSubgroup_fixedField ⟨K, hKc⟩
  have hle : Ω ≤ F₁ ⊔ N₀ := by
    refine (IntermediateField.fixedField_antitone hK).trans ?_
    exact le_of_eq (InfiniteGalois.fixedField_fixingSubgroup _)
  have hfd : FiniteDimensional ℚ Ω := by
    have := fin_sup hF₁ hN₀
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hF₁Ω : F₁ ≤ Ω := by
    refine (IntermediateField.le_iff_le _ _).2 fun a ha => ?_
    exact ha.1
  have hr : F₁.relfinrank Ω ≤ p ^ m := by
    rw [(CharactersWithLocalConditions.relfinrank_eq hF₁Ω).1, hΩ]
    exact ker_relIndex F₁ χ hadd'
  have hle' := H Ω hfd hF₁Ω hr (fun P hP ho a ha => hΩ ▸
    ⟨ha.2, hur P hP (ho p (Finset.mem_singleton_self p) hp) a ha.1 (hin a ha.2)⟩)
  have hgK : g ∈ K := hΩ ▸ gal_anti (hle'.trans le_sup_right) hg
  exact hgK.2

end ArtinGaloisProofs.B3full
