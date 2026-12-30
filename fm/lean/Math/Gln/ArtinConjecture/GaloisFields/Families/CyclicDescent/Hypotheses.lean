import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

variable [ArtinGalois.Fam.CanP]

def Pre {p : ℕ} [Fact p.Prime] (𝓦 : FamilySystem p) {i : 𝓦.I} (i' : 𝓦.I) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (p ^ n))
    (τ : (𝓦.D i).GK) : Prop :=
  C.Cuts (𝓦.D i').F ∧ (∀ v ∈ pPlaces p, C.Split v) ∧ (∀ v, ¬ C.Unr v → v.Split (𝓦.D i).F (𝓦.D i).K1) ∧
    C.π ⟨τ, (𝓦.D i).K_le_F τ.2⟩ = .ofAdd 1

def EtaleHypothesis : Prop := AllR fun p _ 𝓦 => FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (p ^ n))
  (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k (Q : Ideal (𝓦.Y i' k).T) [Q.IsPrime],
    Q.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = RingHom.ker (𝓦.sm h k) →
    Q ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i')) Q

def Desc : Prop := AllR fun p _ 𝓦 => FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (p ^ n))
  (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k₀, ∃ k₁, (𝓦.cf k₀).O ≤ (𝓦.cf k₁).O ∧ ∀ k, (𝓦.cf k₁).O ≤ (𝓦.cf k).O →
    Nat.card (Multiplicative (ZMod (p ^ n)) →* (𝓦.cf k).Oˣ) = p ^ n → ∃ γ, IsGam (𝓦.bc h k) (p ^ n) τ γ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L),
        Function.Injective σ → (∀ s, y (algebraMap _ _ s) = σ (𝓦.sm h k s)) → (∀ a, y (γ a) = y a) →
        RingHom.ker y ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → ∃ j β ι, 𝓦.Descends h k C σ y j β ι

theorem mu (hF : FIn) (hC : K_coord) (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
    (hW : IsPadicFamilySystem Δ D₀ 𝓦) (n : ℕ) (k₁ : 𝓦.Kf) : ∃ k, (𝓦.cf k₁).O ≤ (𝓦.cf k).O ∧
    Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n := by
  obtain ⟨-, -, -, h4⟩ := hC hF B
  have hp0 : B.p ^ n ≠ 0 := pow_ne_zero n (Fact.out : B.p.Prime).ne_zero
  haveI : NeZero (B.p ^ n) := ⟨hp0⟩
  haveI : NeZero (((B.p ^ n : ℕ)) : PadicAlgCl B.p) := ⟨by exact_mod_cast hp0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl B.p) (B.p ^ n)
  obtain ⟨c', norms_le_uniformBound, hle, hT⟩ := h4 Δ (hW.c k₁) {ζ}
  obtain ⟨k, hkc⟩ := hW.exists_eq_of_big c' norms_le_uniformBound
  subst hkc
  refine ⟨k, ?_, ?_⟩
  · rw [hW.hk k₁, hW.hk k]
    intro x hx
    rw [ArtinGalois.Fam.Oof, Subring.mem_inf] at hx ⊢
    exact ⟨hle hx.1, hx.2⟩
  · have hv : (Valued.v : Valuation (PadicAlgCl B.p) NNReal) ζ ≤ 1 := by
      by_contra hlt
      push_neg at hlt
      have h1 := one_lt_pow₀ hlt hp0
      rw [← map_pow, hζ.pow_eq_one, map_one] at h1
      exact lt_irrefl _ h1
    have hmem : ζ ∈ (𝓦.cf k).O := by
      rw [hW.hk k, ArtinGalois.Fam.Oof, Subring.mem_inf]
      exact ⟨hT ζ (Finset.mem_singleton_self ζ), hv⟩
    set ζO : (𝓦.cf k).O := ⟨ζ, hmem⟩
    have hO : IsPrimitiveRoot ζO (B.p ^ n) :=
      IsPrimitiveRoot.of_map_of_injective (f := (𝓦.cf k).O.subtype) hζ Subtype.val_injective
    have hc : Nat.card (Multiplicative (ZMod (B.p ^ n))) = B.p ^ n := by
      simp [Nat.card_eq_fintype_card]
    haveI : HasEnoughRootsOfUnity (𝓦.cf k).O (Nat.card (Multiplicative (ZMod (B.p ^ n)))) := by
      rw [hc]; exact ⟨⟨ζO, hO⟩, rootsOfUnity.isCyclic _ _⟩
    obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self (Multiplicative (ZMod (B.p ^ n))) (𝓦.cf k).O
    rw [Nat.card_congr e.toEquiv, hc]

end ArtinGaloisProofs.rk_l5
