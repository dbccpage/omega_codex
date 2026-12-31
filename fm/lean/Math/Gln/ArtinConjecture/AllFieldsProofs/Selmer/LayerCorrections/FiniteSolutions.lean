import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteLayerSolutions
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ}

theorem exists_openNormal_sub (W : Set F.G) (hW : W ∈ nhds (1 : F.G)) :
    ∃ H : OpenNormalSubgroup (𝔾 p), ∀ g : F.G, (g : 𝔾 p) ∈ H → g ∈ W := by
  rw [mem_nhds_subtype] at hW
  obtain ⟨u, hu, huW⟩ := hW
  obtain ⟨t, htu, ht, h1⟩ := mem_nhds_iff.mp hu
  have hG : IsOpen ((F.G : Subgroup (𝔾 p)) : Set (𝔾 p)) := F.K.isOpen'
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ht.inter hG)
    ⟨h1, (F.G).one_mem⟩
  refine ⟨H, fun g hg => huW ?_⟩
  exact htu (hH hg).1

variable {A : Type} [CommRing A]

def conjRep (ρ : F.G → Mat n A) (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h) (hρ1 : ρ 1 = 1) :
    Representation A F.G (Mat n A) where
  toFun g := (LinearMap.mulLeft A (ρ g)).comp (LinearMap.mulRight A (ρ g⁻¹))
  map_one' := by
    apply LinearMap.ext; intro M
    simp [hρ1]
  map_mul' g h := by
    apply LinearMap.ext; intro M
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.mul_apply,
      mul_inv_rev, hρ, mul_assoc]

theorem conjRep_apply (ρ : F.G → Mat n A) (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h) (hρ1 : ρ 1 = 1) (g : F.G)
    (M : Mat n A) : conjRep ρ hρ hρ1 g M = ρ g * M * ρ g⁻¹ := by
  simp [conjRep, mul_assoc]

theorem finite_sols {A : Type} [CommRing A] [Finite A] (hp : ∃ N : ℕ, (p : A) ^ N = 0) (S : F.Lev)
    (ρ : F.G → Mat n A) (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h) (hρ1 : ρ 1 = 1) (hρc : ∀ᶠ g in nhds (1 : F.G), ρ g = 1)
    (a : F.G → F.G → Mat n A) :
    {k : F.G → Mat n A | (∀ t, ∀ᶠ t' in nhds t, k t' = k t) ∧ ArtinAllFieldsProofs.SquareZeroLiftDefects.UnrOff S k ∧
      ∀ g h, a g h = k (g * h) - ρ g * k h - k g * ρ h}.Finite := by
  classical
  set T := {k : F.G → Mat n A | (∀ t, ∀ᶠ t' in nhds t, k t' = k t) ∧ ArtinAllFieldsProofs.SquareZeroLiftDefects.UnrOff S k ∧
      ∀ g h, a g h = k (g * h) - ρ g * k h - k g * ρ h} with hT
  rcases T.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
  · rw [he]; exact Set.finite_empty
  have hinvR : ∀ g : F.G, ρ g * ρ g⁻¹ = 1 := fun g => by rw [← hρ, mul_inv_cancel, hρ1]
  have hinvL : ∀ g : F.G, ρ g⁻¹ * ρ g = 1 := fun g => by rw [← hρ, inv_mul_cancel, hρ1]
  have hR2 : ∀ (g : F.G) (X : Mat n A), ρ g * (ρ g⁻¹ * X) = X := fun g X => by rw [← mul_assoc, hinvR, one_mul]
  let ρ' := conjRep ρ hρ hρ1
  have hρ' : ∀ g M, ρ' g M = ρ g * M * ρ g⁻¹ := conjRep_apply ρ hρ hρ1
  have hfinA : Finite (Mat n A) := inferInstanceAs (Finite (Fin (n + 1) → Fin (n + 1) → A))
  obtain ⟨N, hN⟩ := hp
  have hsmooth : DiscreteCohomology.Smooth ρ' := by
    intro M
    obtain ⟨H, hH⟩ := exists_openNormal_sub _ hρc
    refine ⟨H, fun g hg => ?_⟩
    have h1 : ρ g = 1 := hH g hg
    have h2 : ρ g⁻¹ = 1 := hH g⁻¹ (by show ((g : 𝔾 p))⁻¹ ∈ H; exact inv_mem hg)
    rw [hρ', h1, h2, one_mul, mul_one]
  have hIsFin : DiscreteCohomology.IsFin p ρ' :=
    ⟨hfinA, hsmooth, ⟨N, fun M => by rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, hN, zero_smul]⟩⟩
  have hfin : Finite (Dual.Z1S ρ' S.set) := Dual.finite_Z1S (K := F.K) hIsFin S.isLevel.toIsPrimeSet
  have hmem : ∀ k ∈ T, (fun g : F.G => (k g - k0 g) * ρ g⁻¹) ∈ Dual.Z1S ρ' S.set := by
    intro k hk
    obtain ⟨hkc, hku, hka⟩ := hk
    obtain ⟨hk0c, hk0u, hk0a⟩ := hk0
    have hd : ∀ g h, k (g * h) - k0 (g * h) = ρ g * (k h - k0 h) + (k g - k0 g) * ρ h := by
      intro g h
      have e1 := hka g h
      have e2 := hk0a g h
      rw [e1] at e2
      have : k (g * h) - k0 (g * h) = (k (g * h) - ρ g * k h - k g * ρ h) - (k0 (g * h) - ρ g * k0 h - k0 g * ρ h) +
          (ρ g * k h - ρ g * k0 h) + (k g * ρ h - k0 g * ρ h) := by abel
      rw [this, e2, sub_self, zero_add, mul_sub, sub_mul]
    have hd1 : k 1 - k0 1 = 0 := by
      have := hd 1 1
      rw [mul_one, hρ1, one_mul, mul_one] at this
      have h2 : k 1 - k0 1 + (k 1 - k0 1) = (k 1 - k0 1) + 0 := by rw [add_zero]; exact this.symm
      exact (add_left_cancel h2)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    ·
      have hW : {g : F.G | k g = k 1 ∧ k0 g = k0 1} ∈ nhds (1 : F.G) :=
        (hkc 1).and (hk0c 1)
      obtain ⟨H, hH⟩ := exists_openNormal_sub _ hW
      refine ⟨H, fun x u _ _ hu => ?_⟩
      obtain ⟨e1, e2⟩ := hH u hu
      show (k (x * u) - k0 (x * u)) * ρ (x * u)⁻¹ = (k x - k0 x) * ρ x⁻¹
      rw [hd, e1, e2, hd1, mul_zero, zero_add, mul_inv_rev, hρ]
      simp only [mul_assoc, hR2]
    · intro x y _ _
      show (k (x * y) - k0 (x * y)) * ρ (x * y)⁻¹ = (k x - k0 x) * ρ x⁻¹ + ρ' x ((k y - k0 y) * ρ y⁻¹)
      rw [hρ', hd, mul_inv_rev, hρ, add_mul]
      simp only [mul_assoc, hR2]
      exact add_comm _ _
    · intro w hw g hg
      have hg' : g ∈ inertiaOff F.G S.set := ⟨w, hw, hg⟩
      have e1 := hku 1 g hg'
      have e2 := hk0u 1 g hg'
      rw [one_mul] at e1 e2
      show (k g - k0 g) * ρ g⁻¹ = 0
      rw [e1, e2, hd1, zero_mul]
  have hinj : Function.Injective (fun k : T => (⟨_, hmem k.1 k.2⟩ : Dual.Z1S ρ' S.set)) := by
    intro k k' h
    apply Subtype.ext
    funext g
    have h' := congrFun (congrArg Subtype.val h) g
    simp only at h'
    have h'' := congrArg (· * ρ g) h'
    simp only [mul_assoc, hinvL, mul_one] at h''
    exact sub_left_injective h''
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

end ArtinAllFieldsProofs.FiniteLayerSolutions
