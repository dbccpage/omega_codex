import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.KummerLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.ContinuousHomomorphisms

noncomputable section
namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_lagrange_resolvent (hE : ExtensionStatement) (S : gaussFieldSetting p CC) (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (k : ℕ)
    (P : isometricAutFixing S.FF → ZMod (p ^ k)) (hP : ∀ σ τ, P (σ * τ) = P σ + P τ) (hF : factorsThroughFiniteQuotient S.FF P) :
    ∃ al : CC, al ≠ 0 ∧ al ^ (p ^ k) ∈ S.FF ∧ ∀ σ : isometricAutFixing S.FF, σ.1 al = ε k ^ (P σ).val * al := by
  classical
  have hp := (Fact.out : p.Prime)
  have hnz : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨T, hT, hfac⟩ := hF
  obtain ⟨N, hfin, hgal, hTN⟩ := exists_finite_galois_containing_finset₂ S.FF T hT
  have hnor : Normal S.FF N := hgal.to_normal
  choose L hL using fun τ : N ≃ₐ[S.FF] N => exists_isometricAutFixing_extending hE S N τ
  let χ : (N ≃ₐ[S.FF] N) → ZMod (p ^ k) := fun τ => P (L τ)
  have hres : ∀ σ : isometricAutFixing S.FF, χ (restrictIsometricAutNormal S.FF N σ) = P σ := by
    intro σ
    exact hfac _ _ fun s hs => (hL _ ⟨s, hTN s hs⟩).trans (coe_restrictIsometricAutNormal_apply _ _ σ _)
  have hhom : ∀ g h : N ≃ₐ[S.FF] N, χ (g * h) = χ g + χ h := by
    intro g h
    have e1 : P (L (g * h)) = P (L g * L h) := by
      refine hfac _ _ fun s hs => ?_
      rw [hL _ ⟨s, hTN s hs⟩, isometricAutFixing_mul_apply, hL h ⟨s, hTN s hs⟩, hL g]
      rfl
    show P (L (g * h)) = _
    rw [e1, hP]
  have hεK : ε k ∈ S.FF := constants_mem_FF S _ (eps_mem_C' S hε k)
  have he1 : (⟨ε k, hεK⟩ : S.FF) ^ (p ^ k) = 1 := Subtype.ext (isCompatibleRootsOfUnity_pow_eq_one hε k)
  obtain ⟨β, hβ0, hβg⟩ := hilbert90_rootsOfUnity_character (L := N) ⟨ε k, hεK⟩ he1 χ hhom
  let e : N := algebraMap S.FF N ⟨ε k, hεK⟩
  have he1' : e ^ (p ^ k) = 1 := by rw [← map_pow, he1, map_one]
  refine ⟨((β : N) : CC), fun h0 => hβ0 (Subtype.ext h0), ?_, fun σ => ?_⟩
  · have hb : (β : N) ^ (p ^ k) ∈ (⊥ : IntermediateField S.FF N) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro g
      rw [map_pow, hβg, mul_pow, ← pow_mul, mul_comm (χ g).val, pow_mul, he1', one_pow, one_mul]
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hb
    have h3 : (((β : N) ^ (p ^ k) : N) : CC) = ((β : N) : CC) ^ (p ^ k) := by
      rw [IntermediateField.coe_pow]
    rw [← h3, ← ha]
    exact a.2
  · rw [← coe_restrictIsometricAutNormal_apply S.FF N σ, hβg, ← hres σ]
    rfl

theorem exists_padicInt_lift_of_hom_zmod_pow (hE : ExtensionStatement) (S : gaussFieldSetting p CC) (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (k : ℕ)
    (P : isometricAutFixing S.FF → ZMod (p ^ k)) (hP : ∀ σ τ, P (σ * τ) = P σ + P τ) (hF : factorsThroughFiniteQuotient S.FF P) :
    ∃ κ : isometricAutFixing S.FF → ℤ_[p], Hom S.FF κ ∧ ∀ σ, PadicInt.toZModPow k (κ σ) = P σ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨al, h0, hK, hal⟩ := exists_lagrange_resolvent hE S ε hε k P hP hF
  choose rt hrt using fun a : CC => IsAlgClosed.exists_pow_nat_eq a hp.pos
  have hr := isCompatiblePowRoots_rootFamily p rt hrt al k
  have hne : al ^ (p ^ k) ≠ 0 := pow_ne_zero _ h0
  obtain ⟨κ, hκ⟩ := (kummerDataExists_thm p CC S).2.2.1 ε hε _ hK hne _ hr
  refine ⟨κ, HiggsFieldBound.et_hom_kummer S hε hK hne hr hκ, fun σ => HiggsFieldBound.et_eps_inj hε k ?_⟩
  have e : compatibleRootSystem₂ p rt al k k = al := by
    rw [rootFamily_of_le p rt al k k le_rfl, Nat.sub_self]
    simp [iteratedRoot]
  have h1 := hκ σ k
  rw [e, hal σ] at h1
  exact (mul_right_cancel₀ h0 h1).symm

end AbsoluteGrothendieck.TransportRankOne.Res
end
