import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DerivationCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.SelmerLifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerFromLinking.Forward
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SelmerToDerivation.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DualSelmer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}
theorem selmer_of_link (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level)
    (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let ρ₂ : ArtinSoluble.MatRep D.K.G (IxB C) (Kap 𝔶) := adjointBlockRep C (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ d₁ ∈ Tan ((toKap 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((toKap 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    (∃ N : Submodule B₀ (Kap 𝔶), N.FG ∧ (∀ r, d₁ r ∈ N) ∧ ∀ r, d₂ r ∈ N) →
    ∃ h₂ ∈ ArtinSoluble.MatRep.cocycles B₀ ρ₂ T.set,
      (∃ x₂ ∈ condL₂ v C ρ ρ₂ L, ∀ i, (x₂ i).1 = ArtinSoluble.Tate.loc (v i) h₂) ∧
      ∀ hh ∈ ArtinSoluble.MatRep.cocycles B₀ ρ T.set, (∃ x ∈ L, ∀ i, (x i).1 = ArtinSoluble.Tate.loc (v i) hh) →
        (fun g => twoBlockCoordMap C (hh g) - h₂ g) ∈ LinearMap.range (ArtinSoluble.cobd ρ₂.lin) →
        ∃ d ∈ Tan (toKap 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (Kap 𝔶), ∃ s : WildPrime D.K → Kap 𝔶,
          (∃ N : Submodule B₀ (Kap 𝔶), N.FG ∧ (∀ r, d r ∈ N) ∧ (∀ g, ψ g ∈ N) ∧ ∀ v, s v ∈ N) ∧
          (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = d₁ r) ∧
          let P := (uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _))
          (uS O D.K C.k').map (fun r => d (C.other O _ r) - d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } := by
  filter_upwards [ArtinAllFieldsProofs.BlockSelmerTransfer.selmer_fwd h C X S₀ h₀, ArtinAllFieldsProofs.BlockSelmerTransfer.derivation_of_selmer_cocycle h C X S₀ h₀] with S hf hb
  intro hs T hST hTp σ _ v hv B₀ ρ ρ₂ L d₁ hd₁ d₂ hd₂ hN
  obtain ⟨hc, hloc⟩ := hf hs T hST hTp v hv d₁ hd₁ d₂ hd₂ hN
  refine ⟨ArtinAllFieldsProofs.BlockSelmerTransfer.hTwo C d₁ d₂, hc, hloc, ?_⟩
  intro hh hhc hhloc hcob
  obtain ⟨m₂, hm₂⟩ := hcob
  have hseq := seq_exact (G := D.K.G) (k := Kap 𝔶) C (xRep h hs)
  obtain ⟨m, rfl⟩ := hseq.2.1 m₂
  obtain ⟨hρ, -, -⟩ := isRep_adjoint_reps h C hs T hST
  have hcont : IsCont B₀ (fun g => ρ.lin g m) := by
    refine IsCont.pi fun i => ?_
    simp only [ArtinSoluble.MatRep.lin_apply, Matrix.mulVec, dotProduct]
    exact IsCont.sum _ fun j _ => (hρ.cont i j).mul (IsCont.const _)
  have hcm : ArtinSoluble.cobd ρ.lin m ∈ ArtinSoluble.MatRep.cocycles B₀ ρ T.set :=
    ArtinSoluble.IsContCocycle.cobd hcont fun g hg => by rw [ArtinSoluble.MatRep.lin_apply, hρ.unr g hg, Matrix.one_mulVec]
  refine hb hs T hST hTp v hv d₁ hd₁ d₂ hd₂ hN (hh - ArtinSoluble.cobd ρ.lin m) (sub_mem hhc hcm) ?_ ?_
  · obtain ⟨x, hx, hxe⟩ := hhloc
    let y : ∀ i, ArtinSoluble.MatRep.localOneCocycles B₀ ρ (v i) := fun i => ⟨ArtinSoluble.Tate.loc (v i) (ArtinSoluble.cobd ρ.lin m), by
      exact ArtinSoluble.IsContCocycle.cobd (hcont.comp (continuous_subtype_val.subtype_mk _)) fun g hg => by simp at hg⟩
    have hy : y ∈ L := coboundary_mem_selmerLocalCondition h hs v _ _ y fun i => ⟨m, rfl⟩
    refine ⟨x - y, sub_mem hx hy, fun i => ?_⟩
    funext g
    simp only [Pi.sub_apply, Submodule.coe_sub, hxe i]
    rfl
  · intro g
    have e := congrFun hm₂ g
    simp only [ArtinSoluble.cobd_apply] at e
    have hq : twoBlockCoordMap C (ρ.lin g m) = ρ₂.lin g (twoBlockCoordMap C m) := hseq.2.2.2.2.1 g m
    show twoBlockCoordMap C (hh g - ArtinSoluble.cobd ρ.lin m g) = _
    rw [map_sub, ArtinSoluble.cobd_apply, map_sub, hq, e]
    abel

theorem link_field_of_nodes (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) :
    ∀ᶠ S in far A, LinkField 𝔶 C X S := by
  obtain ⟨S₀, h₀⟩ := h.level
  filter_upwards [sols_le_far h, dualVanishing_of_nodes h C X S₀ h₀, selmer_of_link h C X S₀ h₀] with S hs hd hsel
  have := isCNL_quotient_of_sols_le₂ hs
  intro d₁ hd₁ d₂ hd₂ hN
  obtain ⟨T, hST, hTp, σ, _, v, hv⟩ := exists_level_reps S X
  obtain ⟨h₂, hh₂, hloc₂, hback⟩ := hsel hs T hST hTp v hv d₁ hd₁ d₂ hd₂ hN
  obtain ⟨hρ, hρ₁, hρ₂⟩ := isRep_adjoint_reps h C hs T hST
  obtain ⟨hj, hq, hex, hje, hqe, hjt⟩ := seq_exact (G := D.K.G) (k := Kap 𝔶) C (xRep h hs)
  have hdu := hd hs T hST hTp v hv
  obtain ⟨hh, hhmem, hhloc, hcob⟩ := lift_of_dual_fld (D := D) (S := T.set) (v := v) (A₀ := 𝒰 O D.K n ⧸ 𝔶) (κ := Kap 𝔶)
    (ρ := adjointTwistRep (xRep h hs)) (ρ₁ := rhoH C (xRep h hs)) (ρ₂ := adjointBlockRep C (xRep h hs))
    totallyComplex_K T.isLevel hv hρ hρ₁ hρ₂ (jH C) (twoBlockCoordMap C) hj hq hex hje hqe (jHTranspose C) hjt
    _ _
    (coboundary_mem_selmerLocalCondition h hs v _ _) (fun _ => Iff.rfl)
    hdu h₂ hh₂ hloc₂
  exact hback hh hhmem hhloc hcob

end ArtinAllFieldsProofs.TwoBlockLinking
