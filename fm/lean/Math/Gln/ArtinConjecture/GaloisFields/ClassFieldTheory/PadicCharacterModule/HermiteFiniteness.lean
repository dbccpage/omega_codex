import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.UniversalMap
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FiniteExtension

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.B3axis
open DworkFamily.St ArtinGalois.Data
open scoped Pointwise NumberField

variable {p : ℕ} [hp : Fact p.Prime]

def InertiaAwayFromConjugatePair (G Gv : Fld) (c : AbsGaloisRat) (Pv : Ideal Zb) : Set AbsGaloisRat :=
  {h | ∃ P : Ideal Zb, P.IsMaximal ∧ ¬ LieOverSamePlace Gv P Pv ∧ ¬ LieOverSamePlace Gv P (c • Pv) ∧ h ∈ Ine P ⊓ Gal G}

theorem p_mem_smul {c : AbsGaloisRat} {Pv : Ideal Zb} (h : (p : Zb) ∈ Pv) : (p : Zb) ∈ c • Pv := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : c⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb c⁻¹) p
  rw [e]
  exact h

theorem not_same {Gv : Fld} {P Pv : Ideal Zb} (hPv : (p : Zb) ∈ Pv) (hP : (p : Zb) ∉ P) :
    ¬ LieOverSamePlace Gv P Pv := by
  intro h
  apply hP
  have h1 : ((p : 𝓞 Gv)) ∈ Pv.under (𝓞 Gv) := by
    rw [Ideal.mem_under, map_natCast]
    exact hPv
  rw [LieOverSamePlace] at h
  rw [← h, Ideal.mem_under, map_natCast] at h1
  exact h1

theorem herm (G : Fld) (hG : FiniteDimensional ℚ G) (Gv : Fld) (c : AbsGaloisRat) (Pv : Ideal Zb) (hPv : Over p Pv) :
    ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧
      ∀ l, Good p (Gal G) c (InertiaAwayFromConjugatePair G Gv c Pv) l → ∀ g ∈ Gal Nf, (p : ℤ_[p]) ∣ l g := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨Nf, hNf, Hm⟩ := ArtinGaloisProofs.B3full.hermite G {p} p hG
  refine ⟨Nf, hNf, fun l hl g hg => ?_⟩
  let χ : AbsGaloisRat → ZMod p := fun h => PadicInt.toZMod (l h)
  have hadd : ∀ a ∈ Gal G, ∀ b ∈ Gal G, χ (a * b) = χ a + χ b := fun a ha b hb => by
    simp only [χ, hl.hom a ha b hb, map_add]
  have hopen : IsOpen ((Gal G : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen G
  have hca : ContinuousAt l 1 := hl.cont.continuousAt (hopen.mem_nhds (one_mem _))
  have hU : l ⁻¹' Metric.ball (l 1) 1 ∈ nhds (1 : AbsGaloisRat) :=
    hca.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨N₀, hN₀, hN₀U⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU
  let K := ArtinGaloisProofs.B3full.ker G χ hadd
  have hK : Gal (G ⊔ N₀) ≤ K := fun a ha => by
    have ha1 : a ∈ Gal G := ArtinGaloisProofs.B3full.gal_anti le_sup_left ha
    have ha2 : a ∈ (N₀.fixingSubgroup : Set AbsGaloisRat) := ArtinGaloisProofs.B3full.gal_anti le_sup_right ha
    have hb := hN₀U ha2
    simp only [Set.mem_preimage, Metric.mem_ball, hl.one, dist_zero_right] at hb
    refine ⟨ha1, ?_⟩
    simp only [χ]
    rw [toZMod_eq_zero_iff, ← PadicInt.norm_lt_one_iff_dvd]
    exact hb
  have hKc : IsClosed (K : Set AbsGaloisRat) :=
    (⟨K, Subgroup.isOpen_mono hK (ArtinGaloisProofs.B3full.gal_open _ (ArtinGaloisProofs.B3full.fin_sup hG hN₀))⟩ : OpenSubgroup AbsGaloisRat).isClosed
  let Ω : Fld := IntermediateField.fixedField K
  have hΩ : CharactersWithLocalConditions.Gal Ω = K := InfiniteGalois.fixingSubgroup_fixedField ⟨K, hKc⟩
  have hle : Ω ≤ G ⊔ N₀ := by
    refine (IntermediateField.fixedField_antitone hK).trans ?_
    exact le_of_eq (InfiniteGalois.fixedField_fixingSubgroup _)
  have hfd : FiniteDimensional ℚ Ω := by
    have := ArtinGaloisProofs.B3full.fin_sup hG hN₀
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hGΩ : G ≤ Ω := by
    refine (IntermediateField.le_iff_le _ _).2 fun a ha => ?_
    exact ha.1
  have hr : G.relfinrank Ω ≤ p := by
    rw [(CharactersWithLocalConditions.relfinrank_eq hGΩ).1, hΩ]
    exact ArtinGaloisProofs.B3full.ker_relIndex G χ hadd
  have hur : ∀ P : Ideal Zb, P.IsMaximal → AutomorphyLiftingStatement.Off {p} P → ∀ a ∈ Ine P ⊓ Gal G, χ a = 0 := by
    intro P hP ho a ha
    have hpP : (p : Zb) ∉ P := ho p (Finset.mem_singleton_self p) hp.out
    have h0 := hl.zero a ⟨P, hP, not_same hPv.2 hpP, not_same (p_mem_smul hPv.2) hpP, ha⟩
    simp only [χ, h0, map_zero]
  have hle' := Hm Ω hfd hGΩ hr (fun P hP ho a ha => by rw [hΩ]; exact ⟨ha.2, hur P hP ho a ha⟩)
  have hgK : g ∈ K := by rw [← hΩ]; exact ArtinGaloisProofs.B3full.gal_anti hle' hg
  exact (toZMod_eq_zero_iff _).1 hgK.2

theorem exists_isW (G Gv : Fld) (hG : FiniteDimensional ℚ G) (c : AbsGaloisRat) (Pv : Ideal Zb) (hPv : Over p Pv) :
    ∃ (d : ℕ) (a : AbsGaloisRat → Fin d → ℤ_[p]), IsAbelianProPQuotient₂ G Gv c Pv d a := by
  obtain ⟨Nf, hNf, hN⟩ := herm G hG Gv c Pv hPv
  have hfd : FiniteDimensional ℚ (Nf ⊔ G : Fld) := ArtinGaloisProofs.B3full.fin_sup hNf hG
  have hfin : Finite (AbsGaloisRat ⧸ Gal (Nf ⊔ G)) :=
    Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen (Nf ⊔ G))
  have hcpt : IsCompact ((Gal G : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    (IntermediateField.fixingSubgroup_isClosed G).isCompact
  obtain ⟨d, a, h1, h2, h3, h4, h5, h6⟩ := exists_W (p := p) (Z := InertiaAwayFromConjugatePair G Gv c Pv) (c := c) hcpt (Gal (Nf ⊔ G))
    (ArtinGaloisProofs.B3full.gal_anti le_sup_right) (fun l hl n hn => hN l hl n (ArtinGaloisProofs.B3full.gal_anti le_sup_left hn))
  exact ⟨d, a, ⟨h1, h2, h3, fun P hP n1 n2 h hh => h4 h ⟨P, hP, n1, n2, hh⟩, h5,
    fun lam e1 e2 e3 e4 => h6 lam ⟨e1, e2, e3, fun z ⟨P, hP, n1, n2, hz⟩ => e4 P hP n1 n2 z hz⟩⟩⟩

end ArtinGaloisProofs.B3axis
