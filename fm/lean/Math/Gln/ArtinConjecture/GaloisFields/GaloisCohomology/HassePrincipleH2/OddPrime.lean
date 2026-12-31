import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.TrivializingSubgroup
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.BrauerClassFieldTheory
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RestrictionInjectiveH2
open Matrix ArtinGalois.Data DworkFamily.St
open scoped Pointwise

variable {l d : ℕ} [hl : Fact l.Prime]

theorem pTorsion_pi_zmod : ArtinSoluble.IsTorsionKilledByPow l (Fin d → ZMod l) := ⟨1, fun a => by funext i; simp [nsmul_eq_mul]⟩

theorem tw_id {g : AbsGaloisRat} (hg : cyclotomicCharModL l g = 1) (a : Fin d → ZMod l) :
    ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter l) (Fin d → ZMod l) g a = a := by
  unfold ArtinSoluble.PoitouTate₃.tw
  rw [ArtinSoluble.pmul_eq_of_cast (n := 1) (k := 1) (fun a => by funext i; simp [nsmul_eq_mul]) (by rw [Nat.cast_one]; exact hg) a,
    one_smul]

theorem mem_dec {v : ArtinSoluble.QPlace} {g : AbsGaloisRat} (hg : g ∈ v.D) : g ∈ DecompositionGroupAt v.ideal := by
  have := congrArg ArtinSoluble.QPlace.ideal (MulAction.mem_stabilizer_iff.1 hg)
  exact MulAction.mem_stabilizer_iff.2 this

theorem hasse_odd (h2 : l ≠ 2) (F : Fld) [FiniteDimensional ℚ F] (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
    (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)
    (F1 : Fld) [FiniteDimensional ℚ F1] (hF1 : ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1)
    (z : AbsGaloisRat → AbsGaloisRat → Fin d → ZMod l) (hz : IsContinuousTwoCocycle ρ F z)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → IsContinuousTwoCoboundary ρ (DecompositionGroupAt P ⊓ Gal F) z) :
    ∃ (y : AbsGaloisRat → Fin d → ZMod l) (V : Subgroup AbsGaloisRat), IsOpen (V : Set AbsGaloisRat) ∧
      (∀ a ∈ TrivializingSubgroup F ρ hρ h1, ∀ h ∈ V, y (a * h) = y a) ∧
      ∀ a ∈ TrivializingSubgroup F ρ hρ h1, ∀ b ∈ TrivializingSubgroup F ρ hρ h1, z a b = dd ρ y a b := by
  classical
  obtain ⟨inv, hB⟩ := ArtinSoluble.ClassicalResults.brauer_proof l
  set U := TrivializingSubgroup F ρ hρ h1 with hUd
  have hUo : IsOpen (U : Set AbsGaloisRat) := isOpen_trivializingSubgroup F ρ hρ h1 F1 hF1
  have hUF : ∀ g ∈ U, g ∈ Gal F := fun g hg => hg.1
  have hUρ : ∀ g ∈ U, ρ g = 1 := fun g hg => hg.2.1
  have htw : ∀ g ∈ U, ∀ a, ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter l) (Fin d → ZMod l) g a = a := fun g hg => tw_id hg.2.2
  obtain ⟨F2, hF2, hzF2⟩ := hz.2
  haveI := hF2
  obtain ⟨N, hN, hNo, hNle⟩ := exists_normal (V := U ⊓ Gal F2) (hUo.inter (isOpen_gal F2))
  set c : AbsGaloisRat → AbsGaloisRat → Fin d → ZMod l := fun a b => if a ∈ U ∧ b ∈ U then z a b else 0 with hcd
  have hsm : ArtinSoluble.PoitouTate₃.IsContinuousCochain2 c := by
    refine ⟨{ toSubgroup := N, isOpen' := hNo, isNormal' := hN }, ?_, ?_⟩
    · intro a j hj
      have hjU : j ∈ U := (hNle hj).1
      funext b
      simp only [hcd, U.mul_mem_cancel_right hjU]
      split_ifs with h
      · have := hzF2 a (hUF a h.1) b (hUF b h.2) j (hNle hj).2 1 (Gal F2).one_mem
        rwa [mul_one] at this
      · rfl
    · intro a b j hj
      have hjU : j ∈ U := (hNle hj).1
      simp only [hcd, U.mul_mem_cancel_right hjU]
      split_ifs with h
      · have := hzF2 a (hUF a h.1) b (hUF b h.2) 1 (Gal F2).one_mem j (hNle hj).2
        rwa [mul_one] at this
      · rfl
  have hZ : ∀ H' : Subgroup AbsGaloisRat, H' ≤ U → ArtinSoluble.PoitouTate₃.Z2 (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter l) (Fin d → ZMod l)) H' c :=
    fun H' hH' => ⟨hsm, fun a ha b hb e he => by
      have := hz.1 a (hUF a (hH' ha)) b (hUF b (hH' hb)) e (hUF e (hH' he))
      simp only [ArtinSoluble.PoitouTate₃.d2, htw a (hH' ha), hcd, if_pos (And.intro (hH' hb) (hH' he)),
        if_pos (And.intro (U.mul_mem (hH' ha) (hH' hb)) (hH' he)), if_pos (And.intro (hH' ha) (U.mul_mem (hH' hb) (hH' he))),
        if_pos (And.intro (hH' ha) (hH' hb))]
      rwa [hUρ a (hH' ha), one_mulVec] at this⟩
  have hlocal : ∀ v : ArtinSoluble.QPlace, inv U v (Fin d → ZMod l) c = 0 := by
    intro v
    rw [(hB.loc U hUo v).eq_zero pTorsion_pi_zmod (hZ _ inf_le_right)]
    obtain ⟨y, ⟨K, hK, hyK⟩, hy⟩ := hloc v.ideal v.isMaximal
    haveI := hK
    have hD : ∀ g ∈ v.D ⊓ U, g ∈ DecompositionGroupAt v.ideal ⊓ Gal F := fun g hg => ⟨mem_dec hg.1, hUF g hg.2⟩
    obtain ⟨N', hN', hN'o, hN'le⟩ := exists_normal (isOpen_gal K)
    have key : ∀ e ∈ v.D ⊓ U, ∀ e' ∈ v.D ⊓ U, e⁻¹ * e' ∈ N' → y e' = y e := fun e he e' he' h => by
      have := hyK e (hD e he) (e⁻¹ * e') ⟨hD _ ((v.D ⊓ U).mul_mem ((v.D ⊓ U).inv_mem he) he'), hN'le h⟩
      rwa [mul_inv_cancel_left] at this
    set u : AbsGaloisRat → Fin d → ZMod l := fun g => if h : ∃ e ∈ v.D ⊓ U, e⁻¹ * g ∈ N' then y h.choose else 0 with hud
    have hu : ∀ a ∈ v.D ⊓ U, u a = y a := fun a ha => by
      have h : ∃ e ∈ v.D ⊓ U, e⁻¹ * a ∈ N' := ⟨a, ha, by rw [inv_mul_cancel]; exact N'.one_mem⟩
      simp only [hud, dif_pos h]
      exact (key _ h.choose_spec.1 a ha h.choose_spec.2).symm
    have huN : ∀ g, ∀ j ∈ N', u (g * j) = u g := fun g j hj => by
      have iff : (∃ e ∈ v.D ⊓ U, e⁻¹ * (g * j) ∈ N') ↔ (∃ e ∈ v.D ⊓ U, e⁻¹ * g ∈ N') := by
        simp only [← mul_assoc, N'.mul_mem_cancel_right hj]
      by_cases h : ∃ e ∈ v.D ⊓ U, e⁻¹ * g ∈ N'
      · have h' := iff.2 h
        simp only [hud, dif_pos h, dif_pos h']
        refine key _ h.choose_spec.1 _ h'.choose_spec.1 ?_
        have e1 : h.choose⁻¹ * h'.choose = (h.choose⁻¹ * g) * j * (h'.choose⁻¹ * (g * j))⁻¹ := by group
        rw [e1]
        exact N'.mul_mem (N'.mul_mem h.choose_spec.2 hj) (N'.inv_mem h'.choose_spec.2)
      · simp only [hud, dif_neg h, dif_neg (mt iff.1 h)]
    refine ⟨u, ⟨{ toSubgroup := N', isOpen' := hN'o, isNormal' := hN' }, huN⟩, fun a ha b hb => ?_⟩
    simp only [ArtinSoluble.PoitouTate₃.d1, htw a ha.2, hcd, if_pos (And.intro ha.2 hb.2), hu a ha, hu b hb, hu _ ((v.D ⊓ U).mul_mem ha hb)]
    rw [hy a (hD a ha) b (hD b hb), hUρ a ha.2, one_mulVec]
    exact if_pos ⟨ha.2, hb.2⟩
  obtain ⟨u, ⟨Nu, hNu⟩, hu⟩ := hB.hasse hUo (conj_not_mem F ρ hρ h1 h2) pTorsion_pi_zmod (hZ U le_rfl) hlocal
  refine ⟨u, Nu.toSubgroup, Nu.isOpen, fun a _ h hh => hNu a h hh, fun a ha b hb => ?_⟩
  have := hu a ha b hb
  simp only [ArtinSoluble.PoitouTate₃.d1, htw a ha, hcd, if_pos (And.intro ha hb)] at this
  rw [this, dd, hUρ a ha, one_mulVec]

end ArtinGaloisProofs.RestrictionInjectiveH2
