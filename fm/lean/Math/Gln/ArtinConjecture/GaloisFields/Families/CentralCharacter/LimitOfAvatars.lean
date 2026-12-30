import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.LimitStatements
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.LimitCharacterUnramified
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

variable {R : Type} [CommRing R]

theorem glOne_entry_mul₂ (A C : GL (Fin 1) R) : (A * C).val 0 0 = A.val 0 0 * C.val 0 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem glOne_entry_pow₂ (A : GL (Fin 1) R) (k : ℕ) : (A ^ k).val 0 0 = A.val 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, glOne_entry_mul₂, ih, pow_succ]

theorem glOne_entry_one : (1 : GL (Fin 1) R).val 0 0 = 1 := by simp

theorem good_of {B : Base} {K : DworkFamily.St.Fld} {N : Subgroup AbsGaloisRat} {M b : ℕ} {ρ : Rep B.p 1} (hr : DworkFamily.St.IsRep K ρ)
    (hf : ∀ g ∈ Gal K, ρ g ^ M = 1) (hc : ∀ g ∈ N, ‖(ρ g).val 0 0 - 1‖ < 1)
    (hb : ∃ T : Finset ℕ, T.card ≤ b ∧ ∀ v : ArtinSoluble.QPlace, v.char ∉ T → ∀ g ∈ v.I, g ∈ Gal K ∧ ρ g = 1) :
    Good (Gal K) N M b fun g => (ρ g).val 0 0 where
  mul x hx y hy := by
    show (ρ (x * y)).val 0 0 = (ρ x).val 0 0 * (ρ y).val 0 0
    rw [hr.1 x hx y hy, glOne_entry_mul₂]
  cont := (continuous_id.matrix_elem 0 0).comp_continuousOn hr.2
  fin g hg := by
    show (ρ g).val 0 0 ^ M = 1
    rw [← glOne_entry_pow₂, hf g hg, glOne_entry_one]
  cong := hc
  ram := by
    obtain ⟨T, hT, h⟩ := hb
    exact ⟨T, hT, fun v hv g hg => ⟨(h v hv g hg).1, by show (ρ g).val 0 0 = 1; rw [(h v hv g hg).2, glOne_entry_one]⟩⟩

end ArtinGaloisProofs.F8c_lim

open ArtinGalois.Fam ArtinGaloisProofs.F8c_lim in
theorem ArtinGalois.Fam.F8c_lim.n_join_holds : ArtinGalois.Fam.F8c_lim.N_join := by
  unfold ArtinGalois.Fam.F8c_lim.N_join ArtinGalois.Fam.F8_cen.N_Lim
  intro h1 h2 h3 _ hUp hIns hO hS hFamilyThroughAnchor hFrob
  unfold ArtinGalois.Fam.F8_cen.Lim AllF
  intro B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hC
  obtain ⟨M, hM, hfin⟩ := h1 hUp hIns hO hS hFamilyThroughAnchor hFrob B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hC
  obtain ⟨hR, b, hb⟩ := h2 hUp hIns hO hS hFamilyThroughAnchor hFrob B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hC
  obtain ⟨N, hN, hNo, hNG, hcong⟩ := h3 hUp hIns hO hS hFamilyThroughAnchor hFrob B D c 𝔊 φ0 𝓕 χ x Fs ρ hA hC
  have hG : IsOpen ((DworkFamily.St.Gal D.K : Subgroup DworkFamily.St.AbsGaloisRat) : Set DworkFamily.St.AbsGaloisRat) := D.K.fixingSubgroup_isOpen
  have hE : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Good (DworkFamily.St.Gal D.K) N M b fun g => (ρ n g).val 0 0 := by
    filter_upwards [hC, hfin, hb, hcong] with n hCn hfn hbn hcn
    obtain ⟨_, _, _, hbel⟩ := hCn
    exact good_of hbel.2.1 hfn hcn hbn
  have hGK : ∀ g, g ∈ (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) ↔ ArtinSoluble.toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K :=
    fun _ => Iff.rfl
  have hR' : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ v : ArtinSoluble.QPlace, (∀ s ∈ D.S0, ¬ Lies v.ideal s) → (∀ i, ¬ Lies v.ideal (D.q i m)) →
      ∀ g ∈ v.I, g ∈ DworkFamily.St.Gal D.K → (ρ m g).val 0 0 = 1 :=
    hR.mono fun m hm v h1 h2 g hg hgK => by rw [hm v h1 h2 g hg hgK, glOne_entry_one]
  refine ⟨lchar hM hG hN hNo hNG hE hGK, lchar_open hM hG hN hNo hNG hE hGK,
    fun g hg => lchar_ramKer D hM hG hN hNo hNG hE hGK hR' g hg,
    fun s g hs hg => lchar_tendsto hM hG hN hNo hNG hE hGK s g hs hg⟩
