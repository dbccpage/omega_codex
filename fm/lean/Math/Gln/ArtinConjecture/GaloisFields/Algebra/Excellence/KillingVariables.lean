import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.CoheightDimension

variable (O : Type) [CommRing O] [IsLocalRing O]

def psi {n b : ℕ} (e : Fin b ↪ Fin n) : MvPowerSeries (Fin n) O →+* MvPowerSeries (Fin b) (ResidueField O) :=
  (MvPowerSeries.map (residue O)).comp (killCompl (R := O) e).toRingHom

theorem psi_surj {n b : ℕ} (e : Fin b ↪ Fin n) : Function.Surjective (psi O e) := by
  intro G
  let F0 : MvPowerSeries (Fin b) O := fun d => (residue_surjective (coeff d G)).choose
  refine ⟨rename e F0, ?_⟩
  ext d
  simp only [psi, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    killCompl_rename_app, coeff_map]
  exact (residue_surjective (coeff d G)).choose_spec

theorem ker_psi [IsNoetherianRing O] {n b : ℕ} (e : Fin b ↪ Fin n) :
    RingHom.ker (psi O e) = ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ := by
  classical
  apply le_antisymm
  · intro F hF
    have h1 : killCompl (R := O) e F ∈ RingHom.ker (MvPowerSeries.map (Ideal.Quotient.mk (maximalIdeal O)) :
        MvPowerSeries (Fin b) O →+* _) := hF
    rw [Ultrapatching.ker_map_eq _ (IsNoetherian.noetherian _)] at h1
    have h2 : rename e (killCompl (R := O) e F) ∈ (maximalIdeal O).map (C (σ := Fin n)) := by
      have := Ideal.mem_map_of_mem (rename (R := O) e).toRingHom h1
      rwa [Ideal.map_map, show (rename (R := O) e).toRingHom.comp (C (σ := Fin b)) = C from
        RingHom.ext fun r => by simp] at this
    have h3 : F - rename e (killCompl (R := O) e F) ∈ Ideal.span (MvPowerSeries.X '' (Set.range e)ᶜ) := by
      have := (ArtinSoluble.CA.mem_span_X_pow (R := O) 1 ((Set.range e)ᶜ).toFinset (F - rename e (killCompl (R := O) e F))).2
      simp only [pow_one, Set.coe_toFinset] at this
      refine this fun d hd => ?_
      have hs : (d.support : Set (Fin n)) ⊆ Set.range e := by
        intro i hi
        by_contra h
        have := hd i (by simpa using h)
        simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hi
        omega
      rw [← Finsupp.embDomain_comapDomain hs, map_sub, coeff_embDomain_rename, coeff_killCompl, sub_self]
    have : F = rename e (killCompl (R := O) e F) + (F - rename e (killCompl (R := O) e F)) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h2) (Ideal.mem_sup_right h3)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro o ho
      simp only [Ideal.mem_comap, RingHom.mem_ker, psi, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, killCompl_C, map_C]
      rw [(residue_eq_zero_iff o).2 ho, map_zero]
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, psi, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [killCompl_X_eq_zero hi, map_zero]

theorem specialization_isPrime_and_ringKrullDim [IsNoetherianRing O] {n b : ℕ} (e : Fin b ↪ Fin n) :
    (ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ).IsPrime ∧
      ringKrullDim (MvPowerSeries (Fin n) O ⧸ ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ) = b := by
  rw [← ker_psi O e]
  have eq := RingHom.quotientKerEquivOfSurjective (psi_surj O e)
  haveI : IsDomain (MvPowerSeries (Fin b) (ResidueField O)) := NoZeroDivisors.to_isDomain _
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  rw [eq.ringKrullDim, ArtinSoluble.CA.ringKrullDim_mvPowerSeries, ringKrullDim_eq_zero_of_field, Fintype.card_fin, zero_add]

end ArtinGaloisProofs.CoheightDimension
