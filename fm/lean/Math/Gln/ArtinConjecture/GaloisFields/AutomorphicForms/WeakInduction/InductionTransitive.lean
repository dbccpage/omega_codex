import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

section one
variable {F : Type} [Field F] [NumberField F]
theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Eventually.of_forall fun _ _ _ => rfl
theorem ae_mul {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a * b) (a' * b') := by
  filter_upwards [h, h'] with v x y m hm
  simp only [Pi.mul_apply, x m hm, y m hm]
theorem auto_congr {a b : Dat F} (h : EqAtAlmostAllPlaces a b) (ha : Auto a) : Auto b := by
  obtain ⟨S, hS, hA⟩ := ha
  exact ⟨S, hS, ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_symm h) hA⟩
end one

section tower
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

theorem under_under' (w : RamanujanSelberg.Pl M) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) := by
  ext1
  simp only [HeightOneSpectrum.under_asIdeal]
  exact Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal

theorem deg_tower (w : RamanujanSelberg.Pl M) : w.asIdeal.inertiaDeg (𝓞 F) =
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) := by
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_tower (R := 𝓞 F) (w.under (𝓞 K)).asIdeal w.asIdeal

theorem ind_ind (b : Dat M) : ind F (ind K b) = ind F b := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := F) (K := K) v),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := F) (K := M) v)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : RamanujanSelberg.Pl M => w.under (𝓞 K))
    (t := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := F) (K := K) v).toFinset) (fun w hw => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
      rw [under_under']; exact hw)]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := K) (K := M) u)]
  have hs : {w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := F) (K := M) v).toFinset | w.under (𝓞 K) = u} =
      (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (F := K) (K := M) u).toFinset := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [← under_under' (K := K), h, hu]
  rw [hs]
  by_cases hd : u.asIdeal.inertiaDeg (𝓞 F) ∣ m
  · rw [if_pos hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have e1 := deg_tower (F := F) (K := K) w
    rw [hw] at e1
    simp only [e1]
    by_cases h : u.asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) ∣ m
    · have h' : w.asIdeal.inertiaDeg (𝓞 K) ∣ m / u.asIdeal.inertiaDeg (𝓞 F) := (Nat.dvd_div_iff_mul_dvd hd).2 h
      rw [if_pos h', if_pos h, Nat.div_div_eq_div_mul]; push_cast; ring
    · have h' : ¬ w.asIdeal.inertiaDeg (𝓞 K) ∣ m / u.asIdeal.inertiaDeg (𝓞 F) :=
        fun h'' => h ((Nat.dvd_div_iff_mul_dvd hd).1 h'')
      rw [if_neg h', if_neg h, mul_zero]
  · rw [if_neg hd]
    refine (Finset.sum_eq_zero fun w hw => ?_).symm
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have e1 := deg_tower (F := F) (K := K) w
    rw [hw] at e1
    simp only [e1]
    rw [if_neg fun h => hd (dvd_trans (dvd_mul_right _ _) h)]
end tower
end ArtinGaloisProofs.WeakInductionTransitivity
