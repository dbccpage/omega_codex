import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TemperedDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section near
variable {k : Type} [Field k] [NumberField k]

theorem near_symm {f g : RamanujanSelberg.Form k} (h : Near f g) : Near g f := ae_symm h
theorem near_trans {f g h : RamanujanSelberg.Form k} (h1 : Near f g) (h2 : Near g h) : Near f h := ae_trans h1 h2

theorem sum_swap {ι : Type} [Fintype ι] (L : List (RamanujanSelberg.Form k)) (g : RamanujanSelberg.Form k → ι → ℂ) :
    (L.map fun h => ∑ j, g h j).sum = ∑ j, (L.map fun h => g h j).sum := by
  induction L with
  | nil => simp
  | cons f L ih => simp [ih, Finset.sum_add_distrib]

end near

section LimitStatement
variable {k : Type} [Field k] [NumberField k] (π' : RamanujanSelberg.Form k) {R : ℕ} (τ : Fin R → RamanujanSelberg.Form k)
  (U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k)

def ChosenIsobaricSum (h : RamanujanSelberg.Form k) : RamanujanSelberg.RealIsobaricSum k := if H : Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces then U h H.1 H.2 else ofList []

def val (h : RamanujanSelberg.Form k) : ℂ := ip (isobaricSumDatum (ChosenIsobaricSum U h)) (cuspFormDatum π')

def mlt (h : RamanujanSelberg.Form k) : ℕ := (Finset.univ.filter fun j => Near h (τ j)).card

def phi (j : Fin R) : ℂ :=
  if H : ∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j) then val π' U H.choose / mlt τ H.choose else 0

variable {π' τ U}

theorem isSum_chosenIsobaricSum (hU : ∀ h H1 H2, IsSum (U h H1 H2)) (h : RamanujanSelberg.Form k) : IsSum (ChosenIsobaricSum U h) := by
  unfold ChosenIsobaricSum; split_ifs with H
  · exact hU h H.1 H.2
  · exact isSum_ofList fun _ hf => by simp at hf

theorem sumDatum_chosenIsobaricSum (hU : ∀ h H1 H2, IsSum (U h H1 H2)) (h : RamanujanSelberg.Form k) : isobaricSumDatum (ChosenIsobaricSum U h) = dL (toL (ChosenIsobaricSum U h)) :=
  sumDatum_eq_listDatum_toList (isSum_chosenIsobaricSum hU h).1

theorem finiteNorm_chosenIsobaricSum (hO : Orth) (hU : ∀ h H1 H2, IsSum (U h H1 H2)) (h : RamanujanSelberg.Form k) : HasFiniteNorm (isobaricSumDatum (ChosenIsobaricSum U h)) := by
  rw [sumDatum_chosenIsobaricSum hU]; exact finN_dL hO (allSpherical_toList_of_isSum (isSum_chosenIsobaricSum hU h))

theorem bdP_datS_Uc (hL : LuoRudnickSarnakExponentBound) (hU : ∀ h H1 H2, IsSum (U h H1 H2)) (h : RamanujanSelberg.Form k) : HasExponentBound (isobaricSumDatum (ChosenIsobaricSum U h)) := by
  rw [sumDatum_chosenIsobaricSum hU]; exact bdP_dL hL (allSpherical_toList_of_isSum (isSum_chosenIsobaricSum hU h))

variable (π : RamanujanSelberg.Form k)

theorem val_eq (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hπ' : Sph π'.φ)
    (hU : ∀ h H1 H2, IsSum (U h H1 H2) ∧ EqAtAlmostAllPlaces (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π * cuspFormDatum h) ∧
      ((∀ j, ¬ Near h (τ j)) → Pair (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π') 0))
    {h : RamanujanSelberg.Form k} (hs : Sph h.φ) (ht : h.IsTemperedAtAlmostAllPlaces) :
    val π' U h = ∑ j, if Near h (τ j) then phi π' τ U j else 0 := by
  have hU1 : ∀ h H1 H2, IsSum (U h H1 H2) := fun h H1 H2 => (hU h H1 H2).1
  have hUc : ∀ g (H1 : Sph g.φ) (H2 : g.IsTemperedAtAlmostAllPlaces), ChosenIsobaricSum U g = U g H1 H2 := fun g H1 H2 => by
    unfold ChosenIsobaricSum; rw [dif_pos ⟨H1, H2⟩]
  by_cases hn : ∀ j, ¬ Near h (τ j)
  · have := (hU h hs ht).2.2 hn
    rw [val, hUc h hs ht, datumInner_eq_of_pair this]
    symm; exact Finset.sum_eq_zero fun j _ => by rw [if_neg (hn j)]
  · simp only [not_forall, not_not] at hn
    obtain ⟨j0, hj0⟩ := hn
    have hm : 0 < mlt τ h := Finset.card_pos.2 ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩⟩
    have key : ∀ j, Near h (τ j) → phi π' τ U j = val π' U h / mlt τ h := by
      intro j hj
      have H : ∃ g : RamanujanSelberg.Form k, Sph g.φ ∧ g.IsTemperedAtAlmostAllPlaces ∧ Near g (τ j) := ⟨h, hs, ht, hj⟩
      rw [phi, dif_pos H]
      obtain ⟨g1, g2, g3⟩ := H.choose_spec
      set g := H.choose
      have hgh : Near g h := near_trans g3 (near_symm hj)
      have hmlt : mlt τ g = mlt τ h := by
        unfold mlt; congr 1; ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 => near_trans (near_symm hgh) h1, fun h1 => near_trans hgh h1⟩
      have hval : val π' U g = val π' U h := by
        unfold val
        rw [hUc g g1 g2, hUc h hs ht]
        have a1 := (hU g g1 g2).2.1
        have a2 := (hU h hs ht).2.1
        have e : EqAtAlmostAllPlaces (isobaricSumDatum (U g g1 g2)) (isobaricSumDatum (U h hs ht)) :=
          ae_trans a1 (ae_trans (ae_mul (ae_refl _) hgh) (ae_symm a2))
        have b1 := bdP_datS_Uc hL hU1 g; rw [hUc g g1 g2] at b1
        have b2 := bdP_datS_Uc hL hU1 h; rw [hUc h hs ht] at b2
        have f1 := finiteNorm_chosenIsobaricSum hO hU1 g; rw [hUc g g1 g2] at f1
        exact ((ae_ip' b1 b2 (hasExponentBound_formDatum hL hπ') e f1 (finiteNorm_formDatum hO hπ')).2).symm
      rw [hval, hmlt]
    calc val π' U h = ∑ j ∈ Finset.univ.filter (fun j => Near h (τ j)), val π' U h / mlt τ h := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold mlt at hm ⊢
          have hm' : ((Finset.univ.filter fun j => Near h (τ j)).card : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
          rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hm', mul_one]
      _ = ∑ j, if Near h (τ j) then phi π' τ U j else 0 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by split_ifs with hj; exacts [(key j hj).symm, rfl]

end LimitStatement
end ArtinGaloisProofs.e_core
