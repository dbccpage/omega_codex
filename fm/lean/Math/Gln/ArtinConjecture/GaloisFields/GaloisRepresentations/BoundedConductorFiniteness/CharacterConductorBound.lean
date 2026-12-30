import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.InducedTrace
set_option autoImplicit false
set_option maxHeartbeats 800000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem chr_bound (hLLC : LocalCorrespondence.LLC) (hA : WDa) (hB : WDb) (hC : WDc) (hCd : WeilDeligneDictionary.Conductors)
    (hTen : ArtinGalois.LocalGlobalCompatibilityInputs.TensorConductorBound) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y)
    (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y) (hD : ∀ b, D'.ψ b = D.ψ (e.tr b)) (n c : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) (U : WD x m) (RU : WD y m), m ≤ n → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U c → WD.IsRes e U RU →
      ∀ μ : Fin m → WD y 1, RU.tr = ∑ i, (μ i).tr → ∀ i, ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D' (μ i) C := by
  obtain ⟨oE, -, hoE⟩ := one_ex hB y
  obtain ⟨I, hI⟩ := ArtinGaloisProofs.InducedConductorBound.ind_ex e oE
  obtain ⟨f, hf0, hf⟩ := q_pow hLLC e
  obtain ⟨g1, hg1⟩ := exists_epsilon_exponent hP hL D' oE
  obtain ⟨gI, hgI⟩ := exists_epsilon_exponent hP hL D I
  obtain ⟨c', hc'⟩ := hTen a ε r hL x D (e.deg * 1) n c I
  obtain ⟨Lx, hLx⟩ := G_low hLLC hCd hL x D
  obtain ⟨Ly, hLy⟩ := G_low hLLC hCd hL y D'
  refine ⟨c' + e.deg * 1 * n + n * (e.deg * 1 * Lx) + f * g1.natAbs + gI.natAbs + Ly + 1,
    fun m U RU hm hU hRU μ hμ i => ?_⟩
  obtain ⟨T, hT⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 (e.deg * 1) m I U)
  have hTc := hc' m (e.deg * 1 * m) U T hm hU hT
  obtain ⟨gT, hgT⟩ := exists_epsilon_exponent hP hL D T
  have hTup := G_up hLLC hCd hL D T hTc hgT
  obtain ⟨F, hF⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.2 (Fin m) (fun _ => y) (fun _ => e) 1 μ)
  have hFT := fam_tr hLLC hA hB hC e oE hoE I hI U T (ArtinGaloisProofs.e_ranks.trace_of_isTensor hT) RU hRU μ hμ F hF
  choose W hW using fun j : Fin m => ArtinGaloisProofs.InducedConductorBound.ind_ex e (μ j)
  have hFW := ArtinGaloisProofs.InducedConductorBound.ind_tr (fun _ : Fin m => e) μ F hF W hW
  choose gW hgW using fun j => exists_epsilon_exponent hP hL D (W j)
  have hsum := epsilon_exponent_sum hL D W T (hFT ▸ hFW) gW hgW
  have hsT : ∑ j, gW j = gT := epsilon_exponent_unique hsum hgT
  have hlow : ∀ j, -((e.deg * 1 * Lx : ℕ) : ℤ) ≤ gW j := fun j => hLx _ (W j) (gW j) (hgW j)
  obtain ⟨gμ, hgμ⟩ := exists_epsilon_exponent hP hL D' (μ i)
  have hind := G_ind hL e hf D D' hD (μ i) oE (W i) I (hW i) hI (hgW i) hgI hgμ hg1
  have hμlow := hLy 1 (μ i) gμ hgμ
  set B : ℤ := ((e.deg * 1 * Lx : ℕ) : ℤ) with hB
  have hWi : gW i + B ≤ ∑ j, (gW j + B) :=
    Finset.single_le_sum (f := fun j => gW j + B) (fun j _ => by linarith [hlow j]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, hsT] at hWi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hWi
  have hB0 : 0 ≤ B := by positivity
  have hmn : (m : ℤ) * B ≤ n * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB0
  have hdm : ((e.deg * 1 * m : ℕ) : ℤ) ≤ ((e.deg * 1 * n : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left _ hm
  have hgIa : -gI ≤ |gI| := neg_le_abs gI
  have hf1 : (1 : ℤ) ≤ f := by exact_mod_cast hf0
  have hfg : (f : ℤ) * gμ ≤ c' + (e.deg * 1 * n : ℕ) + n * B + f * g1.natAbs + gI.natAbs := by
    have : (f : ℤ) * g1 ≤ f * |g1| := mul_le_mul_of_nonneg_left (le_abs_self g1) (by positivity)
    push_cast at hTup hdm ⊢
    nlinarith
  have hup : gμ ≤ c' + (e.deg * 1 * n : ℕ) + n * B + f * g1.natAbs + gI.natAbs := by
    by_cases h0 : gμ ≤ 0
    · have : (0 : ℤ) ≤ c' + (e.deg * 1 * n : ℕ) + n * B + f * g1.natAbs + gI.natAbs := by positivity
      linarith
    · push Not at h0
      have : gμ ≤ f * gμ := le_mul_of_one_le_left h0.le hf1
      linarith
  have habs : gμ.natAbs ≤ c' + e.deg * 1 * n + n * (e.deg * 1 * Lx) + f * g1.natAbs + gI.natAbs + Ly := by
    have h2 : (|gμ| : ℤ) ≤ ((c' + e.deg * 1 * n + n * (e.deg * 1 * Lx) + f * g1.natAbs + gI.natAbs + Ly : ℕ) : ℤ) := by
      rw [abs_le]; push_cast at hup hμlow ⊢; rw [hB] at hup; push_cast at hup
      have h9 : (0 : ℤ) ≤ (c' : ℤ) + e.deg * 1 * n + n * (e.deg * 1 * Lx) + f * |g1| + |gI| := by positivity
      constructor <;> linarith
    rw [← Int.natCast_natAbs] at h2
    exact_mod_cast h2
  exact condLe_of hgμ _ habs

end ArtinGaloisProofs.BoundedConductorFiniteness₂
