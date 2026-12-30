import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Symmetry
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph Equiv
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k)

theorem iwasawaExponent_eq_of_mul_integral {l : Fin n → ℤ} {g k0 : GL (Fin n) (w.adicCompletion k)} (hk0 : k0 ∈ IntegralGLSubgroup w (Fin n))
    (e : g = tμ n w l * k0) : iwasawaExponent₂ g = l := by
  obtain ⟨k', a, b, e'⟩ := (iwasawa_GL g).choose_spec.choose_spec
  exact iwasawa_unique b UniT.one a hk0 (e'.symm.trans (by rw [e, one_mul]))

theorem main_ind : ∀ (m : ℕ) (l : Fin n → ℤ), Antitone l → (hI l).toNat = m → Gd w l (ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro l hl hm
  obtain ⟨J, hJ⟩ := ex_reps (v := w) (tμ n w l)
  have hb : ∀ h ∈ J, (∀ c : Fin n, ∀ S : Finset (Fin n), S.card = (Ici c).card →
      ∑ i ∈ Ici c, l i ≤ ∑ i ∈ S, iwasawaExponent₂ h i) ∧ ∑ i, iwasawaExponent₂ h i = ∑ i, l i := fun h hh => by
    obtain ⟨u, hu, v', hv, e⟩ := hJ.1 h hh
    exact iwasawaExponent_partialSum_bound hl hu hv e
  have G2 : ∀ h ∈ J.filter (fun h => ¬ iwasawaExponent₂ h = l),
      Gd w l (fun t => (δnh w (iwasawaExponent₂ h) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (iwasawaExponent₂ h) t) := by
    intro h hh
    obtain ⟨hJh, hne⟩ := Finset.mem_filter.1 hh
    obtain ⟨ha, hs⟩ := hb h hJh
    rcases straight (iwasawaExponent₂ h) with z | ⟨hk, hf⟩
    · exact Gd_congr_of_eq_on_NZt (isHeckeAlternantCombination_zero l) fun t _ => by simp [z t]
    · have T := kap_tail ha
      have s : ∑ i, kap (iwasawaExponent₂ h) i = ∑ i, l i := (kap_sum _).trans hs
      have hdom := dominanceLe_of_tail_sums hk hl T s
      have hlt : hI (kap (iwasawaExponent₂ h)) < hI l := by
        rcases hI_lt T s with e | e
        · exact absurd (kap_eq_self ha e) hne
        · exact e
      have hIH := ih _ (by rw [← hm]; have := hI_nonneg hk; omega) (kap (iwasawaExponent₂ h)) hk rfl
      have := isHeckeAlternantCombination_smul ((δnh w (iwasawaExponent₂ h) : ℂ) * (((shiftedExponentSort (iwasawaExponent₂ h)).sign : ℤ) : ℂ)) (isHeckeAlternantCombination_mono hIH hdom)
      exact Gd_congr_of_eq_on_NZt this fun t _ => by rw [hf t]; ring
  have hJ1 : (J.filter (fun h => iwasawaExponent₂ h = l)).Nonempty := by
    obtain ⟨j, ⟨hj, hj2⟩, -⟩ := hJ.2 1 (one_mem _) 1 (one_mem _)
    refine ⟨j, Finset.mem_filter.2 ⟨hj, iwasawaExponent_eq_of_mul_integral w (inv_mem hj2) ?_⟩⟩
    group
  have hδ : (δnh w l : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
  have hc : ((J.filter (fun h => iwasawaExponent₂ h = l)).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hJ1).ne'
  have key : ∀ t, NZt t → ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l t = (((J.filter (fun h => iwasawaExponent₂ h = l)).card : ℂ) * δnh w l)⁻¹ *
      (ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (tμ n w l) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t -
        ∑ h ∈ J.filter (fun h => ¬ iwasawaExponent₂ h = l), (δnh w (iwasawaExponent₂ h) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (iwasawaExponent₂ h) t) := by
    intro t ht
    rw [expand w l hJ t ht, ← sum_filter_add_sum_filter_not J (fun h => iwasawaExponent₂ h = l), add_sub_cancel_right]
    have : ∑ h ∈ J.filter (fun h => iwasawaExponent₂ h = l), (δnh w (iwasawaExponent₂ h) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (iwasawaExponent₂ h) t =
        (J.filter (fun h => iwasawaExponent₂ h = l)).card * δnh w l * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l t := by
      rw [sum_congr rfl fun h hh => by rw [(Finset.mem_filter.1 hh).2], sum_const, nsmul_eq_mul]; ring
    rw [this]; field_simp
  have Gl := Gd_lamG_mul_altA (w := w) hl
  have G2s := isHeckeAlternantCombination_sum _ _ G2
  have := isHeckeAlternantCombination_smul ((((J.filter (fun h => iwasawaExponent₂ h = l)).card : ℂ) * δnh w l)⁻¹) (isHeckeAlternantCombination_add Gl (isHeckeAlternantCombination_smul (-1) G2s))
  exact Gd_congr_of_eq_on_NZt this fun t ht => by rw [key t ht]; ring

def gp (ϖ : (w.adicCompletion k)ˣ) (μ : Fin n → ℤ) : GL (Fin n) (w.adicCompletion k) := dg fun i => ϖ ^ μ i

theorem val_zpow' {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (m : ℤ) :
    Valued.v ((ϖ ^ m : (w.adicCompletion k)ˣ) : w.adicCompletion k) = WithZero.exp (-m) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]

theorem gp_injective₂ {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) : Function.Injective (gp (n := n) w ϖ) := fun μ μ' e => by
  funext i
  have := congrArg (fun g : GL (Fin n) (w.adicCompletion k) => Valued.v (g.val i i)) e
  simp only [gp, diagonalGL_val, diagonal_apply_eq, val_zpow' w hϖ] at this
  exact neg_injective (WithZero.exp_injective this)

theorem exists_gp_eq_mul_integral {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (μ : Fin n → ℤ) :
    ∃ k0 ∈ IntegralGLSubgroup w (Fin n), gp w ϖ μ = tμ n w μ * k0 := by
  refine ⟨dg fun i => (unif w ^ μ i)⁻¹ * ϖ ^ μ i, diagonal_mem_integralGL_iff.2 fun i => ?_, ?_⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow,
      norm_of_val w (val_zpow' w hϖ (μ i))]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (residueCard_pos₃ w).ne')
  · rw [gp, tμ, ← diagonalGL_mul₂]; congr 1; funext i; simp

theorem lamG_mul_integral (t : Fin n → ℂ) (g : GL (Fin n) (w.adicCompletion k)) {k0 : GL (Fin n) (w.adicCompletion k)}
    (hk0 : k0 ∈ IntegralGLSubgroup w (Fin n)) : ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (g * k0) = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  rw [heckeEigenvalue_eq_sum_sphericalFunction w t _ (reps_congr (one_mem _) hk0 (by group) hJ), heckeEigenvalue_eq_sum_sphericalFunction w t g hJ]

theorem clause2 (ϖ : (w.adicCompletion k)ˣ) (l : Fin n → ℤ) (hϖ : RamanujanSelberg.Unif w ϖ) (hl : Antitone l) :
    ∃ (s : Finset (GL (Fin n) (w.adicCompletion k))) (c : GL (Fin n) (w.adicCompletion k) → ℂ),
      (∀ g ∈ s, ∃ μ, ArtinGalois.AutomorphicAnalyticInputs.DomLe μ l ∧ ArtinGalois.AutomorphicAnalyticInputs.dpow w ϖ μ g) ∧
      ∀ t : Fin n → ℂ, (∀ i, t i ≠ 0) →
        ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l t = (∑ g ∈ s, c g * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t := by
  obtain ⟨d, hd, hF⟩ := main_ind w _ l hl rfl
  refine ⟨d.support.image (gp w ϖ), fun g => d (Function.invFun (gp w ϖ) g), fun g hg => ?_, fun t ht => ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨μ, hd μ hμ, diagonalGL_val _⟩
  · rw [hF t ht, HeckeEigenvalueCombination, Finsupp.sum, sum_image fun x _ y _ e => gp_injective₂ w hϖ e]
    congr 1
    refine sum_congr rfl fun μ _ => ?_
    obtain ⟨k0, hk0, e⟩ := exists_gp_eq_mul_integral w hϖ μ
    show _ = d (Function.invFun (gp w ϖ) (gp w ϖ μ)) * _
    rw [Function.leftInverse_invFun (gp_injective₂ w hϖ) μ, e, lamG_mul_integral w t _ hk0]

end ArtinGaloisProofs.a12_satake
