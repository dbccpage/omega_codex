import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.WeakLimitOfSums
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.LocalGlobalCompatibilityInputs

theorem char_sat {F : Type} [Field F] [NumberField F] (hk : HeckeCharacterRankOneForm) (f : RamanujanSelberg.Form F) (hn : f.n = 1) (v : RamanujanSelberg.Pl F)
    {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v f.φ a) : ∃ z : ℂ, a = {z} ∧ ‖z‖ = 1 := by
  obtain ⟨n, pos, φ, cu⟩ := f
  change n = 1 at hn
  subst hn
  change RamanujanSelberg.Sat v φ a at hs
  obtain ⟨χ, -, hχ⟩ := (hk F).2 φ cu
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hs.1
  refine ⟨z, rfl, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have h := hs.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.e_tw.hecke_one hs.2.1, one_mul] at h
  simp [Multiset.esymm, Multiset.powersetCard_one] at h
  have hne : φ 1 ≠ 0 := ArtinGaloisProofs.e_tw.chi_one cu
  have hn := congrArg norm h
  rw [hχ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)), norm_mul, norm_mul, Circle.norm_coe, mul_one] at hn
  have hp : ‖φ 1‖ ≠ 0 := norm_ne_zero_iff.2 hne
  field_simp at hn
  linarith

theorem char_le {F : Type} [Field F] [NumberField F] (hk : HeckeCharacterRankOneForm) (f : RamanujanSelberg.Form F) (hn : f.n = 1) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ‖cuspFormDatum f v m‖ ≤ 1 := by
  change ‖ps (sat f.φ v) m‖ ≤ 1
  by_cases hx : ∃ a, RamanujanSelberg.Sat v f.φ a
  · obtain ⟨z, hz, h1⟩ := char_sat hk f hn v (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec hx)
    simp [hz, ps, h1]
  · rw [sat, dif_neg hx]; simp [ps]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_le {b : Dat K} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w m, ‖b w m‖ ≤ C) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ‖ind F b v m‖ ≤ C * Module.finrank F K := by
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v,
    Nat.cast_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs with hd
  · rw [norm_mul, Complex.norm_natCast, mul_comm C]
    refine mul_le_mul ?_ (h _ _) (norm_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  · simp only [norm_zero]; positivity

theorem ind_ae {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  have hfin := (Filter.eventually_cofinite.1 h).image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)
  filter_upwards [hfin.compl_mem_cofinite] with v hv m hm
  refine finsum_mem_congr rfl fun w hw => ?_
  split_ifs with hd
  · congr 1
    by_contra hne
    exact hv ⟨w, fun hall => hne (hall _ (Nat.div_pos (Nat.le_of_dvd hm hd) (Ideal.inertiaDeg_pos _ _))), hw⟩
  · rfl

theorem hb_ind_of_bounded {b : Dat K} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w m, ‖b w m‖ ≤ C) : HasPositiveBound (ind F b) :=
  ⟨1 / 2, by norm_num, bd_of_le fun v m _ => ind_le hC h v m⟩

theorem char_mul (hk : HeckeCharacterRankOneForm) (f g : RamanujanSelberg.Form K) (hf : f.n = 1) (hg : g.n = 1) (w : RamanujanSelberg.Pl K) (m : ℕ) :
    ‖(cuspFormDatum f * cuspFormDatum g) w m‖ ≤ 1 ∧ ‖(cuspFormDatum f * star (cuspFormDatum g)) w m‖ ≤ 1 := by
  simp only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, and_self]
  exact mul_le_one₀ (char_le hk f hf w m) (norm_nonneg _) (char_le hk g hg w m)

theorem temperedAE_of_ae_ind_character (hk : HeckeCharacterRankOneForm) (hD : WeakTransferIffDataEq) (g : RamanujanSelberg.Form K) (hg : Sph g.φ) (hn : g.n = 1) (π : RamanujanSelberg.Form F) (hπ : Sph π.φ)
    (h : EqAtAlmostAllPlaces (ind F (cuspFormDatum g)) (cuspFormDatum π)) : π.IsTemperedAtAlmostAllPlaces := by
  let S : RamanujanSelberg.RealIsobaricSum F := ⟨1, fun _ => π, fun _ => 0⟩
  have hS : IsSum S := ⟨fun _ => rfl, fun _ => hπ⟩
  have e : isobaricSumDatum S = cuspFormDatum π := by rw [datS_eq_sum_datF hS.1]; simp [S]
  have hw := ((hD F K).1 g S hg hS).2 (by rw [e]; exact ae_symm h)
  filter_upwards [hw.2.2.2, ArtinGaloisProofs.WeakTransferDataEquality.good_ae (F := F) g hg] with v hv hgood
  obtain ⟨b, hb, he⟩ := hv (fun w => sat g.φ w) fun w hw => ⟨(hgood w hw).1, ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hgood w hw).2⟩
  refine ⟨b 0, hb 0, fun z hz => ?_⟩
  have hz' : z ∈ ∑ i : Fin 1, (b i).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-S.x i) : ℝ) := by
    simpa [S] using hz
  have hm : z ∈ ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter (fun w => sat g.φ w) v := by
    rw [← ArtinGaloisProofs.WeakTransferDataEquality.finsum_eq_inducedSatakeParameter]; exact he ▸ hz'
  unfold ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter at hm
  rw [Multiset.mem_sum] at hm
  obtain ⟨w, hw', hm⟩ := hm
  rw [Multiset.mem_bind] at hm
  obtain ⟨u, hu, hm⟩ := hm
  have hf := Ideal.inertiaDeg_pos (R := 𝓞 F) w.asIdeal
  rw [Polynomial.mem_nthRoots hf] at hm
  obtain ⟨u', hu', h1⟩ := char_sat hk g hn w (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hgood w (ArtinGaloisProofs.WeakTransferDataEquality.under_eq hw')).2)
  change u ∈ sat g.φ w at hu
  rw [hu', Multiset.mem_singleton] at hu
  subst hu
  rw [← hm, norm_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hf.ne').1 h1

end ArtinGaloisProofs.AutomorphicInductionCharacters
