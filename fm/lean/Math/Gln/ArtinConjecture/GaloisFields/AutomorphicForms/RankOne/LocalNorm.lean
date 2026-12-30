import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_r1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem under_of_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) : w.under (𝓞 F) = v := by
  by_contra hne
  have hle : ¬ v.asIdeal ≤ (w.under (𝓞 F)).asIdeal := fun h =>
    hne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under (𝓞 F)).isPrime.ne_top h).symm)
  obtain ⟨a, hav, hau⟩ := SetLike.not_le_iff_exists.1 hle
  have h1 : ‖(algebraMap F (lf v).K (algebraMap (𝓞 F) F a))‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) v (algebraMap (𝓞 F) F a)
    erw [this]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem v a).2 hav
  have h2 : ‖e.f (algebraMap F (lf v).K (algebraMap (𝓞 F) F a))‖ = 1 := by
    rw [he]
    have hb : algebraMap F K (algebraMap (𝓞 F) F a) = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a) := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [hb]
    have hw : algebraMap (𝓞 F) (𝓞 K) a ∉ w.asIdeal := fun h => hau h
    apply le_antisymm
    · rw [Valued.toNormedField.norm_le_one_iff]
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) w (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a))
      erw [this, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hw]
    · rw [Valued.toNormedField.one_le_norm_iff]
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) w (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a))
      erw [this, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hw]
  have ht : Tendsto (fun n : ℕ => e.f ((algebraMap F (lf v).K (algebraMap (𝓞 F) F a)) ^ n)) atTop (𝓝 0) := by
    have := (e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
    rwa [map_zero] at this
  have hn := ht.norm
  simp only [map_pow, norm_pow, h2, one_pow, norm_zero] at hn
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)

theorem gl_det_ne {n : ℕ} (X : GL (Fin n) ℂ) : X.val.det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _

theorem res_det {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U)
    {w' : y.W} {w : x.W} (hw : e.Im w' w) : (U.ρ w').det = (V.ρ w).det := by
  obtain ⟨X, -, hX⟩ := h
  have := congrArg Matrix.det (hX w' w hw)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det X.val)] at this
  exact mul_right_cancel₀ (gl_det_ne X) this

theorem cast_det {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) (w : x.W) :
    ((h ▸ V : WD x m).ρ w).det = (V.ρ w).det := by
  subst h; rfl

theorem det_eq_of_isSum_single {x : LocalCorrespondence.LF} {n : ℕ} {d : Fin 1 → ℕ} (U : ∀ i, WD x (d i)) (s : Fin 1 → ℂ) (hs : s 0 = 0)
    (V : WD x n) (h : WD.IsSum U s V) (w : x.W) : (V.ρ w).det = ((U 0).ρ w).det := by
  obtain ⟨hn, j, hj, hrel⟩ := h
  rw [Fin.sum_univ_one] at hn
  subst hn
  have hr : LinearMap.range (j 0).mulVecLin = ⊤ := by
    rw [← hj]; exact le_antisymm (le_iSup (fun i => LinearMap.range (j i).mulVecLin) 0)
      (iSup_le fun i => by rw [Subsingleton.elim i 0])
  have hsurj : Function.Surjective (j 0).mulVecLin := LinearMap.range_eq_top.1 hr
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  have hdet : (j 0).det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hu (hinj (by rw [Matrix.mulVecLin_apply, hu0, map_zero]))
  have e1 := (hrel 0).2 w
  rw [hs] at e1
  have hn1 : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]
  rw [hn1, one_smul] at e1
  have := congrArg Matrix.det e1
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det (j 0))] at this
  exact mul_right_cancel₀ hdet this

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem isobaric_data_single (g : RamanujanSelberg.Form F) : isobaricSumDatum (single g) = cuspFormDatum g := by
  funext u m
  change ∑ i : Fin 1, (((RamanujanSelberg.q u ^ (-((0 : ℝ) * m)) : ℝ)) : ℂ) * cuspFormDatum g u m = cuspFormDatum g u m
  simp

theorem loc_norm_res (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (χ' : RamanujanSelberg.Form K) (hn : χ.n = 1)
    (hn' : χ'.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ))) (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w))
    (he : e.Over) (y : (lf w).Kˣ) (z : (lf v).Kˣ)
    (hz : letI := e.f.toAlgebra; (z : (lf v).K) = Algebra.norm (lf v).K (y : (lf w).K)) :
    loc χ' w y = loc χ v z := by
  have hv := under_of_over e he
  subst hv
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨g, hwb, hex⟩ := hM.norm F K χ hn (sph_one hk χ hn)
  have hgn : g.n = 1 := by
    have h0 : (single g).rank = χ.n := hwb.2.2.1
    change ∑ _i : Fin 1, g.n = χ.n at h0
    simp at h0
    rw [h0, hn]
  have hs : Sph g.φ := sph_one hk g hgn
  have h1 := ((ArtinGalois.Pair.weakTransferIffDataEq_holds F K).2.1 χ (single g) (sph_one hk χ hn) ⟨fun _ => rfl, fun _ => hs⟩).1 hwb
  rw [isobaric_data_single] at h1
  have hnear : ArtinGalois.Pair.Near g χ' := by
    filter_upwards [h1, hae] with u h1 h2 m hm
    rw [h1 m hm, h2 m hm]
  rw [← loc_near hM hNP hk g χ' hgn hn' hnear w]
  obtain ⟨φ, θ, hφ, ⟨hφθ, hres, -⟩, θs, hθs, hsum, -⟩ := hex a ε r hL
  obtain ⟨w', rfl⟩ := (hL.1 (lf w)).1 y
  obtain ⟨w0, hw0, -⟩ := hM.llc.2.1.2.1 _ _ e w'
  have hnat := ((hM.llc.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 w' w0 hw0
  have hz' : z = a (lf (w.under (𝓞 F))) w0 := Units.ext (hz.trans hnat.symm)
  subst hz'
  have hd := det_eq_of_isSum_single (d := fun i => (θs i).n) (fun i => (θs i).fin w) (fun i => ((single g).x i : ℂ))
    (by simp [single]) (θ.fin w) (hsum w) w'
  rw [local_component_artin_map_eq_det hM hL χ hn φ hφ, local_component_artin_map_eq_det hM hL g hgn (θs ⟨0, Nat.one_pos⟩) (hθs ⟨0, Nat.one_pos⟩)]
  exact hd.symm.trans ((res_det (hres w e he) hw0).trans (cast_det _ _ _))

end ArtinGaloisProofs.e_r1
