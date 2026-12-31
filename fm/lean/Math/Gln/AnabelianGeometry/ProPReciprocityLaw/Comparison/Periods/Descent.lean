import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open MvPowerSeries

variable {σ K L : Type} [Field K] [Field L] (ι : K →+* L) {g : ℕ}

def mapLaw (G : ThetaLaw K g) : ThetaLaw L g where
  add i := map ι (G.add i)
  sub i := map ι (G.sub i)
  log i := map ι (G.log i)
  zeta i := map ι (G.zeta i)
  logTheta := map ι G.logTheta
  parallelogram := map ι G.parallelogram

theorem quasiLog_castAdd (G : ThetaLaw K g) (i : Fin g) : G.quasiLog (Fin.castAdd g i) = G.log i :=
  Fin.append_left ..

theorem quasiLog_natAdd (G : ThetaLaw K g) (i : Fin g) : G.quasiLog (Fin.natAdd g i) = G.zeta i :=
  Fin.append_right ..

theorem quasiLog_mapLaw (G : ThetaLaw K g) (i : Fin (g + g)) :
    (mapLaw ι G).quasiLog i = map ι (G.quasiLog i) := by
  induction i using Fin.addCases <;> simp only [quasiLog_castAdd, quasiLog_natAdd, mapLaw]

theorem map_pderiv (j : σ) (f : MvPowerSeries σ K) : map ι (pderiv j f) = pderiv j (map ι f) := by
  ext d
  simp [coeff_pderiv]

theorem hasSubst_X {τ : Type} [Finite σ] (e : σ → τ) :
    HasSubst fun i => (X (e i) : MvPowerSeries τ K) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _

theorem map_left (f : MvPowerSeries (Fin g) K) : map ι (left f) = left (map ι f) := by
  simp only [left, map_subst (hasSubst_X _), map_X]

theorem map_right (f : MvPowerSeries (Fin g) K) : map ι (right f) = right (map ι f) := by
  simp only [right, map_subst (hasSubst_X _), map_X]

variable {ι} {R : Subring L}

theorem exists_map_eq (hR : R ≤ ι.range) {f : MvPowerSeries σ L} (hf : HasCoeffsIn R f) :
    ∃ h, map ι h = f := by
  choose h hh using fun d => hR (hf d)
  exact ⟨h, MvPowerSeries.ext hh⟩

variable [CharZero L]

theorem exists_map_eq_of_pderiv {f : MvPowerSeries σ L} (h0 : constantCoeff f = 0)
    (hf : ∀ j, ∃ h, map ι h = pderiv j f) : ∃ h, map ι h = f := by
  refine exists_map_eq le_rfl fun d => ?_
  obtain rfl | hd := eq_or_ne d 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single j 1 :=
    ⟨_, (Finsupp.sub_add_single_one_cancel hj).symm⟩
  obtain ⟨h, hh⟩ := hf j
  refine ⟨coeff e h / (e j + 1), ?_⟩
  rw [map_div₀, ← coeff_map, hh, coeff_pderiv]
  simp [Nat.cast_add_one_ne_zero]

variable [Algebra ℚ L]

theorem exists_mapLaw_eq (hR : R ≤ ι.range) {F : ThetaLaw L g} (hF : F.IsOver R) :
    ∃ G, mapLaw ι G = F := by
  choose add hadd using fun i => exists_map_eq hR (hF.add_mem i)
  choose sub hsub using fun i => exists_map_eq hR (hF.sub_mem i)
  choose l hl using fun i => exists_map_eq_of_pderiv (hF.constantCoeff_quasiLog i)
    fun j => exists_map_eq hR (hF.pderiv_mem i j)
  obtain ⟨D, hD⟩ := exists_map_eq hR hF.parallelogram_mem
  obtain ⟨s, hs⟩ := exists_map_eq_of_pderiv (ι := ι) hF.constantCoeff_logTheta fun j =>
    ⟨∑ i, l (Fin.natAdd g i) * pderiv j (l (Fin.castAdd g i)), by
      simp only [hF.pderiv_logTheta, map_sum, map_mul, map_pderiv, hl, quasiLog_castAdd,
        quasiLog_natAdd]⟩
  refine ⟨⟨add, sub, fun i => l (Fin.castAdd g i), fun i => l (Fin.natAdd g i), s, D⟩, ?_⟩
  simp only [mapLaw, hadd, hsub, hl, hD, hs, quasiLog_castAdd, quasiLog_natAdd]

omit [CharZero L] in
theorem isOver_comap [Algebra ℚ K] {G : ThetaLaw K g} (hG : (mapLaw ι G).IsOver R) :
    G.IsOver (R.comap ι) := by
  have inj {σ : Type} : Function.Injective (map (σ := σ) ι) := fun f h e =>
    MvPowerSeries.ext fun d => ι.injective (congrArg (coeff d) e)
  have mem {σ : Type} {f : MvPowerSeries σ K} (hf : HasCoeffsIn R (map ι f)) :
      HasCoeffsIn (R.comap ι) f := hf
  have ha i : constantCoeff (G.add i) = 0 := by simpa [mapLaw] using hG.constantCoeff_add i
  have hs i : constantCoeff (G.sub i) = 0 := by simpa [mapLaw] using hG.constantCoeff_sub i
  have hD : constantCoeff G.parallelogram = 1 :=
    ι.injective (hG.constantCoeff_parallelogram.trans ι.map_one.symm)
  have ma := map_subst (h := ι) (hasSubst_of_constantCoeff_zero ha)
  have ms := map_subst (h := ι) (hasSubst_of_constantCoeff_zero hs)
  have mD := PowerSeries.map_subst (h := ι)
    (.of_constantCoeff_zero (a := G.parallelogram - 1) (by simp [hD]))
  refine ⟨ha, hs, fun i => ?_, ?_, hD, fun i j => ι.injective ?_, fun i => inj ?_, fun i => inj ?_,
    fun j => inj ?_, inj ?_, hG.add_mem, hG.sub_mem, hG.parallelogram_mem, fun i j => mem ?_,
    fun i => mem ?_⟩
  · simpa [quasiLog_mapLaw] using hG.constantCoeff_quasiLog i
  · simpa [mapLaw] using hG.constantCoeff_logTheta
  · simpa [mapLaw] using hG.coeff_log i j
  · simpa only [mapLaw, ma, map_add, map_left, map_right] using hG.log_add i
  · simpa only [mapLaw, ms, map_sub, map_left, map_right] using hG.log_sub i
  · simpa only [mapLaw, map_sum, map_mul, map_pderiv] using hG.pderiv_logTheta j
  · simpa only [mapLaw, ma, ms, mD, map_add, map_mul, map_sub, map_one, map_ofNat, map_left,
      map_right, PowerSeries.map_log] using hG.logTheta_add
  · simpa only [quasiLog_mapLaw, map_pderiv] using hG.pderiv_mem i j
  · simp only [ThetaLaw.coboundary, map_sub, ma, map_left, map_right, ← quasiLog_mapLaw]
    exact hG.coboundary_mem i

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
