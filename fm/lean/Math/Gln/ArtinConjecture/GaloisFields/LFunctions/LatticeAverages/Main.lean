import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_x4g
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {x : LocalCorrespondence.LF}

lemma ev_smul {n : ℕ} (c : ℂ) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * W g) M = c * LocalCorrespondence.ev W M := by
  unfold LocalCorrespondence.ev; split <;> simp

lemma columnAverage_const_mul (D : LocalCorrespondence.Ms x) (n r c l : ℕ) (t : ℂ) (W : x.G n → ℂ) :
    columnAverage D n r c l (fun g => t * W g) = fun g => t * columnAverage D n r c l W g := by
  funext g; simp only [columnAverage, ev_smul]; rw [integral_const_mul]

lemma flatAverage_const_mul (D : LocalCorrespondence.Ms x) (n r' L : ℕ) (t : ℂ) (W : x.G n → ℂ) :
    twistedColumnAverage D n r' L (fun g => t * W g) = fun g => t * twistedColumnAverage D n r' L W g := by
  funext g; simp only [twistedColumnAverage, ev_smul]
  rw [← integral_const_mul]; congr 1; funext z; ring

lemma naturalAverage_const_mul (D : LocalCorrespondence.Ms x) (n r : ℕ) (lv : ℕ → ℕ) (t : ℂ) (W : x.G n → ℂ) :
    iteratedColumnAverage D n r lv (fun g => t * W g) = fun g => t * iteratedColumnAverage D n r lv W g := by
  unfold iteratedColumnAverage
  generalize List.range (n - r - 1) = l
  induction l generalizing W with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, columnAverage_const_mul]; exact ih _

lemma DualZetaIntegral_smul (D : LocalCorrespondence.Ms x) (n r : ℕ) (t : ℂ) (W : x.G n → ℂ) (W' : x.G r → ℂ) (s : ℂ) :
    DualZetaIntegral D n r (fun g => t * W g) W' s = t * DualZetaIntegral D n r W W' s := by
  unfold DualZetaIntegral LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]
  congr 1; funext a
  simp only [ev_smul, mul_assoc, ev_smul]
  rw [integral_const_mul]; ring

lemma whittaker_unipotent_mul₇ {n : ℕ} {ψ : AddChar x.K Circle} {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (h : W ∈ σ.Wh ψ)
    (u g : x.G n) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W g := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := h
  simp only [map_mul, Module.End.mul_apply]
  exact hΛ u h1 h2 _

end ArtinGaloisProofs.a5x_x4g

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL ArtinGaloisProofs.a5x_x4g

theorem inertLatticeMeanOfParts_holds : ArtinGalois.EllipticWhittakerLocal.InertLatticeMeanOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertLatticeMeanOfParts
  intro F k _ _ _ _ _ hFac hSan hWG1 _ hAvg hExch hGam hCont hGen hMeanStatement hPhi
  intro G m r' hodd hr Q a εf rr hIs hNx hNy ω Φ E hT hU σ' hσ' hExp V hV hVc hVm hExp_neg_tsum_add_half_pairing W' hW' hSp
  obtain ⟨V₀, hV₀, hlev⟩ := E.level
  obtain ⟨L₀, hL⟩ := hGam Q.x Q.Dx (m + 1) r' hodd hr hNx V hV hVc hVm σ' hσ' W' hW' hSp V₀ hV₀
  refine ⟨L₀, fun L lv h1 h2 h3 => ?_⟩
  haveI := E.prob
  have hgen : ∀ o, (E.τ o).Generic := fun o => hGen hSan Q.x Q.Dx (m + 1) (E.τ o) (E.W o) (E.wh o)
    (fun h => by simpa [h] using E.one o)
  have hper : ∀ o, ∃ C : ℝ, ∀ s : ℂ, s.re < C →
      DualZetaIntegral Q.Dx (m + 1) (r' + 1) (iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (E.W o))) W' s =
        rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) := fun o =>
    hL (E.τ o) (hgen o)
      (hFac a εf rr hIs hSan Q.x Q.Dx (m + 1) (r' + 1) (E.τ o) σ' (by omega) (by omega) (hgen o) hσ')
      (E.W o) (E.wh o) (E.one o) (fun g h hh => (hlev o g h hh).1)
      (fun g p hp => (hExp_neg_tsum_add_half_pairing o g p hp).1) L lv h1 h2 h3
  have hW : Q.InertWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv
        (fun s' => ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
          (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp (m + 1) (r' + 1) (r' + 1) z))
          ∂Measure.pi fun _ => Q.Dx.dx)) =
      iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (Q.InertWhittakerOfTestFunction Φ)) :=
    funext fun g => hPhi G m r' hr Q ω Φ hT L lv g
  show ∃ C : ℝ, ∀ s : ℂ, s.re < C → DualZetaIntegral Q.Dx (m + 1) (r' + 1) _ W' s = _
  rw [hW]
  rcases hU with hg | hs
  · obtain ⟨hg2, -, hl2, hm2⟩ := hAvg Q.x Q.Dx (m + 1) r' hr E.Ω E.W hg
      (fun o u g hu hd => whittaker_unipotent_mul₇ (E.wh o) u g hu hd)
      ⟨V₀, hV₀, fun o g h hh => (hlev o g h hh).1⟩ E.meas L lv
    have hc : Continuous (Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) := by
      rw [show ((Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) : Q.x.K → Circle) = fun b => Q.Dx.ψ (-b) from
        funext fun b => AddChar.inv_apply _ b]
      exact Q.Dx.cont.comp continuous_neg
    obtain ⟨hg', hl'⟩ := hWG1 Q.x Q.Dx (r' + 1) σ' Q.Dx.ψ⁻¹ hc (inv_ne_one.mpr Q.Dx.ne) W' hW'
    obtain ⟨C₀, hC⟩ := hExch Q.x Q.Dx (m + 1) r' hr E.Ω E.μ E.prob _ E.f E.fmeas.1 E.fmeas.2 hg2 hl2 hm2 W' hg' hl'
    refine ⟨min C₀ 0, fun s hs => ?_⟩
    rw [show iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (Q.InertWhittakerOfTestFunction Φ)) = _ from
      funext fun g => hMeanStatement G m r' hr Q Φ E hg L lv g, (hC s (hs.trans_le (min_le_left _ _))).2]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    obtain ⟨C₁, hC₁⟩ := hper o
    simp only
    rw [hCont a εf rr hIs Q.x Q.Dx (m + 1) (r' + 1) (E.τ o) σ' (by omega) (by omega) (E.temp a εf rr hIs o) hExp
      _ (min C₀ 0) C₁ (min_le_right _ _) (fun t ht => (hC t (ht.trans_le (min_le_left _ _))).1 o) hC₁ s hs]
  · haveI := hs
    obtain ⟨o₀⟩ : Nonempty E.Ω := nonempty_of_isProbabilityMeasure E.μ
    have hint : ∀ φ : E.Ω → ℂ, (∫ o, φ o ∂E.μ) = φ o₀ := fun φ => by
      rw [show φ = fun _ => φ o₀ from funext fun o => by rw [Subsingleton.elim o o₀]]
      simp
    obtain ⟨C, hC⟩ := hper o₀
    refine ⟨C, fun s hs' => ?_⟩
    have hP : Q.InertWhittakerOfTestFunction Φ = fun g => E.f o₀ * E.W o₀ g := funext fun g => by rw [E.mean g, hint]
    rw [hP, flatAverage_const_mul, naturalAverage_const_mul, DualZetaIntegral_smul, hC s hs', hint]

theorem inertLatticeMeanOfParts_holds₂ : ArtinGalois.EllipticWhittakerLocal.InertLatticeMeanOfParts := inertLatticeMeanOfParts_holds

end ArtinGalois.EllipticWhittakerLocal
