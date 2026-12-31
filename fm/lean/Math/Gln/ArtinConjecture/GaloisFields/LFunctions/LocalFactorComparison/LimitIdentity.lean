import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.UnramifiedCharacterLogarithm
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

lemma bad_finite (φ ψ : Fam F) (hSmallSpreadSmallDefect : ArtinGalois.Par.Near φ ψ) :
    ∃ B0 : Finset (RamanujanSelberg.Pl F), ∀ u ∉ B0, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr := by
  have hev : ∀ᶠ u in cofinite, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr := by
    filter_upwards [φ.unr, ψ.unr, hSmallSpreadSmallDefect] with u h1 h2 h3 using ⟨h1.1, h2.1, h3⟩
  refine ⟨(Filter.eventually_cofinite.1 hev).toFinset, fun u hu => ?_⟩
  by_contra h
  exact hu ((Filter.eventually_cofinite.1 hev).mem_toFinset.2 h)

lemma cont_shifts {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℂ → ℂ) (g : κ → ℂ → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) (s : ℂ) :
    Continuous (fun σ : ι ⊕ κ → ℂ => (∏ i, f i (s + σ (Sum.inl i))) * ∏ j, g j (s + σ (Sum.inr j))) := by
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) (continuous_finsetProd _ fun j _ => ?_)
  · exact (hf i).comp (continuous_const.add (continuous_apply _))
  · exact (hg j).comp (continuous_const.add (continuous_apply _))

theorem approx_identity {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hOps : ArtinGalois.E.OpsEx) (hWD : ArtinGalois.EL.WDa) (hHk : ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents) (φ ψ : Fam F) (hGam : GamEq ε r φ ψ)
    (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (hD : StdPsi D) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (hΦ : IsGeometricFrobeniusFamily Φ)
    (T : Finset (RamanujanSelberg.Pl F)) (hgood : ∀ u ∉ T, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr)
    {nA nA' nB nB' : ℕ} (A : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nA) (A' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nA')
    (B : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nB) (B' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nB')
    (μ : ∀ u : RamanujanSelberg.Pl F, (lf u).W → ℂ)
    (hA : nA = φ.n) (hAρ : ∀ u ∈ T, ∀ w, (hA ▸ A u : WD (lf u) φ.n).ρ w = μ u w • (φ.fin u).ρ w)
    (hAN : ∀ u ∈ T, (hA ▸ A u : WD (lf u) φ.n).N = (φ.fin u).N)
    (hA2 : nA = nA') (hAd : ∀ u ∈ T, (hA2 ▸ A u : WD (lf u) nA').IsDual (A' u))
    (hB : nB = ψ.n) (hBρ : ∀ u ∈ T, ∀ w, (hB ▸ B u : WD (lf u) ψ.n).ρ w = μ u w • (ψ.fin u).ρ w)
    (hBN : ∀ u ∈ T, (hB ▸ B u : WD (lf u) ψ.n).N = (ψ.fin u).N)
    (hB2 : nB = nB') (hBd : ∀ u ∈ T, (hB2 ▸ B u : WD (lf u) nB').IsDual (B' u))
    (ξ : ∀ u : RamanujanSelberg.Pl F, (lf u).Kˣ →* Circle) (hξ : ∀ u, Continuous (ξ u)) (Z : RamanujanSelberg.Pl F → ℂ → ℂ)
    (hZ : ∀ u ∈ T, ∀ z : ℂ, ‖z‖ = 1 → ∀ w, (ξ u (a (lf u) w) : ℂ) * z ^ (-LocalCorrespondence.LF.deg w) = μ u w * LocalCorrespondence.LF.nrm (-(Z u z)) w)
    (hZc : ∀ u ∈ T, ContinuousAt (Z u) 1)
    (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ) (t0 : InfinitePlace F → ℝ) :
    ∀ s, (∏ u ∈ T, FiniteComparisonFactor ε (A u) (B' u) (Φ u) (D u).ψ (s - Z u 1)) * ∏ w, InfiniteComparisonFactor φ ψ e k w (s + t0 w * I) =
      (∏ u ∈ T, FiniteComparisonFactor ε (B u) (A' u) (Φ u) (D u).ψ (s - Z u 1)) * ∏ w, InfiniteComparisonFactor ψ φ e k w (s + t0 w * I) := by
  intro s
  let fA : T → ℂ → ℂ := fun u => FiniteComparisonFactor ε (A u) (B' u) (Φ u) (D u).ψ
  let fB : T → ℂ → ℂ := fun u => FiniteComparisonFactor ε (B u) (A' u) (Φ u) (D u).ψ
  let H : (T ⊕ InfinitePlace F → ℂ) → ℂ := fun σ =>
    (∏ u, fA u (s + σ (Sum.inl u))) * (∏ w, InfiniteComparisonFactor φ ψ e k w (s + σ (Sum.inr w))) -
      (∏ u, fB u (s + σ (Sum.inl u))) * (∏ w, InfiniteComparisonFactor ψ φ e k w (s + σ (Sum.inr w)))
  have hH : Continuous H := (cont_shifts fA _ (fun u => (entire_XF hL hM (D u) (A u) (B' u) (Φ u) (hΦ u)).1.continuous)
      (fun w => (entire_infiniteComparisonFactor φ ψ e k w).1.continuous) s).sub
    (cont_shifts fB _ (fun u => (entire_XF hL hM (D u) (B u) (A' u) (Φ u) (hΦ u)).1.continuous)
      (fun w => (entire_infiniteComparisonFactor ψ φ e k w).1.continuous) s)
  let σ0 : T ⊕ InfinitePlace F → ℂ := Sum.elim (fun u => -Z u 1) (fun w => t0 w * I)
  have key : H σ0 = 0 := by
    refine limit_eq H hH σ0 fun δ hδ => ?_
    have hcZ : ContinuousAt (fun z => fun u : T => Z u z) 1 := continuousAt_pi.2 fun u => hZc u u.2
    obtain ⟨δ1, hδ1, hb⟩ := Metric.continuousAt_iff.1 hcZ δ hδ
    obtain ⟨χ, c, hχn, hc, hfin, hre, hco⟩ := hHk a ε r hL F T ξ e k t0 (min δ δ1) hξ (lt_min hδ hδ1)
    let zf : RamanujanSelberg.Pl F → ℂ := fun u => if hu : u ∈ T then (hfin u hu).choose else 1
    have hzf : ∀ u ∈ T, ‖zf u‖ = 1 ∧ ‖zf u - 1‖ < min δ δ1 ∧
        ∀ w, (c.fin u).ρ w = ((ξ u (a (lf u) w) : ℂ) * zf u ^ (-LocalCorrespondence.LF.deg w)) • 1 := fun u hu => by
      simp only [zf, dif_pos hu]; exact (hfin u hu).choose_spec
    let tf : InfinitePlace F → ℝ := fun w => if hw : w.IsReal then (hre w hw).choose
      else (hco w (InfinitePlace.not_isReal_iff_isComplex.1 hw)).choose
    have htr : ∀ w hw, |tf w - t0 w| < min δ δ1 ∧ c.re w hw = {(.inl (e w hw, tf w), 0)} := fun w hw => by
      simp only [tf, dif_pos hw]; exact (hre w hw).choose_spec
    have htc : ∀ w hw, |tf w - t0 w| < min δ δ1 ∧ c.co w hw = {(k w hw, (tf w : ℂ) * I)} := fun w hw => by
      have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
      simp only [tf, dif_neg hnr]; exact (hco w hw).choose_spec
    have hcu : ∀ u ∈ T, ∀ w, (c.fin u).ρ w = (μ u w * LocalCorrespondence.LF.nrm (-(Z u (zf u))) w) • (1 : LocalCorrespondence.Mat c.n) :=
      fun u hu w => by rw [(hzf u hu).2.2 w, hZ u hu (zf u) (hzf u hu).1 w]
    have ID := char_identity hL hM hOps hWD φ ψ hGam D hD Φ hΦ T hgood χ c hχn hc A A' B B' μ (fun u => Z u (zf u))
      hcu hA hAρ hAN hA2 hAd hB hBρ hBN hB2 hBd e k tf (fun w hw => (htr w hw).2) (fun w hw => (htc w hw).2) s
    refine ⟨Sum.elim (fun u => -Z u (zf u)) (fun w => tf w * I), fun i => ?_, ?_⟩
    · rcases i with u | w
      · simp only [σ0, Sum.elim_inl]
        have hd : dist (zf u) 1 < δ1 := by
          rw [dist_eq_norm]; exact lt_of_lt_of_le (hzf u u.2).2.1 (min_le_right _ _)
        have := lt_of_le_of_lt (dist_le_pi_dist _ _ u) (hb hd)
        rw [dist_eq_norm] at this
        rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
        exact this
      · simp only [σ0, Sum.elim_inr]
        have hlt : |tf w - t0 w| < δ := by
          by_cases hw : w.IsReal
          · exact lt_of_lt_of_le (htr w hw).1 (min_le_left _ _)
          · exact lt_of_lt_of_le (htc w (InfinitePlace.not_isReal_iff_isComplex.1 hw)).1 (min_le_left _ _)
        rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hlt
    · simp only [H, Sum.elim_inl, Sum.elim_inr, fA, fB, ← sub_eq_add_neg]
      rw [sub_eq_zero]
      rw [Finset.prod_coe_sort T (fun u => FiniteComparisonFactor ε (A u) (B' u) (Φ u) (D u).ψ (s - Z u (zf u))),
        Finset.prod_coe_sort T (fun u => FiniteComparisonFactor ε (B u) (A' u) (Φ u) (D u).ψ (s - Z u (zf u)))]
      exact ID
  simp only [H, σ0, Sum.elim_inl, Sum.elim_inr, fA, fB, ← sub_eq_add_neg] at key
  rw [sub_eq_zero, Finset.prod_coe_sort T (fun u => FiniteComparisonFactor ε (A u) (B' u) (Φ u) (D u).ψ (s - Z u 1)),
    Finset.prod_coe_sort T (fun u => FiniteComparisonFactor ε (B u) (A' u) (Φ u) (D u).ψ (s - Z u 1))] at key
  exact key

end ArtinGaloisProofs.LocalFactorComparisonTwist
