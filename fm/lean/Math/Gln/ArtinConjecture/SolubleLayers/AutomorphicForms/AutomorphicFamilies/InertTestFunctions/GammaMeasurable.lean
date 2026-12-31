import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedGamma.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedGamma.NonGeneric
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UnramifiedTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
namespace ArtinSoluble.X.OutI
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGaloisProofs.UnramifiedGammaFactor₂ Matrix
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

theorem ev_val (W : x.G N → ℂ) (g : x.G N) : LocalCorrespondence.ev W g.val = W g := by
  rw [LocalCorrespondence.ev, dif_pos (isUnits_det_units g).ne_zero]; exact congrArg W (Units.ext rfl)

theorem zetaIntegral_rank_zero_congr (D : LocalCorrespondence.Ms x) (j : ℕ) {W V : x.G N → ℂ} (e : W 1 = V 1) (W' : x.G 0 → ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank D j W W' = LocalCorrespondence.RankinSelbergIntegralLowerRank D j V W' := by
  have : ∀ (h : x.G 0) (u : Fin j × Fin 0 → x.K), LocalCorrespondence.blk N h u = (1 : x.G N).val := fun h u =>
    Matrix.ext fun a b => by simp [LocalCorrespondence.blk, Matrix.one_apply]
  funext s
  simp only [LocalCorrespondence.RankinSelbergIntegralLowerRank, this, ev_val, e]

theorem weylTranslate_zero_tilde (W : x.G N → ℂ) : LocalCorrespondence.partialLongWeylTranslate 0 (LocalCorrespondence.tilde W) 1 = W 1 := by
  let A : Matrix (Fin N) (Fin N) x.K := of fun a b => if a = b.rev then 1 else 0
  have h : A * A = 1 := Matrix.ext fun a b => by simp [A, Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (congrArg (LocalCorrespondence.ev (LocalCorrespondence.tilde W)) ?_) ((ev_val _ ⟨A, A, h, h⟩).trans
    (Eq.trans (congrArg (LocalCorrespondence.ev W) ?_) (ev_val W 1)))
  · rw [Units.val_one, one_mul]
    refine Matrix.ext fun a b => ?_
    simp only [A, of_apply, Nat.not_lt_zero, if_false]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, Fin.val_rev]; omega
  · exact Matrix.ext fun a b => by simp [A, Matrix.one_apply, eq_comm]

theorem exists_whittaker_apply_one_eq (D : LocalCorrespondence.Ms x) {τ : LocalCorrespondence.Irr x N} (h : τ.Generic) (c : ℂ) : ∃ W ∈ τ.Wh D.ψ, c = W 1 := by
  obtain ⟨_, ⟨Λ, a, hΛ, rfl⟩, h0⟩ := h D.ψ D.cont D.ne
  obtain ⟨g, hg : Λ (τ.π g a) ≠ 0⟩ := Function.ne_iff.1 h0
  exact ⟨_, ⟨Λ, (c / Λ (τ.π g a)) • τ.π g a, hΛ, rfl⟩, by simp [hg]⟩

theorem gam_zero (D : LocalCorrespondence.Ms x) {τ τ' : LocalCorrespondence.Irr x N} (h : τ.Generic) (h' : τ'.Generic) (σ : LocalCorrespondence.Irr x 0) (s : ℂ) :
    rankinSelbergGamma D τ σ s = rankinSelbergGamma D τ' σ s := by
  refine rankinSelbergGamma_congr D τ τ' σ (fun P Pd ε => forall₂_congr fun ω _ => and_congr (imp_congr_right fun _ => ?_)
    (iff_of_true (fun k _ h => by omega) fun k _ h => by omega)) s
  refine iff_of_eq (congrArg (fun I => LocalCorrespondence.HasLocalFactors x I P Pd _) (Set.ext fun Ψ => ⟨?_, ?_⟩)) <;> rintro ⟨W, -, W', hW', rfl⟩
  · obtain ⟨V, hV, e⟩ := exists_whittaker_apply_one_eq D h' (W 1)
    exact ⟨V, hV, W', hW', Prod.ext (zetaIntegral_rank_zero_congr D _ e _) (zetaIntegral_rank_zero_congr D _ (by rw [weylTranslate_zero_tilde, weylTranslate_zero_tilde, e]) _)⟩
  · obtain ⟨V, hV, e⟩ := exists_whittaker_apply_one_eq D h (W 1)
    exact ⟨V, hV, W', hW', Prod.ext (zetaIntegral_rank_zero_congr D _ e _) (zetaIntegral_rank_zero_congr D _ (by rw [weylTranslate_zero_tilde, weylTranslate_zero_tilde, e]) _)⟩

theorem measurable_gam {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {Ω : Type} [MeasurableSpace Ω]
    {e : Ω → Fin N → ℂ} (hS : SymMeas e) (he0 : ∀ o i, e o i ≠ 0) {τ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N} (hg : ∀ o, (τ o).Generic)
    (hu : ∀ o, IsUnramifiedWithPowerSums (τ o) fun m => ∑ i, e o i ^ m) (ht : ∀ o a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) N (τ o)).IsTemperedParameter)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (r : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ) : Measurable fun o => rankinSelbergGamma D (τ o) σ s := by
  rcases r.eq_zero_or_pos with rfl | hr
  · exact measurable_const' fun o o' => gam_zero D (hg o) (hg o') σ s
  rcases em' σ.Generic with hgen | hgen
  · exact measurable_const' fun o o' => ArtinGaloisProofs.NongenericGammaFactor.gam D (τ o) (τ o') σ hgen s
  rcases lt_or_ge N r with hrN | hrN
  · exact measurable_const' fun o o' => rankinSelbergGamma_eq_of_lt D (τ o) (τ o') σ hrN s
  obtain ⟨a, ε, rr, hI⟩ := llc.2.2.1
  obtain ⟨Φ, hΦ⟩ := (llc.2.1.1 (LocalCorrespondence.lf w)).2.2
  obtain ⟨c₀, e', f, hc⟩ := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.gamUnr2_holds a ε rr hI (LocalCorrespondence.lf w) D r σ hgen hr
  set V := rr (LocalCorrespondence.lf w) r σ with hV
  obtain ⟨p, hp⟩ := detOn_poly (V.ρ Φ) V.inertiaInvariantsKerMonodromy (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  obtain ⟨p', hp'⟩ := detOn_poly ((dualWeilDeligne₄ V).ρ Φ) (dualWeilDeligne₄ V).inertiaInvariantsKerMonodromy (((LocalCorrespondence.lf w).q : ℂ) ^ (-(1 - s)))
  have key : ∀ o, rankinSelbergGamma D (τ o) σ s = c₀ ^ N * (∏ i, (e o i - 0)) ^ e' * ((LocalCorrespondence.lf w).q : ℂ) ^ (((N : ℤ) * f : ℤ) * s) *
      (∏ i, p.eval (e o i)) / ∏ i, p'.eval (e o i)⁻¹ := by
    intro o
    have hcard : (Finset.univ.val.map (e o)).card = N := by simp
    have hnz : ∀ u ∈ Finset.univ.val.map (e o), u ≠ 0 := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hu
      exact he0 o i
    have hps : psum (Finset.univ.val.map (e o)) = fun m => ∑ i, e o i ^ m := by
      funext j
      simp only [psum, Multiset.map_map]
      rfl
    have h := hc N (τ o) (Finset.univ.val.map (e o)) hrN (hg o) hcard hnz (ht o a ε rr hI) (hps ▸ hu o)
    rw [h.2.1 Φ hΦ (dualWeilDeligne₄ V) (isDual_dualWeilDeligne₂ V) s, h.1 s]
    have h1 : frobeniusDetProduct V Φ (Finset.univ.val.map (e o)) s = ∏ i, p.eval (e o i) := by
      rw [frobeniusDetProduct, Multiset.map_map]
      exact Finset.prod_congr rfl fun i _ => hp _ (he0 o i)
    have h2 : dualFrobeniusDetProduct (dualWeilDeligne₄ V) Φ (Finset.univ.val.map (e o)) s = ∏ i, p'.eval (e o i)⁻¹ := by
      rw [dualFrobeniusDetProduct, Multiset.map_map]
      exact Finset.prod_congr rfl fun i _ => hp' _ (inv_ne_zero (he0 o i))
    have h3 : (Finset.univ.val.map (e o)).prod = ∏ i, (e o i - 0) := by
      simp only [sub_zero]; rfl
    rw [h1, h2, h3]
  simp_rw [key]
  exact ((((measurable_const.mul ((meas_prod_sub e hS 0).pow_const e')).mul measurable_const).mul
    (meas_prod_eval e hS p)).div (meas_prod_eval_inv e hS he0 p'))


end ArtinSoluble.X.OutI
