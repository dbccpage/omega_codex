import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.CongruenceElements
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.condS
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem exists_fixed_vector_local_component (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (hσ : ArtinGalois.Aut.Loc w f.φ σ) {φ' : RamanujanSelberg.G k f.n → ℂ} (hsp : φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ) (h0 : φ' ≠ 0) (l : ℕ)
    (hfix : ∀ g : GL (Fin f.n) (w.adicCompletion k),
      (∀ i j, Valued.v (((g : Matrix (Fin f.n) (Fin f.n) (w.adicCompletion k)) - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) →
      ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h) :
    ∃ y : σ.V, y ≠ 0 ∧ ∀ g : (LocalCorrespondence.lf w).G f.n,
      (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → σ.π g y = y := by
  obtain ⟨D⟩ := ((LocalCorrespondence.Fin1.san LocalCorrespondence.dic).1 (LocalCorrespondence.lf w)).1
  have hϖ : RamanujanSelberg.Unif w D.ϖ := D.unif
  have hr : 0 < ‖((D.ϖ : (w.adicCompletion k)ˣ) : w.adicCompletion k) ^ (l + 1)‖ :=
    norm_pos_iff.2 (pow_ne_zero _ (D.ϖ : (w.adicCompletion k)ˣ).ne_zero)
  have hopen : IsOpen {g : GL (Fin f.n) (w.adicCompletion k) | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    show IsOpen ((ArtinGaloisProofs.TensorFunctionalEquation.stab w φ' : Subgroup _) : Set (GL (Fin f.n) (w.adicCompletion k)))
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    filter_upwards [ArtinGaloisProofs.TensorFunctionalEquation.nhds_small (n := f.n) w hr] with g hg
    apply hfix
    intro i j
    have := (hg i j).le
    rw [ArtinGaloisProofs.TensorFunctionalEquation.norm_le_iff_v, v_pow w _ hϖ] at this
    rw [Matrix.sub_apply]
    convert this using 2
    push_cast; ring
  obtain ⟨a, ha0, ha⟩ := hSL _ f w σ (ArtinGaloisProofs.TensorFunctionalEquation.stab w φ') (fun _ => 1) φ' hσ hsp h0 hopen
    (fun g hg h => by rw [one_mul]; exact hg h)
  exact ⟨a, ha0, fun g hg => by rw [ha g (hfix g hg), one_smul]⟩

theorem q_one_le (x : LocalCorrespondence.LF) : (1 : ℝ) ≤ (x.q : ℝ) := by
  have hq0 : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hq0

theorem conductorExponent_le_of_monomial_epsilon {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (D : LocalCorrespondence.Ms x) (hD : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) (Φ : x.W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (c : ℂ) (m : ℕ) (h : ∀ s : ℂ, V.eps ε Φ D.ψ s = c * ((x.q : ℂ) ^ (-s)) ^ m) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V ≤ m := by
  have hq := q_one_le x
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  apply Nat.sInf_le
  refine ⟨D, Φ, c, hΦ, fun m' => ⟨fun hm => ?_, fun hm y hy => ?_⟩, fun s => ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, hne⟩ := hD.2
    apply hne
    apply hm b
    calc ‖b‖ ≤ (x.q : ℝ) := hb
      _ = (x.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ (x.q : ℝ) ^ m' := zpow_le_zpow_right₀ hq (by omega)
  · exact hD.1 y (hy.trans (zpow_le_one_of_nonpos₀ hq hm))
  · rw [h s, ← Complex.cpow_nat_mul]
    congr 2
    ring

theorem deep (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hE : ArtinGalois.EllipticWhittakerLocal.EllipticGaloisEpsilonConductor) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (e : ℕ) (w : RamanujanSelberg.Pl k) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hEl : ArtinGalois.FieldTowers.Elliptic e w f)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hσ : ArtinGalois.Aut.Loc w f.φ σ) (h2 : 2 ≤ f.n) (hodd : Odd f.n) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r _ f.n σ) ≤ e * f.n := by
  have hEll := ArtinGaloisProofs.TensorFunctionalEquation.ell_of_elliptic hSL ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds e w f hf hEl σ hσ
  have hsan : LocalCorrespondence.LocalDataNonempty := LocalCorrespondence.Fin1.san LocalCorrespondence.dic
  obtain ⟨D, hD⟩ := ArtinGalois.EllipticWhittakerLocal.e3PsiEx_holds hsan (LocalCorrespondence.lf w)
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.bddN.exPhi (LocalCorrespondence.lf w)
  obtain ⟨c, -, hc⟩ := hE a ε r hL hsan (LocalCorrespondence.lf w) D f.n e σ Φ h2 hodd hEll hD hΦ
  exact conductorExponent_le_of_monomial_epsilon _ D hD Φ hΦ c _ hc

end ArtinGaloisProofs.condS
