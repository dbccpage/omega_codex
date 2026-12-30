import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.PhragmenLindelof
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.Main
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArchimedeanComparison
import Gln.Functoriality.Statements.LFunctions.InducedParameters.Conductors
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open ArtinGalois.Par
namespace ArtinGaloisProofs.ConverseTheoremNiceness

theorem ram_of {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) (h : ∀ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv φ s = 1) : ∀ a ∈ φ, ¬ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := by
  intro a ha hu
  set b : WeilDeligneTheory.IrrF x := a.1 with hb
  obtain ⟨c, hc, -⟩ := AutomorphicRepresentationsGL.exists_unramified_character_of_unramified LocalCoefficients.wlf.weil hu
  obtain ⟨PW, -, q1, -⟩ := LocalCoefficients.wlf.weil.phi x
  set α : ℂ := b.1.1 (WeilDeligneTheory.Phi x.k x.P) with hα
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 : b.1.1 (WeilDeligneTheory.Phi x.k x.P) = 0 := h0
    rw [show b.1.1 = WeilDeligneTheory.subgroupExtendByZero₃ c from hc, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos PW] at h1
    have e := map_mul c ⟨_, PW⟩ (⟨_, PW⟩ : x.W)⁻¹
    rw [mul_inv_cancel, map_one, h1, zero_mul] at e
    exact one_ne_zero e
  have hq0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans q1).ne'
  have hlq : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [show ((x.q : ℕ) : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity)]
    exact_mod_cast (Real.log_pos (by exact_mod_cast q1)).ne'
  set w : ℂ := Complex.log α / Complex.log (x.q : ℂ)
  have hw : α * (x.q : ℂ) ^ (-w) = 1 := by
    rw [Complex.cpow_def_of_ne_zero hq0, show Complex.log (x.q : ℂ) * -w = -Complex.log α by
      simp only [w]; field_simp, Complex.exp_neg, Complex.exp_log hα0, mul_inv_cancel₀ hα0]
  have z : (WeilDeligneTheory.locOf x).Linv b ((w - a.2 - (b.2 : ℂ) / 2) + a.2) = 0 := by
    rw [AutomorphicRepresentationsGL.Gl.Linv_eq_ite_one_add_xf b, if_pos hu, WeilDeligneTheory.E.xf, if_pos hu,
      show w - (a.2 : ℂ) - (b.2 : ℂ) / 2 + a.2 + (b.2 : ℂ) / 2 = w by ring]
    change 1 + -(α * (x.q : ℂ) ^ (-w)) = 0
    rw [hw]; ring
  have := h (w - a.2 - (b.2 : ℂ) / 2)
  rw [SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, z⟩)] at this
  exact zero_ne_one this

theorem invLFactor_eq_one_of_inv_eq_bot {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (h : V.inv = ⊥) (Φ : x.W) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = 1 := by
  have hN : V.inertiaInvariantsKerMonodromy = ⊥ := by rw [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq]
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.detOn
  rw [hN, dif_pos (fun a ha => by rw [Submodule.mem_bot] at ha ⊢; simp [ha])]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem cpow_real (q : ℕ) (hq : 0 < q) (f : ℤ) (s : ℂ) :
    (q : ℂ) ^ (-((f : ℂ) * s)) = ((((q : ℝ) ^ (-(f : ℝ)) : ℝ)) : ℂ) ^ s := by
  have hlog : (Complex.log (q : ℂ)).im = 0 := by
    rw [show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity), Complex.ofReal_im]
  have him : (Complex.log (q : ℂ) * ((-(f : ℝ) : ℝ) : ℂ)).im = 0 := by
    rw [Complex.mul_im, hlog, Complex.ofReal_im]; ring
  rw [Complex.ofReal_cpow (by positivity), show (((q : ℝ)) : ℂ) = (q : ℂ) by push_cast; rfl,
    ← Complex.cpow_mul _ (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
  congr 1; push_cast; ring

theorem mono_prod {ι : Type} (T : Finset ι) (q : ι → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℂ) (f : ι → ℤ)
    (hb : ∀ i, b i ≠ 0) : ∃ (c : ℂ) (B : ℝ), c ≠ 0 ∧ 0 < B ∧
      ∀ s : ℂ, ∏ i ∈ T, b i * (q i : ℂ) ^ (-((f i : ℂ) * s)) = c * (B : ℂ) ^ s := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, one_pos, fun s => by simp⟩
  | insert a T ha ih =>
    obtain ⟨c, B, c0, B0, e⟩ := ih
    have p : 0 < (q a : ℝ) ^ (-(f a : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hq a) _
    refine ⟨b a * c, (q a : ℝ) ^ (-(f a : ℝ)) * B, mul_ne_zero (hb a) c0, mul_pos p B0, fun s => ?_⟩
    rw [Finset.prod_insert ha, e, cpow_real _ (hq a), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg p.le B0.le]
    ring

theorem famPar_cast {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {m n : ℕ}
    (h : m = n) (ψ : AutomorphicRepresentation.Fam F n) (χ : TotallyRealAndCMFunctoriality.Fam k) (hp : AutomorphicRepComparison.FamPar σ (h.symm ▸ ψ) χ) : AutomorphicRepComparison.FamPar σ ψ χ := by
  subst h; exact hp

theorem localFactorComparison_holds₂ : LocalFactorComparison := by
  intro L2 Lc Le Bo a ε r hL k _ F _ _ σ
  obtain ⟨⟨D, hD⟩, hD2⟩ := Lc.2.2 F
  have hΦex : ∀ v : RamanujanSelberg.Pl F, ∃ Φ : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg Φ = -1 := fun v => (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)
  choose Φ hΦ using hΦex
  set A := ArtinGaloisProofs.LEpsilonFactorComparison₂.aux D Φ hD hΦ with hA
  have hc : A.c = 1 := rfl
  have ht : ∀ w, A.t w = w.embedding := fun w => rfl
  have hcO : CompletedLFunctionTheory.cOf σ A = 1 := by show Units.map _ (1 : Fˣ) = 1; exact map_one _
  have dF := CompletedLFunctionTheory.dF L2.auxiliaryHypotheses₃.sch CompletedLFunctionTheory.additiveCharacterUniqueness_holds a ε r hL k F σ A
  have dI := CompletedLFunctionTheory.dI (CompletedLFunctionTheory.dA CompletedLFunctionTheory.coord CompletedLFunctionTheory.coordW) k F σ
  have dD := CompletedLFunctionTheory.finiteFactors_statement_holds L2.auxiliaryHypotheses₃ k F σ
  have EM := Lc.2.1 a ε r hL
  refine ⟨D, Φ, hD, hΦ, fun η ηX η₀ hX hpar => ?_⟩
  have fin : ∀ v s, (η.fin v).WeilDeligneLFactorInv (Φ v) s = CompletedLFunctionTheory.LF η₀ (AutomorphicRepresentationsGL.plE σ v) s ∧
      (η.fin v).eps ε (Φ v) (D v).ψ s = CompletedLFunctionTheory.eF 1 η₀ (AutomorphicRepresentationsGL.plE σ v) s := fun v s => by
    have i := ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts (hX.1 v) (Φ v)
    have d := dF η.n ηX η₀ hpar v s
    rw [hcO] at d
    exact ⟨(i.1 s).trans d.1, (i.2 ε (D v).ψ s).trans d.2⟩
  have inf := fun s => (dI η.n ηX η₀ hpar).2.2.2 A s
  have lI : ∀ s, invLFactorInfinite η s = CompletedLFunctionTheory.LI η₀ s := fun s => by
    rw [← (inf s).2.1]
    unfold invLFactorInfinite CompletedLFunctionResults.InfiniteLFactorInv
    exact Finset.prod_congr rfl fun w _ => ((ArtinGaloisProofs.LEpsilonFactorComparison₂.infFac hc ht ε hX w s).1).symm
  have eI : ∀ s, epsilonInfinite η = CompletedLFunctionTheory.eI 1 η₀ s := fun s => by
    rw [← hcO, ← (inf s).2.2 ε]
    unfold epsilonInfinite
    exact Finset.prod_congr rfl fun w _ => ((ArtinGaloisProofs.LEpsilonFactorComparison₂.infFac hc ht ε hX w s).2).symm
  have eI0 : epsilonInfinite η ≠ 0 := by
    rw [eI 0]
    exact Finset.prod_ne_zero_iff.2 fun w _ => CompletedLFunctionTheory.AdjointFactorisation.infinitePlaceEpsilon_one_ne_zero η₀ w 0
  have unr6 : ∀ᶠ v in cofinite, ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s = 1 := by
    filter_upwards [η.unr, hD.1, hD2 D hD] with v hu hd hn
    exact (EM (LocalCorrespondence.lf v) (D v) η.n (η.fin v) (Φ v) (hΦ v)).2 hu hd hn
  have hfin := Filter.eventually_cofinite.1 unr6
  have cof : ∀ᶠ u in cofinite, ∀ s, CompletedLFunctionTheory.eF 1 η₀ u s = 1 := by
    refine Filter.eventually_cofinite.2 ((hfin.image (AutomorphicRepresentationsGL.plE σ)).subset ?_)
    intro u hu
    refine ⟨(AutomorphicRepresentationsGL.plE σ).symm u, ?_, by simp⟩
    intro h'
    apply hu
    intro s
    rw [← (AutomorphicRepresentationsGL.plE σ).apply_symm_apply u, ← (fin _ s).2]
    exact h' s
  have mono : ∃ (b : ℂ) (B : ℝ), b ≠ 0 ∧ 0 < B ∧ ∀ s, ∏ᶠ u, CompletedLFunctionTheory.eF 1 η₀ u s = b * (B : ℂ) ^ s := by
    have hm : ∀ v, ∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s =
        b * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(f * s)) := fun v => (EM (LocalCorrespondence.lf v) (D v) η.n (η.fin v) (Φ v) (hΦ v)).1
    choose b f hb hbf using hm
    have hq : ∀ v : RamanujanSelberg.Pl F, 0 < (LocalCorrespondence.lf v).q := fun v =>
      Nat.pos_of_ne_zero fun e => LocalCorrespondence.LocalFieldBasicFacts.q_ne (LocalCorrespondence.lf v) (by rw [e]; simp)
    obtain ⟨c, B, c0, B0, e⟩ := mono_prod hfin.toFinset (fun v => (LocalCorrespondence.lf v).q) hq b f hb
    refine ⟨c, B, c0, B0, fun s => ?_⟩
    rw [← fp_move σ (fun v => (η.fin v).eps ε (Φ v) (D v).ψ s) _ (fun v => (fin v s).2),
      finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) ?_, ← e s]
    · exact Finset.prod_congr rfl fun v _ => hbf v s
    · intro v hv
      rw [Set.Finite.coe_toFinset]
      intro h'
      exact hv (h' s)
  refine ⟨fun v s => (fin v s).1, fun v s => (fin v s).2, lI, eI, eI0, cof, mono, fun η' hdu => ?_, fun v hv => ?_⟩
  · have h : η.n = η'.n := hdu.1
    obtain ⟨ψ0, hψ0⟩ := (Bo.1 F).1 η'
    have hcst : IsSameParameterFamily η' (h ▸ (h.symm ▸ ψ0)) := ArtinGaloisProofs.LEpsilonFactorComparison₂.famX_cast h hψ0
    have xd := ((Bo.1 F).2.2.1 η η' h ηX (h.symm ▸ ψ0) hX hcst).2.1 hdu
    exact ⟨ψ0, hψ0, famPar_cast h ψ0 _ ((dD η.n ηX η₀ hpar).1 _ xd)⟩
  · refine ram_of _ fun s => ?_
    show CompletedLFunctionTheory.LF η₀ (AutomorphicRepresentationsGL.plE σ v) s = 1
    rw [← (fin v s).1]
    exact invLFactor_eq_one_of_inv_eq_bot _ hv _ _

end ArtinGaloisProofs.ConverseTheoremNiceness
