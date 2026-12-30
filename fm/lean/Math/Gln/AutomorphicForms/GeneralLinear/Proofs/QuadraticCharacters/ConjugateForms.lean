import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.CuspFormsUnderIsomorphism

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticConjugateForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Rq

theorem gen {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [Algebra k' k]
    (hM : St_mat) (hbas : St_bas) (hcmp : St_cmp) (hapi : ExtensionEmbeddingPropertiesHold) (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x)
    (f : Form k') : ∃ f' : Form k, ∀ (w : Pl k') (v : Pl k) (a : Multiset ℂ),
      (∀ (x : 𝓞 k) (y : 𝓞 k'), (y : k') = algebraMap k k' x → (x ∈ v.asIdeal ↔ y ∈ w.asIdeal)) →
      Sat w f.φ a → Sat v f'.φ a := by
  refine ⟨⟨f.n, f.pos, fun g => f.φ (X.j le_rfl g),
    cusp_tr hM (hbas k) (hbas k') X Y (hapi k k' X _ _ _) h1 h2 f.φ f.cusp⟩, fun w v a h hs => ?_⟩
  have hv : w.under (𝓞 k) = v := by
    apply HeightOneSpectrum.ext
    ext x
    exact (h x (algebraMap (𝓞 k) (𝓞 k') x) rfl).symm
  rw [← hv]
  exact sat_tr hM (hbas k) (hbas k') (hcmp k _) (hcmp k' _) X Y (hapi k k' X _ _ _) h1 h2 f.φ w a hs

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg →
    AdelicAnalysis.St_cusp → AdelicAnalysis.St_ext → ReductionTheory.St_mat → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → St_sig := by
  intro _ _ hbas _ hadl hcmp _ _ _ _ hext hmat hapi k K _ _ _ _ _ σ S S' a hS hf
  obtain ⟨f, hf⟩ := hf
  let A1 : Algebra K K := (σ : K →+* K).toAlgebra
  let A2 : Algebra K K := (σ.symm : K →+* K).toAlgebra
  obtain ⟨X⟩ := @hext K K _ _ _ _ A1 (hadl K) (hadl K)
  obtain ⟨Y⟩ := @hext K K _ _ _ _ A2 (hadl K) (hadl K)
  obtain ⟨f', hf'⟩ := @gen K K _ _ _ _ A1 A2 hmat hbas hcmp hapi X Y (fun x => σ.symm_apply_apply x)
    (fun x => σ.apply_symm_apply x) f
  refine ⟨f', fun w hw => hf' (Hk.gal σ w) w _ (fun x y hy => ?_) (hf _ (hS w hw))⟩
  have e : y = σ • x := RingOfIntegers.ext hy
  rw [e]
  exact (Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := w.asIdeal) (x := x)).symm

end GeneralLinearForms.Proofs₂.QuadraticConjugateForms
