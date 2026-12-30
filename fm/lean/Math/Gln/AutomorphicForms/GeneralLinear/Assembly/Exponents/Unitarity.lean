import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top

theorem s_end : St_end := by
  intro fl wp t1 hT
  have rep := s_ExactTransfers_St_rep
  have ae : ∀ f : Form ℚ, Eigen f → f.IsTemperedAtAlmostAllPlaces := fun f => fl _ f rfl
  have e := s_TemperedEverywhere_St_ev ℚ wp t1 hT
  have t : ∀ f : Form ℚ, f.Tempered := fun f => e.2 f (fl _)
  have c2 := (s_ExactTransfers_St_c2 ℚ wp (s_ExactTransfers_St_addS ℚ (s_AdditiveExponents_weakProductExponentsAdd ℚ)) e).2 fl
  have cor := s_TemperedCorollaries_St_Cor.1 ℚ t c2
  have sc : SelbergConj ℚ := fun τ f l hl hs => s_TemperedSphericalParameters_St_SphT ℚ τ f l hl hs (Or.inr fun g _ => t g)
  have h1 : ClassicalForms.ClOf True (ClassicalForms.ImpliesPurelyImaginary fun _ _ => True) := fun _ n N l φ h _ => by
    obtain ⟨-, f, S, a, -, -, -, h2⟩ := s_ClassicalMaassForms_St_Cl n N l φ h
    exact sc (algebraMap ℚ ℂ) f l (h2 _).2 (Or.inl ⟨RingHom.ext_rat _ _, (h2 _).1⟩)
  refine ⟨fun n N φ => ⟨fun l h => h1 trivial n N l φ h trivial, fun c h => ?_⟩, ⟨t, sc, fun f f' => ?_, cor,
    fun S r f a h => s_SelbergMembership_St_pol ℚ S (cor.1 S) r f a fun i => ⟨h i, fun v hv => (t _).2.2.2.1 v _ (h i v hv)⟩⟩, fun r f => ?_⟩
  · exact (s_LaplaceEigenvalues_St_LGe True (fun _ => True) (spherical_implies_maass_jacquet_shalika s_SphericalVectors_St_sph) h1 trivial n N c φ h).imp fun x hx => ⟨hx.1, hx.2 trivial⟩
  · obtain ⟨g, e, hE, h2, h3⟩ := rep ℚ f
    obtain ⟨S, s1, s2, s3⟩ := c2 g f'
    exact ⟨S, e ▸ s1, (s3 (Or.inl (ae g hE))).1, fun v a a' h => s2 v a a' (h2 v a h), fun τ l l' h => (s3 (Or.inl (ae g hE))).2 τ l l' ((h3 τ).2 l h)⟩
  · choose g e' hE h2 _ using fun i => rep ℚ (f i)
    obtain ⟨T, c, F, β, a1, a2, a3, a4, a5⟩ := s_SelbergMembership_St_all ℚ ℚ t1 hT wp e
      (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ))) r g fun i => ae _ (hE i)
    simp only [e'] at a2
    exact ⟨T, c, F, β, a1, a2, a3, a4, fun v a h => a5 v a fun w hw => ⟨(h w hw).1, fun i => h2 i w _ ((h w hw).2 i)⟩⟩

open scoped Matrix.Norms.L2Operator in
theorem s_uni : St_uni := fun d U z hz => by
  have h : z ∈ spectrum ℂ U.val := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz)
  simpa using spectrum.subset_circle_of_unitary U.2 h

end GeneralLinearForms.LanglandsGroupStatements
