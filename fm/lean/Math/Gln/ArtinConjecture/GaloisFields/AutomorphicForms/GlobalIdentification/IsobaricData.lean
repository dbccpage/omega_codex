import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.DeterminantCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.Exponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)

section
variable {k : Type} [Field k] [NumberField k]

theorem rho_iso {m : ℕ} (hm : 0 < m) (π : AutomorphicRepresentationsGL.Cusp k (Fin m)) {F : RamanujanSelberg.G k m → ℂ} (hF : RamanujanSelberg.IsCuspForm F)
    (hs : ∀ᶠ w in cofinite, (π.loc w).Sph ∧ RamanujanSelberg.Sat w F (RamanujanSelberg.satR π w))
    {v : RamanujanSelberg.Pl k} {τ : LocalCorrespondence.Irr (lf v) m} (h : ArtinGalois.Aut.Loc v F τ) : AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGaloisProofs.FlathLocalFixedLines.repOfIrreducible τ) (π.loc v) := by
  obtain ⟨π', -, hL⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp k (Fin m), π'.Unitary ∧ RamanujanSelberg.Link F π' := RamanujanSelberg.down k ⟨m, hm, F, hF⟩
  have h1 := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hm h hL
  have hsat : ∀ᶠ w in cofinite, RamanujanSelberg.satR π' w = RamanujanSelberg.satR π w := by
    filter_upwards [hs] with w hw
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m F π' w hL).1 _ hw.2).2
  exact AutomorphicRepresentationsGL.Loc.RIso.trans h1 (RamanujanSelberg.strongMultiplicityOneSatake_holds k m π' π hm hsat v).1

end

section
variable {k : Type} [Field k] [NumberField k]

theorem iso_final {v : RamanujanSelberg.Pl k} {m : ℕ} (L : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)) (s : ℝ) {τ τ' σ₀ : LocalCorrespondence.Irr (lf v) m}
    (h1 : AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGaloisProofs.FlathLocalFixedLines.repOfIrreducible τ) (L.tw ((s : ℂ) * I)))
    (h2 : AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGaloisProofs.FlathLocalFixedLines.repOfIrreducible τ') L) (e3 : τ'.V ≃ₗ[ℂ] σ₀.V)
    (h3 : ∀ g y, e3 (τ'.π g y) = (((‖(g : Matrix (Fin m) (Fin m) (lf v).K).det‖ : ℝ) : ℂ) ^ (((-s : ℝ) : ℂ) * I)) •
      (ArtinGaloisProofs.InverseTransposeDual.thTw σ₀).π g (e3 y)) :
    τ.Iso (ArtinGaloisProofs.InverseTransposeDual.thTw σ₀) := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨e1.trans (e2.symm.trans e3), fun g a => ?_⟩
  have hL : ∀ b, e2.symm (L.π g b) = τ'.π g (e2.symm b) := fun b => by
    apply e2.injective
    rw [LinearEquiv.apply_symm_apply]
    have := he2 g (e2.symm b)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have k1 : e1 (τ.π g a) = (((‖(g : Matrix (Fin m) (Fin m) (lf v).K).det‖ : ℝ) : ℂ) ^ ((s : ℂ) * I)) •
      L.π g (e1 a) := he1 g a
  have hne : (((‖(g : Matrix (Fin m) (Fin m) (lf v).K).det‖ : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, norm_ne_zero_iff, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [MonoidHom.one_apply, Units.val_one, one_smul]
  show (ArtinGaloisProofs.InverseTransposeDual.thTw σ₀).π g (e3 (e2.symm (e1 a))) = e3 (e2.symm (e1 (τ.π g a)))
  rw [k1, map_smul]
  erw [hL]
  rw [map_smul]
  erw [h3]
  have hc : (((‖(g : Matrix (Fin m) (Fin m) (lf v).K).det‖ : ℝ) : ℂ) ^ ((s : ℂ) * I)) *
      (((‖(g : Matrix (Fin m) (Fin m) (lf v).K).det‖ : ℝ) : ℂ) ^ (((-s : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.cpow_add _ _ hne]
    have : (s : ℂ) * I + ((-s : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [this, Complex.cpow_zero]
  erw [smul_smul, hc, one_smul]

end

section
variable {k : Type} [Field k] [NumberField k]

theorem ps_sum {ι : Type} [Fintype ι] (b : ι → Multiset ℂ) (m : ℕ) : ps (∑ i, b i) m = ∑ i, ps (b i) m := by
  unfold ps
  rw [ArtinGaloisProofs.EigenfunctionCuspidalSupport.multiset_map_finset_sum₁₃]
  exact map_sum (Multiset.sumAddMonoidHom) _ _

theorem ps_map_mul (M : Multiset ℂ) (R : ℂ) (m : ℕ) : ps (M.map (· * R)) m = R ^ m * ps M m := by
  unfold ps
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun b _ => by simp [mul_pow, mul_comm]

theorem eventually_datS_eq_of_isX {S : RamanujanSelberg.RealIsobaricSum k} {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {x : Dat k} (hX : IsDatumOfIsobaricSum Sg r S x) :
    ∀ᶠ w in cofinite, ∀ m, isobaricSumDatum S w m = x w m := by
  obtain ⟨⟨hUn, hSph⟩, -, -, hx⟩ := hX
  filter_upwards [Sg.finite_toSet.compl_mem_cofinite, Filter.eventually_all.2 hSph] with w hw hc m
  obtain ⟨a, ⟨b, hb, rfl⟩, hxa⟩ := hx w hw
  have hbi : ∀ i, sat (S.f i).φ w = b i := fun i => by
    obtain ⟨ψ, hψ, hψ0, hψs⟩ := hb i
    obtain ⟨ψ', hψ'c, hψ's, hae⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ hψ0 hψs
    obtain ⟨c, hc'⟩ := hc i
    have H : ∀ᶠ u in cofinite, ∃ c, RamanujanSelberg.Sat u (S.f i).φ c ∧ RamanujanSelberg.Sat u ψ' c := by
      filter_upwards [hSph i, hae] with u hu h2
      obtain ⟨c, hc⟩ := hu
      exact ⟨c, hc, h2 c hc⟩
    have := sat_eq_near (S.f i).pos (S.f i).cusp hψ'c H w c (b i) hc' hψ's
    rw [ArtinGaloisProofs.e_tw.sat_eq (S.f i).cusp.ne hc', this]
  have hx0 : ∀ i, S.x i = 0 := hUn
  rw [hxa m, ps_sum]
  unfold isobaricSumDatum cuspFormDatum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbi, hx0]
  simp

theorem datS_eq_powerSum_of_satake {S₀ : RamanujanSelberg.RealIsobaricSum k} {w : RamanujanSelberg.Pl k} (B : Fin S₀.r → Multiset ℂ)
    (hB : ∀ j, RamanujanSelberg.Sat w (S₀.f j).φ (B j)) (m : ℕ) :
    isobaricSumDatum S₀ w m = ps (∑ j, (B j).map (· * ((RamanujanSelberg.q w ^ (-S₀.x j) : ℝ) : ℂ))) m := by
  rw [ps_sum]
  unfold isobaricSumDatum cuspFormDatum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ps_map_mul, ArtinGaloisProofs.e_tw.sat_eq (S₀.f j).cusp.ne (hB j), ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_lt_one.trans (ArtinGaloisProofs.InducedDatumPositivePairing.one_lt_residueCardinality w)).le]
  congr 3
  ring

end

end ArtinGaloisProofs.GlobalParameterIdentity
