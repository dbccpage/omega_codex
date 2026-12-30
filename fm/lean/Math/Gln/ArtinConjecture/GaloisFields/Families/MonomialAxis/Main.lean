import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.HeckePolynomial
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

def padicCoordCast {p : ℕ} [Fact p.Prime] {d d' : ℕ} (h : d = d') : PadicIntPower p d ≃ₜ* Multiplicative (Fin d' → ℤ_[p]) where
  toFun y := Multiplicative.ofAdd fun i => y.toAdd (Fin.cast h.symm i)
  invFun z := Multiplicative.ofAdd fun i => z.toAdd (Fin.cast h i)
  left_inv y := by subst h; rfl
  right_inv z := by subst h; rfl
  map_mul' _ _ := rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

theorem ext_self {p : ℕ} [Fact p.Prime] (S : Setting p) : ArtinGalois.ReciprocityTheoremAssembly.Ext S S where
  E := rfl
  F := le_rfl
  K := by rw [inf_eq_left.2 S.K_le_F]
  ω := rfl
  rot _ _ := rfl
  c := by rw [inv_mul_cancel]; exact one_mem _
  R := rfl

end ArtinGaloisProofs.rk_ax

set_option maxHeartbeats 800000 in
open ArtinGaloisProofs.rk_ax in
theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_ax_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_ax := by
  intro _
  unfold ArtinGalois.ReciprocityTheoremAssembly.K_ax
  intro hF hS h11 hco B Δ x ρ hρ
  obtain ⟨-, -, hco3, -⟩ := hco hF B
  have hv : x.A.ValIn x.c := x.seed.2.2.1
  obtain ⟨⟨θ, hθU, -⟩, eI, hC, hθ⟩ := hco3 x.c x.k x.hk x.A.Wax x.S.d (padicCoordCast x.fits.d)
  refine ⟨{
      ext := ext_self x.S
      hK := le_rfl
      θ := θ
      univ := hθU
      ψ := fun b g => monomialCocycle₂ x.A x.k x.hk hv b g
      ψ_one := fun j g hg => monomialCocycle_sub_one_mem_nonunits x.A x.fits x.k x.hk hv j hg
      ψ_cont := fun j => isCont_monomialCocycle x.A x.fits x.k x.hk hv j
      ψ_unr := fun j w hw g hgI hg1 => monomialCocycle_eq_one_of_mem_inertia x.A x.fits x.k x.hk hv hS j hw hgI hg1
      r := rr x.A x.fits x.k x.hk hv θ
      hr := fun g a b => rfl
      ax := eI.symm.toRingHom.comp (x.a.α.comp x.l.eT.toRingHom)
      loc := by
        haveI : IsLocalRing x.X.T := x.X.cover.2.2.1
        haveI := finite_res hF.coefficientRingProperties₂ x.c x.k x.hk
        exact isLocalHom_of_finite _
      axO := ?_
      rho := ?_
      F2 := fun w hw g hg => f2_holds hF hS x hv θ eI hC (hθ θ hθU) w hw g hg
      wt := by
        intro θS hU
        obtain ⟨-, hfin⟩ := hF.axisWeightMapUnique₂ B x.D x.A
        haveI := (hfin x.a.j x.a.hj).2
        obtain ⟨n, hn⟩ := exists_pow_mem x.a.j.range
        refine ⟨n, fun z => ?_⟩
        obtain ⟨w, hw⟩ := hn (padicCoordCast x.fits.d z)
        refine ⟨x.bas.b.symm (w, 1), ?_⟩
        show eI.symm (x.a.α (x.l.eT (algebraMap (WeightAlgebra x.k x.m) x.X.T (θS (x.bas.b.symm (w, 1)) : WeightAlgebra x.k x.m)))) = _
        rw [x.l.alg, x.he.2 θS hU, x.a.αS, RingEquiv.symm_apply_eq, hθ θ hθU]
        simp only [ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_of, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, ArtinSoluble.Iwasawa.push_of, ContinuousMulEquiv.apply_symm_apply]
        rw [map_pow (padicCoordCast x.fits.d), ← hw]; rfl
      psi_eq := psi_eq_all x.A x.fits x.k x.hk hv hS h11 hF.axisWeightMapUnique₂
      dist := dist_all x.A x.fits hS h11 hF.axisWeightMapUnique₂ }, x.fits.d, eI, ⟨hC, hθ⟩, ?_, ?_⟩
  ·
    intro o
    have ho : o.1 ∈ ArtinGalois.Fam.Oof B x.c.Ep := by rw [← x.hk]; exact o.2
    have h1 := x.he.1 o ⟨o.1, ho⟩ rfl
    show eI.symm (x.a.α (x.l.eT (algebraMap _ _ (MvPowerSeries.C o)))) = _
    rw [x.l.alg, h1, x.a.αS, RingEquiv.symm_apply_eq, hC o ⟨o.1, ho⟩ rfl]
    simp [ArtinGalois.Fam.iwasawaAlgebraMap]
  ·
    intro g
    have := hρ g
    show Polynomial.map (eI.symm.toRingHom.comp (x.a.α.comp x.l.eT.toRingHom)) (ρ.poly g) = _
    rw [← Polynomial.map_map, this]
    exact (charpoly_eq x.A x.fits x.k x.hk hv θ eI hC (hθ θ hθU) g.2).symm
  · intro t; simp
  · intro g hg h0
    exact coe_monomialCocycle_zero x.A x.fits x.k x.hk hv hg h0
