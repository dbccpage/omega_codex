import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.ContinuousDerivative
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def iInf : InfiniteAdeleRing k →ₙ+* RamanujanSelberg.Ad k :=
  { toFun := fun x => (x, 0)
    map_zero' := rfl
    map_add' := fun x y => Prod.ext rfl (add_zero _).symm
    map_mul' := fun x y => Prod.ext rfl (mul_zero _).symm }
def iFin : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k →ₙ+* RamanujanSelberg.Ad k :=
  { toFun := fun x => (0, x)
    map_zero' := rfl
    map_add' := fun x y => Prod.ext (add_zero _).symm rfl
    map_mul' := fun x y => Prod.ext (mul_zero _).symm rfl }
theorem iInf_apply (x : InfiniteAdeleRing k) : iInf x = ((x, 0) : RamanujanSelberg.Ad k) := rfl
theorem iFin_apply (x : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) : iFin x = ((0, x) : RamanujanSelberg.Ad k) := rfl
theorem decomp (g : RamanujanSelberg.G k r) : ∃ gi gf : RamanujanSelberg.G k r, g = gf * gi ∧
    (∀ (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)), RamanujanSelberg.finitePlaceEmbedding v y * gi = gi * RamanujanSelberg.finitePlaceEmbedding v y) ∧
    (∀ (p : InfinitePlace k) (m : GL (Fin r) ℂ), complexPlaceInclusion₂ p m * gf = gf * complexPlaceInclusion₂ p m) := by
  refine ⟨RamanujanSelberg.emb iInf (Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing k)
      (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) g),
    RamanujanSelberg.emb iFin (Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing k)
      (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) g), ?_, ?_, ?_⟩
  · apply Units.ext
    simp only [RamanujanSelberg.emb, Units.val_mul, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk]
    set G1 : GL (Fin r) (InfiniteAdeleRing k) := Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) g
    set G2 : GL (Fin r) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) g
    have hz : ((G2 : Matrix (Fin r) (Fin r) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) - 1).map iFin *
        ((G1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) - 1).map iInf = 0 := by
      ext i j; rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun _ _ => by
        simp only [Matrix.map_apply, iFin_apply, iInf_apply]; exact Prod.ext (zero_mul _) (mul_zero _)
    rw [add_mul, one_mul, mul_add, mul_one, hz, add_zero]
    ext i j
    have e1 : (G1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) i j = ((g : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 := rfl
    have e2 : (G2 : Matrix (Fin r) (Fin r) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) i j = ((g : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 := rfl
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, iFin_apply, iInf_apply, e1, e2]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]
      exact Prod.ext (by show _ = (1 : InfiniteAdeleRing k) + (_ - 1) + 0; ring)
        (by show _ = (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) + 0 + (_ - 1); ring)
    · simp only [Matrix.one_apply_ne hij]
      exact Prod.ext (by show _ = (0 : InfiniteAdeleRing k) + (_ - 0) + 0; ring)
        (by show _ = (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) + 0 + (_ - 0); ring)
  · intro v y
    unfold RamanujanSelberg.finitePlaceEmbedding
    exact emb_comm _ _ (fun a b => Prod.ext (zero_mul _) (mul_zero _)) _ _
  · intro p m
    unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
    exact emb_comm _ _ (fun a b => Prod.ext (mul_zero _) (zero_mul _)) _ _
theorem good_fin (Ψ : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ)) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (gf : RamanujanSelberg.G k r)
    (hc : ∀ (p : InfinitePlace k) (m : GL (Fin r) ℂ), complexPlaceInclusion₂ p m * gf = gf * complexPlaceInclusion₂ p m)
    (h4 : ∀ φ ∈ V, ∀ (g : RamanujanSelberg.G k r), Ψ (fun a => φ (a * g)) = fun a => Ψ φ (a * g))
    {ψ : RamanujanSelberg.G k r → ℂ} (hψ : ψ ∈ V) (hl : ∀ a : LieAlgebraBasisIndex k r, RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ ∈ V) (gψ : Good Ψ ψ) :
    Good Ψ (fun x => ψ (x * gf)) := by
  intro a h
  have e1 : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (fun x => ψ (x * gf)) = fun x => RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ (x * gf) := by
    funext x
    show deriv (fun t : ℝ => ψ (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * gf)) 0 =
      deriv (fun t : ℝ => ψ (x * gf * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0
    congr 1; funext t; rw [mul_assoc, hc, ← mul_assoc]
  rw [e1, h4 _ (hl a) gf, h4 ψ hψ gf]
  have e2 : (fun t : ℝ => Ψ ψ (h * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * gf)) =
      fun t : ℝ => Ψ ψ (h * gf * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) := by
    funext t; rw [mul_assoc, hc, ← mul_assoc]
  show HasDerivAt (fun t : ℝ => Ψ ψ (h * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * gf))
    (Ψ (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X ψ) (h * gf)) 0
  rw [e2]; exact gψ a (h * gf)
theorem eig_arch (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (gi : RamanujanSelberg.G k r)
    (hc : ∀ (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)), RamanujanSelberg.finitePlaceEmbedding v y * gi = gi * RamanujanSelberg.finitePlaceEmbedding v y)
    {φ : RamanujanSelberg.G k r → ℂ} (he : IsHeckeEigenfunctionAt Sg x φ) : IsHeckeEigenfunctionAt Sg x (fun a => φ (a * gi)) := by
  refine ⟨he.1, fun v hv => ⟨(he.2 v hv).1, fun y hy g => ?_, fun y g => ?_⟩⟩
  · show φ (g * RamanujanSelberg.finitePlaceEmbedding v y * gi) = φ (g * gi)
    rw [mul_assoc, hc, ← mul_assoc]; exact (he.2 v hv).2.1 y hy _
  · show RamanujanSelberg.hecke v y (fun a => φ (a * gi)) g = evX x v y⁻¹ * φ (g * gi)
    rw [← (he.2 v hv).2.2 y (g * gi)]
    unfold RamanujanSelberg.hecke
    refine finsum_congr fun h => finsum_congr fun _ => ?_
    show φ (g * RamanujanSelberg.finitePlaceEmbedding v h.out * gi) = φ (g * gi * RamanujanSelberg.finitePlaceEmbedding v h.out)
    rw [mul_assoc, hc, ← mul_assoc]
theorem core2 (hC : ArtinGalois.AutomorphicHeckeAnalysis.DistributionalDerivativeIsDerivative) (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) : ArtinGalois.AutomorphicHeckeAnalysis.Hd.EquivariantMapCommutesSmoothDeriv := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Hd.EquivariantMapCommutesSmoothDeriv
  intro k _ _ r Z hr Sg x V ι Ψ h1 h2 h3 h4 h5 φ hφ i
  have hB' := convolutionIntegrationByParts_holds hU k r Z hr
  have hC' := hC hU k r Z hr
  have hall : ∀ ψ ∈ V, Good (Ψ i) ψ := by
    intro ψ hψ
    refine (Submodule.span_induction (p := fun ψ _ => ψ ∈ V ∧ Good (Ψ i) ψ) ?_ ?_ ?_ ?_ (h2 hψ)).2
    · rintro _ ⟨φ0, hφ0, he, g', rfl⟩
      obtain ⟨gi, gf, hg, hci, hcf⟩ := decomp g'
      have hφ1 : (fun a => φ0 (a * gi)) ∈ V := (h1 φ0 hφ0).2.1 gi
      have g1 := good_eig (Ψ i) Z Sg x V (fun β f a hβ hf => hB' Sg β f a hβ hf)
          (fun F W a hF hW hi hd => hC' Sg F W a hF hW hi hd) h1 (fun φ hφ => h3 φ hφ i)
          (fun φ hφ g => h4 φ hφ i g) (fun φ hφ β hβ hm => h5 φ hφ i β hβ hm) hφ1 (eig_arch Sg x gi hci he)
      have g2 := good_fin (Ψ i) V gf hcf (fun φ hφ g => h4 φ hφ i g) hφ1 (fun a => (h1 _ hφ1).2.2.1 [a]) g1
      have e : (fun a => φ0 (a * g')) = fun a => φ0 (a * gf * gi) := by
        funext a; rw [hg, mul_assoc]
      refine ⟨(h1 φ0 hφ0).2.1 g', ?_⟩
      rw [e]; exact g2
    · exact ⟨V.zero_mem, good_zero _⟩
    · rintro p q _ _ ⟨hp, gp⟩ ⟨hq, gq⟩
      exact ⟨V.add_mem hp hq, good_add _ (h1 p hp).1.1 (h1 q hq).1.1 gp gq⟩
    · rintro a p _ ⟨hp, gp⟩
      exact ⟨V.smul_mem a hp, good_smul _ (h1 p hp).1.1 gp a⟩
  have hcomm : ∀ l, Ψ i (der l φ) = der l (Ψ i φ) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hl : der l φ ∈ V := (h1 φ hφ).2.2.1 l
      show Ψ i (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l φ)) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (Ψ i φ))
      rw [← ih]
      funext h
      exact ((hall _ hl) a h).deriv.symm
  refine ⟨fun l => ?_, hcomm⟩
  have hl : der l φ ∈ V := (h1 φ hφ).2.2.1 l
  rw [← hcomm l]
  exact ⟨h3 _ hl i, fun a g => ((hall _ hl) a g).differentiableAt⟩
theorem assemble2 (hC1 : ArtinGalois.AutomorphicHeckeAnalysis.TestApproximateIdentities) : ArtinGalois.AutomorphicHeckeAnalysis.Hd.SmoothEquivariantDerivOfUnimodular := by
  intro hU
  have h := core2 (distributionalDerivativeIsDerivative_of_approxIdentities hC1) hU
  refine ⟨h, ?_⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Hd.EquivariantMapCommutesDerivatives
  intro k _ _ r Z hr Sg x V ι Ψ h1 h2 h3 h4 h5 φ hφ i
  exact (h k r Z hr Sg x V ι Ψ h1 h2 h3 h4 h5 φ hφ i).2
end ArtinGaloisProofs.OneParameterDerivative
