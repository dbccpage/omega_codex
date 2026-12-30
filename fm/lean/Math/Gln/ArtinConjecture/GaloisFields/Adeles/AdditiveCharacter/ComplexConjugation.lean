import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.AdelicComplexConjugation

set_option linter.unusedSectionVars false
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem fin_zero (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(c x).2 w‖ = ‖x.2 (ArtinGalois.PW.conjOf w)‖)
    (x : RamanujanSelberg.Ad k) (hx : x.2 = 0) : (c x).2 = 0 := by
  refine RestrictedProduct.ext _ _ fun w => norm_eq_zero.1 ?_
  exact (hn x w).trans ((congrArg (fun y : FiniteAdeleRing (𝓞 k) k => ‖y (ArtinGalois.PW.conjOf w)‖) hx).trans norm_zero)

def eI : RamanujanSelberg.Ad k := ((1 : InfiniteAdeleRing k), 0)

theorem mul_archIdempotent_of_snd_eq_zero {x : RamanujanSelberg.Ad k} (hx : x.2 = 0) : x * eI = x :=
  Prod.ext (mul_one _) ((mul_zero x.2).trans hx.symm)

theorem conj_archIdempotent (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hi : ∀ x, c (c x) = x)
    (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(c x).2 w‖ = ‖x.2 (ArtinGalois.PW.conjOf w)‖) : c eI = eI := by
  have h1 : c eI * eI = c eI := mul_archIdempotent_of_snd_eq_zero (fin_zero c hn _ rfl)
  have h2 := congrArg c h1
  rw [map_mul, hi, mul_comm, h1] at h2
  exact h2

theorem norm_inf (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (he : c eI = eI)
    (u : InfiniteAdeleRing k) (w : InfinitePlace k) :
    ‖(c (u, 0)).1 w‖ = ‖u w‖ := by
  have h : (fun u : InfiniteAdeleRing k => ‖(c (u, 0)).1 w‖) = fun u => ‖u w‖ := by
    refine (InfiniteAdeleRing.denseRange_algebraMap k).equalizer ?_ ?_ ?_
    · exact continuous_norm.comp ((continuous_apply w).comp
        (continuous_fst.comp (hc.1.comp (continuous_id.prodMk continuous_const))))
    · exact continuous_norm.comp (continuous_apply w)
    · funext a
      have e : ((algebraMap k (InfiniteAdeleRing k) a, 0) : RamanujanSelberg.Ad k) = algebraMap k (RamanujanSelberg.Ad k) a * eI :=
        Prod.ext (mul_one _).symm (mul_zero _).symm
      show ‖(c (algebraMap k (InfiniteAdeleRing k) a, 0)).1 w‖ = ‖algebraMap k (InfiniteAdeleRing k) a w‖
      have e2 : c (algebraMap k (RamanujanSelberg.Ad k) a * eI) = algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k a) * eI := by
        rw [map_mul, hc.2, he]
      rw [e]
      refine (congrArg (fun y : RamanujanSelberg.Ad k => ‖y.1 w‖) e2).trans ?_
      show ‖(algebraMap k (InfiniteAdeleRing k) (IsCMField.complexConj k a) * 1) w‖ = _
      rw [mul_one]
      simp [InfiniteAdeleRing.algebraMap_apply]
      exact IsCMField.infinitePlace_complexConj k w a
  exact congrFun h u

end ArtinGaloisProofs.AdelicComplexConjugation

open ArtinGaloisProofs.AdelicComplexConjugation in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy.adelicConjugationOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy.AdelicConjugationOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy.AdelicConjugationOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.Sx.ConjugationOnAdelicComponents
  intro hC _ _ k _ _ _ c hc
  obtain ⟨hi, hn⟩ := hC k c hc
  have he : c eI = eI := conj_archIdempotent c hi hn
  refine ⟨fun x hx => ?_, fun w x hx2 hx1 => ⟨fin_zero c hn x hx2, fun w' hw' => norm_eq_zero.1 ?_⟩⟩
  · have h0 : x * eI = 0 := Prod.ext ((mul_one x.1).trans hx) (mul_zero x.2)
    have h1 := congrArg c h0
    rw [map_mul, map_zero, he] at h1
    exact (mul_one (c x).1).symm.trans (congrArg Prod.fst h1)
  · have hx : x = (x.1, 0) := Prod.ext rfl hx2
    rw [hx]
    exact (norm_inf c hc he x.1 w').trans (by rw [hx1 w' hw']; exact norm_zero)
