import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentPart02
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentPart01
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.ArtinMain
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FiniteAutomorphismGroup

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem nonIsotrivial_ascent_of_riemannHurwitz (hHw : FunctionFieldRiemannHurwitz) (hBase : PadicSections.V.CurveBasicProperties.{0}) (hAuF : AuF) (hOm : UniversalDomainExists)
    (hMdE : MdE) (hGnB : GnB) (hJac : ThetaVarieties.Jac) (hEx2 : CurveMapExistence) : MoU := by
  intro p k F E _ _ _ _ _ _ _ _ _ hp hk hFF hFE g hg hg2 hMoF
  have := hk
  by_contra hME
  obtain ⟨J, s, N, hJ, hN, hsc, hsJ⟩ := isotrivialFrobeniusWithGenerators_holds p k E hp hk hFE hME
  obtain ⟨g', hg'⟩ := (hBase k E hFE).1
  have hGE : NonHyperellipticDiagonalPair.GenEx := fun k F _ _ _ hk hF => by
    have := hk
    exact (hBase k F hF).1
  have h2' : (2 : ℤ) ≤ g' := GenusAscent.hGenUp hHw hGE k F E hk hFF hFE
    (IsScalarTower.toAlgHom k F E) g g' hg hg' (by exact_mod_cast hg2)
  have hfin := finiteAutomorphismsCharP_of hAuF hOm hMdE hGnB hJac hEx2 p k E hp hk hFE g' hg'
    (by exact_mod_cast h2')
  obtain ⟨m, hm, hcomm⟩ := automorphismPowerCommutes_holds k E hfin s.σ s.keep s.keep_symm
  have hpow : ∀ (i : ℕ) (c : k), (s.σ ^ i) (algebraMap k E c) =
      algebraMap k E (c ^ (p ^ N) ^ i) := by
    intro i
    induction i with
    | zero => intro c; simp
    | succ i ih =>
      intro c
      rw [ringAut_pow_succ_apply₂, ih, hsc, ← pow_mul, pow_succ (p ^ N) i]
  have hpowJ : ∀ (i : ℕ), ∀ y ∈ J, (s.σ ^ i) y = y := by
    intro i
    induction i with
    | zero => intro y _; rfl
    | succ i ih =>
      intro y hy
      rw [ringAut_pow_succ_apply₂, ih y hy, hsJ y hy]
  obtain ⟨J', τ, hJ', hτc, hτJ⟩ := commutingGaloisDescent_holds k F E hk hFF hFE J (s.σ ^ m) ((p ^ N) ^ m)
    (pow_pos (pow_pos hp.pos N) m) hJ (hpow m) (hpowJ m)
    (fun γ z => hcomm (γ.restrictScalars k) z)
  refine isotrivialOfFrobeniusAutomorphism_holds p k F hp hFF J' τ (N * m) hJ' (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    hτJ hMoF
  intro c
  rw [hτc, ← pow_mul]

end PadicSections.G.Mv
