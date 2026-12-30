import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.EpsilonFactorProduct
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.RootNumber
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {K : IntermediateField ℚ Qb} [NumberField K] {c j : GQ} {q : QPlace} {M : ℕ}
open C.Zeta.FunctionalEquation₂ (lo)
open Z (primeOf)

section
variable {x : WeilDeligneTheory.Pt} {θ μ : x.Kˣ →* ℂˣ}

end

section
variable {η : AutomorphicRepresentationsGL.Hecke K} (eG : π.G = grp K) (le : π.G ≤ B.E) (pol : π.Polarised c) (tor : ∀ v, ToralAt π v M) (hχ : HasWt B (grp K) χ k) (av : IsPadicAvatar₂ B.ι η χ)
include eG le pol tor hχ av

theorem eps_inert (n : c ∉ B.E) (unram : ∀ i ∈ v.I, c⁻¹ * i ∉ π.G) (e : pl K (c • v) = pl K v) : epsF (twist B π χ) (Z.Form.pl _ v) 0 = ep (lo η (pl K v)) ^ π.N := by
  obtain rfl := K_eq eG
  obtain ⟨V, hV, nil, d, -⟩ := tor v
  obtain ⟨a, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨μ, s⟩ := exists_sum (x := WeilDeligneTheory.ptV π.K (pl π.K v)) L nil d π.x
  obtain ⟨m, -, z, eu, -, -, o, -⟩ := (Partner.locEx p B.toZ IsIso.out π v le (inert_ne le n e)).2 (pol.unr v e)
  have un := sum_unr (w := pl π.K v) L.1 hV s (pol.unr v e)
  exact (twist_par (w := pl π.K v) L hV s le rfl hχ av).1.trans
    (prod_ep_mul_eq_pow un z ((o c pol (mt (@le c) n) e).2 unram) (eu.symm.trans (euler_sum (w := pl π.K v) L.1 hV s un)))

theorem eps_pair (odd : Odd M) (un : ∀ᶠ v in almostAll, π.Unr v) (du : ∀ g ∈ grp K, χ (c * g * c⁻¹) = C.cyc p g / χ g) (v) :
    epsF (twist B π χ) (Z.Form.pl _ v) 0 * epsF (twist B π χ) (Z.Form.pl _ (c • v)) 0 = lo η (pl K v) (-1) ^ π.N := by
  obtain rfl := K_eq eG
  obtain ⟨V, hV, nil, d, o⟩ := tor v
  obtain ⟨a, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨μ, s⟩ := exists_sum (x := WeilDeligneTheory.ptV π.K (pl π.K v)) L nil d π.x
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨U, hU, s'⟩ := par_dual (w := pl π.K v) L hP hV s
  obtain ⟨η', av', d⟩ := C.Zeta.FunctionalEquation₂.exists_dual av
  have t := Aut.isTwist (π := dual hP) (wt_dual hχ le)
  rw [((Partner.locWell.2.2.2 _ _ c (Aut.tc (t.field.trans_le le)) (Z.PartialLFunctionIdentity.isConj t (Aut.isTwist hχ) (conj_dual pol (isDual hP tor un)) du)).2.2 v).2.2.1,
    (twist_par (w := pl π.K v) L hV s le rfl hχ av).1, (twist_par (π := dual hP) (w := pl π.K v) L hU s' le rfl (wt_dual hχ le) av').1,
    ← Finset.prod_mul_distrib, Z.Form.N, ← Fin.prod_const, d]
  exact Finset.prod_congr rfl fun i _ => epsilon_mul_epsilon_dual (η.loc_cont _) (s.cont i) odd (s.pow L.1 o i)
end

end ArtinSoluble.L.Fam.RootNumber₂
