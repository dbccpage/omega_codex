import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NormalisedLeviOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AuxiliaryFamilyStatement
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.OrdinaryLine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.LineEigenvalues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.EulerPolynomial
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

variable (φ w) in
structure Roots (a : Multiset ℂ) : Prop where
  card : a.card + 1 = D.N
  ne : 0 ∉ a
  euler : ∀ π : Z.Form, π.IsUnitaryFormOf φ → ∀ v, Main.LayerFamilies.pl D.K v = w → ¬ π.Unr v →
    (Str D w → π.euler (π.pl v) = Z.ofRoots a) ∧ (¬ Str D w → π.euler (π.pl v) = Z.ofRoots (a.map (·⁻¹)))

namespace Line
open ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f42 ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.CyclicBaseChangeInputs (IsChi secondBlockDet)

theorem exists_chi {x : LocalCorrespondence.LF} {ϖ : x.Kˣ} (u : RamanujanSelberg.Unif x.v ϖ) (Ψ : x.K → ℂ) (one : Ψ 1 = 1)
    (mul : ∀ a b : x.K, Valued.v a = 1 → Valued.v b = 1 → Ψ (a * b) = Ψ a * Ψ b) {k : ℕ}
    (lev : ∀ z : x.K, Valued.v z = 1 → Valued.v (z - 1) ≤ WithZero.exp (-k : ℤ) → Ψ z = 1) :
    ∃ χ, (∀ᶠ c in atTop, IsChi c ϖ χ) ∧ ∀ z : x.K, Valued.v z = 1 → χ z = Ψ z := by
  refine ⟨extChi u Ψ one mul, (eventually_gt_atTop k).mono fun c lt => ⟨u, extChi_pi u _ _ _, fun z h => ?_⟩, fun _ => extChi_unit u _ _ _⟩
  rw [map_pow, show Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) from u, ← WithZero.exp_nsmul, nsmul_eq_mul] at h
  have := Valued.v.map_one_add_of_lt (h.trans_lt (WithZero.exp_lt_exp (b := (0 : ℤ)) |>.2 (by omega)))
  rw [add_sub_cancel] at this
  rw [extChi_unit u _ _ _ this, lev z this (h.trans (WithZero.exp_le_exp.2 (by omega)))]

open Classical in
theorem tau_lp (u : (LocalCorrespondence.lf w).Kˣ) : (localThetaTwist D w (ArtinGalois.CyclicBaseChangeInputs.lp i u)).1 = .diagonal fun j => if j.1 < i then (if Str D w then u.1 else u.1⁻¹) else 1 := by
  rw [localThetaTwist, ArtinGaloisProofs.f43.lp_eq]
  split_ifs
  · exact (ArtinGaloisProofs.f43.uniformizerDiagonal_val₂ ..).trans (congrArg _ (funext fun j => by by_cases h : j.1 < i <;> simp [ArtinGaloisProofs.f43.dv, h]))
  · exact ((congrArg Matrix.transpose (ArtinGaloisProofs.f43.diagonalElement_inv_val ..)).trans (Matrix.diagonal_transpose _)).trans
      (congrArg _ (funext fun j => by by_cases h : j.1 < i <;> simp [ArtinGaloisProofs.f43.dv, h]))

theorem euler {K : DworkFamily.St.Fld} [NumberField K] {φ : RamanujanSelberg.G K n → ℂ} {w σ a ε r Φ α v} {π : Z.Form} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (loc : ArtinGalois.Aut.Loc w φ σ)
    (is : π.IsUnitaryFormOf φ) (e : Main.LayerFamilies.pl K v = w) (ram : ¬ π.Unr v) (h : Almost (r _ _ σ) Φ α) (d : LocalCorrespondence.LF.deg Φ = -1) : π.euler (π.pl v) = Z.ofRoots α := by
  subst e
  have := @Almost.euler α π v
  obtain ⟨_, _, _, _, _, _, rfl⟩ := is
  have iso {x n} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp⟩
  exact this ⟨a, ε, r, σ, L, loc.2, iso _⟩ h rfl ram d

end Line

end ArtinSoluble.L.PatchedFamilies.Ord
