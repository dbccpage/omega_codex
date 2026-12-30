import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Koszul

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFieldsProofs.RieszInductionTower
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Filter Topology ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.An

section
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : ArtinAllFields.EF.An.Places p K)
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem isTower_ind (M : ∀ (i : Sh.StageIndex₂) u, LocalMonoidModule N (R i.1) (V.𝒦 u)) (h : ∀ i, V.Good (M i))
    (fr : ∀ i u, Module.Free (R i.1) (M i u).M) : Sh.IsTower V.set (fun i => Sh.one.obj (V.ind (M i))) := by
  refine ⟨⟨0, fun i a ha => HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ a (by omega)⟩, fun i a => ArtinAllFields.EF.An.Core.isMod_one ?_ a⟩
  have := fr i
  have : Module.Free (R i.1) (V.rep (M i)) := .of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis (R i.1) (M i u).M)
  exact V.isCompactOpenSubgroupAt_J.isMod (h i).isSm_rep

end

section
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] {s : Bool} {𝒱 : Weight N} (Q : Piece K s 𝒱)
  {R : Type} [CommRing R]

theorem coe_rho {x : GL (Fin N) K} (h : x ∈ mon K N) (f : Q.hi) :
    Q.ρ x (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨Crit.act s 𝒱 x f.1, Q.act_hi x h f.1 f.2⟩ := by
  exact (LinearMap.congr_fun (dif_pos h : Q.ρ x = _) _).trans rfl

variable [HasQuad K]

theorem isAct_rho (hp : 2 < p) : IsAct (mon K N) fun x => Q.ρ x := by
  have a := Crit.isAct (K := K) (s := s) (𝒱 := 𝒱) hp
  refine ⟨a.le, fun _ => map_add _, ?_, ?_⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ f => rw [coe_rho Q (one_mem _)]; exact congrArg _ (Subtype.ext (a.one f.1))
  · intro x hx y hy q
    induction q using Submodule.Quotient.induction_on with
    | _ f => rw [coe_rho Q (mul_mem hx hy), coe_rho Q hx, coe_rho Q hy]; exact congrArg _ (Subtype.ext (a.mul x hx y hy f.1))

theorem smooth_rho (hp : 2 < p) (n : ℕ) : ∀ᶠ x in 𝓝 1, ∀ q : Q.M, ∃ g, Q.ρ x q = q + p ^ n • g := by
  obtain ⟨c, hc⟩ := Crit.smooth K s 𝒱 hp
  obtain ⟨d, hd⟩ := Q.bdd
  filter_upwards [eventually_of_mem (basis_lev.mem_of_mem (i := n + d + c) trivial) fun x hx => hc (n + d) x hx, LocalMonoidModule.eventually_mem_iwahori] with x hx m q
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    obtain ⟨g, e⟩ := hx f.1
    have mg : p ^ d • g ∈ Q.hi := hd g (n + d) <| by
      rw [show p ^ (n + d) • g = Crit.act s 𝒱 x f.1 - f.1 by rw [e]; abel]
      exact sub_mem (Q.act_hi x (iwahori_le_monoid m) f.1 f.2) f.2
    refine ⟨Submodule.Quotient.mk ⟨_, mg⟩, ?_⟩
    rw [coe_rho Q (iwahori_le_monoid m)]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_ : (_ : Q.hi) = f + p ^ n • ⟨_, mg⟩)
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, e, pow_add, mul_smul]

end

theorem good_pieces {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : ArtinAllFields.EF.An.Places p K) {R : Type} [CommRing R] {𝒱 : Weight N}
    (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (hp : 2 < p) (nil : IsNilpotent (p : R)) :
    V.Good fun u => LocalMonoidModule.of (Q u).ρ (k u) (j u) 0 :=
  ⟨fun u => LocalMonoidModule.isAct_of _ _ _ (isAct_rho (Q u) hp), fun u => basis_lev.mem_iff.1 <| LocalMonoidModule.smooth_of (k u) (j u) 0 nil (smooth_rho (Q u) hp)⟩

end ArtinAllFieldsProofs.RieszInductionTower
