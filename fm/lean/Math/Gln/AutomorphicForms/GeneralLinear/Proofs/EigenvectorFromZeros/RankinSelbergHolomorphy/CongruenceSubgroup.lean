import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.WeakApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCongruenceNeighbourhood
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {u : Pl k}

theorem entries_bounded_of_mem_maximalCompact (C : AdelicGLComponentProperties k n) {x : GL (Fin n) (u.adicCompletion k)} (hx : x ∈ KO u n) : mb x.val 1 ∧ mb x⁻¹.val 1 :=
  ⟨fun a b => ((C.ko u x).1 hx a b).1, fun a b => ((C.ko u x).1 hx a b).2⟩

def NN (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) (r : ℝ) (hr : 0 ≤ r) : Subgroup (GL (Fin n) (u.adicCompletion k)) where
  carrier := {y | y ∈ KO u n ∧ mb (y.val - 1) r}
  one_mem' := ⟨one_mem _, fun a b => by simpa using hr⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
    rw [Units.val_mul, show x.val * y.val - 1 = (x.val - 1) * y.val + (y.val - 1) by noncomm_ring]
    exact mb.add (mul_one r ▸ mb.mul hx.2 (entries_bounded_of_mem_maximalCompact C hy.1).1) hy.2⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun a b => GeneralLinearForms.Proofs₂.AdelicGroupComponents.norm_inv_sub_one_le_of_integral B u x hx.1 hr hx.2 a b⟩

theorem nn_conj (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {r : ℝ} (hr : 0 ≤ r) {p y : GL (Fin n) (u.adicCompletion k)} (hp : p ∈ KO u n) (hy : y ∈ NN B C u r hr) :
    p⁻¹ * y * p ∈ NN B C u r hr := ⟨mul_mem (mul_mem (inv_mem hp) hy.1) hp, by
  rw [Units.val_mul, Units.val_mul, show p⁻¹.val * y.val * p.val - 1 = p⁻¹.val * (y.val - 1) * p.val by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul p⁻¹ p, inv_mul_cancel, Units.val_one]]
  have := mb.mul (mb.mul (entries_bounded_of_mem_maximalCompact C hp).2 hy.2) (entries_bounded_of_mem_maximalCompact C hp).1
  rwa [one_mul, mul_one] at this⟩

theorem nn_open (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {r : ℝ} (hr : 0 < r) : IsOpen (NN B C u r hr.le : Set (GL (Fin n) (u.adicCompletion k))) := by
  have e : (NN B C u r hr.le : Set (GL (Fin n) (u.adicCompletion k))) = (KO u n : Set _) ∩ ⋂ a, ⋂ b, {y | ‖(y.val - 1) a b‖ ≤ r} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_iInter]; rfl
  rw [e]
  refine (GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isOpen_integralGL₆ C u).inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
  exact (GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation.clo u (fun y => (y.val - 1) a b) (Continuous.matrix_elem (Units.continuous_val.sub continuous_const) a b) r hr).isOpen

theorem main : AdelicBasicFactsHold → CongruenceCosetRepresentativeSet := by
  intro kit k _ _ n u M _
  have B := kit.bas k
  have C := kit.cmp k n
  haveI := GeneralLinearForms.Proofs₂.SupportCuttingStep.proper B u
  have r0 : 0 < ‖pv u M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv u)).ne_zero
  set N := NN B C u ‖pv u M.val‖ r0.le with hN
  haveI : DiscreteTopology (GL (Fin n) (u.adicCompletion k) ⧸ N) := QuotientGroup.discreteTopology (nn_open B C r0)
  have fin : ((fun x : GL (Fin n) (u.adicCompletion k) => (x : GL (Fin n) (u.adicCompletion k) ⧸ N)) '' (KO u n : Set _)).Finite :=
    ((GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isCompact_integralGL₈ C u).image continuous_quotient_mk').finite_of_discrete
  have out : ∀ x : GL (Fin n) (u.adicCompletion k), ∃ y ∈ N, ((x : GL (Fin n) (u.adicCompletion k) ⧸ N)).out = x * y := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul N x
    exact ⟨y, y.2, hy⟩
  have memF : ∀ {c : GL (Fin n) (u.adicCompletion k) ⧸ N}, c ∈ fin.toFinset ↔ c.out ∈ KO u n := fun {c} => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := out x
      rw [e]; exact mul_mem hx hy.1
    · intro h; exact ⟨c.out, h, Quotient.out_eq c⟩
  have oi : Set.InjOn (fun c : GL (Fin n) (u.adicCompletion k) ⧸ N => c.out) fin.toFinset := fun a _ b _ h => by
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]; exact congrArg _ h
  refine ⟨fin.toFinset.image fun c => c.out, fun κ hκ => ?_, ?_, fun Ξ hΞ p hp => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hκ
    exact memF.1 hc
  · obtain ⟨y, hy, e⟩ := out 1
    refine ⟨_, Finset.mem_image.2 ⟨((1 : GL (Fin n) (u.adicCompletion k)) : _ ⧸ N), memF.2 (by rw [e, one_mul]; exact hy.1), rfl⟩, ?_⟩
    rw [e, one_mul]; exact hy.2
  · have inv : ∀ x ∈ KO u n, Ξ ((x : GL (Fin n) (u.adicCompletion k) ⧸ N)).out = Ξ x := fun x hx => by
      obtain ⟨y, hy, e⟩ := out x
      rw [e, hΞ x hx y hy.1 hy.2]
    have mk_eq : ∀ x y : GL (Fin n) (u.adicCompletion k), x⁻¹ * y ∈ N → (x : GL (Fin n) (u.adicCompletion k) ⧸ N) = y := fun x y h => QuotientGroup.eq.2 h
    rw [Finset.sum_image oi, Finset.sum_image oi, Finset.sum_image oi]
    have hp' := inv_mem hp
    refine ⟨?_, ?_⟩
    · refine Finset.sum_bij' (fun c _ => ((p * c.out : GL (Fin n) (u.adicCompletion k)) : _ ⧸ N)) (fun c _ => ((p⁻¹ * c.out : GL (Fin n) (u.adicCompletion k)) : _ ⧸ N))
        (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
      · obtain ⟨y, hy, e⟩ := out (p * c.out)
        exact memF.2 (by rw [e]; exact mul_mem (mul_mem hp (memF.1 hc)) hy.1)
      · obtain ⟨y, hy, e⟩ := out (p⁻¹ * c.out)
        exact memF.2 (by rw [e]; exact mul_mem (mul_mem hp' (memF.1 hc)) hy.1)
      · obtain ⟨y, hy, e⟩ := out (p * c.out)
        rw [← Quotient.out_eq c]
        refine mk_eq _ _ ?_
        simp only [Quotient.out_eq]
        rw [e]
        have : (p⁻¹ * (p * c.out * y))⁻¹ * c.out = y⁻¹ := by group
        rw [this]; exact inv_mem hy
      · obtain ⟨y, hy, e⟩ := out (p⁻¹ * c.out)
        rw [← Quotient.out_eq c]
        refine mk_eq _ _ ?_
        simp only [Quotient.out_eq]
        rw [e]
        have : (p * (p⁻¹ * c.out * y))⁻¹ * c.out = y⁻¹ := by group
        rw [this]; exact inv_mem hy
      · exact (inv _ (mul_mem hp (memF.1 hc))).symm
    · refine Finset.sum_bij' (fun c _ => ((c.out * p : GL (Fin n) (u.adicCompletion k)) : _ ⧸ N)) (fun c _ => ((c.out * p⁻¹ : GL (Fin n) (u.adicCompletion k)) : _ ⧸ N))
        (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
      · obtain ⟨y, hy, e⟩ := out (c.out * p)
        exact memF.2 (by rw [e]; exact mul_mem (mul_mem (memF.1 hc) hp) hy.1)
      · obtain ⟨y, hy, e⟩ := out (c.out * p⁻¹)
        exact memF.2 (by rw [e]; exact mul_mem (mul_mem (memF.1 hc) hp') hy.1)
      · obtain ⟨y, hy, e⟩ := out (c.out * p)
        rw [← Quotient.out_eq c]
        refine mk_eq _ _ ?_
        simp only [Quotient.out_eq]
        rw [e]
        have : (c.out * p * y * p⁻¹)⁻¹ * c.out = (p⁻¹)⁻¹ * y⁻¹ * p⁻¹ := by group
        rw [this]; exact nn_conj B C r0.le hp' (inv_mem hy)
      · obtain ⟨y, hy, e⟩ := out (c.out * p⁻¹)
        rw [← Quotient.out_eq c]
        refine mk_eq _ _ ?_
        simp only [Quotient.out_eq]
        rw [e]
        have : (c.out * p⁻¹ * y * p)⁻¹ * c.out = p⁻¹ * y⁻¹ * p := by group
        rw [this]; exact nn_conj B C r0.le hp (inv_mem hy)
      · exact (inv _ (mul_mem (memF.1 hc) hp)).symm

end GeneralLinearForms.Proofs₂.OpenCongruenceNeighbourhood
