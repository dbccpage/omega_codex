import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.EigenlineSplitting
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.Tr
open CategoryTheory Polynomial IsLocalRing
open ArtinAllFields.OperatorCalculus (tens RankAt)
open RankInduction₂ (Vec)
open Sh.AutomorphicLocus (Ext)
variable {A R : Type} {Ω : Type*} [CommRing A] [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx A} {Y' : ArtinAllFields.OperatorCalculus.Cx R} {φ : A →+* R} {j : ℤ}

def cf (c : Vec Y j) : End Y →ₗ[A] A := RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap c
theorem coefficient_one (c : Vec Y j) : cf c 1 = 1 := c.one

section
variable {a : Ω → End Y} {b : Ω → End Y'} (h : Ext a b φ)
include h
theorem vec_ext (c : Vec Y j) : ∃ c' : Vec Y' j, ∀ T, cf c' (b T) = φ (cf c (a T)) ∧ (c.IsProj (a T) → c'.IsProj (b T)) := by
  obtain ⟨⟨e, h⟩, c', k⟩ := And.intro h (RankInduction₂.InductionComplexes.vec_tens c φ)
  exact (RankInduction₂.InductionComplexes.vec_iso c' e).imp fun _ l T => ⟨(l _ _ (h T)).1.trans (k _).1, (l _ _ (h T)).2 ∘ (k _).2⟩

theorem rank_ext {T i r} : RankAt (.id R) (b T) i r ↔ RankAt (.id R) ((tens φ).cx.map (a T)) i r := h.elim fun e h =>
  ⟨fun k => ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq ((k.precomp e.hom).postcomp e.inv) (e.comp_inv_eq.2 (h T).symm), fun k => ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq ((k.postcomp e.hom).precomp e.inv) (e.inv_comp_eq.2 (h T))⟩
end

variable [Ring Ω] (P : Subring Ω) (ρ : Ω →+* End Y) {ρ' : Ω →+* End Y'}

def pol : MonoidAlgebra A P →ₐ[A] End Y := MonoidAlgebra.lift A _ _ (ρ.comp P.subtype).toMonoidHom
@[simp] theorem pol_single (T a) : pol P ρ (.single T a) = a • ρ T.1 := MonoidAlgebra.lift_single ..

theorem pol_mp (x : R →+* A) (g) : pol P ρ (mp x g) = g.coeff.sum fun T a => x a • ρ T.1 := by
  rw [pol, MonoidAlgebra.lift_apply, show (mp x g).coeff = g.coeff.mapRange x x.map_zero by ext; simp, Finsupp.sum_mapRange_index (by simp)]; rfl

theorem exists_sum (F) : ∃ e : Ω →₀ A, (∀ T ∈ e.support, T ∈ P) ∧ Finsupp.linearCombination A ρ e = pol P ρ F := by
  refine (Finsupp.mem_span_image_iff_linearCombination A (s := (P : Set Ω))).1 ?_
  rw [pol, MonoidAlgebra.lift_apply]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨T.1, T.2, rfl⟩)

theorem exists_pol {e : Ω →₀ A} (su : ∀ T ∈ e.support, T ∈ P) : ∃ F, pol P ρ F = Finsupp.linearCombination A ρ e :=
  (pol P ρ).range.sum_mem fun T m => ⟨.single ⟨T, su T m⟩ (e T), pol_single ..⟩

variable {ρ}
theorem cf_pol_eq_ev {c : Vec Y j} {v : Ω → A} (h : ∀ T, cf c (ρ T) = v T) (F) : cf c (pol P ρ F) = ev (fun T : P => v T.1) F := by
  induction F using MonoidAlgebra.induction_linear <;> simp [*]

theorem exists_ext (h : Ext (fun T => ρ T) (fun T => ρ' T) φ) : ∃ E : End Y →+* End Y', Ext (fun f : End Y => f) (fun f => E f) φ ∧ (∀ T, E (ρ T) = ρ' T) ∧
    ∀ F, E (pol P ρ F) = pol P ρ' (mp φ F) := by
  obtain ⟨e, h⟩ := h
  have k (T) : ArtinAllFields.OperatorCalculus.Lift.map ⟨tens φ, e⟩ (ρ T) = ρ' T := e.inv_comp_eq.2 (h T)
  have s (a : A) (f : End Y) : ArtinAllFields.OperatorCalculus.Lift.map ⟨tens φ, e⟩ (a • f) = φ a • ArtinAllFields.OperatorCalculus.Lift.map ⟨tens φ, e⟩ f := by
    have this (f : Y ⟶ Y) : e.inv ≫ (tens φ).cx.map (a • f) ≫ e.hom = φ a • (e.inv ≫ (tens φ).cx.map f ≫ e.hom) := by
      rw [ArtinAllFields.OperatorCalculus.Coeff.coeffComplex_map_smul, Linear.smul_comp, Linear.comp_smul]
    exact this f
  refine ⟨ArtinAllFields.OperatorCalculus.Lift.map ⟨tens φ, e⟩, ⟨e, fun f => (e.hom_inv_id_assoc _).symm⟩, k, fun F => ?_⟩
  clear h
  induction F using MonoidAlgebra.induction_linear <;> simp [*]

theorem ext_pol (h : Ext (fun T => ρ T) (fun T => ρ' T) φ) : Ext (fun F => pol P ρ F) (fun F => pol P ρ' (mp φ F)) φ := by
  obtain ⟨E, ⟨e, h⟩, -, k⟩ := exists_ext P h
  exact ⟨e, fun F => (h _).trans (congrArg _ (k F))⟩

theorem exists_comp [IsLocalRing A] [IsLocalRing R] (inj : Function.Injective φ) (nil : ∀ a, residue R (φ a) = 0 → IsNilpotent a) {u} (pf : Sh.Perf u Y) (hu : IsUnit u)
    (ex : Ext (fun T => ρ T) (fun T => ρ' T) φ) {c : Vec Y' j} {val : Ω → R} (va : ∀ T, cf c (ρ' T) = val T) (co : IsCoef (ev fun T : P => val T.1))
    {τ : P → A} (reg : ∀ T : P, residue R (val T.1) = residue R (φ (τ T))) {z} (un : IsUnit (ev τ z)) (cu : ArtinAllFields.OperatorCalculus.Cuts (residue A) (pol P ρ z) j) :
    ∃ (Q : A[X]) (c' : Vec Y j), c'.IsProj (pol P ρ (aeval z Q)) ∧ (∀ T ∈ P, residue R (φ (cf c' (ρ T))) = residue R (val T)) ∧
      ∀ T T' r, (∀ x ∈ P, ∀ y ∈ P, val (x * T * y) = φ r * val (x * T' * y)) → cf c' (ρ T) = r * cf c' (ρ T') := by
  obtain ⟨E, ex, eρ, eP⟩ := exists_ext P ex
  obtain ⟨c₀, v₀⟩ : ∃ c₀ : Vec ((tens φ).cx.obj Y) j, ∀ f : End Y, c₀.val ((tens φ).cx.map f) = cf c (E f) :=
    ex.elim fun i k => (RankInduction₂.InductionComplexes.vec_iso c i.symm).imp fun _ h T => (h _ _ (CommSq.mk (k T)).vert_inv.w).1
  have rz : residue R (ev (fun T : P => val T.1) (mp φ z)) = residue R (φ (ev τ z)) := by
    rw [← ev_mp, show (residue R ∘ fun T : P => val T.1) = residue R ∘ φ ∘ τ from funext reg, ev_mp, ev_mp]
  have pw (Q : A[X]) : residue R (ev (fun T : P => val T.1) (mp φ (aeval z Q))) = residue R (φ (Q.eval (ev τ z))) := by
    rw [mp_aeval, co.res_aeval, ← eval₂_at_apply, rz, eval₂_at_apply, Polynomial.eval_map, eval₂_at_apply]
  obtain ⟨Q, c', uQ, pr⟩ := ParallelLoci.RegularCompressions.exists_vec c₀ inj nil pf hu cu un fun Q => by rw [v₀, aeval_algHom_apply, eP, cf_pol_eq_ev P va, pw]
  rw [aeval_algHom_apply] at pr
  refine ⟨Q, c', pr, ?_⟩
  obtain ⟨c'', k⟩ := vec_ext ex c'
  have ne := (pw Q).trans_ne ((uQ.map φ).map _).ne_zero
  replace pr := (k _).2 pr
  rw [eP] at pr
  generalize mp φ (aeval z Q) = ε at ne pr
  have out (T) : cf c (pol P ρ' ε * ρ' T * pol P ρ' ε) = ev (fun T : P => val T.1) ε * φ (cf c' (ρ T)) := by
    rw [← (k _).1, eρ, ← cf_pol_eq_ev P va, show cf c (pol P ρ' ε) = _ from RankInduction₂.InductionComplexes.proj_pair pr c.cyc c.cocyc]
    exact RankInduction₂.ThetaCoefficients.val_outer pr c _
  refine ⟨fun T m => ?_, fun T T' r h => inj (((residue_ne_zero_iff_isUnit _).1 ne).mul_left_cancel ?_)⟩
  · have key (T) (m : T ∈ P) : residue R (φ (cf c' (ρ T))) = residue R (val T) * residue R (ev (fun T : P => val T.1) ε) := mul_left_cancel₀ ne <| by
      rw [← map_mul, ← out, show ρ' T = pol P ρ' (.single ⟨T, m⟩ 1) by simp, ← map_mul, ← map_mul, cf_pol_eq_ev P va, co.mul, co.mul, ev_single, one_mul, mul_assoc]
    have := key 1 P.one_mem
    rw [← va 1] at this
    simp only [RingHom.map_one, coefficient_one, one_mul] at this
    rw [key T m, ← this, mul_one]
  · obtain ⟨e, su, he⟩ := exists_sum P ρ' ε
    rw [map_mul, mul_left_comm, ← out, ← out, ← he]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y b => Finset.sum_congr rfl fun x a => ?_
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, ← ρ'.map_mul, va, h x (su _ a) y (su _ b), smul_eq_mul]; ring

end ArtinAllFields.EF.Rat.ThinPolynomials.Tr
