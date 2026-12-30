import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.CoefficientwiseLimits
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinGalois.Fam ArtinSoluble
set_option linter.unusedSectionVars false
open DworkFamily.St (Ql)
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

local instance : Fact B.p.Prime := B.fp

theorem norm_p_lt : ‖((B.p : ℕ) : ℂ_[B.p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] ℂ_[B.p]), norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)

theorem norm_completedUnramified_le_one (o : c.Br) : ‖(o : ℂ_[B.p])‖ ≤ 1 := by
  let S : Subring ℂ_[B.p] :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun ha hb => by
        show ‖_ * _‖ ≤ 1
        rw [norm_mul]
        exact mul_le_one₀ ha (norm_nonneg _) hb
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      neg_mem' := fun ha => by
        show ‖-_‖ ≤ 1
        rw [norm_neg]
        exact ha
      one_mem' := by simp
      zero_mem' := by simp }
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_)
    (show IsClosed (S : Set ℂ_[B.p]) from isClosed_le continuous_norm continuous_const) o.2
  rintro z (⟨y, hy, rfl⟩ | ⟨m, hm, hz⟩)
  · show ‖algebraMap (Ql B.p) ℂ_[B.p] y‖ ≤ 1
    exact (PadicComplex.norm_extends B.p y).trans_le hy.2
  · show ‖z‖ ≤ 1
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact absurd hm (by simp [Nat.coprime_zero_left, (Fact.out : B.p.Prime).ne_one])
    · have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) h0.ne').1 h1).le

theorem pComplete_coefficientRing₂ (hO : CoefficientRingProperties) : PComplete B.p c.O := by
  obtain ⟨⟨_, _, hc, -, hu, -⟩, -⟩ := hO B c
  refine PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  intro h
  have : ‖((B.p : ℕ) : ℂ_[B.p])‖ = 1 := by
    rw [← map_natCast (algebraMap (Ql B.p) ℂ_[B.p])]
    exact (PadicComplex.norm_extends B.p _).trans (by simpa using h)
  exact norm_p_lt.ne this

theorem pComplete_Br (hO : CoefficientRingProperties) : PComplete B.p c.Br := by
  obtain ⟨⟨_, _, -, -, -, ⟨_, _, hc, -, hu⟩, -⟩, -⟩ := hO B c
  refine PComplete.of_mem (IsLocalRing.maximalIdeal c.Br) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  intro h
  exact norm_p_lt.ne (by simpa using h)

theorem pComplete_ultrapowerCoefficientRing (hO : CoefficientRingProperties) : PComplete B.p c.WW := by
  obtain ⟨⟨_, _, -, -, -, -, _, _, hc, -, -, hu⟩, -⟩ := hO B c
  refine PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  intro h
  apply norm_p_lt.ne
  rw [← Ultra.norm_const, map_natCast]
  simpa using h

theorem isFiniteZpModule_weightDiamondGroup (hS : WeightRingProperties) (c : Coef B) : IsFiniteZpModule B.p (WeightGroup D × Dg D) := by
  obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := hS B D c
  have : T2Space (WeightGroup D) := e.toHomeomorph.isEmbedding.t2Space
  have : IsFiniteZpModule B.p (WeightGroup D) :=
    IsFiniteZpModule.of_surjective (G := Multiplicative (Fin m → ℤ_[B.p])) (e.symm : _ →ₜ* WeightGroup D) e.symm.surjective
  infer_instance

def mkN (D : Datum B) (n : ℕ) : (WeightGroup D × Dg D) →ₜ* WeightDiamondModPow D n := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

theorem exists_lift (hO : CoefficientRingProperties) (hS : WeightRingProperties) (n : ℕ) (x : Sbr D c n) :
    ∃ y : Iwasawa c.Br (WeightGroup D × Dg D), Iwasawa.push c.Br (mkN D n) y = x := by
  have := isFiniteZpModule_weightDiamondGroup (D := D) hS c
  have := pComplete_Br (c := c) hO
  have : IsClosed (((powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range : Subgroup _) : Set (WeightGroup D × Dg D)) := by
    have hT : T2Space (WeightGroup D × Dg D) := by
      obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := hS B D c
      have : T2Space (WeightGroup D) := e.toHomeomorph.isEmbedding.t2Space
      exact Prod.t2Space
    exact (isCompact_range (continuous_pow (M := WeightGroup D × Dg D) (B.p ^ n))).isClosed
  exact Iwasawa.push_surjective (φ := mkN D n) (fun q => QuotientGroup.induction_on q fun g => ⟨g, rfl⟩) x

def chC (ψ : WeightGroup D × Dg D →* (Ql B.p)ˣ) : WeightGroup D × Dg D →* (ℂ_[B.p])ˣ :=
  (Units.map (algebraMap (Ql B.p) ℂ_[B.p]).toMonoidHom).comp ψ

theorem exists_hasLim_completedUnramified (a : ℕ → c.Br) :
    ∃ w : c.WW, Ultra.HasLim (fun n => (Obr (Oof B c.Ep)).subtype (a n)) ((WW (Oof B c.Ep)).subtype w) := by
  obtain ⟨z, hz⟩ := Ultra.exists_hasLim (a := fun n => ((a n : c.Br) : ℂ_[B.p])) (C := 1)
    (Eventually.of_forall fun n => norm_completedUnramified_le_one (a n))
  exact ⟨⟨z, _, fun n => (a n).2, hz⟩, hz⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_limit (hO : CoefficientRingProperties) (hS : WeightRingProperties) (x : ∀ n, Sbr D c n) :
    ∃ A : SrW D c, ∀ (ψ : WeightGroup D × Dg D →* (Ql B.p)ˣ) (U : OpenSubgroup (WeightGroup D × Dg D)), (∀ g ∈ U, ψ g = 1) →
      ∀ f : SrW D c →+* PadicComplexUltrapower B.p, (∀ w : c.WW, f (algebraMap c.WW _ w) = w.1) →
      (∀ g, f (Iwasawa.of c.WW g) = cstQ B.p (ψ g : Ql B.p)) →
      ∀ e : ∀ n, Sbr D c n →+* ℂ_[B.p],
        (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, (∀ o : c.Br, e n (algebraMap c.Br _ o) = o) ∧
          ∀ g, e n (Iwasawa.of c.Br (QuotientGroup.mk g)) = algebraMap (Ql B.p) ℂ_[B.p] (ψ g : Ql B.p)) →
        Ultra.HasLim (fun n => e n (x n)) (f A) := by
  have hG := isFiniteZpModule_weightDiamondGroup (D := D) hS c
  have := pComplete_Br (c := c) hO
  have := pComplete_ultrapowerCoefficientRing (c := c) hO
  choose y hy using fun n => exists_lift hO hS n (x n)
  obtain ⟨A, hA⟩ := exists_coeff_limit (p := B.p) (Obr (Oof B c.Ep)).subtype (WW (Oof B c.Ep)).subtype
    Subtype.val_injective exists_hasLim_completedUnramified y
  refine ⟨A, fun ψ U hU f hf1 hf2 e he => ?_⟩
  have hC : ∀ g ∈ U, chC ψ g = 1 := fun g hg => by simp [chC, hU g hg]
  have hfA := eq_evalLevel (p := B.p) f ((Units.map (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)).toMonoidHom).comp (chC ψ)) U
    (fun g hg => by simp [hC g hg]) hf2 A
  rw [hfA]
  rw [evalLevel_congr U (f' := (WW (Oof B c.Ep)).subtype) (hU' := fun g hg => by simp [hC g hg])
    (RingHom.ext hf1) rfl]
  refine (hA U (chC ψ) hC).congr ?_
  filter_upwards [he] with n hn
  have h2 : ∀ g, ((e n).comp (Iwasawa.push c.Br (mkN D n)).toRingHom) (Iwasawa.of c.Br g) = chC ψ g := fun g => by
    show e n (Iwasawa.push c.Br (mkN D n) (Iwasawa.of c.Br g)) = _
    rw [Iwasawa.push_of]
    exact hn.2 g
  have h3 := eq_evalLevel (p := B.p) ((e n).comp (Iwasawa.push c.Br (mkN D n)).toRingHom) (chC ψ) U hC h2 (y n)
  conv_rhs => rw [← hy n]
  refine Eq.trans ?_ h3.symm
  refine evalLevel_congr U (RingHom.ext fun o => ?_) rfl _
  show _ = e n (Iwasawa.push c.Br (mkN D n) (algebraMap c.Br _ _))
  rw [AlgHom.commutes]
  exact (hn.1 _).symm

end ArtinGaloisProofs.F8_one
