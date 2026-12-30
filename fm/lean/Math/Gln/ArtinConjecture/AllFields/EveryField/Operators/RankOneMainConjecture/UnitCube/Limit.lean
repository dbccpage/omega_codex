import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.ThetaMass
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.EigenfunctionalSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.RatioFormula
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.R1Cube
open ArtinAllFields.Cx Lc ArtinAllFields.EF.Op ArtinAllFields.EF.Op.EulerCycleRatio NumberField IsLocalRing
open Kron (kuhn)
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
open MC (𝕆 LaurentRing₃)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (𝔰 : EF.Op.Stage Q K F)
  [Fact (7 ≤ p)] {O W I : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [Algebra ℤ_[p] O] [CommRing W] [ArtinSoluble.CA.IsCNL W]
  (X : Side p K) (S : Set (Pl K))

def IsMass (U : (Af K)ˣ → Prop) (u : 𝕆 O) : Prop := ∀ j, ∃ (σ : 𝔰.Twist (Witt p)⟦X⟧ (LaurentRing₃ (Sh.TruncatedStageRing O j))) (la : (Af K)ˣ → LaurentRing₃ (Sh.TruncatedStageRing O j)),
  (∀ a, (σ.ψ a).1 = algebraMap _ _ (cyclotomicTwistIdele p (Witt p) a).1) ∧ (∀ a, la a = if U a then σ.tame a else 0) ∧ IsZeta X S σ.χ (σ.ker X 1) la ∧
    ∀ n, LaurentRing₃.coeff n (zOne X S (σ.ker X 1) la) = algebraMap O _ (u.coeff n)

variable {𝔰 X S} (hS : 𝔰.IsModulus S) [Fintype I] {a : I → (Af K)ˣ} (reps : ∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i)) (one : ∀ i, part S (a i) = 1)
include hS reps one

theorem red_mass {U} {u : 𝕆 O} (h : IsMass 𝔰 X S U u) {j} {τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O (j + 1))} (std : IsStd τ) {c} (hc : τ.IsPre (N := 1) c) :
    Units.torsionOrder K * red O (j + 1) u = (sgn X : ℤ) * ∑ i, kuhn (fun r => integ (c r) (testElement S (fun a => if U a then τ.tame a else 0) (a i))) (cb k K) := by
  obtain ⟨σ, la, hσ, hl, Z, co⟩ := h j
  obtain ⟨c₀, h₀, E⟩ := zOne_ker hS Z reps one
  obtain ⟨φ, cm, su⟩ := EigenfunctionalSystem.exists_laurent_lift p O j
  have eψ a : φ (σ.ψ a) = τ.ψ a := by rw [hσ, std, cm]; refine congrArg _ ?_; simp only [cyclotomicTwistIdele, MonoidHom.comp_apply]; exact ArtinAllFields.EF.MC.Det.map_onePow _ _
  generalize zOne X S (σ.ker X 1) la = z at co E
  obtain ⟨x, e, cx⟩ := su z
  have : red O (j + 1) x = red O _ u := Ideal.Quotient.eq.2 (MC.𝕆.mem_map_iff.2 fun n => by
    rw [(MC.𝕆.isLinear_coeff (R := O) n).map_sub]; exact Ideal.Quotient.eq.1 ((cx n).trans (co n)))
  rw [← this, ← e, ← map_natCast φ, ← φ.map_mul, E, φ.map_mul, map_intCast, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => (Kron.map_kuhn _ _ φ).trans (Kron.kuhn_congr fun r _ _ => ?_))
  have s := (isSch_tst_of_isLocallyConstant hS.1 Z.cls.smooth (a i)).mono (KernelInterpolation.le_dom hS)
  refine (integ_mapₛₗ (h₀.dist r trivial) s φ.toSemilinearMap).symm.trans ((integ_congr (s.comp φ φ.map_zero) fun _ t _ =>
    KernelInterpolation.isPre_map (φ₀ := PowerSeries.map (algebraMap (Witt p) O)) cm (PowerSeries.mapAlgHom (Algebra.ofId (Witt p) O)).commutes (fun _ _ => eψ _) h₀ hc r t).trans
      (congrArg _ (funext fun y => ?_)))
  simp only [testElement, hl, apply_ite φ, φ.map_zero, EF.Op.Stage.Twist.tame, eψ]

theorem of_approx {f : W →+* O} [IsLocalHom f] {θ la t} (ap : Approx S θ f la t)
    (H : ∀ l u, θ l u → ∃ U : (Af K)ˣ → Prop, l = (if U · then 1 else 0) ∧ IsMass 𝔰 X S U (MC.𝕆.map f u)) :
    Units.torsionOrder K * t = (sgn X : ℤ) * ∑ i, kuhn (fun r => theta 𝔰 S 1 (a i)⁻¹ r (testElement S la (a i))) (cb k K) := by
  choose B _ x l u hl near sum using ap
  obtain ⟨ε, hε⟩ : ∃ ε : (Af K)ˣ → 𝕆 O, ∀ a, MC.𝕆.of O (cyclotomicTwistIdele p O (part (wild p K)ᶜ a)) = ε a := ⟨_, fun _ => rfl⟩
  have sm : IsLocallyConstant ε := funext hε ▸ (KernelInterpolation.isLocallyConstant_einf_part_compl_wild 𝔰 O).comp (MC.𝕆.of O)
  have th (a r) : theta 𝔰 S 1 a⁻¹ r (testElement S la a) = pre 𝔰 r (testElement S (la • ε) a) := congrArg (pre 𝔰 r) (funext fun y => by
    simp only [testElement, hε, Pi.one_apply, one_mul, ite_smul, zero_smul, Pi.smul_apply'])
  have s (e b a) := (isSch_tst_of_isLocallyConstant hS.1 ((hl e b).1.1.comp₂ sm fun w z => red O e (f w • z)) a).mono (KernelInterpolation.le_dom hS)
  have E (e a) : red O e ∘ testElement S (la • ε) a = fun y => ∑ b, red O e (algebraMap O _ (x e b)) • testElement S (fun a => red O e (f (l e b a) • ε a)) a y := funext fun y => by
    simp only [Function.comp_apply, testElement, Pi.smul_apply', smul_eq_mul]
    split_ifs
    · simp only [Algebra.smul_def, map_mul, KernelInterpolation.red_alg (near e _), map_sum, Finset.sum_mul, mul_assoc]
    · simp only [map_zero, mul_zero, Finset.sum_const_zero]
  have ct (a) : IsCts 𝔰 (testElement S (la • ε) a) := ⟨⟨_, (test_entry (test_shell hS.1 a)).mono (KernelInterpolation.le_dom hS), fun _ n => (ite_ne_right_iff.1 n).1⟩,
    fun e => by rw [E]; exact (IsSch.sum fun b _ => (s e b a).const_smul _).1⟩
  refine KernelInterpolation.red_ext ?_
  rintro (_ | j)
  · exact Ideal.Quotient.eq.2 (by rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; trivial)
  obtain ⟨τ, std⟩ := KernelInterpolation.exists_std 𝔰 O (j + 1)
  obtain ⟨c, hc⟩ := KernelInterpolation.exists_pre 1 τ
  have R (a r) : red O (j + 1) (theta 𝔰 S 1 a⁻¹ r (testElement S la a)) =
      ∑ b, red O _ (algebraMap O _ (x (j + 1) b)) * integ (c r) (testElement S (fun a => red O (j + 1) (f (l _ b a) • ε a)) a) := by
    rw [th, (ct a).red_pre r std hc, E, integ_sum (hc.dist r trivial) fun b _ => (s _ b a).const_smul _]
    exact Finset.sum_congr rfl fun b _ => integ_smul (hc.dist r trivial) (s _ b a) _
  have ks (g : B (j + 1) → _ → LaurentQuotientRing O (j + 1)) : kuhn (fun r => ∑ b, g b r) (cb k K) = ∑ b, kuhn (g b) (cb k K) := by
    simp only [kuhn, Finset.smul_sum]; exact Finset.sum_comm
  simp only [map_mul, map_natCast, map_intCast, sum, map_sum, Kron.map_kuhn, R, ks, Kron.kuhn_const_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨U, e, m⟩ := H _ _ (hl _ b).2
  have this (a) : red O (j + 1) (f (l _ b a) • ε a) = if U a then τ.tame a else 0 := by
    simp only [e]; split_ifs
    · rw [f.map_one, one_smul, ← hε]; exact (std _).symm
    · rw [f.map_zero, zero_smul, map_zero]
  rw [Algebra.smul_def, map_mul, mul_left_comm, red_mass hS reps one m std hc, ← Finset.mul_sum, mul_left_comm, funext this]

end ArtinAllFields.EF.R1Cube
