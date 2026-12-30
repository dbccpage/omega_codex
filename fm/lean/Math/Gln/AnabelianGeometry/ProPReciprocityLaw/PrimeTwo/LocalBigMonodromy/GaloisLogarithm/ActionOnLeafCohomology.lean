import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.FiniteDimensionalFunctionSpaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.MahlerExpansion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RamisExponentialTorus.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
open Filter Topology PowerSeries Laplace
open Forms.Rigidity.MochizukiProPIsomorphism (IsCharacter)
open scoped PowerSeries.WithPiTopology Nat

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  {L : Leaf Y r} {ψ : Character p P} {c c' : P → L.K⟦X⟧}

abbrev normedAlgebra : NormedAlgebra ℚ_[p] L.K := .restrictScalars ℚ_[p] ℂ_[p] L.K

theorem isAddTorsionFree : IsAddTorsionFree L.K⟦X⟧ := .of_module_rat _

attribute [local instance] normedAlgebra isAddTorsionFree

variable (L) in
theorem isTopologicallyNilpotent : IsTopologicallyNilpotent (p : L.K) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one <| by
    rw [← map_natCast (algebraMap ℚ_[p] L.K), norm_algebraMap']
    exact Padic.norm_p_lt_one

theorem isCocycle_add (hc : L.IsCocycle ψ c) (hc' : L.IsCocycle ψ c') (a b : L.K⟦X⟧) :
    L.IsCocycle ψ fun y => a * c y + b * c' y :=
  ⟨(hc.1.const_mul a).add (hc'.1.const_mul b), fun x y => by rw [hc.2, hc'.2]; ring⟩

theorem isUnit_sub_one {y : P} (hy : ψ y ≠ 1) : IsUnit (L.character ψ y - 1) := by
  rwa [isUnit_iff_constantCoeff, map_sub, Torus.constantCoeff_character, map_one, isUnit_iff_ne_zero, sub_ne_zero, Ne,
    map_eq_one_iff _ L.const.injective, Units.val_eq_one]

theorem cohomologous_of_eq (B : L.Frame ψ) (hc : L.IsCocycle ψ c) (hc' : L.IsCocycle ψ c')
    (eq : ∀ k, c (B.z k) = c' (B.z k)) : L.Cohomologous ψ c c' := by
  have unit := isUnit_sub_one (L := L) B.ne_one
  refine (unit.dvd (a := c B.y - c' B.y)).imp fun b hb y => (unit.pow 2).mul_left_cancel ?_
  simp only [mul_add, B.expand hc, B.expand hc', eq]
  linear_combination (L.character ψ B.y - 1) * (L.character ψ y - 1) * hb

theorem coeff_mem_polynomials (hc : L.IsCocycle ψ c) {m n : ℕ} (lt : n < m) :
    (fun y => coeff n (c y)) ∈ polynomials L.K ψ.ker (m + 1) := by
  induction m generalizing c n with
  | zero => omega
  | succ m ih =>
    refine mem_polynomials_succ.2 ⟨(WithPiTopology.continuous_coeff _ n).comp hc.1, fun x (hx : ψ x = 1) => ?_⟩
    obtain ⟨b, hb⟩ : X ∣ L.character ψ x - 1 := X_dvd_iff.2 (by simp [Torus.constantCoeff_character, hx])
    simp only [← map_sub, hc.2, add_sub_assoc, ← sub_one_mul, hb, mul_assoc]
    simp only [map_add]
    refine add_mem (a := fun _ : P => coeff n (c x)) (mem_polynomials_of_invariant continuous_const fun _ _ _ => rfl) ?_
    cases n with
    | zero => simp only [coeff_zero_X_mul]; exact zero_mem _
    | succ n => simpa using ih (isCocycle_add hc hc b 0) (n := n) (by omega)

namespace IsSmallAction
variable [IsTopologicalGroup P] [CompactSpace P] {G : Type} [Group G] [TopologicalSpace G] [MulDistribMulAction G P]
  (h : IsSmallAction p G ψ.ker) {ξ : G →₀ ℂ_[p]} {α : P → ℂ_[p]}
include h

theorem isDifferentiable_character (hα : IsCharacter ⊤ α) : IsDifferentiable p G α :=
  (h.characters ℂ_[p] le_top).isDifferentiable ⟨hα, by simp⟩

theorem lieSum_eq_zero (hα : IsCharacter ⊤ α) (zero : lieSum p ξ ((ψ.ker : Set P).indicator α) = 0) (y : P) :
    lieSum p ξ α y = 0 := by
  have := ψ.ker.quotient_finite_of_isOpen h.isOpen
  refine nsmul_right_injective ψ.ker.index_ne_zero_of_finite <| ((h.isDifferentiable_character hα).lieSum_map
    (ψ.ker.index • .id) (continuous_nsmul _) (fun γ => ?_) ξ).symm.trans <|
      (congrFun zero (y ^ ψ.ker.index)).trans (nsmul_zero _).symm
  rw [smul_pow', Set.indicator_of_mem (ψ.ker.pow_index_mem _)]
  exact (MonoidHom.mk' (Multiplicative.ofAdd ∘ α) fun x y => hα.2 x trivial y trivial).map_pow _ _

theorem isDifferentiable (hc : L.IsCocycle ψ c) : IsDifferentiable p G c := fun γ y => HasSlope.hasSlope_lie <|
  .of_coeff fun n => (h.polynomials L.K _).isDifferentiable (coeff_mem_polynomials hc n.lt_succ_self) γ y

theorem coeff_lieSum (hc : L.IsCocycle ψ c) (ξ : G →₀ ℂ_[p]) (n : ℕ) (y : P) :
    coeff n (lieSum p ξ c y) = lieSum p ξ (fun y => coeff n (c y)) y :=
  ((h.isDifferentiable hc).lieSum_map (f' := fun y => coeff n (c y)) ((coeff n).restrictScalars ℂ_[p])
    (WithPiTopology.continuous_coeff _ n) (fun _ => rfl) ξ).symm

section pencil
variable (h₀ : ∀ y, lieSum p ξ L.α₀ y = 0) (h₁ : ∀ y, lieSum p ξ L.α₁ y = 0)
include h₀ h₁

theorem exists_hasSlope_character (y : P) : ∃ d : G → L.K⟦X⟧,
    (∀ γ : G, HasSlope p (fun m => L.character ψ (γ ^ m • y)) (d γ)) ∧ ∑ γ ∈ ξ.support, ξ γ • d γ = 0 := by
  have slope {α} (hα : IsCharacter ⊤ α) (γ : G) :=
    (h.isDifferentiable_character hα γ y).map (algebraMap ℂ_[p] L.K : ℂ_[p] →+ L.K) (continuous_algebraMap ℂ_[p] L.K)
  refine ⟨_, fun γ => .of_coeff fun n => ((((slope L.weight₁.1 γ).add ((slope L.weight₀.1 γ).const_mul (-L.t))).pow
    (isTopologicallyNilpotent L) n).const_mul (L.const (ψ y) / n !)).congr fun m => ?_, ext fun n => ?_⟩
  · simp only [Leaf.character, coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₄, ψ.eq_iff.2 (h.inv_mul_mem _ y), Leaf.ω, AddMonoidHom.coe_coe]
    ring
  · have zero {α : P → ℂ_[p]} (hα : lieSum p ξ α y = 0) : ∑ γ ∈ ξ.support, ξ γ • algebraMap _ L.K (lie p γ α y) = 0 := by
      simpa [lieSum_apply, Algebra.smul_def] using congrArg (algebraMap _ L.K) hα
    simp only [map_sum, coeff_smul, coeff_mk, pow_zero, ← mul_smul_comm, smul_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      AddMonoidHom.coe_coe, zero (h₀ y), zero (h₁ y), mul_zero, add_zero, map_zero]

theorem lieSum_coboundary : lieSum p ξ (fun y => L.character ψ y - 1) = 0 := funext fun y =>
  have ⟨_, slope, zero⟩ := h.exists_hasSlope_character h₀ h₁ y
  (Finset.sum_congr rfl fun γ _ => congrArg (ξ γ • ·) <|
    (((slope γ).add (.const (-1))).lie_eq fun _ => sub_eq_add_neg _ _).trans (add_zero _)).trans zero

theorem isCocycle_lieSum (hc : L.IsCocycle ψ c) : L.IsCocycle ψ (lieSum p ξ c) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => ?_, fun x y => ?_⟩
  · simp only [h.coeff_lieSum hc]
    exact Continuous.tendsto ((h.polynomials L.K _).lieSum_mem (coeff_mem_polynomials hc n.lt_succ_self) ξ).1 y
  obtain ⟨d, slope, zero⟩ := h.exists_hasSlope_character h₀ h₁ x
  have nilpotent : IsTopologicallyNilpotent (p : L.K⟦X⟧) := by
    simpa using (isTopologicallyNilpotent L).map WithPiTopology.continuous_C
  have leibniz (γ : G) : lie p γ c (x * y) = _ := ((h.isDifferentiable hc γ x).add
    ((slope γ).mul nilpotent (h.isDifferentiable hc γ y))).lie_eq fun _ => by rw [smul_mul', hc.2]
  simp only [lieSum_apply, leibniz, pow_zero, one_smul, smul_add, ← mul_smul_comm, Finset.sum_add_distrib, ← Finset.mul_sum,
    zero, mul_zero, zero_add]

end pencil

theorem isAnalytic_lie (hP : ∀ y : P, Tendsto (fun j => y ^ p ^ j) atTop (𝓝 1)) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) {γ : G}
    (hγ : ∀ y, y⁻¹ * γ • y ∈ closedFrattini p P) (hc : L.IsRationalCocycle ψ c) (y : P) : IsAnalytic L.ω (lie p γ c y) := by
  obtain ⟨v, lim, eq⟩ := h.isDifferentiable hc.1 γ y
  have := isCompact_iff_compactSpace.1 facts.isCompact
  have p0 : (p : L.K) ≠ 0 := NeZero.ne _
  refine isAnalytic_of_tendsto (Torus.continuous_ω L) lim fun ε hε => ?_
  let 𝔞 (j : ℕ) : Ideal (L.rational ψ) :=
    { carrier := {f | HasBound L.ω ε (‖(p : L.K)‖ ^ j) f}
      zero_mem' := hasBound_zero hε.le (by positivity)
      add_mem' := .add
      smul_mem' a _ hf := by simpa using (facts.hasBound a.2 hε).mul (Torus.ω_mul L) hf }
  have isOpen (j) : IsOpen (𝔞 j : Set (L.rational ψ)) := (𝔞 j).toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
    (eventually_nhds_subtype_iff (L.rational ψ : Set L.K⟦X⟧) ⟨0, zero_mem _⟩ _).2
      (facts.eventually_hasBound hε (pow_pos (norm_pos_iff.2 p0) j))
  have pow (j) : 𝔞 1 ^ j ≤ 𝔞 j := by
    induction j with
    | zero => exact fun f _ => show HasBound .. by simpa using facts.hasBound f.2 hε
    | succ j ih =>
      rw [pow_succ]
      exact Ideal.mul_le.2 fun a ha b hb => show HasBound .. by rw [pow_add]; exact .mul (Torus.ω_mul L) (ih ha) hb
  obtain ⟨N, hN⟩ := exists_mul_sub_mem_closure_pow hγ hP (h.continuous_smul γ) (smul_mul' γ)
    (χ := (Torus.universalCharacterHom L ψ).codRestrict (L.rational ψ) (Torus.character_mem L))
    ((Torus.continuous_character L h.isOpen).subtype_mk _) (hc.continuous.subtype_mk hc.mem)
    (fun x y => Subtype.ext (hc.map_mul x y)) (isOpen 1)
    (show HasBound .. by simpa using hasBound_C (Torus.ω_mul L) hε.le (p : L.K)) y
  refine ⟨(‖(p : L.K)‖ ^ N)⁻¹, .of_forall fun j => ?_⟩
  have bound : HasBound L.ω ε (‖(p : L.K)‖ ^ j) ((p : L.K) ^ N • (p : L.K) ^ j • v j) := by
    have : HasBound .. := closure_minimal (pow j) ((𝔞 j).toAddSubgroup.isClosed_of_isOpen (isOpen j)) (hN j)
    simpa [smul_iterate, show c _ = _ from eq j, smul_eq_C_mul] using this
  convert (bound.smul ((p : L.K) ^ N)⁻¹).smul ((p : L.K) ^ j)⁻¹ using 1
  · simp only [norm_inv, norm_pow]
    field_simp
  · rw [inv_smul_smul₀ (pow_ne_zero _ p0), inv_smul_smul₀ (pow_ne_zero _ p0)]

theorem exists_lieSum_eq_mul [IsTopologicalGroup G] [CompactSpace G] (cartan : Cartan p) (B : L.Frame ψ)
    (scalar : ∀ n : G, (∀ f ∈ Logarithm.characters ℚ_[p] ⊤, ∀ y : P, f (n • y) = f y) →
      ∃ a, ∀ c, L.IsCocycle ψ c → L.Cohomologous ψ (fun y => c (n • y)) fun y => a * c y)
    (zero : ∀ α : P → ℂ_[p], IsCharacter ⊤ α → ∀ y, lieSum p ξ α y = 0) :
    ∃ a, ∀ c, L.IsCocycle ψ c → ∀ k, lieSum p ξ c (B.z k) = a * c (B.z k) := by
  have approx (m : ℕ) : ∃ a, ∀ c, L.IsCocycle ψ c → ∀ k, X ^ m ∣ lieSum p ξ c (B.z k) - a * c (B.z k) := by
    choose! a ha using scalar
    obtain ⟨ν, torelli, eq⟩ := (h.polynomials L.K (m + 1)).exists_sum_eq cartan (h.characters ℚ_[p] le_top) ξ.support
        (fun γ => algebraMap _ _ (ξ γ)) fun f hf y => by
      have := congrArg (algebraMap _ L.K) <| zero (algebraMap _ _ ∘ f)
        ⟨(continuous_algebraMap _ _).comp_continuousOn hf.1.1, fun x hx y hy => by simp [hf.1.2 x hx y hy]⟩ y
      simp only [lieSum_apply, map_sum, smul_eq_mul, map_mul, map_zero,
        ((h.characters ℚ_[p] le_top).isDifferentiable hf).lie_map (f' := algebraMap _ ℂ_[p] ∘ f) (y := y)
          (algebraMap ℚ_[p] ℂ_[p]) (continuous_algebraMap ℚ_[p] ℂ_[p]) fun _ => rfl] at this
      exact this
    refine ⟨∑ n ∈ ν.support, ν n • (a n - 1), fun c hc k => X_pow_dvd_iff.2 fun i hi => ?_⟩
    rw [map_sub, sub_eq_zero, h.coeff_lieSum hc, lieSum_apply, Finset.sum_mul, map_sum]
    simp only [Algebra.smul_def (ξ _), eq _ (coeff_mem_polynomials hc hi)]
    refine Finset.sum_congr rfl fun n hn => (ha n (torelli n hn) c hc).elim fun b hb => ?_
    have one : L.character ψ (B.z k) = 1 := congrArg Units.val <|
      Abelianization.commutator_subset_ker (Torus.universalCharacterHom L ψ).toHomUnits (B.mem_commutator k)
    simp [show c _ = _ from hb _, one, sub_mul]
  obtain _ | ⟨⟨l⟩⟩ := isEmpty_or_nonempty (Fin r)
  · exact ⟨0, fun _ _ => isEmptyElim⟩
  have unit : IsUnit (B.c l (B.z l)) := by simpa [B.apply_eq] using isUnit_sub_one (L := L) B.ne_one
  refine (unit.dvd (a := lieSum p ξ (B.c l) (B.z l))).imp fun a ha c hc k => sub_eq_zero.1 <| ext fun n =>
    X_pow_dvd_iff.1 ?_ n n.lt_succ_self
  obtain ⟨b, hb⟩ := approx (n + 1)
  have := hb _ (B.isRational l).1 l
  rw [ha, mul_comm, ← sub_mul, unit.dvd_mul_right] at this
  exact ((hb c hc k).sub (this.mul_right (c (B.z k)))).trans (dvd_of_eq (by ring))

end IsSmallAction
end MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
