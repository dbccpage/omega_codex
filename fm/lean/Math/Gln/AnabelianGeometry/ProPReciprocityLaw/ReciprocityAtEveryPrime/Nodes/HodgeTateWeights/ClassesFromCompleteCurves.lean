import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
open Filter Topology Module Forms.Rigidity
open MochizukiProPIsomorphism (IsCharacter)

attribute [local instance] Descent.Levels.compactSpace_openSubgroup

variable {p g k : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D]

theorem eq_zero_of_restrict {ψ : Character p D} (N : Subgroup D) [N.Normal] [Finite (D ⧸ N)] (f : cohomology ψ)
    (h : ∀ x ∈ N, f.1 x = 0) : f = 0 := by
  obtain ⟨-, out, add, -⟩ := mem_cohomology.1 f.2
  refine Subtype.ext (funext fun x => (ne_or_eq (ψ x) 1).elim (out x) fun hx => ?_)
  have pow (n : ℕ) : f.1 (x ^ n) = n * f.1 x := by
    induction n with
    | zero => simpa using h 1 N.one_mem
    | succ n ih => rw [pow_succ, add _ (by simp [hx]) _ hx, ih, Nat.cast_succ, add_one_mul]
  simpa [pow, N.index_ne_zero_of_finite] using h _ (N.pow_index_mem x)

variable [IsTopologicalGroup D]

theorem exists_corestriction {ψ : Character p D} {N : Subgroup D} [N.Normal] [Fintype (D ⧸ N)] (hN : IsOpen (N : Set D))
    (le : N ≤ ψ.ker) (φ : N → PadicAlgCl p) (continuous : Continuous φ) (add : ∀ x y, φ (x * y) = φ x + φ y) :
    ∃ f : cohomology ψ, ∀ x : N, f.1 x = ∑ a : D ⧸ N, ψ a.out * φ (MulAut.conjNormal a.out⁻¹ x) := by
  have := QuotientGroup.discreteTopology hN
  let s (a : D ⧸ N) (x : D) : N := ⟨a.out⁻¹ * x * ((x : D ⧸ N)⁻¹ * a).out, by simp [← QuotientGroup.eq_one_iff, mul_assoc]⟩
  have cont a : Continuous (s a) := ((continuous_const_mul _).mul
    ((continuous_of_discreteTopology (f := fun x : D ⧸ N => (x⁻¹ * a).out)).comp QuotientGroup.continuous_mk)).subtype_mk _
  have mul a x y : s a (x * y) = s a x * s ((x : D ⧸ N)⁻¹ * a) y := Subtype.ext (by simp [s, mul_assoc])
  refine ⟨cohomologyClass (Subgroup.isOpen_mono le hN) ⟨fun x => ∑ a : D ⧸ N, ψ a.out * φ (s a x),
    continuous_finsetSum _ fun a _ => continuous_const.mul (continuous.comp (cont a)), fun x y => ?_⟩, fun x => ?_⟩
  · simp only [mul, add, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_right_inj]
    refine Fintype.sum_equiv (.mulLeft (x : D ⧸ N)⁻¹) _ _ fun a => ?_
    have : ψ (a.out⁻¹ * x * _) = 1 := le (s a x).2
    rw [mul_assoc, map_mul, map_inv, inv_mul_eq_one] at this
    simp [this, mul_assoc]
  · rw [cohomologyClass_apply _ _ (le x.2)]
    exact Finset.sum_congr rfl fun a _ => congrArg (_ * φ ·) (Subtype.ext (by simp [s, (QuotientGroup.eq_one_iff _).2 x.2]))

variable {z : J → D} {U U' : OpenNormalSubgroup D} {C : PuncturedCurve p z}

variable (z) in
def IsRamified (ψ : Character p U.toSubgroup) : Prop := ∀ x ∈ cuspidal z, ∃ u, ψ u ≠ 1 ∧ Commute u.1 x

variable [CompactSpace D]

theorem IsRamified.exists_descent {ψ : Character p U.toSubgroup} (h : IsRamified z ψ) (A : C.Filling U')
    (le : U'.toSubgroup ≤ U.toSubgroup) (hψ : U'.toSubgroup.subgroupOf U.toSubgroup ≤ ψ.ker) (f : cohomology ψ) :
    ∃ φ : A.Q → PadicAlgCl p, IsCharacter ⊤ φ ∧ ∀ x, φ (A.q x) = f.1 (Subgroup.inclusion le x) := by
  obtain ⟨continuous, -, add, conj⟩ := mem_cohomology.1 f.2
  let F : U'.toSubgroup →* Multiplicative (PadicAlgCl p) := .mk' (fun x => .ofAdd (f.1 (Subgroup.inclusion le x)))
    fun x y => add (Subgroup.inclusion le x) (hψ x.2) (Subgroup.inclusion le y) (hψ y.2)
  have hF : Continuous fun x => f.1 (Subgroup.inclusion le x) := continuous.comp (continuous_inclusion le)
  have ker : A.q.ker ≤ F.ker := by
    refine A.ker ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x hx => ?_)
      ((isClosed_singleton (x := (0 : PadicAlgCl p))).preimage hF :)
    obtain ⟨u, ne, commute⟩ := h x hx
    refine eq_zero_of_mul_eq_self_left (Units.val_eq_one.not.2 ne) ((conj u (Subgroup.inclusion le x)).symm.trans ?_)
    exact congrArg f.1 (Subtype.ext commute.mul_inv_cancel)
  obtain ⟨φ, hφ⟩ : ∃ φ : A.Q →* Multiplicative (PadicAlgCl p), ∀ x, φ (A.q x) = F x :=
    ⟨A.q.liftOfSurjective A.surjective ⟨F, ker⟩, by simp⟩
  exact ⟨fun y => (φ y).toAdd, ⟨Continuous.continuousOn <|
    (A.continuous.isClosedMap.isQuotientMap A.continuous A.surjective).continuous_iff.2 (hF.congr fun x => (hφ x).symm),
    fun a _ b _ => map_mul φ a b⟩, hφ⟩

variable [TotallyDisconnectedSpace D]

theorem eventually_isRamified (h : IsPuncturedGroup p z) :
    ∀ᶠ U : OpenNormalSubgroup D in atBot, ∀ᶠ ψ in generic p U.toSubgroup, IsRamified z ψ := by
  have := h.finite
  filter_upwards [eventually_all.2 h.eventually_exists_padicCharacter] with U hU
  choose x n ε hx hε using hU
  have (j) (a : D ⧸ U.toSubgroup) : ∀ᶠ ψ in generic p U.toSubgroup, ψ (MulAut.conjNormal a.out (x j)) ≠ 1 :=
    (tendsto_generic_comp (continuousAut (MulAut.conjNormal a.out : MulAut U.toSubgroup)
      (((IsTopologicalGroup.continuous_conj a.out).comp continuous_subtype_val).subtype_mk _))).eventually
        (eventually_apply_ne_one ⟨ε j, hε j⟩)
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (this j)] with ψ hψ y ⟨j, γ, hy⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
  refine ⟨MulAut.conjNormal γ (x j), by simpa [hu, MulAut.conjNormal_val] using hψ j γ, ?_⟩
  have : Commute (z j) (γ⁻¹ * y * γ) := procyclicSubgroup_le (H := .centralizer {z j}) (Set.isClosed_centralizer _)
    (Subgroup.mem_centralizer_singleton_iff.2 rfl) hy _ rfl
  simpa [hx, mul_assoc] using (this.pow_left (n j)).conj γ

theorem two_mul_genus_le [RiemannExistence] {x : Fin (k + 1) → D} (free : IsFreeBasis p x) (A : C.Filling U)
    (h : IsProSurfaceGroup p g A.Q) : 2 * g ≤ k * U.toSubgroup.index + 1 := by
  obtain ⟨y, free⟩ := free.nielsen_schreier_index_formula (U := U.toSubgroup) U.isOpen
  obtain ⟨e, b, dual⟩ := A.Y.exists_isDualBasis h.1 ⊤
  have := free.finiteDimensional_cohomology (t := 1) (by simp)
  let ι := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  let f i : cohomology (1 : Character p U.toSubgroup) := ⟨fun x => ι (b i (A.q x)), Free.cohomology_one.ge
    ⟨(continuous_algebraMap ℚ_[p] _).comp ((continuousOn_univ.1 (dual.2 i).1).comp A.continuous).subtype_val,
      fun x y => by simp [(dual.2 i).2 _ trivial _ trivial]⟩⟩
  have : LinearIndependent (PadicAlgCl p) f := Fintype.linearIndependent_iff.2 fun c hc i => by
    obtain ⟨x, hx⟩ := A.surjective (e i)
    simpa [f, hx, dual.apply_eq] using congrArg (·.1 x) hc
  rw [← free.finrank_cohomology_one, ← A.Y.genus_eq h]
  exact (Fintype.card_fin _).ge.trans this.fintype_card_le_finrank

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
