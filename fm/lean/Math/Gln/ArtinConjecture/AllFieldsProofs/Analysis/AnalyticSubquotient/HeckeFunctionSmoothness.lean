import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
open scoped Polynomial
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinAllFields.EF.An Filter Topology

section hk
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B}

theorem natCast_pow_dvd_mul_left {q e : ℕ} {b : B} (a : B) (h : (q : B) ^ e ∣ b) : (q : B) ^ e ∣ a * b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨a * c, by rw [← mul_assoc, ← mul_assoc, ((Nat.cast_commute q a).pow_left e).eq]⟩

theorem jz_mul_comm (z : Z2 p) (b : B) : integersToAlgebraHom K B z * b = b * integersToAlgebraHom K B z := Algebra.commutes _ _

theorem heckeFunction_of_mem {x : GL (Fin N) K} (hx : x ∈ P.J K) :
    P.hk ρ 1 x = integersToAlgebraHom K B (cycPow P.k x.val.det) * ρ (idOrInverseTranspose P.o x) := by
  rw [Par.hk, if_pos ⟨idOrInverseTranspose P.o x, hx, 1, one_mem _, by simp⟩]

theorem hk_eq_zero_of_notMem_J {x : GL (Fin N) K} (hx : x ∉ P.J K) : P.hk ρ 1 x = 0 := by
  rw [Par.hk, if_neg]
  rintro ⟨g, hg, h, hh, e⟩
  exact hx (by rw [Par.J, Subgroup.mem_comap, e, mul_one]; exact mul_mem hg hh)

variable (P) in
theorem lev_le_J (h : ℕ) : lev K N h ≤ P.J K := fun _ hu => lev_le (Circ.ori_mem_lev P.o hu)

variable (P) in
theorem isOpen_J : IsOpen (P.J K : Set (GL (Fin N) K)) :=
  (P.J K).isOpen_of_mem_nhds (Filter.mem_of_superset (basis_lev.mem 0) (lev_le_J P 0))

variable (P) in
theorem isCompact_J : IsCompact (P.J K : Set (GL (Fin N) K)) :=
  Vec.RationalInterpolation.isCompact_cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_J P)) fun x hx =>
    (Overconvergence.mem_cpt (o := P.o) hx : x ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N)

theorem exists_level_heckeFunction_smooth (h : P.IsSub ρ) : ∃ c : ℕ, ∀ (e : ℕ) (x : GL (Fin N) K), ∀ u ∈ lev K N (e + c),
    (p : B) ^ e ∣ P.hk ρ 1 (x * u) - P.hk ρ 1 x := by
  classical
  obtain ⟨c0, hc0⟩ := h.le
  obtain ⟨c1, hc1⟩ := Crit.smooth K P.s P.𝒱 Overconvergence.two_lt
  refine ⟨c0 + c1, fun e x u hu => ?_⟩
  have uJ : u ∈ P.J K := lev_le_J P _ hu
  by_cases hx : x ∈ P.J K
  swap
  · rw [hk_eq_zero_of_notMem_J hx, hk_eq_zero_of_notMem_J (fun k => hx (by simpa using mul_mem k (inv_mem uJ))), sub_zero]
    exact dvd_zero _
  have hxu : x * u ∈ P.J K := mul_mem hx uJ
  rw [heckeFunction_of_mem hx, heckeFunction_of_mem hxu, map_mul]
  have xm : idOrInverseTranspose P.o x ∈ mon K N := iwahori_le_monoid hx
  have ou : idOrInverseTranspose P.o u ∈ lev K N ((e + c0) + c1) := by rw [add_assoc]; exact Circ.ori_mem_lev P.o hu
  have um : idOrInverseTranspose P.o u ∈ mon K N := iwahori_le_monoid (lev_le ou)
  have hρ : (p : B) ^ e ∣ ρ (idOrInverseTranspose P.o x * idOrInverseTranspose P.o u) - ρ (idOrInverseTranspose P.o x) := by
    have := hc0 (Finsupp.single (idOrInverseTranspose P.o x * idOrInverseTranspose P.o u) 1 + Finsupp.single (idOrInverseTranspose P.o x) (-1)) e ?_ ?_
    · rwa [Finsupp.sum_add_index' (h := fun y (Q : (NormalClosureIntegers K)[X]) => Q • ρ y) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
        Finsupp.sum_single_index (h := fun y (Q : (NormalClosureIntegers K)[X]) => Q • ρ y) (zero_smul _ _),
        Finsupp.sum_single_index (h := fun y (Q : (NormalClosureIntegers K)[X]) => Q • ρ y) (zero_smul _ _), one_smul, neg_one_smul,
        ← sub_eq_add_neg] at this
    · intro y hy
      rcases Finset.mem_union.1 (Finsupp.support_add hy) with hy | hy
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]; exact (mon K N).mul_mem xm um
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]; exact xm
    · intro f ω
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [map_one, map_neg, one_mul, neg_one_mul, ← sub_eq_add_neg]
      obtain ⟨g, hg⟩ := hc1 (e + c0) _ ou (Crit.act P.s P.𝒱 (idOrInverseTranspose P.o x) f)
      have key := Crit.pow_dvd_iff.1 ⟨g, sub_eq_of_eq_add' hg⟩ ω
      rwa [Crit.sub_apply, Crit.act_apply Overconvergence.two_lt um, Crit.act_apply Overconvergence.two_lt xm, Crit.act_apply Overconvergence.two_lt xm,
        AffinoidPoint.mul_mul _ xm um] at key
  have hcp : (p : Z2 p) ^ e ∣ cycPow P.k (x * u).val.det - cycPow P.k x.val.det := by
    have cx : x ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := Overconvergence.mem_cpt hx
    have cxu : x * u ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := Overconvergence.mem_cpt hxu
    have n1 : ‖(x.val.det : K)‖ = 1 := (show x ∈ Vec.cpt K N from cx).2
    have n2 : ‖((x * u).val.det : K)‖ = 1 := (show x * u ∈ Vec.cpt K N from cxu).2
    have hle : u ∈ lev K N e := basis_lev.antitone (Nat.le_add_right e (c0 + c1)) hu
    have := (Overconvergence.alg_cong cx hle (fun _ => P.k)).2
    rw [ClassicalWeights.algHom_const_eq_norm_zpow, ClassicalWeights.algHom_const_eq_norm_zpow] at this
    rw [Vec.CoefficientExtension₂.dvd_iff, ← Vec.CoefficientExtension₂.norm_inc, ← Vec.CoefficientExtension₂.norm_inc, map_sub, map_pow, map_natCast, ClassicalWeights.inc_cycPow n1,
      ClassicalWeights.inc_cycPow n2, norm_pow, Pow.norm_p p ℂ_[p]]
    simpa using this
  have split : integersToAlgebraHom K B (cycPow P.k (x * u).val.det) * ρ (idOrInverseTranspose P.o x * idOrInverseTranspose P.o u) -
      integersToAlgebraHom K B (cycPow P.k x.val.det) * ρ (idOrInverseTranspose P.o x) =
      integersToAlgebraHom K B (cycPow P.k (x * u).val.det - cycPow P.k x.val.det) * ρ (idOrInverseTranspose P.o x * idOrInverseTranspose P.o u) +
      integersToAlgebraHom K B (cycPow P.k x.val.det) * (ρ (idOrInverseTranspose P.o x * idOrInverseTranspose P.o u) - ρ (idOrInverseTranspose P.o x)) := by
    rw [map_sub]; noncomm_ring
  rw [split]
  refine dvd_add (Dvd.dvd.mul_right ?_ _) (natCast_pow_dvd_mul_left _ hρ)
  have := map_dvd (integersToAlgebraHom K B) hcp
  rwa [map_pow, map_natCast] at this

theorem exists_isCc_approx_heckeFunction (h : P.IsSub ρ) (e : ℕ) :
    ∃ g : GL (Fin N) K → B, IsCc g ∧ ∀ x, (p : B) ^ e ∣ P.hk ρ 1 x - g x := by
  obtain ⟨c, hc⟩ := exists_level_heckeFunction_smooth h
  let L := lev K N (e + c)
  let o (x : GL (Fin N) K) : GL (Fin N) K := Quotient.out (QuotientGroup.mk x : GL (Fin N) K ⧸ L)
  have rep (x : GL (Fin N) K) : ∃ u ∈ L, x = o x * u := by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul L x
    refine ⟨v⁻¹, inv_mem v.2, ?_⟩
    simp only [o]
    rw [hv, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun x => P.hk ρ 1 (o x), ⟨?_, ?_⟩, fun x => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    refine (Overconvergence.ev_lev x (e + c)).mono fun y ⟨u, hu, hy⟩ => ?_
    have : (QuotientGroup.mk y : GL (Fin N) K ⧸ L) = QuotientGroup.mk x := by
      rw [← hy]
      exact QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hu)
    simp only [o, this]
  · refine HasCompactSupport.intro' (isCompact_J P) (Subgroup.isClosed_of_isOpen _ (isOpen_J P)) fun x hx => ?_
    obtain ⟨u, hu, hxu⟩ := rep x
    apply hk_eq_zero_of_notMem_J
    intro k
    exact hx (by rw [hxu]; exact mul_mem k (lev_le_J P _ hu))
  · obtain ⟨u, hu, hxu⟩ := rep x
    have : P.hk ρ 1 x = P.hk ρ 1 (o x * u) := congrArg _ hxu
    rw [this]
    exact hc e _ u hu

end hk
end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
