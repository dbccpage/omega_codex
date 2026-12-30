import Gln.AnabelianGeometry.TeichmullerForms.Prym.Kummer
import Gln.AnabelianGeometry.TeichmullerForms.Prym.RiemannSurface
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.TorsionClasses
open Rigidity RiemannSurface Module AbcNumberFields.Torelli
open Finsupp (single)
open scoped Pointwise

theorem exists_eq_sum_sub {X : Type*} [Nonempty X] {D : X →₀ ℤ} (hD : D.degree = 0) :
    ∃ (n : ℕ) (P Q : Fin n → X), D = ∑ i, (single (Q i) 1 - single (P i) 1) := by
  obtain ⟨O⟩ := ‹Nonempty X›
  have key (E : X →₀ ℤ) :
      E - single O E.degree ∈ AddSubgroup.closure (Set.range fun Q => single Q 1 - single O (1 : ℤ)) := by
    induction E using Finsupp.induction_linear with
    | zero => simp
    | add E E' h h' => simpa [add_sub_add_comm] using add_mem h h'
    | single Q a =>
      rw [Finsupp.degree_single, ← Finsupp.smul_single_one Q a, ← Finsupp.smul_single_one O a, ← smul_sub]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self Q)) a
  specialize key D
  rw [hD, Finsupp.single_zero, sub_zero] at key
  clear hD
  induction key using AddSubgroup.closure_induction_left with
  | zero => exact ⟨0, ![], ![], rfl⟩
  | add_left _ hR _ _ ih =>
    obtain ⟨⟨R, rfl⟩, n, P, Q, rfl⟩ := hR, ih
    exact ⟨n + 1, Fin.cons O P, Fin.cons R Q, by rw [Fin.sum_univ_succ]; rfl⟩
  | neg_add_cancel _ hR _ _ ih =>
    obtain ⟨⟨R, rfl⟩, n, P, Q, rfl⟩ := hR, ih
    exact ⟨n + 1, Fin.cons R P, Fin.cons O Q, by rw [Fin.sum_univ_succ, neg_sub]; rfl⟩

variable {F W : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {L : AddSubgroup W} {m : (surface F).Map L} {n : ℕ}

variable (m) in
def abelJacobi : Divisor ℂ F →+ W := (Finsupp.linearCombination ℤ m.curve.x).toAddMonoidHom

theorem abelJacobi_apply (D : Divisor ℂ F) : abelJacobi m D = m.curve.aj D := rfl

@[simp] theorem abelJacobi_single (v : Place ℂ F) (a : ℤ) : abelJacobi m (single v a) = a • m.curve.x v :=
  Finsupp.linearCombination_single ..

variable (m) in
structure IsJacobian : Prop where
  principal : Principal L
  minimal : m.curve.Minimal
  abel : ∀ D : Divisor ℂ F, D.degree = 0 → (D ∈ principalDivisors ℂ F ↔ abelJacobi m D ∈ L)
  jacobi : ∀ y, ∃ D : Divisor ℂ F, D.degree = 0 ∧ abelJacobi m D - y ∈ L

variable (F) in
theorem exists_isJacobian :
    ∃ (L : AddSubgroup (EuclideanSpace ℂ (Fin (genus ℂ F)))) (m : (surface F).Map L), IsJacobian m := by
  rw [← genus_surface]
  have S := Abel.done
  have exact := S.exact S.localPrim S.joinLaws
  have thom := S.thom S.weakLaws (S.thomStep S.localPrim)
  have solvable := S.solvable (S.dirichlet S.weyl (S.riesz (S.topExact S.divergence))) S.weakLaws thom exact
  obtain ⟨φ, hφ⟩ := S.basisExists (surface F)
  obtain ⟨integral, -, discrete⟩ := S.pairing S.joinLaws exact S.weakLaws thom solvable _ _ φ hφ
  obtain ⟨m, minimal, hm⟩ := S.abelMap S.localPrim S.joinLaws _ _ φ hφ
  have onto (y) := S.onto S.localPrim S.joinLaws _ _ φ y hφ
  have dual {n P Q I} := S.abelDual S.joinLaws exact S.weakLaws thom solvable _ _ φ n P Q I hφ
  have abel {D : Divisor ℂ F} (h : ∃ a, (surface F).IsDiv 0 a D) : abelJacobi m D ∈ (surface F).lattice φ :=
    h.elim fun a => S.abelSum _ _ m.curve a D
  have chain {n} {P Q : Fin n → Place ℂ F} {I : Fin n → _} (h : ∀ i, (surface F).Joins (P i) (Q i) (I i)) :
      abelJacobi m (∑ i, (single (Q i) 1 - single (P i) 1)) - ∑ i, (surface F).vecOf φ (I i) ∈
        (surface F).lattice φ := by
    simpa using sum_mem (t := .univ) fun i _ => hm _ _ _ (h i)
  refine ⟨_, m, ⟨discrete, fun y => ⟨integral y, fun hy => ?_⟩⟩, minimal,
    fun D hD => exists_isDiv_iff.symm.trans ⟨abel, fun h => ?_⟩, fun y => ?_⟩
  · obtain ⟨n, P, Q, I, hI, rfl⟩ := onto y
    simpa only [sub_sub_cancel] using sub_mem (abel (dual hI hy)) (chain hI)
  · obtain ⟨n, P, Q, rfl⟩ := exists_eq_sum_sub hD
    choose I hI using fun i => (S.joinLaws (surface F)).1 (P i) (Q i)
    exact dual hI (integral _ (by simpa only [sub_sub_cancel] using sub_mem h (chain hI)))
  · obtain ⟨n, P, Q, I, hI, rfl⟩ := onto y
    exact ⟨_, by simp, chain hI⟩

theorem IsJacobian.exists_inverse (h : IsJacobian m) :
    ∃ j : W →+ Divisor ℂ F ⧸ principalDivisors ℂ F, (∀ y, j y = 0 ↔ y ∈ L) ∧
      ∀ D : Divisor ℂ F, D.degree = 0 → j (abelJacobi m D) = D := by
  choose E hE hy using h.jacobi
  have key (y) (D : Divisor ℂ F) (hD : D.degree = 0) :
      (E y : Divisor ℂ F ⧸ principalDivisors ℂ F) = D ↔ abelJacobi m D - y ∈ L := by
    rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem, h.abel _ (by simp [hD, hE]),
      ← add_mem_cancel_right (hy y), map_sub, sub_add_sub_cancel]
  exact ⟨.mk' (fun y => E y) fun y z => (key _ (E y + E z) (by simp [hE])).2
    (by simpa [add_sub_add_comm] using add_mem (hy y) (hy z)),
    fun y => (key y 0 (map_zero _)).trans (by simp), fun D hD => (key _ D hD).2 (by simp)⟩

theorem degree_eq_zero_of_nsmul_mem [NeZero n] {D : Divisor ℂ F} (h : n • D ∈ principalDivisors ℂ F) :
    D.degree = 0 := by
  obtain ⟨f, -, hf⟩ := h
  simpa [NeZero.ne n] using congrArg Finsupp.degree hf

variable (F n) in
theorem card_torsion [NeZero n] :
    Nat.card {c : Divisor ℂ F ⧸ principalDivisors ℂ F | n • c = 0} = n ^ (2 * genus ℂ F) := by
  obtain ⟨L, m, h⟩ := exists_isJacobian F
  obtain ⟨j, hL, hj⟩ := h.exists_inverse
  have hn := NeZero.ne (n : ℂ)
  let M := L.toIntSubmodule
  have : DiscreteTopology M := h.principal.1
  have : IsZLattice ℝ M := ⟨h.principal.span⟩
  let e : M →+ _ := j.comp ((n : ℂ)⁻¹ • M.subtype.toAddMonoidHom)
  have he (l : M) : e l = j ((n : ℂ)⁻¹ • l.1) := rfl
  have range : {c : Divisor ℂ F ⧸ principalDivisors ℂ F | n • c = 0} = e.range := by
    refine Set.Subset.antisymm (fun c hc => ?_) ?_
    · obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
      have hD := hj D (degree_eq_zero_of_nsmul_mem (n := n) ((QuotientAddGroup.eq_zero_iff _).1 hc))
      refine ⟨⟨n • abelJacobi m D, (hL _).1 (by rwa [map_nsmul, hD])⟩, (he _).trans ?_⟩
      simpa [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn] using hD
    · rintro _ ⟨l, rfl⟩
      change n • e l = 0
      rw [he, ← map_nsmul, hL, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn]
      exact l.2
  have ker : e.ker = (nsmulAddMonoidHom n).range := by
    ext l
    simp only [AddMonoidHom.mem_ker, he, hL, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
      Subtype.ext_iff, AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← eq_inv_smul_iff₀ hn]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  rw [range, SetLike.coe_sort_coe, ← AddSubgroup.index_ker, ker, AddSubgroup.index_range_nsmul,
    ZLattice.rank ℝ M, finrank_real_of_complex, finrank_euclideanSpace_fin]

variable {B H : Type} [Field B] [Algebra ℂ B] [IsFunctionField ℂ B] [Algebra B F] [IsScalarTower ℂ B F]
  [Group H] [MulSemiringAction H F] [SMulCommClass H ℂ F] [IsGaloisGroup H B F]

theorem exists_eigenfunction [NeZero n] (free : ∀ w : Place ℂ F, MulAction.stabilizer H w.ring = ⊥) {g : ℕ}
    (hg : genus ℂ B = g) {π : H →* Multiplicative (Fin (2 * g) → ZMod n)} (hπ : Function.Surjective π)
    {D : Divisor ℂ B} (hD : n • D ∈ principalDivisors ℂ B) :
    ∃ ψ : H →* ℂˣ, ψ ^ n = 1 ∧ ∃ f ∈ eigenspace F ψ, f ≠ 0 ∧ kummerDivisor ℂ B f = D := by
  obtain ⟨κ, injective, hκ⟩ := exists_kummerHom B free
  have pow (ψ : _ →* ℂˣ) : ψ.comp π ^ n = 1 := MonoidHom.ext fun γ => by
    have : π γ ^ n = 1 := by ext; simp
    exact (map_pow ψ _ n).symm.trans (this ▸ map_one ψ)
  let e (ψ : _ →* ℂˣ) : {c : Divisor ℂ B ⧸ principalDivisors ℂ B | n • c = 0} :=
    ⟨κ (.ofMul (ψ.comp π)), by simp [← map_nsmul, ← ofMul_pow, pow]⟩
  have he : Function.Injective e := fun _ _ h =>
    (MonoidHom.cancel_right hπ).1 (injective (congrArg Subtype.val h))
  have := Nat.finite_of_card_ne_zero ((card_torsion B n).trans_ne (NeZero.ne _))
  obtain ⟨ψ, hψ⟩ := (he.bijective_of_nat_card_le (by
    rw [card_torsion, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    simp [hg])).2 ⟨D, (QuotientAddGroup.eq_zero_iff _).2 hD⟩
  exact ⟨_, pow ψ, (hκ _ _).1 (congrArg Subtype.val hψ)⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.TorsionClasses
