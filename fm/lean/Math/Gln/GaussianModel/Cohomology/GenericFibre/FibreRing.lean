import Gln.GaussianModel.Cohomology.GenericFibre.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace RamanujanBound.Variety.Map.GenericFibre
open Function Filter

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {σ : Type} {j : Map Y X} {x : X.System (Option σ)} {t : σ → K}
  (h : j.GenericFibre x t)
include h

theorem deg_val : j.deg x.deg = 0 := h.deg_eq_zero.2 ⟨1, one_smul ..⟩
theorem ring_none : j.ring (x.val none) = 1 := by simp [h.ring_val]

theorem eq_zero_of_fixed (M : X.Mod) {m : M} (e : x.val none • m = m) : m = 0 := by
  rw [← M.sum_proj m]
  refine Finset.sum_eq_zero fun g hg => ((M.degrees m).finite_toSet.not_infinite (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => g - n • x.deg) (sub_right_injective.comp (injective_nsmul_iff_not_isOfFinAddOrder.2 (not_isOfFinAddOrder_of_isAddTorsionFree h.ne_zero))) fun n => ?_)).elim
  induction n with
  | zero => simpa using hg
  | succ n ih => exact M.mem_degrees.2 fun z => M.mem_degrees.1 ih (by rw [← e, M.proj_smul (x.mem none), sub_sub, ← succ_nsmul, z, smul_zero])

theorem eventually_homog {M : X.Mod} {N : Y.Mod} (φ : M →ₛₗ[j.ring] N) (mem : ∀ {g m}, m ∈ M.deg g → φ m ∈ N.deg (j.deg g)) (g : X.G) (m : M) :
    ∀ᶠ u : ℕ in atTop, ∃ w ∈ M.deg (g + u • x.deg), φ w = N.proj (j.deg g) (φ m) := by
  induction m using M.induction with
  | add m n a b => filter_upwards [a, b] with u ⟨v, a, e⟩ ⟨w, b, f⟩ using ⟨v + w, add_mem a b, by simp [e, f]⟩
  | mem l m hm =>
    rw [N.proj_eq_ite (mem hm)]
    split_ifs with e; swap; · exact .of_forall fun _ => ⟨0, by simp⟩
    obtain ⟨n, e⟩ := (h.deg_eq_zero (g := l - g)).1 (by simp [e])
    filter_upwards [eventually_ge_atTop n.toNat] with u le
    refine ⟨x.val none ^ (u - n).toNat • m, M.smul_mem' (X.pow_mem (x.mem none) _) hm ?_, by simp [h.ring_none]⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), sub_smul, e, natCast_zsmul]; abel

variable [j.Linear]

omit h in
@[simp] theorem _root_.RamanujanBound.Variety.Map.toExtend_extendMap_ring (a : X.A) : j.toExtend.ring ((X.extendMap K).ring a) = j.ring a :=
  congr($(j.extendMap_toExtend).ring a)

theorem surjective : Surjective j.toExtend.ring := fun b =>
  Algebra.adjoin_le (S := j.toExtend.alg.range) (Set.range_subset_iff.2 fun a => ⟨_, toExtend_extendMap_ring a⟩) (h.adjoin.ge (Set.mem_univ b))

@[elab_as_elim] theorem induction {C : Y.A → Prop} (b : Y.A) (smul : ∀ (c : K) a, C (c • j.ring a)) (add : ∀ a b, C a → C b → C (a + b)) : C b := by
  obtain ⟨a, rfl⟩ := h.surjective b
  induction a using extend_induction with
  | mul c a => simpa only [map_mul, toExtend_extendMap_ring, Map.Linear.commutes, Algebra.smul_def] using! smul c a
  | add _ _ a b => rw [map_add]; exact add _ _ a b

theorem ker_le {I : Ideal (X.extend K).A} (m : ∀ a, (X.extendMap K).ring (x.val a) - algebraMap K _ (a.elim 1 t) ∈ I) : RingHom.ker j.toExtend.ring ≤ I := by
  obtain ⟨g, e⟩ := h.lift (_ ⧸ I) ((Ideal.Quotient.mk I).comp (X.extendMap K).ring) (fun c => congrArg (Ideal.Quotient.mk I) (Map.Linear.commutes c))
    fun a => Ideal.Quotient.eq.2 (m a)
  have q a : Ideal.Quotient.mk I a = g (j.toExtend.ring a) := by
    induction a using extend_induction with
    | mul c a => simp only [map_mul, toExtend_extendMap_ring, Map.Linear.commutes, e, g.commutes]; rfl
    | add _ _ a b => simp only [map_add, a, b]
  exact fun a z => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [q, z, map_zero])

end RamanujanBound.Variety.Map.GenericFibre

namespace GaussianCohomology.Extend
open Filter

def vol (N u : ℕ) : ℝ := u ^ N / N.factorial

theorem vol_nonneg (N u : ℕ) : 0 ≤ vol N u := by unfold vol; positivity

theorem eventually_vol_le (N v : ℕ) {c c' : ℝ} (l : c < c') : ∀ᶠ u in atTop, c * vol N (u + v) ≤ c' * vol N u := by
  have := (((tendsto_const_div_atTop_nhds_zero_nat (v : ℝ)).const_add 1).pow N).const_mul c
  filter_upwards [this.eventually_le_const (u := c') (by simpa), eventually_gt_atTop 0] with u l p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right l (vol_nonneg N u))
  rw [vol, vol, one_add_div (by positivity), div_pow]; push_cast; field_simp

end GaussianCohomology.Extend

theorem GaussianCohomology.Variables.linearIndependent {k K σ : Type} [Field k] [Field K] [Algebra k K] {t : σ → K} (v : GaussianCohomology.Variables k t) (n : ℕ) :
    LinearIndependent k fun s : Sym (Option σ) n => (s.1.map fun a => a.elim 1 t).prod := by
  classical
  have e (s : Multiset (Option σ)) : s = (s.filterMap id).map some + .replicate (s.count none) none := by
    induction s using Multiset.induction with
    | empty => rfl
    | cons a s ih => cases a <;> simpa [Multiset.filterMap_cons] using ih
  convert ((MvPolynomial.basisMonomials σ k).linearIndependent.comp (fun s : Sym (Option σ) n => (s.1.filterMap id).toFinsupp) ?_).map'
    (MvPolynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 v.indep) using 1
  · ext s
    change _ = MvPolynomial.aeval t (MvPolynomial.monomial (s.1.filterMap id).toFinsupp (1 : k))
    induction s.1 using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.filterMap_cons, map_add]
      cases a <;> simp [ih, MvPolynomial.monomial_single_add]
  · intro a b q
    have q := Multiset.toFinsupp.injective q
    have c := a.2.trans b.2.symm
    rw [e a.1, e b.1] at c
    simp only [q, Multiset.card_add, Multiset.card_replicate, add_right_inj] at c
    exact Subtype.ext ((e _).trans (by rw [q, c, ← e]))
