import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.ExpansionArrangement
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas

section
variable {V k A J : Type} [Field k] [CommRing A] [Algebra k A] [Fintype J] {X : Set V → Subalgebra k A} {u : J → V}

theorem map_lower {B : Type} [CommRing B] [Algebra k B] {Y : Set V → Subalgebra k B} (σ : A →ₗ[k] B) (h : ∀ S, ∀ f ∈ X S, σ f ∈ Y S) {f} (m : f ∈ lower X u) : σ f ∈ lower Y u :=
  (iSup_le fun i f m => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i (h _ f m)) : lower X u ≤ (lower Y u).comap σ) m

theorem prod_lower (mono : Monotone X) {a b : J → A} (h : ∀ i, b i ∈ X {u i}) (d : ∀ i, a i - b i ∈ X ∅) : ∏ i, a i - ∏ i, b i ∈ lower X u := by
  have := Fintype.prod_add b fun i => a i - b i
  simp only [add_sub_cancel] at this
  rw [this, Fintype.sum_eq_add_sum_compl Finset.univ, Finset.compl_univ, Finset.prod_empty, mul_one, add_sub_cancel_left]
  refine sum_mem fun t m => ?_
  obtain ⟨i, n⟩ : ∃ i, i ∉ t := by simpa [Finset.eq_univ_iff_forall] using m
  exact Submodule.mem_iSup_of_mem i ((X _).mul_mem (prod_mem fun j m => mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem u (ne_of_mem_of_not_mem m n))) (h j))
    (prod_mem fun j _ => mono (Set.empty_subset _) (d j)))
end

variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]
  {S : Set (J → E)} {v : J → E} {g r : PseudoMeasure (J → 𝔟) k} {h h' : PseudoMeasure 𝔟 k} {φ : (J → 𝔟) → k} {ψ : J → 𝔟 → k}

theorem lam_le {B} (r : reg _ k ≤ B) (h : ∀ v ∈ S, ∀ n : v ≠ 0, ∀ h ∈ pole 𝔟 k, onLine n h ∈ B) : Lam 𝔟 k S ≤ B :=
  sup_le r (Algebra.adjoin_le fun _ ⟨v, s, n, g, m, e⟩ => e ▸ h v s n g m)

theorem reg_lam : reg _ k ≤ Lam 𝔟 k S := le_sup_left
theorem onLine_lam (s : v ∈ S) (n : v ≠ 0) (m : h ∈ pole 𝔟 k) : onLine n h ∈ Lam 𝔟 k S := Algebra.mem_sup_right (Algebra.subset_adjoin ⟨v, s, n, h, m, rfl⟩)
theorem lam_monotone : Monotone (Lam 𝔟 k : Set (J → E) → _) := fun _ _ le => lam_le reg_lam fun _ s n _ => onLine_lam (le s) n

local notation "Lo" => lower (Lam 𝔟 k) (std (J := J) E)

theorem mul_lo (a : r ∈ reg _ k) : g ∈ Lo → r * g ∈ Lo := map_lower (.mulLeft k r) fun _ _ => mul_mem (reg_lam a)

theorem nhds_smul {Q : 𝔟 → Prop} (a : E) (h : ∀ᶠ t in 𝓝 0, Q t) : ∀ᶠ t in 𝓝 0, Q (a • t) := ((continuous_const_smul a).tendsto' (0 : 𝔟) 0 (smul_zero _)).eventually h

include hp E in
variable (p E) in
theorem pole_mul (a : h ∈ pole 𝔟 k) (b : h' ∈ pole 𝔟 k) : h * h' ∈ pole 𝔟 k := (nhds_smul (p : E)⁻¹ (Eventually.and a b)).mono fun t m => by
  have : τ k t = τ k ((p : E)⁻¹ • t) ^ (p - 2 + 2) := by simp [Nat.sub_add_cancel hp.1.two_le, τ_pow, ← Nat.cast_smul_eq_nsmul E, hp.1.ne_zero]
  convert mul_mem (pow_mem (τ_mem ((p : E)⁻¹ • t)) (p - 2)) (mul_mem m.1 m.2) using 1; rw [this]; ring

def tensorProductFunction (ψ : J → 𝔟 → k) (l : J → 𝔟) : k := ∏ i, ψ i (l i)

theorem continuous_tensor₃ (h : ∀ i, Continuous (ψ i)) : Continuous (tensorProductFunction ψ) := continuous_finset_prod _ fun i _ => (h i).comp (continuous_apply i)

theorem isSchwartz_tensor (h : ∀ i, IsSch (ψ i)) : IsSch (tensorProductFunction ψ) := .of (continuous_tensor₃ fun i => (h i).1) (isCompact_univ_pi fun i => (h i).2) fun _ n =>
  by_contra fun z => n fun i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 z i (Finset.mem_univ i))

theorem exists_pi {Q : (J → 𝔟) → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ L : OpenAddSubgroup 𝔟, IsCompact (L : Set 𝔟) ∧ ∀ t : J → 𝔟, (∀ i, t i ∈ L) → Q t := by
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at h
  obtain ⟨I, -, t, ht, s⟩ := h
  exact (exists_small (eventually_all.2 ht)).imp fun L h => ⟨h.1, fun y m => s fun i _ => h.2 _ (m i) i⟩

theorem IsSch.schwartz_tensorProductFunction_induction {Q : ((J → 𝔟) → k) → Prop} (s : IsSch φ) (t : ∀ ψ, (∀ i, IsSch (ψ i)) → Q (tensorProductFunction ψ)) (lin : ∀ (c : k) φ φ', Q φ → Q φ' → Q (c • φ + φ')) : Q φ := by
  have z : Q 0 := by simpa using lin (-1) _ _ (t 0 fun _ => .zero) (t 0 fun _ => .zero)
  obtain ⟨L, c, q⟩ := exists_pi s.per
  obtain ⟨r, e⟩ := exists_eq_sum k (L := piGrp fun _ : J => L) (isCompact_univ_pi fun _ => c) s.2
  rw [e φ le_rfl fun t m => q t fun i => m i trivial, ← Finset.sum_fn]
  refine Finset.sum_induction _ _ (by simpa using lin 1) z fun a _ => ?_
  convert lin (φ a) _ _ (t _ fun i => isSch_cs c (a i)) z using 1; ext y
  have : y - a ∈ piGrp (fun _ : J => L) ↔ ∀ i, y i - a i ∈ L := Set.mem_univ_pi
  simp only [Pi.smul_apply, add_zero, smul_eq_mul, tensorProductFunction, cs, this, Fintype.prod_boole]

theorem prod_map_apply_tensorProductFunction (m : J → Meas 𝔟 k) (s : Finset J) (c : ∀ i, Continuous (ψ i)) :
    (∏ i ∈ s, Meas.map (line 𝔟 (std E i)) (m i)) (tensorProductFunction ψ) = ∏ i, if i ∈ s then m i (ψ i) else ψ i 0 := by
  induction s using Finset.induction generalizing ψ with
  | empty => simp [Meas.one_apply (continuous_tensor₃ c), tensorProductFunction]
  | insert j s n ih =>
    have := continuous_tensor₃ c
    rw [Finset.prod_insert n, Meas.mul_apply this, Meas.map_apply (by cts), Fintype.prod_eq_mul_prod_compl j, if_pos (by simp), ← int_mul']
    congr 1; ext y
    refine (ih (ψ := fun i z => ψ i (z + line 𝔟 (std E j) y i)) (by fun_prop)).trans ?_
    rw [Fintype.prod_eq_mul_prod_compl j]
    exact congrArg₂ _ (by simp [n]) (Finset.prod_congr rfl (by simp +contextual))

variable (E) in
def prodOn (h : J → PseudoMeasure 𝔟 k) : PseudoMeasure (J → 𝔟) k := ∏ i, onLine (std_ne E i) (h i)

theorem prodOn_mul (a b : J → PseudoMeasure 𝔟 k) : prodOn E a * prodOn E b = prodOn E fun i => a i * b i := by simp [prodOn, Finset.prod_mul_distrib]

theorem prodOn_sub {a b : J → PseudoMeasure 𝔟 k} (h : ∀ i, b i ∈ pole 𝔟 k) (d : ∀ i, a i - b i ∈ reg 𝔟 k) : prodOn E a - prodOn E b ∈ Lo :=
  prod_lower lam_monotone (fun i => onLine_lam (Set.mem_singleton _) _ (h i)) fun i => by rw [← map_sub]; exact reg_lam (onLine_reg _ (d i))

theorem prodOn_δ (t : J → 𝔟) : prodOn E (fun i => ps (δ k (t i))) = ps (δ k t) := by
  conv_rhs => rw [← Finset.univ_sum_single t]
  unfold prodOn; induction (Finset.univ : Finset J) using Finset.induction with
  | empty => simp
  | insert j s n ih => rw [Finset.prod_insert n, ih]; simp [n, δ_add]

include hp in
variable (p) in
theorem lam_span {T : Set J} {M : Submodule k (PseudoMeasure (J → 𝔟) k)} (le : ∀ m h, (∀ i, h i ∈ pole 𝔟 k) → (∀ i ∉ T, h i = 1) → ps m * prodOn E h ∈ M) :
    (Lam 𝔟 k (std E '' T)).toSubmodule ≤ M := by
  have one : 1 ∈ pole 𝔟 k := reg_pole (one_mem _)
  let N : Submonoid (PseudoMeasure (J → 𝔟) k) := ⟨⟨{f | ∃ m h, (∀ i, h i ∈ pole 𝔟 k) ∧ (∀ i ∉ T, h i = 1) ∧ ps m * prodOn E h = f}, by
    rintro _ _ ⟨m, h, a, b, rfl⟩ ⟨n, g, c, d, rfl⟩
    exact ⟨m * n, fun i => h i * g i, fun i => pole_mul p E (a i) (c i), by simp +contextual [b, d], by rw [← prodOn_mul, map_mul]; ring⟩⟩,
    1, 1, fun _ => one, fun _ _ => rfl, by simp [prodOn]⟩
  refine (Subalgebra.toSubmodule.monotone (lam_le (B := Algebra.adjoin k N) (fun _ h => Algebra.subset_adjoin ?_) ?_)).trans ?_
  · exact (mem_reg.1 h).imp fun m e => ⟨1, fun _ => one, fun _ _ => rfl, by simp [prodOn, e]⟩
  · rintro _ ⟨j, t, rfl⟩ n h m
    exact Algebra.subset_adjoin ⟨1, fun i => if i = j then h else 1, fun i => by dsimp only; split <;> assumption,
      fun i n => if_neg (ne_of_mem_of_not_mem t n).symm, by simp [prodOn, apply_ite (onLine _)]⟩
  · rw [Algebra.adjoin_eq_span, N.closure_eq]; exact Submodule.span_le.2 fun _ ⟨m, h, a, b, e⟩ => e ▸ le m h a b

def dil (a : E) : 𝔟 →ₜ+ 𝔟 := ⟨DistribSMul.toAddMonoidHom 𝔟 a, continuous_const_smul a⟩
@[simp] theorem dil_apply (a : E) (y : 𝔟) : dil a y = a • y := rfl
theorem split_dil (a : Eˣ) : Split (dil (𝔟 := 𝔟) (a : E)) := ⟨dil (a : E)⁻¹, by simp⟩

theorem scalar_onLine (a : Eˣ) (n : v ≠ 0) : glPs (Matrix.GeneralLinearGroup.scalar J a) (onLine n h) = onLine n (PseudoMeasure.map (split_dil a) h) := by
  refine DFunLike.congr_fun (PseudoMeasure.hom_ext (f := (glPs _).comp (onLine n)) (g := (onLine n).comp (PseudoMeasure.map _)) fun m => ?_) h
  have : (Matrix.GeneralLinearGroup.scalar J a).val.mulVec v = (a : E) • v := by simp
  simp only [AlgHom.comp_apply, PseudoMeasure.map_ps, onLine_ps, glPs]; congr 1; ext ψ c
  simp (disch := cts) only [Meas.map_apply, mat_line, this, line_smul, dil_apply]

theorem glPs_reg (γ : GL J E) : g ∈ reg _ k → glPs γ g ∈ reg _ k := (tame_map (split_mat γ)).mem

theorem scalar_lo (a : Eˣ) : g ∈ Lo → glPs (Matrix.GeneralLinearGroup.scalar J a) g ∈ Lo := by
  have e (v n h) := scalar_onLine (J := J) (𝔟 := 𝔟) (k := k) (v := v) (h := h) a n
  have r (g) := glPs_reg (𝔟 := 𝔟) (k := k) (g := g) (Matrix.GeneralLinearGroup.scalar J a)
  generalize glPs (𝔟 := 𝔟) (k := k) (Matrix.GeneralLinearGroup.scalar J a) = σ at e r
  have le (S : Set (J → E)) : Lam 𝔟 k S ≤ (Lam 𝔟 k S).comap σ := by
    refine lam_le (fun g m => ?_) fun v s n h m => ?_ <;> rw [Subalgebra.mem_comap]
    · exact reg_lam (r g m)
    rw [e]
    refine onLine_lam s n (Eventually.mono (nhds_smul (Q := fun t => τ k t * h ∈ reg 𝔟 k) (a : E)⁻¹ m) fun t r => ?_)
    simpa using (tame_map (split_dil a)).mem r
  exact map_lower (X := Lam 𝔟 k) (Y := Lam 𝔟 k) σ.toLinearMap le

theorem exists_scalar {σ : (𝔟 → k) → 𝔟 → k} (sch : ∀ φ, IsSch φ → IsSch (σ φ)) (lin : ∀ (c : k) φ ψ, IsSch φ → IsSch ψ → σ (c • φ + ψ) = c • σ φ + σ ψ)
    (move : ∀ t φ, IsSch φ → σ (fun l => φ (l - t)) = fun l => σ φ (l - t))
    (scal : ∀ (a : Eˣ) φ, IsSch φ → ∃ c : k, σ (fun l => φ ((a : E)⁻¹ • l)) = c • fun l => σ φ ((a : E)⁻¹ • l)) : ∃ c : k, ∀ φ, IsSch φ → σ φ = c • φ := by
  obtain ⟨L, c, -⟩ := Tate.large (∅ : Set 𝔟) isCompact_empty
  have t := isSch_cs (k := k) c 0
  have zero : σ 0 = 0 := by simpa using lin 1 0 0 .zero .zero
  have loc (φ) (s : IsSch φ) (z : φ 0 = 0) : σ φ 0 = 0 := by
    obtain ⟨n, ne, q⟩ := absorb (c.union (sch _ t).2) s.per
    have a : (n : E) ≠ 0 := Nat.cast_ne_zero.2 ne
    have q (y : 𝔟) (m : (n : E)⁻¹ • y ∈ (L : Set 𝔟) ∪ tsupport (σ (cs k L 0))) : Periodic φ y := by simpa [← Nat.cast_smul_eq_nsmul E, ne] using q _ m
    let M := L.comap (DistribSMul.toAddMonoidHom 𝔟 (n : E)⁻¹) (continuous_const_smul _)
    have cM : IsCompact (M : Set 𝔟) := (Homeomorph.smulOfNeZero _ (inv_ne_zero a)).isCompact_preimage.2 c
    obtain ⟨r, e⟩ := exists_eq_sum k cM s.2
    obtain ⟨d, hd⟩ := scal (.mk0 _ a) _ t
    rw [e φ le_rfl fun t m => q t (.inl m)]; clear e
    induction r using Finset.cons_induction with
    | empty => exact congrFun zero 0
    | cons y r _ ih =>
      simp only [Finset.sum_cons]
      refine (congrFun (lin (φ y) _ (fun z => ∑ a ∈ r, φ a * cs k M a z) (isSch_cs cM y) (.sum r fun _ => (isSch_cs cM _).smul _)) 0).trans ?_
      have : cs k M y = fun l => cs k L 0 ((n : E)⁻¹ • (l - y)) := by ext; simp only [cs, sub_zero]; rfl
      simp only [Units.val_mk0] at hd
      rw [Pi.add_apply, ih, this, move y _ (t.comp ((n : E)⁻¹ • ·) ((n : E) • ·) (by simp [ne])), hd, add_zero]
      by_contra h
      exact left_ne_zero_of_mul h (by simpa [z] using (q _ (.inr (subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul h)))) y).symm)
  refine ⟨σ (cs k L 0) 0, fun φ s => funext fun y => ?_⟩
  have u := s.comp (· - -y) (· - y)
  have := loc _ ((t.smul (-φ y)).add u) (by simp [cs])
  rw [lin _ _ _ t u, move _ _ s] at this; simp at this ⊢; linear_combination this

namespace Kernel
variable [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k)

theorem dil_pol (a : Eˣ) : ∃ c : k, ∀ ψ, IsSch ψ → PseudoMeasure.map (split_dil a) (D.pol ψ) - c • D.pol (fun l => ψ ((a : E)⁻¹ • l)) ∈ reg 𝔟 k := by
  have s₀ : Split (.id 𝔟) := ⟨.id 𝔟, fun _ => rfl⟩
  have i : PseudoMeasure.map (k := k) s₀ = .id k _ := PseudoMeasure.hom_ext fun m => by simp; congr 1; ext; meas []
  refine (D.fn_scal (U := 𝔟) a.ne_zero).imp fun c e ψ s => ?_
  obtain ⟨L, l, -⟩ := D.line𝔞.lattice
  obtain ⟨φ, t, d⟩ := D.exists_dif ((isSch_cs l 0).prod s)
  have e := e s₀ (split_dil a) (fun _ => rfl) 1 φ 0 t
  have d (l) : φ (1, l) - φ (0, l) = ψ l := by simpa [dif, cs] using congrFun d (0, l)
  rw [smul_zero] at e
  simpa [e, i, dif, d, smul_sub] using sub_mem (Subalgebra.smul_mem _ (D.fn_pol (a : E)⁻¹ (fun y => φ ((a : E) • y.1, (a : E)⁻¹ • y.2)) 0) c) ((tame_map (split_dil a)).mem (D.fn_pol 1 φ 0))

def IsPol (ρ : ((J → 𝔟) → k) →ₗ[k] PseudoMeasure (J → 𝔟) k) : Prop := ∀ ψ, (∀ i, IsSch (ψ i)) → ρ (tensorProductFunction ψ) = prodOn E fun i => D.pol (ψ i)

theorem exists_isPol : ∃ ρ, D.IsPol (J := J) ρ := by
  let A := Finsupp.linearCombination k fun ψ : {ψ : J → 𝔟 → k // ∀ i, IsSch (ψ i)} => tensorProductFunction ψ.1
  let B := Finsupp.linearCombination k fun ψ : {ψ : J → 𝔟 → k // ∀ i, IsSch (ψ i)} => prodOn E fun i => D.pol (ψ.1 i)
  have le : LinearMap.ker A ≤ LinearMap.ker B := fun c (z : _ = _) => by
    obtain ⟨L, l, q⟩ := exists_small (c.support.eventually_all.2 fun ψ _ => eventually_all.2 fun i => (ψ.2 i).per)
    obtain ⟨s, e⟩ := exists_eq_sum k l (c.support.isCompact_biUnion fun ψ _ => isCompact_iUnion fun i => (ψ.2 i).2)
    let T : ((J → 𝔟) → k) →ₗ[k] PseudoMeasure (J → 𝔟) k := ∑ l ∈ Fintype.piFinset fun _ => s, (LinearMap.proj l).smulRight (prodOn E fun i => D.pol (cs k L (l i)))
    rw [LinearMap.mem_ker, ← T.map_zero, ← z]
    simp only [A, B, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun ψ m => congrArg _ ?_
    have e (i) := (congrArg D.pol (e (ψ.1 i) (Set.subset_iUnion₂_of_subset ψ m (Set.subset_iUnion_of_subset i le_rfl)) fun t h => q t h ψ m i)).trans (D.pol_sum s _ (isSch_cs l))
    simp [T, e, prodOn, Finset.prod_univ_sum, Finset.prod_smul, tensorProductFunction]
  obtain ⟨g, e⟩ := ((LinearMap.ker A).liftQ A le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨(LinearMap.ker A).liftQ B le ∘ₗ g, fun ψ s => ?_⟩
  simpa [A, B] using congrArg ((LinearMap.ker A).liftQ B le) (LinearMap.congr_fun e (Submodule.Quotient.mk (.single ⟨ψ, s⟩ 1)))

namespace IsPol
variable {D} {ρ : ((J → 𝔟) → k) →ₗ[k] PseudoMeasure (J → 𝔟) k} (H : D.IsPol ρ)
include H

theorem move (s : IsSch φ) (t) : ps (δ k t) * ρ φ - ρ (fun l => φ (l - t)) ∈ Lo := by
  refine s.schwartz_tensorProductFunction_induction (Q := (· ∈ (Lo).comap (.mulLeft k (ps (δ k t)) ∘ₗ ρ - ρ ∘ₗ .funLeft k k (· - t)))) (fun ψ s => ?_) fun c _ _ a b => add_mem (Submodule.smul_mem _ c a) b
  change ps (δ k t) * ρ (tensorProductFunction ψ) - ρ (tensorProductFunction fun i l => ψ i (l - t i)) ∈ Lo
  rw [H _ s, H _ fun i => (s i).comp (· - t i) (· + t i), ← prodOn_δ (E := E), prodOn_mul]
  exact prodOn_sub (fun i => D.pol_mem ((s i).comp (· - t i) (· + t i))) fun i => D.pol_move (s i) _

theorem scal (s : IsSch φ) (a : Eˣ) : ∃ c : k, glPs (Matrix.GeneralLinearGroup.scalar J a) (ρ φ) - c • ρ (fun l => φ ((a : E)⁻¹ • l)) ∈ Lo := by
  obtain ⟨c, e⟩ := D.dil_pol a
  refine ⟨c ^ Fintype.card J, s.schwartz_tensorProductFunction_induction (Q := (· ∈ (Lo).comap ((glPs (Matrix.GeneralLinearGroup.scalar J a)).toLinearMap ∘ₗ ρ -
    c ^ Fintype.card J • ρ ∘ₗ .funLeft k k fun l : J → 𝔟 => (a : E)⁻¹ • l))) (fun ψ s => ?_) fun c _ _ a b => add_mem (Submodule.smul_mem _ c a) b⟩
  have t (i) := (s i).comp ((a : E)⁻¹ • ·) ((a : E) • ·)
  change glPs _ (ρ (tensorProductFunction ψ)) - c ^ Fintype.card J • ρ (tensorProductFunction fun i l => ψ i ((a : E)⁻¹ • l)) ∈ Lo
  rw [H _ s, H _ t]
  simpa [prodOn, scalar_onLine, Finset.prod_smul] using prodOn_sub (E := E) (fun i => Submodule.smul_mem _ c (D.pol_mem (t i))) fun i => e _ (s i)

theorem inj (s : IsSch φ) (m : ρ φ ∈ Lo) : φ = 0 := funext fun y => by
  let M : Submodule k (PseudoMeasure (J → 𝔟) k × k) :=
    { carrier := {g | ∀ᶠ N in (𝓝 (0 : 𝔟)).smallSets, ∀ (a : E) L, IsLat p L (a • 1) → N = (L : OpenAddSubgroup 𝔟).carrier → ∃ θ,
        ps θ = prodOn E (fun _ => τ k (a • 1)) * g.1 ∧ θ (tensorProductFunction fun i => cs k L (y i)) = g.2 * D.β a (cs k L 0) ^ Fintype.card J}
      zero_mem' := Eventually.of_forall fun _ _ _ _ _ => ⟨0, by simp⟩
      add_mem' := fun a b => (Eventually.and a b).mono fun _ h a L l e => by
        obtain ⟨θ, u, v⟩ := h.1 a L l e
        obtain ⟨θ', u', v'⟩ := h.2 a L l e
        exact ⟨θ + θ', by simp [u, v, u', v', mul_add, add_mul]⟩
      smul_mem' := fun c _ a => Eventually.mono a fun _ h a L l e => by
        obtain ⟨θ, u, v⟩ := h a L l e
        exact ⟨c • θ, by simp [u, v, mul_assoc]⟩ }
  have h₁ : (ρ φ, φ y) ∈ M := by
    refine s.schwartz_tensorProductFunction_induction (Q := (· ∈ M.comap (ρ.prod (.proj y)))) (fun ψ s => ?_) fun c _ _ a b => add_mem (Submodule.smul_mem _ c a) b
    refine (eventually_all.2 fun i => (s i).per).smallSets.mono ?_
    rintro _ q a L l rfl
    refine ⟨∏ i, Meas.map (line 𝔟 (std E i)) (D.bern a (ψ i)), (?_ : _ = _ * ρ (tensorProductFunction ψ)), (?_ : _ = tensorProductFunction ψ y * _)⟩
    · rw [H _ s, prodOn_mul, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [← onLine_ps (std_ne E i), D.pol_spec (s i) (q _ l.mem i)]
    · simp [prod_map_apply_tensorProductFunction _ _ fun _ => continuous_cs, D.bern_eq (s _) continuous_cs, fun i => D.trβ.cs_eq D.line𝔟 l (q · · i), Finset.prod_mul_distrib, tensorProductFunction]
  have h₂ : Lo ≤ M.comap (.inl k _ k) := iSup_le fun i => lam_span p fun m h q z => (eventually_all.2 q).smallSets.mono <| by
    rintro _ q a L l rfl
    choose θ e using fun i => mem_reg.1 (q _ l.mem i)
    refine ⟨m * ∏ i, Meas.map (line 𝔟 (std E i)) (θ i), (?_ : _ = _ * (ps m * prodOn E h)), .trans ?_ (zero_mul _).symm⟩
    · rw [mul_left_comm, prodOn_mul]; simp [prodOn, ← e]
    refine (Meas.dvd_iff (u := Pi.single i (a • 1))).1 (.mul_left (.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _) _ (continuous_tensor₃ fun _ => continuous_cs)
      fun x => Finset.prod_congr rfl fun j _ => cs_per (by rw [Pi.single_apply]; split; exacts [l.mem, zero_mem _]) _
    rw [show θ i = δ k (a • 1) - 1 from ps_injective (by rw [e, z i (by simp), mul_one, τ])]; simp
  obtain ⟨N, n, h⟩ := eventually_smallSets.1 (M.sub_mem h₁ (h₂ m))
  obtain ⟨a, L, a0, l, le⟩ := D.line𝔟.exists_lat n
  obtain ⟨θ, u, v⟩ := h L le a L l rfl
  obtain rfl : θ = 0 := ps_injective (by simpa using u)
  simpa [D.trβ.cs_ne D.line𝔟 a0 l] using v

theorem mul (s : IsSch φ) (m : Meas (J → 𝔟) k) : ∃ φ', IsSch φ' ∧ ps m * ρ φ - ρ φ' ∈ Lo := by
  let I : Ideal (Meas (J → 𝔟) k) := ⟨⟨⟨{m | ps m * ρ φ ∈ Lo}, fun a b => by simpa [add_mul] using (Lo).add_mem a b⟩, by simp⟩,
    fun c _ a => by simpa [mul_assoc] using mul_lo (ps_mem c) a⟩
  obtain ⟨L, -, q⟩ := exists_pi s.per
  obtain ⟨r, le, o⟩ := D.line𝔟.fg L
  obtain ⟨M, hM⟩ := Tate.small _ o
  obtain ⟨C, c, o⟩ := m.supp
  obtain ⟨t, e⟩ := exists_fin k (piGrp fun _ : J => M) c
  have : aug k (piGrp fun _ : J => M : Set (J → 𝔟)) ≤ I := by
    refine le_trans ?_ ((aug_le_span (Finset.image₂ (fun i => line 𝔟 (std E i)) .univ r)).trans (Ideal.span_le.2 ?_))
    · refine fun m h ψ c z => h ψ c fun t n => ?_
      rw [← Finset.univ_sum_single t]
      refine (periods ψ).sum_mem fun i _ => ?_
      rw [← line_single (E := E)]
      exact closure_minimal ((AddSubgroup.closure_le ((periods ψ).comap (line 𝔟 (std E i)).toAddMonoidHom)).2 fun u m => z _ (Finset.mem_image₂.2 ⟨i, Finset.mem_univ i, u, m, rfl⟩))
        ((isClosed_periods c).preimage (line 𝔟 (std E i)).continuous) (hM (n i trivial))
    · rintro _ ⟨t, m, rfl⟩
      have : Periodic φ t := q t fun j => by
        obtain ⟨i, -, u, n, rfl⟩ := Finset.mem_image₂.1 m
        rw [line_single, Pi.single_apply]; split; exacts [(le n).1, zero_mem _]
      change ps _ * ρ φ ∈ Lo
      simpa [this.sub_eq, sub_mul] using H.move s t
  refine ⟨∑ a ∈ t, m (cs k (piGrp fun _ : J => M) a) • fun l => φ (l - a), Finset.sum_induction _ _ (fun _ _ => IsSch.add) .zero fun a _ => (s.comp (· - a) (· + a)).smul _, ?_⟩
  simpa [sub_mul, Finset.sum_mul, smul_sub] using (Lo).add_mem (this (e m o)) ((Lo).sum_mem fun a (_ : a ∈ t) => (Lo).smul_mem (m (cs k (piGrp fun _ : J => M) a)) (H.move s a))

theorem surj (m : g ∈ Lam 𝔟 k (.range (std E))) : ∃ φ, IsSch φ ∧ g - ρ φ ∈ Lo := by
  let M : Submodule k (PseudoMeasure (J → 𝔟) k) := ⟨⟨⟨{g | ∃ φ, IsSch φ ∧ g - ρ φ ∈ Lo}, fun ⟨_, s, a⟩ ⟨_, t, b⟩ => ⟨_, s.add t, by rw [map_add, add_sub_add_comm]; exact add_mem a b⟩⟩,
    0, .zero, by simp⟩, fun c _ ⟨_, s, a⟩ => ⟨_, s.smul c, by rw [map_smul, ← smul_sub]; exact (Lo).smul_mem c a⟩⟩
  rw [← Set.image_univ] at m
  refine lam_span p (M := M) (fun m h q _ => ?_) m
  choose ψ s d using fun i => D.exists_pol (q i)
  refine (H.mul (isSchwartz_tensor s) m).imp fun φ a => ⟨a.1, ?_⟩
  simpa [mul_sub, H _ s] using add_mem (mul_lo (ps_mem m) (prodOn_sub (E := E) (fun i => D.pol_mem (s i)) d)) a.2

end IsPol

theorem exists_const {ρ : ((J → 𝔟) → k) → PseudoMeasure (J → 𝔟) k} (r : IsRes E ρ) :
    ∃ c : k, c ≠ 0 ∧ ∀ ψ : J → 𝔟 → k, (∀ i, IsSch (ψ i)) → ρ (tensorProductFunction ψ) - c • prodOn E (fun i => D.pol (ψ i)) ∈ Lo := by
  obtain ⟨ρ₀, H⟩ := D.exists_isPol (J := J)
  choose! σ sch e using fun φ s => H.surj (r.mem φ s)
  have uniq {φ χ} (s : IsSch φ) (t : IsSch χ) (m : ρ φ - ρ₀ χ ∈ Lo) : σ φ = χ := sub_eq_zero.1 (H.inj ((sch φ s).sub t) (by simpa using sub_mem m (e φ s)))
  suffices ∃ c : k, ∀ φ, IsSch φ → σ φ = c • φ by
    obtain ⟨c, h⟩ := this
    refine ⟨c, fun z => ?_, fun ψ s => by simpa [h _ (isSchwartz_tensor s), H _ s] using e _ (isSchwartz_tensor s)⟩
    obtain ⟨φ, s, n⟩ := r.ne
    exact n (by simpa [h _ s, z] using e φ s)
  refine exists_scalar (E := E) sch (fun c φ ψ s t => uniq ((s.smul c).add t) (((sch _ s).smul c).add (sch _ t)) ?_) (fun t φ s => ?_) fun a φ s => ?_
  · convert add_mem (r.lin c φ ψ s t) (add_mem ((Lo).smul_mem c (e _ s)) (e _ t)) using 1; rw [map_add, map_smul]; module
  · obtain ⟨L, -, q⟩ := exists_pi (Eventually.and s.per (sch _ s).per)
    choose a u m h using fun i => D.line𝔟.approx (Q := (· ∈ L)) L.mem_nhds_zero (t i)
    simp only [show t = line 𝔟 a 1 + u from funext h, ← sub_sub, (q u m).1.sub_eq, (q u m).2.sub_eq]
    refine uniq (s.comp (· - line 𝔟 a 1) (· + line 𝔟 a 1)) ((sch _ s).comp (· - line 𝔟 a 1) (· + line 𝔟 a 1)) ?_
    simpa [mul_sub] using add_mem (add_mem (r.move a φ s) (mul_lo (ps_mem (δ k (line 𝔟 a 1))) (e _ s))) (H.move (sch _ s) (line 𝔟 a 1))
  · obtain ⟨c, h⟩ := r.scal a
    obtain ⟨d, g⟩ := H.scal (sch _ s) a
    refine ⟨c * d, uniq (s.comp ((a : E)⁻¹ • ·) ((a : E) • ·)) (((sch _ s).comp ((a : E)⁻¹ • ·) ((a : E) • ·)).smul _) ?_⟩
    convert add_mem (h φ s) ((Lo).smul_mem c (add_mem (scalar_lo a (e _ s)) g)) using 1; rw [map_sub, map_smul]; module

end Kernel
end ArtinAllFields.SphereSpectrum.PerfectRings
