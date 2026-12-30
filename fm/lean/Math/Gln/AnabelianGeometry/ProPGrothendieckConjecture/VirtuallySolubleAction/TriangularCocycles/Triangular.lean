import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ParametricLinearSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module
open scoped Classical
section
variable {A C X S : Type} [CommRing A] [CommRing C] [Fintype S] {ρ : X → Matrix S S A} {r : S → ℕ}
theorem mem_matrixCoboundaries_iff {b} : b ∈ MatrixCoboundaries₂ ρ ↔ ∃ a, ∀ x, b x = ρ x *ᵥ a - a := exists_congr fun a => funext_iff.trans (forall_congr' fun x => by simp [sub_mulVec, eq_comm])
theorem map_mem_matrixCoboundaries (e : A →+* C) {b} (h : b ∈ MatrixCoboundaries₂ ρ) : (e ∘ b ·) ∈ MatrixCoboundaries₂ fun x => (ρ x).map e := (mem_matrixCoboundaries_iff.1 h).elim fun a o => mem_matrixCoboundaries_iff.2 ⟨e ∘ a, fun x => funext fun T => by simp [o, RingHom.map_mulVec]⟩
theorem linearMap_comp_mem_matrixCoboundaries {S' : Type} [Fintype S'] {ρ' : X → Matrix S' S' A} (l : (S → A) →ₗ[A] S' → A) (h : ∀ x a, l (ρ x *ᵥ a) = ρ' x *ᵥ l a) {b} (m : b ∈ MatrixCoboundaries₂ ρ) : l ∘ b ∈ MatrixCoboundaries₂ ρ' := (mem_matrixCoboundaries_iff.1 m).elim fun a o => mem_matrixCoboundaries_iff.2 ⟨l a, fun x => by simp [o, h]⟩
theorem precomp_mem_matrixCoboundaries {X' : Type} (j : X' → X) {b} (m : b ∈ MatrixCoboundaries₂ ρ) : b ∘ j ∈ MatrixCoboundaries₂ (ρ ∘ j) := mem_matrixCoboundaries_iff.2 ((mem_matrixCoboundaries_iff.1 m).imp fun _ o _ => o _)
def Tri (r : S → ℕ) (ρ : X → Matrix S S A) : Prop := ∀ x T J, J ≠ T → r T ≤ r J → ρ x T J = 0
variable (h : Tri r ρ)
include h
theorem tri_mv {a : S → A} {T} (o : ∀ J, r J < r T → a J = 0) (x) : (ρ x *ᵥ a) T = ρ x T T * a T := Finset.sum_eq_single T (fun J _ n => (le_or_gt (r T) (r J)).elim (by simp [h x T J n ·]) (by simp [o J ·])) (by simp)
theorem tri_ind (e : A →+* C) (G : Set (X → S → A)) (g : ∀ b ∈ G, ∀ c ∈ MatrixCoboundaries₂ ρ, b - c ∈ G) (n : ℕ) (H : ∀ T, r T < n → ∀ b ∈ G, (∀ x J, r J < r T → e (b x J) = 0) → ∃ a, ∀ x, e (b x T) = e (a * (ρ x T T - 1))) :
    ∀ b ∈ G, ∃ c ∈ MatrixCoboundaries₂ ρ, ∀ x J, r J < n → e ((b - c) x J) = 0 := by
  induction n with
  | zero => exact fun _ _ => ⟨0, zero_mem _, nofun⟩
  | succ n ih =>
    intro b m
    obtain ⟨c, u, v⟩ := ih (fun T o => H T (by omega)) b m
    choose a w using fun T (o : r T = n) => H T (by omega) _ (g b m c u) fun x J l => v x J (o ▸ l)
    refine ⟨_, add_mem u (mem_matrixCoboundaries_iff.2 ⟨fun T => if o : r T = n then a T o else 0, fun _ => rfl⟩), fun x J l => ?_⟩
    rw [← sub_sub, Pi.sub_apply, Pi.sub_apply, map_sub, Pi.sub_apply _ _ J, tri_mv h fun T o => dif_neg (by omega)]
    split_ifs with o
    · rw [w J o, sub_eq_zero]; congr 1; ring
    · simp [v x J (by omega), -Pi.sub_apply]
theorem tri_top [NoZeroDivisors A] (n : ∀ T, ∃ x, ρ x T T ≠ 1) {b} (m : b ∈ MatrixCoboundaries₂ ρ) (T) (o : ∀ x J, r J < r T → b x J = 0) : ∃ a, ∀ x, b x T = a * (ρ x T T - 1) := by
  obtain ⟨a, e⟩ := mem_matrixCoboundaries_iff.1 m
  have q : ∀ J, (∀ L, r L < r J → a L = 0) → ∀ x, b x J = a J * (ρ x J J - 1) := fun J u x => by rw [e, Pi.sub_apply, tri_mv h u]; ring
  refine ⟨_, q T fun J => ?_⟩
  induction k : r J using Nat.strong_induction_on generalizing J with
  | _ _ ih => exact fun l => (n J).elim fun x u => (mul_eq_zero.1 ((q J (fun L v => ih _ (k ▸ v) L rfl (by omega)) x).symm.trans (o x J (k ▸ l)))).resolve_right (sub_ne_zero.2 u)
omit [Fintype S] in
theorem tri_e (e : A →+* C) : Tri r fun x => (ρ x).map e := fun x T J a b => by simp [h x T J a b]
theorem tri_sat [NoZeroDivisors C] (e : A →+* C) (n : ∀ T, ∃ x, e (ρ x T T) ≠ 1) (p : ∀ T (w : X → A), (∀ x y, e ((ρ x T T - 1) * w y) = e ((ρ y T T - 1) * w x)) → ∃ a, ∀ x, e (w x) = e (a * (ρ x T T - 1))) {b}
    (m : (e ∘ b ·) ∈ MatrixCoboundaries₂ fun x => (ρ x).map e) : ∃ c ∈ MatrixCoboundaries₂ ρ, ∀ x J, e ((b - c) x J) = 0 :=
  (tri_ind h e {b | (e ∘ b ·) ∈ MatrixCoboundaries₂ fun x => (ρ x).map e} (fun b u c v => by convert sub_mem u (map_mem_matrixCoboundaries e v) using 1; simp [Function.comp_def, Pi.sub_def]) (Finset.univ.sup r + 1)
    (fun T _ b u v => p T _ fun x y => (tri_top (tri_e h e) n u T v).elim fun a w => by rw [map_mul, map_mul, show e _ = _ from w x, show e _ = _ from w y]; simp; ring) b m).imp
    fun c o => ⟨o.1, fun x J => o.2 x J (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ J)))⟩
end
theorem exists_proportional_mod_principal_ker (ko : KoszulExactAtEnds) {R C J : Type} [CommRing R] [CommRing C] [IsDomain R] [Fintype J] {ξ : J → R} (q : IsRegularInEveryOrder ξ) (c : 3 ≤ Fintype.card J) (e : R →+* C) {f} (k : RingHom.ker e = Ideal.span {f}) (w : J → R)
    (h : ∀ i j, e (ξ i * w j) = e (ξ j * w i)) : ∃ a, ∀ i, e (w i) = e (a * ξ i) := by
  choose m o using fun i j => Ideal.mem_span_singleton'.1 (k.le ((RingHom.sub_mem_ker_iff e).2 (h i j)))
  obtain ⟨a, b⟩ := (ko R J ξ q).2 c
  obtain rfl | n := eq_or_ne f 0
  · exact (a w fun i j => by linear_combination -o i j).imp fun a u i => by rw [u]; rfl
  obtain ⟨v, u⟩ := b m fun i j l => ⟨mul_right_cancel₀ n (by linear_combination o i i), mul_right_cancel₀ n (by linear_combination o i j + o j i), mul_right_cancel₀ n (by linear_combination ξ i * o j l + ξ j * o l i + ξ l * o i j)⟩
  exact (a (w - f • v) fun i j => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination f * u i j - o i j).imp fun a z i =>
    (RingHom.sub_mem_ker_iff e).1 (k.ge (Ideal.mem_span_singleton'.2 ⟨v i, by have : w i - f * v i = a * ξ i := congrFun z i; linear_combination -this⟩))
theorem exists_map_ne_zero_of_principal_ker {R C J : Type} [CommRing R] [CommRing C] [IsDomain R] [IsNoetherianRing R] [Nontrivial C] [Nontrivial J] {ξ : J → R} (q : IsRegularInEveryOrder ξ) (e : R →+* C) {f} (k : RingHom.ker e = Ideal.span {f}) : ∃ i, e (ξ i) ≠ 0 := by
  by_contra! n
  obtain ⟨i, j, d⟩ := exists_pair_ne J
  choose m o using fun i => Ideal.mem_span_singleton'.1 (k.le (n i))
  have z : ξ i ≠ 0 := fun z => by simpa using q ∅ i id 1 (by simp [z])
  obtain ⟨u, v⟩ := Ideal.mem_span_singleton'.1 (Set.image_singleton ▸ q {i} j d.symm (m i) (Set.image_singleton ▸ Ideal.mem_span_singleton'.2 ⟨m j, by rw [← o, ← o]; ring⟩))
  exact one_ne_zero ((map_one e).symm.trans (k.ge (Ideal.mem_span_singleton'.2 ⟨u, mul_right_cancel₀ z (by linear_combination o i + f * v)⟩)))
section
variable {A C J J' : Type} [CommRing A] [IsDomain A] [Field C] (e : A →+* C)
theorem fr_ex (W : Submodule A (J → A)) [Module.Finite A W] : ∃ (s : Fin (finrank C (vs e W)) → W) (j : Fin (finrank C (vs e W)) → J), e (of fun a b => (s b).1 (j a)).det ≠ 0 := by
  have : Module.Finite C (span C ((e ∘ ·) '' (W : Set (J → A)))) := finite_valueSpan e W
  obtain ⟨f, a, -, b⟩ := exists_fun_fin_finrank_span_eq C ((e ∘ ·) '' (W : Set (J → A)))
  choose s m o using a
  obtain ⟨j, n⟩ := exists_det_ne_zero_of_dotProduct_injective (fun j i => f i j) fun σ h => funext (Fintype.linearIndependent_iff.1 b σ (funext fun j => by simpa [dotProduct, mul_comm] using h j))
  exact ⟨fun i => ⟨s i, m i⟩, j, ((RingHom.map_det e _).trans (congrArg det (Matrix.ext fun a b => congrFun (o b) _))).trans_ne n⟩
omit [IsDomain A] in
theorem linearIndependent_of_minor_ne_zero₂ {B : Type} [CommRing B] [IsDomain B] {n} {s : Fin n → J → B} {j : Fin n → J} (h : (of fun a b => s b (j a)).det ≠ 0) : LinearIndependent B s :=
  .of_comp (LinearMap.funLeft B B j) (linearIndependent_cols_of_det_ne_zero h)
theorem fr_le (W : Submodule A (J → A)) [Module.Finite A W] : finrank C (vs e W) ≤ finrank A W ∧ ∀ e' : A →+* C, RingHom.ker e' ≤ RingHom.ker e → finrank C (vs e W) ≤ finrank C (vs e' W) := by
  obtain ⟨s, j, n⟩ := fr_ex e W
  generalize finrank C (vs e W) = m at s j n
  have a := linearIndependent_of_minor_ne_zero₂ (s := fun i => (s i).1) (j := j) fun z => n (by rw [z, map_zero])
  refine ⟨by simpa using (LinearIndependent.of_comp W.subtype (v := s) a).fintype_card_le_finrank, fun e' k => ?_⟩
  have b := linearIndependent_of_minor_ne_zero₂ (s := fun i => e' ∘ (s i).1) (j := j) fun z => n (k (show e' _ = 0 from (RingHom.map_det e' _).trans z))
  simpa using (LinearIndependent.of_comp (vs e' W).subtype (v := fun i => ⟨e' ∘ (s i).1, comp_mem_valueSpan e' (s i).2⟩) b).fintype_card_le_finrank
theorem fr_ker {E F : Type} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module C F] (π : E →ₗ[A] J → A) (v : E →ₛₗ[e] F) (W W' : Submodule A (J → A)) [Module.Finite A W'] (w : LinearMap.range π = W) (l : W ≤ W')
    [Module.Finite A W] (k : finrank A W' ≤ finrank C (vs e W)) (B : Submodule C F) (b : ∀ s, π s = 0 → v s ∈ B) {y} (m : y ∈ span C (Set.range fun s => (e ∘ π s, v s))) (z : y.1 = 0) : y.2 ∈ B := by
  obtain ⟨s, j, n⟩ := fr_ex e W
  choose t o using fun i => w.ge (s i).2
  obtain ⟨c, u, q⟩ : ∃ c : _ → C, ∑ i, c i • e ∘ (s i).1 = y.1 ∧ y.2 - ∑ i, c i • v (t i) ∈ B := by
    clear z
    induction m using span_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, by simp [add_smul, Finset.sum_add_distrib, a.1, b.1], by convert add_mem a.2 b.2 using 1; simp [add_smul, Finset.sum_add_distrib]; abel⟩
    | smul d _ _ a => exact a.elim fun c a => ⟨d • c, by simp [← a.1, Finset.smul_sum, mul_smul], by convert B.smul_mem d a.2 using 1; simp [smul_sub, Finset.smul_sum, mul_smul]⟩
    | mem _ a =>
      obtain ⟨x, rfl⟩ := a
      have li := linearIndependent_of_minor_ne_zero₂ (s := fun i => (s i).1) (j := j) fun z => n (by rw [z, map_zero])
      obtain ⟨a, a0, m⟩ := exists_smul_mem_of_le_of_finrank_le (S := span A (Set.range fun i => (s i).1)) (span_le.2 (Set.range_subset_iff.2 fun i => l (s i).2)) (by rwa [finrank_span_eq_card li, Fintype.card_fin]) (l (w.le ⟨x, rfl⟩))
      obtain ⟨d, m⟩ := (mem_span_range_iff_exists_fun A).1 m
      generalize hM : (of fun a b => (s b).1 (j a)) = M at n
      have y : a • M.adjugate *ᵥ (π x ∘ j) = M.det • d := by
        rw [← mulVec_smul, show a • π x ∘ j = M *ᵥ d from funext fun i => (congrFun m _).symm.trans (by simp [← hM, mulVec, dotProduct, mul_comm]), mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      have z : π (M.det • x - ∑ i, (M.adjugate *ᵥ (π x ∘ j)) i • t i) = 0 := smul_right_injective _ a0 (by
        simp only [map_sub, map_sum, map_smul, o, smul_sub, Finset.smul_sum, smul_smul a, show ∀ i, a * _ = M.det * d i from congrFun y, mul_comm a, mul_smul, ← m, smul_zero, sub_self])
      refine ⟨fun i => (e M.det)⁻¹ * e ((M.adjugate *ᵥ (π x ∘ j)) i), funext fun i => ?_, ?_⟩
      · have := congrArg e (congrFun z i)
        simp [o, sub_eq_zero] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this, n]
      convert B.smul_mem (e M.det)⁻¹ (b _ z) using 1
      simp [map_smulₛₗ, smul_sub, Finset.smul_sum, smul_smul, n]
  simpa [Fintype.linearIndependent_iff.1 (linearIndependent_of_minor_ne_zero₂ (s := fun i => e ∘ (s i).1) (j := j) fun z => n ((RingHom.map_det e _).trans z)) c (u.trans z)] using q
end
section
variable {A C U S : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [Group U] [TopologicalSpace U] [Fintype S] {ρ : U → Matrix S S A} {r : S → ℕ} {b : U → S → A}
theorem mem_matrixCocycles_iff : b ∈ MatrixCocycles₃ ρ ↔ Continuous b ∧ ∀ x y, b (x * y) = b x + ρ x *ᵥ b y := ⟨fun h => span_induction (fun _ => id) ⟨continuous_const, by simp⟩
  (fun _ _ _ _ u v => ⟨u.1.add v.1, fun x y => by simp only [Pi.add_apply, u.2, v.2, mulVec_add]; abel⟩) (fun a _ _ u => ⟨u.1.const_smul a, fun x y => by simp only [Pi.smul_apply, u.2, mulVec_smul, smul_add]⟩) h, fun h => subset_span h⟩
theorem map_mem_matrixCocycles (e : A →+* C) (c : Continuous e) (h : b ∈ MatrixCocycles₃ ρ) : (e ∘ b ·) ∈ MatrixCocycles₃ fun x => (ρ x).map e :=
  mem_matrixCocycles_iff.2 ⟨continuous_pi fun T => c.comp ((continuous_apply T).comp (mem_matrixCocycles_iff.1 h).1), fun x y => funext fun T => by simp [(mem_matrixCocycles_iff.1 h).2, RingHom.map_mulVec]⟩
theorem comp_hom_mem_matrixCocycles {O : Type} [Group O] [TopologicalSpace O] (j : O →* U) (c : Continuous j) (h : b ∈ MatrixCocycles₃ ρ) : b ∘ j ∈ MatrixCocycles₃ (ρ ∘ j) := mem_matrixCocycles_iff.2 ⟨(mem_matrixCocycles_iff.1 h).1.comp c, fun x y => by simp [(mem_matrixCocycles_iff.1 h).2]⟩
theorem linearMap_comp_mem_matrixCocycles {S' : Type} [Fintype S'] {ρ' : U → Matrix S' S' A} (l : (S → A) →ₗ[A] S' → A) (h : ∀ x a, l (ρ x *ᵥ a) = ρ' x *ᵥ l a) (m : b ∈ MatrixCocycles₃ ρ) : l ∘ b ∈ MatrixCocycles₃ ρ' :=
  mem_matrixCocycles_iff.2 ⟨l.continuous_on_pi.comp (mem_matrixCocycles_iff.1 m).1, fun x y => by simp [(mem_matrixCocycles_iff.1 m).2, h]⟩
theorem coord_mem_cocycles_of_triangular (t : Tri r ρ) (h : b ∈ MatrixCocycles₃ ρ) {T} {θ : U →* A} (e : ∀ x, ρ x T T = θ x) (o : ∀ x J, r J < r T → b x J = 0) : (b · T) ∈ ContinuousTwistedCocycles θ :=
  subset_span ⟨(continuous_apply T).comp (mem_matrixCocycles_iff.1 h).1, fun x y => by simp only [(mem_matrixCocycles_iff.1 h).2, Pi.add_apply, tri_mv t (o y), e]⟩
variable (ρ) in
def IsContinuousMatrixAction : Prop := Continuous ρ ∧ ρ 1 = 1 ∧ ∀ x y, ρ (x * y) = ρ x * ρ y
theorem IsContinuousMatrixAction.bo (h : IsContinuousMatrixAction ρ) : MatrixCoboundaries₂ ρ ≤ MatrixCocycles₃ ρ := fun b m => (mem_matrixCoboundaries_iff.1 m).elim fun a o => mem_matrixCocycles_iff.2 ⟨funext o ▸ (h.1.matrix_mulVec continuous_const).sub continuous_const, fun x y => by simp [o, h.2.2, mulVec_sub]⟩
omit [IsTopologicalRing A] [IsTopologicalRing C] in
theorem IsContinuousMatrixAction.e (h : IsContinuousMatrixAction ρ) (e : A →+* C) (c : Continuous e) : IsContinuousMatrixAction fun x => (ρ x).map e := ⟨h.1.matrix_map c, by simp [h.2.1], fun x y => by simp only [h.2.2, Matrix.map_mul]⟩
theorem IsContinuousMatrixAction.z [T2Space A] (h : IsContinuousMatrixAction ρ) {J : Type} {x : J → U} (d : Dense (Subgroup.closure (Set.range x) : Set U)) (m : b ∈ MatrixCocycles₃ ρ) (o : b ∘ x ∈ MatrixCoboundaries₂ (ρ ∘ x)) : b ∈ MatrixCoboundaries₂ ρ ∧ (b ∘ x = 0 → b = 0) := by
  have q : ∀ b ∈ MatrixCocycles₃ ρ, b ∘ x = 0 → b = 0 := fun b m o => by
    obtain ⟨c, u⟩ := mem_matrixCocycles_iff.1 m
    have o1 : b 1 = 0 := by simpa [h.2.1] using u 1 1
    exact c.ext_on d continuous_const fun y v => Subgroup.closure_induction (p := fun y _ => b y = 0) (Set.forall_mem_range.2 (congrFun o)) o1 (fun y z _ _ s t => by simp [u, s, t]) (fun y _ s => by simpa [s, o1] using (u y⁻¹ y).symm) v
  exact ⟨(mem_matrixCoboundaries_iff.1 o).elim fun a v => mem_matrixCoboundaries_iff.2 ⟨a, congrFun (sub_eq_zero.1 (q _ (sub_mem m (h.bo (mem_matrixCoboundaries_iff.2 ⟨a, fun _ => rfl⟩))) (funext fun i => sub_eq_zero.2 (v i))))⟩, q b m⟩
end
end ProPGrothendieck.VirtuallySolubleAction
