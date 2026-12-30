import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function
open scoped Quaternion
section
variable {l : ℕ} [Fact l.Prime] {E W Z A : Type} [AddCommGroup E] [Module ℚ_[l] E] [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup Z] [Module ℚ_[l] Z] [Fintype A] {m n : ℚ_[l]} {φ : ℍ[ℚ_[l], m, 0, n] →ₐ[ℚ_[l]] End ℚ_[l] E}
theorem comp_eq_comp_of_mem_span {L : Set (Z →ₗ[ℚ_[l]] E)} {g t} (h : ∀ y ∈ L, y ∘ₗ g = t ∘ₗ y) : ∀ y ∈ Submodule.span ℚ_[l] L, y ∘ₗ g = t ∘ₗ y :=
  fun _ o => LinearMap.eqOn_span' (f := LinearMap.lcomp _ _ g) (g := LinearMap.llcomp _ _ _ _ t) h o
abbrev ProductLinearMaps {Z : A → Type} [∀ x, AddCommGroup (Z x)] [∀ x, Module ℚ_[l] (Z x)] (L : ∀ x, Set (Z x →ₗ[ℚ_[l]] E)) : Set ((∀ x, Z x) →ₗ[ℚ_[l]] E) := {y | ∃ i, ∃ j ∈ L i, y = j ∘ₗ .proj i}
theorem comp_proj_mem_span_lq {Z : A → Type} [∀ x, AddCommGroup (Z x)] [∀ x, Module ℚ_[l] (Z x)] {L : ∀ x, Set (Z x →ₗ[ℚ_[l]] E)} {x y} (h : y ∈ Submodule.span ℚ_[l] (L x)) : y ∘ₗ .proj x ∈ Submodule.span ℚ_[l] (ProductLinearMaps L) :=
  (Submodule.span_le (p := (Submodule.span ℚ_[l] (ProductLinearMaps L)).comap (LinearMap.lcomp ℚ_[l] E (.proj x)))).2 (fun j o => Submodule.subset_span (s := ProductLinearMaps L) ⟨x, j, o, rfl⟩) h
theorem eq_zero_of_ro_comp_pi_eq_zero {V : A → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[l] (V x)] {d : A → ℕ} {j : ∀ x, V x →ₗ[ℚ_[l]] Fin (d x) → E} (h : ∀ x r, ro φ r ∘ₗ j x = 0 → r = 0) (r : (Σ x, Fin (d x)) → _)
    (o : ro φ r ∘ₗ (LinearMap.pi fun s => .proj s.2 ∘ₗ j s.1 ∘ₗ .proj s.1) = 0) : r = 0 := funext fun ⟨x, s⟩ => congrFun (h x (fun s => r ⟨x, s⟩) (LinearMap.ext fun v => by
  classical
  have := LinearMap.congr_fun o (Pi.single x v)
  rw [LinearMap.comp_apply, ro_apply_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single x (fun y _ u => by simp [u]) (by simp)] at this
  simpa [ro_apply_eq_sum] using this)) s
theorem linearIndependent_sigma_eval {k R : Type} [Field k] [AddCommGroup R] [Module k R] {V : A → Type} [∀ x, AddCommGroup (V x)] {d : A → ℕ} {w : ∀ x, Fin (d x) → V x →+ R} (h : ∀ x, LinearIndependent k fun t => ⇑(w x t)) :
    LinearIndependent k fun (s : Σ x, Fin (d x)) (v : ∀ x, V x) => w s.1 s.2 (v s.1) := Fintype.linearIndependent_iff.2 fun c o ⟨x, s⟩ => Fintype.linearIndependent_iff.1 (h x) (fun s => c ⟨x, s⟩) (funext fun v => by
  classical
  have := congrFun o (Pi.single x v)
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single x (fun y _ u => by simp [u]) (by simp)] at this
  simpa using this) s
theorem exists_mem_linearIndependent_of_mem_map_span {f : Z →ₗ[ℚ_[l]] W} {s : Set Z} {v : A → W} (li : LinearIndependent ℚ_[l] v) (h : ∀ q, v q ∈ (Submodule.span ℚ_[l] s).map f) : ∃ y : A → Z, (∀ q, y q ∈ s) ∧ LinearIndependent ℚ_[l] fun q => f (y q) := by
  rw [Submodule.map_span] at h
  obtain ⟨t, s1, s2, s3⟩ := exists_linearIndependent ℚ_[l] (f '' s)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 ((LinearIndependent.of_comp (v := fun q => (⟨_, s2.ge (h q)⟩ : Submodule.span ℚ_[l] t)) (Submodule.subtype _) li).cardinal_le_rank.trans (rank_span_le t))
  choose y y1 y2 using fun q => s1 (e q).2
  exact ⟨y, y1, funext y2 ▸ s3.comp e e.injective⟩
theorem exists_linearIndependent_sum_comp_proj {N : ℕ} {j : W →ₗ[ℚ_[l]] A → E} (ji : ∀ r, ro φ r ∘ₗ j = 0 → r = 0) {L : AddSubgroup (Z →ₗ[ℚ_[l]] E)} {ι : W →ₗ[ℚ_[l]] Fin N → Z}
    (h : ∀ r, ro φ r ∘ₗ j ∈ (Submodule.span ℚ_[l] (ProductLinearMaps fun _ : Fin N => (L : Set (Z →ₗ[ℚ_[l]] E)))).map (LinearMap.lcomp ℚ_[l] E ι)) : ∃ j : Fin (4 * Fintype.card A) → Fin N → L, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ .proj i ∘ₗ ι := by
  let B := finBasisOfFinrankEq ℚ_[l] (A → ℍ[ℚ_[l], m, 0, n]) (n := 4 * Fintype.card A) (by simp [finrank_pi_fintype, QuaternionAlgebra.finrank_eq_four, mul_comm])
  obtain ⟨y, y1, y2⟩ := exists_mem_linearIndependent_of_mem_map_span (v := fun q => ro φ (B q) ∘ₗ j) (B.linearIndependent.map' (LinearMap.lcomp ℚ_[l] E j ∘ₗ ro φ) (LinearMap.ker_eq_bot'.2 ji)) fun q => h (B q)
  choose i x x1 x2 using y1
  refine ⟨fun q => Pi.single (i q) ⟨_, x1 q⟩, (congrArg (fun v : _ → W →ₗ[ℚ_[l]] E => LinearIndependent ℚ_[l] v) (funext fun q => ?_)).mpr y2⟩
  beta_reduce
  rw [Finset.sum_eq_single (i q) (fun y _ u => by rw [Pi.single_eq_of_ne u]; rfl) (by simp), Pi.single_eq_same, x2]; rfl
end
variable {l : ℕ} [Fact l.Prime] {m n : ℤ}
theorem exists_quaternion_algHom_of_anticommute {E : Type} [AddCommGroup E] [Module ℚ_[l] E] {I : Fin 2 → End ℚ_[l] E} (hm : I 0 * I 0 = m) (hn : I 1 * I 1 = n) (ac : I 0 * I 1 = -(I 1 * I 0)) : ∃ φ : ℍ[ℚ_[l], m, 0, n] →ₐ[ℚ_[l]] End ℚ_[l] E,
    ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c := ⟨(⟨I 0, I 1, I 0 * I 1, by simp [hm, Int.cast_smul_eq_zsmul], by simp [hn, Int.cast_smul_eq_zsmul], rfl, by simp [ac]⟩ : QuaternionAlgebra.Basis _ _ _ _).liftHom,
  fun x => by simp [QuaternionAlgebra.Basis.lift, qb, Fin.sum_univ_four, Algebra.algebraMap_eq_smul_one]⟩
theorem exists_quaternion_algHom_smul_mem_range {E Z : Type} [AddCommGroup E] [Module ℚ_[l] E] [AddCommGroup Z] [Module ℚ_[l] Z] {I : Fin 2 → End ℚ_[l] E} {φ : ℍ[ℚ_[l], m, 0, n] →ₐ[ℚ_[l]] End ℚ_[l] E} (h : ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c) :
    (∀ i, I i ∈ φ.range) ∧ (∀ t, (∀ i, Commute t (I i)) → ∀ x, Commute t (φ x)) ∧ (∀ L : Set (Z →ₗ[ℚ_[l]] E), (∀ y ∈ L, ∀ i, I i ∘ₗ y ∈ L) → ∀ y ∈ L, (∀ c, qb I c ∘ₗ y ∈ L) ∧ ∀ x, φ x ∘ₗ y ∈ Submodule.span ℚ_[l] L) ∧
      ∀ x (c : ℚ_[l]), (∃ N : ℤ, N ≠ 0 ∧ N • x ∈ AddSubgroup.closure {1, I 0, I 1, I 0 * I 1}) → c • x ∈ φ.range := by
  have u : ∀ i, I i ∈ φ.range := Fin.forall_fin_two.2 ⟨⟨⟨0, 1, 0, 0⟩, (h _).trans (by simp [qb, Fin.sum_univ_four])⟩, ⟨0, 0, 1, 0⟩, (h _).trans (by simp [qb, Fin.sum_univ_four])⟩
  refine ⟨u, fun t o x => h x ▸ .sum_right _ _ _ fun c _ => .smul_right (by fin_cases c; exacts [.one_right t, o 0, o 1, (o 0).mul_right (o 1)]) _, fun L o y v => ?_, fun x c ⟨N, o, v⟩ => ?_⟩
  · have this (c) : qb I c ∘ₗ y ∈ L := by fin_cases c; exacts [v, o y v 0, o y v 1, o _ (o y v 1) 0]
    exact ⟨this, fun x => by
      rw [show φ x ∘ₗ y = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c ∘ₗ y from LinearMap.ext fun z => (LinearMap.congr_fun (h x) _).trans (by simp only [LinearMap.sum_apply]; rfl)]
      exact sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span (this c))⟩
  have := φ.range.smul_mem ((AddSubgroup.closure_le φ.range.toSubring.toAddSubgroup).2 (by rintro _ (rfl | rfl | rfl | rfl); exacts [one_mem φ.range, u 0, u 1, φ.range.mul_mem (u 0) (u 1)]) v) (c / N)
  rwa [← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.2 o)] at this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
