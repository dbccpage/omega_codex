import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.SeriesMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix Module Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R : Type} [CommRing R] {h r : ℕ}
def lfM : (Fin h ⊕ Fin h → R) →ₗ[R] (Fin h ⊕ Fin h → R) →ₗ[R] R := LinearMap.mk₂ R mu (fun _ _ _ => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; congr; ext; ring)
  (fun _ _ _ => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]; congr; ext; ring) (fun _ _ _ => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; congr; ext; ring)
  fun _ _ _ => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]; congr; ext; ring
theorem intersectionForm_eq_mu (a b : Fin h ⊕ Fin h → R) : lfM a b = mu a b := rfl
theorem intersectionForm_self (a : Fin h ⊕ Fin h → R) : lfM a a = 0 := by simp [intersectionForm_eq_mu, mu, mul_comm]
theorem intersectionForm_single_inl (a : Fin h ⊕ Fin h → R) (i) : lfM a (Pi.single (.inl i) 1) = -a (.inr i) := by simp [intersectionForm_eq_mu, mu, Pi.single_apply]
theorem intersectionForm_single_inr (a : Fin h ⊕ Fin h → R) (i) : lfM a (Pi.single (.inr i) 1) = a (.inl i) := by simp [intersectionForm_eq_mu, mu, Pi.single_apply]
theorem exists_sign_intersectionForm_single (i : Fin h ⊕ Fin h) : ∃ s : ℤ, s * s = 1 ∧ ∀ (R : Type) [CommRing R] (a : Fin h ⊕ Fin h → R), lfM a (Pi.single i 1) = s * a i.swap := by
  rcases i with i | i
  exacts [⟨-1, rfl, fun _ _ _ => by simp [intersectionForm_single_inl]⟩, ⟨1, rfl, fun _ _ _ => by simp [intersectionForm_single_inr]⟩]
theorem intersectionForm_comp_ringHom {S : Type} [CommRing S] (f : R →+* S) (a b : Fin h ⊕ Fin h → R) : lfM (f ∘ a) (f ∘ b) = f (lfM a b) := by simp [intersectionForm_eq_mu, mu]
theorem intersectionForm_comp_single {S : Type} [CommRing S] (f : R →+* S) (a : Fin h ⊕ Fin h → R) (i) : lfM (f ∘ a) (Pi.single i 1) = f (lfM a (Pi.single i 1)) := by
  obtain ⟨s, -, e⟩ := exists_sign_intersectionForm_single i
  simp [e]
variable (i : Fin h ⊕ Fin h) (e : Fin r → Fin h ⊕ Fin h) (u : R) (ξ : Fin h ⊕ Fin h → R)
def lfP : (Fin h ⊕ Fin h → R) →ₗ[R] Fin r → R := LinearMap.funLeft R R e - (lfM.flip (Pi.single i 1)).smulRight (u • ξ ∘ e)
theorem quotientCoordinates_apply (w l) : lfP i e u ξ w l = w (e l) - lfM w (Pi.single i 1) * (u * ξ (e l)) := rfl
def lfK (j : Fin r) : Fin h ⊕ Fin h → R := lfM ξ (Pi.single i 1) • Pi.single (e j) 1 - lfM ξ (Pi.single (e j) 1) • Pi.single i 1
theorem intersectionForm_section_eq_zero (j) : lfM ξ (lfK i e ξ j) = 0 := by simp [lfK, mul_comm]
theorem ringHom_comp_lfK {S : Type} [CommRing S] (f : R →+* S) (j) : f ∘ lfK i e ξ j = lfK i e (f ∘ ξ) j := by
  ext a; simp [lfK, intersectionForm_comp_single, Pi.single_apply, apply_ite f]
theorem ringHom_comp_lfP {S : Type} [CommRing S] (f : R →+* S) (w) : f ∘ lfP i e u ξ w = lfP i e (f u) (f ∘ ξ) (f ∘ w) := by
  ext a; simp [quotientCoordinates_apply, intersectionForm_comp_single]
def enumeratesComplementOfPair : Prop := e.Injective ∧ ∀ j, j ∈ Set.range e ↔ j ≠ i ∧ j ≠ i.swap
theorem exists_enumeration_complement_of_pair : ∃ (r : ℕ) (e : Fin r → Fin h ⊕ Fin h), enumeratesComplementOfPair i e :=
  ⟨_, Subtype.val ∘ (Fintype.equivFin {j // j ≠ i ∧ j ≠ i.swap}).symm, Subtype.val_injective.comp (Equiv.injective _), fun j => by rw [Set.range_comp, Equiv.range_eq_univ]; simp⟩
variable {i e} (he : enumeratesComplementOfPair i e)
include he
theorem quotientCoordinates_single : lfP i e u ξ (Pi.single i 1) = 0 := by
  ext l; simp [quotientCoordinates_apply, intersectionForm_self, ((he.2 _).1 ⟨l, rfl⟩).1]
theorem quotientCoordinates_section (η : Fin h ⊕ Fin h → R) (j) : lfP i e u ξ (lfK i e η j) = lfM η (Pi.single i 1) • Pi.single j 1 := by
  obtain ⟨s, -, q⟩ := exists_sign_intersectionForm_single i
  rw [lfK, map_sub, map_smul, map_smul, quotientCoordinates_single u ξ he, smul_zero, sub_zero]
  congr 1; ext l
  simp [quotientCoordinates_apply, q, Pi.single_apply, he.1.eq_iff, ((he.2 _).1 ⟨j, rfl⟩).2.symm]
variable {u ξ} (hu : u * lfM ξ (Pi.single i 1) = 1)
include hu
omit he in
theorem lfP_self_eq_zero : lfP i e u ξ ξ = 0 := by
  ext l; rw [quotientCoordinates_apply, ← mul_assoc, mul_comm _ u, hu]; simp
theorem eq_smul_of_quotientCoordinates_eq_zero {w} (m : lfM ξ w = 0) (o : lfP i e u ξ w = 0) : w = (lfM w (Pi.single i 1) * u) • ξ := by
  obtain ⟨s, s1, q⟩ := exists_sign_intersectionForm_single i
  replace s1 : (s : R) * s = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) s1
  have a : w - (lfM w (Pi.single i 1) * u) • ξ = (w - (lfM w (Pi.single i 1) * u) • ξ) i • Pi.single i 1 := funext fun j => by
    by_cases j1 : j = i
    · simp [j1]
    rw [Pi.smul_apply, Pi.single_eq_of_ne j1, smul_zero]
    by_cases j2 : j = i.swap
    · rw [q] at hu; simp only [j2, q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (-w i.swap) * hu
    · obtain ⟨l, rfl⟩ := (he.2 j).2 ⟨j1, j2⟩
      simpa [quotientCoordinates_apply, mul_assoc] using congrFun o l
  have b := congrArg (fun t => u * lfM ξ t) a
  simp only [map_sub, map_smul, m, intersectionForm_self, smul_eq_mul, mul_left_comm u, hu] at b
  rw [← sub_eq_zero, a, show (w - (lfM w (Pi.single i 1) * u) • ξ) i = 0 by simpa using b.symm, zero_smul]
end
variable {C V : Type} [Field C] [AddCommGroup V] [Module C V] {h r : ℕ}
def lfQ (Z : Submodule C V) (π : V →ₗ[C] Fin r → C) : Subalgebra C (End C V × Matrix (Fin r) (Fin r) C) where
  carrier := {a | ∀ v ∈ Z, a.1 v ∈ Z ∧ π (a.1 v) = a.2 *ᵥ π v}
  mul_mem' a b v m := ⟨(a _ (b v m).1).1, ((a _ (b v m).1).2.trans (congrArg _ (b v m).2)).trans (mulVec_mulVec ..)⟩
  add_mem' a b v m := ⟨add_mem (a v m).1 (b v m).1, by simp [(a v m).2, (b v m).2, add_mulVec]⟩
  algebraMap_mem' c v m := ⟨Z.smul_mem c m, by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩
theorem eq_zero_of_zero_prod_mem_of_surjective {Z : Submodule C V} {π : V →ₗ[C] Fin r → C} (s : ∀ w, ∃ v ∈ Z, π v = w) (x) (m : (0, x) ∈ lfQ Z π) : x = 0 := toLin'.injective (LinearMap.ext fun w => by
  obtain ⟨v, o, rfl⟩ := s w
  simpa using (m v o).2.symm)
theorem trace_and_trace_sq_of_charpoly_eq_prod [IsAlgClosed C] (H : Matrix (Fin r) (Fin r) C) (w : Fin r → C) (o : H.charpoly = ∏ i, (X - Polynomial.C (w i))) : H.trace = ∑ i, w i ∧ (H ^ 2).trace = ∑ i, w i ^ 2 := by
  have a : ∀ (H : Matrix (Fin r) (Fin r) C) (w : Fin r → C), H.charpoly = ∏ i, (X - Polynomial.C (w i)) → H.trace = ∑ i, w i := fun H w o => by
    rw [trace_eq_sum_roots_charpoly, o, Finset.prod, show Multiset.map _ _ = (Finset.univ.val.map w).map fun a => X - Polynomial.C a by rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]; rfl
  refine ⟨a H w o, a _ _ (Polynomial.funext fun s => ?_)⟩
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have b : ∀ t, (scalar (Fin r) t - H).det = ∏ i, (t - w i) := fun t => by rw [← eval_charpoly, o]; simp [eval_prod]
  rw [eval_charpoly, show scalar (Fin r) (t ^ 2) - H ^ 2 = (scalar (Fin r) t - H) * -(scalar (Fin r) (-t) - H) by
    rw [map_pow, map_neg]; have := (scalar_commute t (Commute.all _) H).eq; simp only [sq, neg_sub, sub_neg_eq_add, mul_add, sub_mul, this]; abel, det_mul, det_neg, b, b, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, eval_prod]
  exact Finset.prod_congr rfl fun i _ => by simp; ring
theorem exists_int_charpoly_eq_prod_of_int_eigenvalues [IsAlgClosed C] [FiniteDimensional C V] {P : Subalgebra C (End C V × Matrix (Fin r) (Fin r) C)} (fn : ∀ x, (0, x) ∈ P → x = 0) {A H} (m : (A, H) ∈ P) (z : ∀ μ, A.HasEigenvalue μ → ∃ a : ℤ, μ = a) :
    ∃ w : Fin r → ℤ, H.charpoly = ∏ i, (X - Polynomial.C (w i : C)) := by
  have q : aeval H (minpoly C A) = 0 := fn _ (by
    have := Algebra.adjoin_le (Set.singleton_subset_iff.2 m) (aeval_mem_adjoin_singleton C (A, H) (p := minpoly C A))
    rwa [aeval_prod_apply, minpoly.aeval] at this)
  have c : H.charpoly.roots.toList.length = r := by rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have : ∀ i : Fin r, ∃ a : ℤ, H.charpoly.roots.toList.get (i.cast c.symm) = a := fun i => z _ (End.hasEigenvalue_of_isRoot (IsRoot.dvd ?_ (minpoly.dvd _ _ q)))
  · choose w hw using this
    refine ⟨w, ?_⟩
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic H.charpoly_monic, ← List.prod_ofFn, ← Multiset.coe_toList H.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    congr 1
    exact List.ext_get (by simp [c]) fun n _ _ => by simp [← hw]
  · rw [← minpoly_toLin']
    exact End.isRoot_of_hasEigenvalue ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rw [charpoly_toLin']; exact isRoot_of_mem_roots (Multiset.mem_toList.1 (List.get_mem ..))))
theorem trace_eq_matrix_trace_add_add [FiniteDimensional C V] {i : Fin h ⊕ Fin h} {e : Fin r → Fin h ⊕ Fin h} (he : enumeratesComplementOfPair i e) {u : C} {ξ} (hu : u * lfM ξ (Pi.single i 1) = 1) (v : V →ₗ[C] Fin h ⊕ Fin h → C) (iv : Function.Injective v)
    (s : ∀ w, lfM ξ w = 0 → ∃ c, v c = w) {A H} (m : (A, H) ∈ lfQ (LinearMap.ker (lfM ξ ∘ₗ v)) (lfP i e u ξ ∘ₗ v)) {a b : C} (ha : ∀ c, v c = ξ → A c = a • c) (hb : ∀ c, lfM ξ (v (A c)) = b * lfM ξ (v c))
    (o : (b = 0 ∧ ∀ c, lfM ξ (v c) = 0) ∨ ∃ c, v c = Pi.single i 1) : LinearMap.trace C V A = H.trace + a + b := by
  obtain ⟨β, hβ⟩ := s ξ (intersectionForm_self ξ)
  choose k hk using fun j => s (u • lfK i e ξ j) (by simp [intersectionForm_section_eq_zero])
  let σ := Fintype.linearCombination C k
  let π := lfP i e u ξ ∘ₗ v
  have s0 : ∀ w, lfM ξ (v (σ w)) = 0 := fun w => by simp [σ, Fintype.linearCombination_apply, hk, intersectionForm_section_eq_zero]
  have s1 : ∀ w, π (σ w) = w := fun w => by
    ext l; simp [π, σ, Fintype.linearCombination_apply, hk, quotientCoordinates_section u ξ he, Pi.single_apply, hu]
  obtain ⟨γ, g1, g2, g3⟩ : ∃ γ, π γ = 0 ∧ b * (u * lfM ξ (v γ)) = b ∧ ∀ c, lfM ξ (v c) * (u * lfM ξ (v γ)) = lfM ξ (v c) := by
    rcases o with o | ⟨c, o⟩
    exacts [⟨0, by simp [o]⟩, ⟨c, by simp [π, o, quotientCoordinates_single u ξ he, hu]⟩]
  let f := u • lfM ξ ∘ₗ v
  let T := 1 - σ ∘ₗ π - f.smulRight γ
  let g := u • lfM.flip (Pi.single i 1) ∘ₗ v ∘ₗ T
  have t : T = g.smulRight β := LinearMap.ext fun c => iv ((eq_smul_of_quotientCoordinates_eq_zero he hu (by simp [T, f, s0]; linear_combination -g3 c) (show π (T c) = 0 by simp [T, s1, g1])).trans (by simp [g, hβ, mul_comm]))
  have : A = (A ∘ₗ σ) ∘ₗ π + g.smulRight (A β) + f.smulRight (A γ) := LinearMap.ext fun c => by
    have := congrArg A (LinearMap.congr_fun t c)
    simp only [T, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul, End.one_apply, LinearMap.comp_apply] at this
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, ← this]; abel
  rw [this, map_add, map_add, LinearMap.trace_comp_comm', LinearMap.trace_smulRight, LinearMap.trace_smulRight, show π ∘ₗ A ∘ₗ σ = toLin' H from LinearMap.ext fun w => ((m _ (s0 w)).2.trans (congrArg _ (s1 w))), trace_toLin'_eq, ha β hβ]
  congr 2
  · simp [g, T, f, π, hβ, lfP_self_eq_zero hu, intersectionForm_self, hu]
  · simp [f, hb]; linear_combination g2
theorem intersectionForm_skew_of_trace_zero [CharZero C] (A : End C (Fin h ⊕ Fin h → C)) (o : ∀ l m, lfM l m = 0 → lfM (A l) m + lfM l (A m) = 0) (t : LinearMap.trace C _ A = 0) (l m) : lfM (A l) m + lfM l (A m) = 0 := by
  let B := lfM ∘ₗ A + lfM.compl₂ A
  have as : ∀ a b : Fin h ⊕ Fin h → C, lfM a b = -lfM b a := fun a b => by have := intersectionForm_self (a + b); simp [intersectionForm_self] at this; linear_combination this
  have b0 : ∀ a b, b ≠ Sum.swap a → B (Pi.single a 1) (Pi.single b 1) = 0 := fun a b n => o _ _ (by obtain ⟨s, -, q⟩ := exists_sign_intersectionForm_single b; rw [q, Pi.single_eq_of_ne (by rintro rfl; simp at n), mul_zero])
  have b1 : ∀ a b, B (Pi.single (.inl a) 1) (Pi.single (.inr a) 1) = B (Pi.single (.inl b) 1) (Pi.single (.inr b) 1) := fun a b => by
    by_cases n : a = b
    · rw [n]
    have : B (Pi.single (.inl a) 1 + Pi.single (.inl b) 1) (Pi.single (.inr a) 1 - Pi.single (.inr b) 1) = 0 := o _ _ (by simp [intersectionForm_single_inr, n, Ne.symm n])
    clear_value B
    rw [map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply, b0 (.inl a) (.inr b) (by simpa using Ne.symm n), b0 (.inl b) (.inr a) (by simpa using n)] at this
    linear_combination this
  have b2 : ∀ a, B (Pi.single (.inl a) 1) (Pi.single (.inr a) 1) = 0 := fun a => by
    have : ∑ b, B (Pi.single (.inl b) 1) (Pi.single (.inr b) 1) = 0 := by
      rw [← t, LinearMap.trace_eq_matrix_trace C (Pi.basisFun C _), Matrix.trace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [B, intersectionForm_single_inr, as (Pi.single (.inl b) 1), intersectionForm_single_inl]
    simp only [← b1 a, Finset.sum_const, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_univ a)))
  have : B = 0 := LinearMap.ext_basis (Pi.basisFun C _) (Pi.basisFun C _) fun a b => by
    simp only [Pi.basisFun_apply, LinearMap.zero_apply]
    by_cases n : b = a.swap
    · subst n
      rcases a with a | a
      · exact b2 a
      · have := b2 a
        simp only [B, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, Sum.swap_inr] at this ⊢
        rw [as, as (Pi.single (.inr a) 1)]; linear_combination -this
    · exact b0 a b n
  exact LinearMap.congr_fun₂ this l m
end ProPGrothendieck.VirtuallySolubleAction
