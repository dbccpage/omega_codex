import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function LinearMap Submodule Filter ProPGrothendieck.AbsoluteGenusZero.N
open scoped Quaternion
theorem det_pi_comp_proj {K : Type} [Field K] {A : Type} [Fintype A] {V : A → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)] [∀ a, FiniteDimensional K (V a)] (g : ∀ a, End K (V a)) : LinearMap.det (.pi fun a => g a ∘ₗ proj a) = ∏ a, (g a).det := by
  classical
  let := LinearOrder.lift' _ (Fintype.equivFin A).injective
  let b := fun a => finBasis K (V a)
  rw [← det_toMatrix (Pi.basis b), show toMatrix (Pi.basis b) (Pi.basis b) (.pi fun a => g a ∘ₗ proj a) = Matrix.blockDiagonal' fun a => toMatrix (b a) (b a) (g a) from Matrix.ext fun ⟨i, s⟩ ⟨j, t⟩ => by
    obtain rfl | u := eq_or_ne i j
    exacts [by simp [toMatrix_apply], by simp [toMatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ u, u]], (Matrix.blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← det_toMatrix (b a), ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype a).symm]
  exact congrArg _ (Matrix.ext fun s t => Matrix.blockDiagonal'_apply_eq (fun a => toMatrix (b a) (b a) (g a)) a s t)
variable {p : ℕ} [Fact p.Prime] {k R C E W Z A G Γ : Type} [Field k] [CommRing R] [Algebra k R] [Field C] [Algebra k C] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup Z] [Module ℚ_[p] Z] [Fintype A]
theorem exists_zsmul_mem_of_mem_rat_span {L : AddSubgroup Z} {y} (h : y ∈ span (RationalSubfieldOfPadics p) (L : Set Z)) : ∃ N ≠ (0 : ℤ), N • y ∈ L :=
  have := isFractionRing_int_rationals (p := p); (multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) (RationalSubfieldOfPadics p) _ y h).elim fun t o => ⟨t, nonZeroDivisors.coe_ne_zero t, (span_le (p := L.toIntSubmodule)).2 le_rfl o⟩
theorem exists_ro_comp_injective_and_spanning {I : Fin 2 → End ℚ_[p] E} {m n : ℤ} (hm : I 0 * I 0 = m) (hn : I 1 * I 1 = n) (ac : I 0 * I 1 = -(I 1 * I 0)) (hu : ∀ c : Fin 4 → ℤ, c ≠ 0 → IsUnit (c 0 • 1 + c 1 • I 0 + c 2 • I 1 + c 3 • (I 0 * I 1)))
    {φ : ℍ[ℚ_[p], m, 0, n] →ₐ[ℚ_[p]] End ℚ_[p] E} (hφ : ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c) (L : AddSubgroup (Z →ₗ[ℚ_[p]] E)) (st : ∀ j ∈ L, ∀ i, I i ∘ₗ j ∈ L) (ι : W →ₗ[ℚ_[p]] Z) {N : ℕ}
    (h1 : ∃ j : Fin (4 * N) → L, LinearIndependent ℚ_[p] fun q => (j q).1 ∘ₗ ι) (h2 : ∀ j : Fin (4 * N + 1) → L, ¬ LinearIndependent ℤ fun q => (j q).1 ∘ₗ ι) : ∃ b : Z →ₗ[ℚ_[p]] Fin N → E, (∀ a, proj a ∘ₗ b ∈ span (RationalSubfieldOfPadics p) (L : Set _)) ∧
      (∀ r, ro φ r ∘ₗ b ∘ₗ ι = 0 → r = 0) ∧ ∀ y ∈ L, ∃ r, ro φ r ∘ₗ b ∈ span (RationalSubfieldOfPadics p) (L : Set _) ∧ y ∘ₗ ι = ro φ r ∘ₗ b ∘ₗ ι := by
  have s (j) (o : j ∈ span (RationalSubfieldOfPadics p) (L : Set (Z →ₗ[ℚ_[p]] E))) (i) : I i ∘ₗ j ∈ span (RationalSubfieldOfPadics p) (L : Set _) := (span_le (p := (span _ _).comap ((llcomp ℚ_[p] _ _ _ (I i)).restrictScalars _))).2 (fun x u => subset_span (st x u i)) o
  have fd {T : Type} [Fintype T] (x : T → W →ₗ[ℚ_[p]] E) (o : ∀ i, x i ∈ (span (RationalSubfieldOfPadics p) (L : Set _)).map ((lcomp ℚ_[p] E ι).restrictScalars _)) (u : LinearIndependent (RationalSubfieldOfPadics p) x) : Fintype.card T ≤ 4 * N := not_lt.1 fun v => by
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin (4 * N + 1)) (β := T) (by simpa using v)
    choose y a c using o
    choose d d0 f using fun i => exists_zsmul_mem_of_mem_rat_span (a i)
    refine h2 (fun q => ⟨_, f (e q)⟩) (.restrict_scalars' (K := RationalSubfieldOfPadics p) ℤ ?_)
    convert (u.units_smul fun i => .mk0 (d i : RationalSubfieldOfPadics p) (Int.cast_ne_zero.2 (d0 i))).comp e e.injective using 1
    exact funext fun q => (congrArg (d (e q) • ·) (c _)).trans (Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics p) _ _).symm
  obtain ⟨g, j, a, b, c⟩ := exists_basis_over_rational_quaternions hm hn ac hu _ fd (by rintro _ ⟨y, o, rfl⟩ i; exact ⟨_, s y o i, rfl⟩)
  obtain ⟨x, e⟩ := h1
  have : FiniteDimensional ℚ_[p] (span ℚ_[p] (Set.range fun x : Fin g × Fin 4 => qb I x.2 ∘ₗ j x.1)) := .span_of_finite _ (Set.finite_range _)
  have f := (LinearIndependent.of_comp (v := fun q => (⟨_, span_le_restrictScalars (RationalSubfieldOfPadics p) ℚ_[p] _ (c.le ⟨_, subset_span (x q).2, rfl⟩)⟩ : span ℚ_[p] _)) (Submodule.subtype _) e).fintype_card_le_finrank
  have u := fd _ (fun x => c.ge (subset_span ⟨x, rfl⟩)) b
  have li := Fintype.linearIndependent_iff.1 (linearIndependent_iff_card_le_finrank_span.2 (u.trans ((Fintype.card_fin _).ge.trans f)))
  obtain rfl : g = N := by have := f.trans (finrank_range_le_card _); simp at this u; omega
  choose y y1 y2 using a
  obtain rfl : (fun a => y a ∘ₗ ι) = j := funext y2
  have w (r) : ro φ r ∘ₗ pi y = ∑ x : Fin g × Fin 4, ![(r x.1).re, (r x.1).imI, (r x.1).imJ, (r x.1).imK] x.2 • qb I x.2 ∘ₗ y x.1 := LinearMap.ext fun z => by simp [ro_apply_eq_sum, hφ, Fintype.sum_prod_type]
  refine ⟨pi y, y1, fun r o => funext fun a => ?_, fun z o => ?_⟩
  · have := li _ (LinearMap.ext fun v => by simpa using (LinearMap.congr_fun (w r) (ι v)).symm.trans (LinearMap.congr_fun o v))
    exact QuaternionAlgebra.ext (this (a, 0)) (this (a, 1)) (this (a, 2)) (this (a, 3))
  obtain ⟨d, v⟩ := (mem_span_range_iff_exists_fun _).1 (c.le ⟨z, subset_span o, rfl⟩)
  have t : ro φ (fun a => ⟨d (a, 0), d (a, 1), d (a, 2), d (a, 3)⟩) ∘ₗ pi y = ∑ x, d x • qb I x.2 ∘ₗ y x.1 := (w _).trans (Finset.sum_congr rfl fun ⟨a, c⟩ _ => by fin_cases c <;> rfl)
  exact ⟨_, t.symm ▸ sum_mem fun (x : Fin g × Fin 4) _ => smul_mem _ _ (by obtain ⟨a, c⟩ := x; fin_cases c; exacts [y1 a, s _ (y1 a) 0, s _ (y1 a) 1, s _ (s _ (y1 a) 1) 0]), v.symm.trans (by rw [← LinearMap.comp_assoc, t]; ext; simp)⟩
theorem not_linearIndependent_logarithms {m n : ℚ_[p]} {φ : ℍ[ℚ_[p], m, 0, n] →ₐ[ℚ_[p]] End ℚ_[p] E} {lg : E →+ R} {q} {𝓕 : Filter G} {t : G → End ℚ_[p] E} (p0 : ∀ x, lg ∘ φ x ∈ P2 k φ lg q) (tφ : ∀ᶠ σ in 𝓕, ∀ x, Commute (t σ) (φ x)) (θ : R →ₐ[k] C)
    {g : G → End ℚ_[p] Z} {LG : Γ → Z →+ R} {L₀ Eg} (h : Cov k φ lg q 𝓕 t g LG L₀ Eg) {L : AddSubgroup (Z →ₗ[ℚ_[p]] E)} (le : L₀ ⊆ L) {ι : W →ₗ[ℚ_[p]] Z} {b : Z →ₗ[ℚ_[p]] A → E} (ji : ∀ r, ro φ r ∘ₗ b ∘ₗ ι = 0 → r = 0)
    (hr : ∀ y ∈ L, ∃ r, ro φ r ∘ₗ b ∈ span (RationalSubfieldOfPadics p) (L : Set _) ∧ y ∘ₗ ι = ro φ r ∘ₗ b ∘ₗ ι) (dj : Disjoint (PeriodsOfPower k A φ lg q) (ker (funLeft k R (b ∘ₗ ι))))
    (bd : ∀ w : Option A → W → R, (∀ s, w s ∈ (PeriodsOfPower k A φ lg q).map (funLeft k R (b ∘ₗ ι)) ∧ ∀ v, θ (w s v) = 0) → ¬ LinearIndependent k w) (e : ∀ v, Eg (ι v) ∧ ∀ γ, θ (LG γ (ι v)) = 0) {T : Type} [Fintype T] (c : Fintype.card A < Fintype.card T)
    (z : T → Z) (z1 : ∀ s, Eg (z s) ∧ ∀ y ∈ L, y ∘ₗ ι = 0 → y (z s) = 0) : ¬ LinearIndependent C fun s γ => θ (LG γ (z s)) := fun li => by
  obtain ⟨i, i1, i2, -⟩ := cov_up p0 tφ h fun y o => (hr y (le o)).imp fun _ => And.right
  have ij (v) : i (b (ι v)) = ι v := i1 _ _ (.inl (e v).1) fun y _ r o => LinearMap.congr_fun o v
  have ib (s) : i (b (z s)) = z s := i1 _ _ (.inl (z1 s).1) fun y o r u => by
    obtain ⟨r', a, d⟩ := hr y (le o)
    obtain rfl := sub_eq_zero.1 (ji (r - r') (by rw [map_sub, sub_comp, ← u, ← d, sub_self]))
    obtain ⟨N, f, v⟩ := exists_zsmul_mem_of_mem_rat_span (sub_mem (subset_span (le o)) a)
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((Int.cast_smul_eq_zsmul ℚ_[p] N _).trans ((z1 s).2 _ v (by rw [smul_comp, sub_comp, u, LinearMap.comp_assoc, sub_self, smul_zero])))).resolve_left (Int.cast_ne_zero.2 f))
  let F := PeriodsOfPower k A φ lg q ⊓ ker (θ.toLinearMap.compLeft W ∘ₗ funLeft k R (b ∘ₗ ι))
  have : FiniteDimensional k (PeriodsOfPower k A φ lg q) := .span_of_finite _ (Set.finite_range _)
  let f := finBasis k F
  have fr : finrank k F ≤ Fintype.card A := not_lt.1 fun o => (Embedding.nonempty_of_card_le (α := Option A) (β := Fin (finrank k F)) (by simpa using o)).elim fun u => bd (fun s => funLeft k R (b ∘ₗ ι) (f (u s)))
    (fun s => ⟨⟨_, (f _).2.1, rfl⟩, congrFun (f _).2.2⟩) ((f.linearIndependent.comp u u.injective).map' (funLeft k R (b ∘ₗ ι) ∘ₗ F.subtype) (ker_eq_bot'.2 fun x v => Subtype.ext (disjoint_def.1 dj _ x.2.1 v)))
  have mF (γ) : LG γ ∘ i ∈ F := ⟨i2 γ, funext fun v => (congrArg (θ <| LG γ ·) (ij v)).trans ((e v).2 γ)⟩
  have := (LinearIndependent.of_comp (R := C) (v := fun s a => θ ((f a).1 (b (z s)))) (pi fun γ => ∑ a, f.repr ⟨_, mF γ⟩ a • (proj a : (_ → C) →ₗ[C] C)) (by
    refine (congrArg (fun v : T → Γ → C => LinearIndependent C v) (funext fun s => funext fun γ => ?_)).mpr li
    simpa [ib, -Basis.sum_repr] using congrArg (fun w : F => θ (w.1 (b (z s)))) (f.sum_repr ⟨_, mF γ⟩))).fintype_card_le_finrank
  simp at this; omega
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
