import Gln.GaussianModel.Cohomology.Lifting.Formal.Coefficients
import Gln.GaussianModel.Cohomology.Lifting.Formal.Flat
import Gln.GaussianModel.Cohomology.Lifting.Sections.Main

namespace GaussianCohomology.Lift
open RamanujanBound Variety ClassSpace GaussianFoundations.Laurent TensorProduct Filter CategoryTheory
variable {k R W T Λ N ι κ : Type} [Field k] {X Y : Variety k} [X.Projective] {S : X.System (Fin 2)} [OpField R] [Algebra k R] [Ring W] [Algebra k W] [Ring T] [Algebra k T]
  [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] [Ring N] [Algebra k N] [Norm N] [Neumann N] [Fintype ι] [Fintype κ]

theorem realDim_cokernel_eq_product_part (Q : Pairing k T Λ N) (θ : Arrow X W Y T) {g' g} {d : Matrix κ ι (X.A ⊗[k] W)} (mem : ∀ i j, d i j ∈ X.O.timesDeg W (g - g')) (E : Y.Rep Λ) :
    rdim N (SectionsCokernel Q E (θ.f.deg g') (θ.f.deg g) (d.map θ.ring)) = rdim N ((Q.product ((Pres.ofRows g d mem).map θ).rep E).Part 0) := by
  rw [← show Pres.ofRows (θ.f.deg g) (d.map θ.ring) (fun i j => θ.ring_mem (mem i j)) = (Pres.ofRows g d mem).map θ from
    Pres.ext rfl (Set.range_comp (fun (r : ι → X.A ⊗[k] W) i => θ.ring (r i)) fun j i => d j i)]
  exact (realModuleDim_congr (nonempty_product_part_equiv_cokernel Q (Pres.presents _) (by simp) (𝟙 E) Function.bijective_id Function.surjective_id).some).symm

theorem isMap_id (E : Y.Rep W) : Rep.IsMap (.id k W) E E (𝟙 _) := ⟨fun _ _ => rfl, fun _ _ => rfl, .of_bijective Function.surjective_id Function.bijective_id⟩

theorem exists_test_matrix (d : Matrix κ ι (X.A ⊗[k] W)) (g' g : X.G) {E : X.Rep R} (s : E.IsSheaf) : ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (R ⊗[k] W)),
    ∀ {T Λ N : Type} [Ring T] [Algebra k T] [Ring Λ] [Algebra k Λ] [Ring N] [Algebra k N] [Norm N] [Neumann N] (Q : Pairing k T Λ N) (ρ : W →ₐ[k] T) {j : R →ₐ[k] Λ}
      (φ : R ⊗[k] W →+* N) {E' u}, Rep.IsMap j (E.H 0) E' u → (∀ r w, φ (r ⊗ₜ w) = Q.right (j r) * Q.left (ρ w)) →
        mrank (A.map φ) = n - rdim N (SectionsCokernel Q E' g' g (d.map (Arrow.of (.id X) ρ).ring)) := by
  let U : Pairing k W R (R ⊗[k] W) := ⟨Algebra.TensorProduct.includeRight, Algebra.TensorProduct.includeLeft, fun _ _ => by simp [commute_iff_eq]⟩
  have := s.finite 0
  have := s.projective 0
  have := Module.finitePresentation_of_projective (R ⊗[k] W) (Sections.Up U (E.H 0) g)
  have : Module.FinitePresentation (R ⊗[k] W) (SectionsCokernel U (E.H 0) g' g d) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range _)
  obtain ⟨m, n, A, e⟩ := exists_corank (R ⊗[k] W) (SectionsCokernel U (E.H 0) g' g d)
  exact ⟨m, n, A, fun Q ρ _ φ _ _ c val => by rw [e, realModuleDim_congr (nonempty_induced U Q ρ φ (by simp [U, val]) (by simp [U, val]) c).some]⟩

theorem special_map (ρ : W →ₐ[k] T) (d : Matrix κ ι (X.A ⊗[k] PowerSeries W)) : (d.map (Arrow.of S.fromSpecial (residue k W)).ring).map (Arrow.of (.id _) ρ).ring =
    (d.map (onSeries X ρ)).map (Arrow.of S.fromSpecial (residue k T)).ring := Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Arrow.ring_ring]; rfl

structure Numbers (n : ℕ → ℕ) (g : ℕ → X.G) (ℓ : X.G →₀ ℝ) (μ : ClassSpace X Λ →L[ℝ] ℝ) (ν : ℕ → ClassSpace X Λ →L[ℝ] ℝ) : Prop where
  first (x) : ν 0 x = (ℓ.sum fun a c => c * chi (twist a x)) + μ x
  next (j x) : ν j x + ν (j + 1) x = n j * chi (twist (g j) x)

theorem exists_numbers (n g ℓ) (μ : ClassSpace X Λ →L[ℝ] ℝ) : ∃ ν, Numbers n g ℓ μ ν :=
  ⟨Nat.rec ((ℓ.sum fun a c => c • chi ∘L twist a) + μ) fun j ν => (n j : ℝ) • chi ∘L twist (g j) - ν, by simp [Finsupp.sum], by simp⟩

theorem Numbers.extend {n g ℓ ν} {μ : ClassSpace X R →L[ℝ] ℝ} (h : Numbers n g ℓ μ ν) (test : IsTest μ 1) {i : R →ₐ[k] Λ} (tame : DeFinettiTheory.Tame i) :
    ∃ μ' ν', ‖μ'‖ ≤ 1 ∧ Numbers n g ℓ μ' ν' ∧ ∀ j x, ν' j (ClassSpace.map i x) = ν j x := by
  obtain ⟨N, P, σ, e⟩ := tame
  obtain ⟨μ', le, ext⟩ := exists_factor_functional μ.toLinearMap (ClassSpace.map i).toLinearMap fun x => (test P.wild i σ e x).trans_eq (one_mul _)
  obtain ⟨ν', h'⟩ := exists_numbers n g ℓ μ'
  refine ⟨μ', ν', le, h', fun j x => ?_⟩
  induction j with
  | zero => simp only [h.first, h'.first, ← map_twist, chi_map]; exact congrArg _ (ext x)
  | succ j _ => have := h'.next j (ClassSpace.map i x); rw [← map_twist, chi_map] at this; linarith [h.next j x]

theorem exists_complex (flat : S.Flat X.A) : ∃ (n : ℕ → ℕ) (g : ℕ → X.G) (ℓ : X.G →₀ ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (μ : ClassSpace S.special R →L[ℝ] ℝ) (ν),
    IsTest μ 1 → Numbers (X := S.special) n g ℓ μ ν → ∃ (E : Ext k R) (M : Lift.Formal S E n g), ∀ j, ∃ h b, S.special.Ample h ∧ ∀ F : S.special.Rep R, F.RegularFrom h b →
      rdim E (SectionsCokernel ((Pairing.sites k E).comap (.id k E) E.emb.alg) (F.H 0) (g (j + 1)) (g j) ((M.d j).map (Arrow.of S.fromSpecial (residue k E)).ring)) = ν j F.cl := by
  obtain ⟨n, g, b, h, ℓ, pol, H⟩ := exists_matrices flat
  have amp : S.special.Ample h := (pol.cut _).ample
  refine ⟨n, g, ℓ, fun R _ _ μ ν test num => ?_⟩
  obtain ⟨W, _, _, z, mem, univ⟩ := exists_universal (X := X) (I := (Σ j, Fin (n (j + 1)) × Fin (n j)) ⊕ Σ j, Fin (n (j + 1 + 1)) × Fin (n j))
    (Sum.elim (fun i => g i.1 - g (i.1 + 1)) fun i => g i.1 - g (i.1 + 1 + 1) - S.deg)
  let D j : Matrix (Fin (n (j + 1))) (Fin (n j)) _ := .of fun i i' => z (.inl ⟨j, i, i'⟩)
  obtain ⟨err, error⟩ : ∃ err : ∀ j, Fin (n (j + 1 + 1)) → Fin (n j) → X.A ⊗[k] PowerSeries W, ∀ {Λ : Type} [Ring Λ] [Algebra k Λ] (ρ : W →ₐ[k] Λ) j i i', onSeries X ρ (err j i i') =
      ((D (j + 1)).map (onSeries X ρ) * (D j).map (onSeries X ρ)) i i' - S.eqn (.X : PowerSeries Λ) * onSeries X ρ (z (.inr ⟨j, i, i'⟩)) :=
    ⟨fun j i i' => (D (j + 1) * D j) i i' - S.eqn (.X : PowerSeries W) * z (.inr ⟨j, i, i'⟩), fun _ _ _ _ => by rw [← Matrix.map_mul, map_sub, map_mul, onSeries_eqn]; rfl⟩
  choose _ c A corank using fun j (F : S.special.Rep R) (r : F.RegularFrom h (b j)) =>
    exists_test_matrix ((D j).map (Arrow.of S.fromSpecial (residue k W)).ring) (g (j + 1)) (g j) (r.isSheaf amp)
  refine (exists_ext_forced (k := k) (R := R) (W := W) (fun m N φ => (∀ j F r, mrank ((A j F r).map φ) = c j F r - ν j F.cl) ∧
    ∀ j i i' f, ∀ l < m, φ (1 ⊗ₜ coefficient f l (err j i i')) = 0) fun Λ ι tame m => ?_).elim fun E ⟨ρ, φ, val, forced⟩ => ?_
  · obtain ⟨μ', ν', le, num, same⟩ := num.extend test tame
    obtain ⟨T, d, deg, mul, dim⟩ := H Λ μ' ν' le num.first num.next m
    choose u hu zero using fun j i i' => exists_quotient (g := g j - g (j + 1 + 1)) (z := (d (j + 1) * d j) i i')
      (by rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun l _ => Sections.mul_mem_times (deg (j + 1) i l) (deg j l i') (sub_add_sub_cancel' ..)) (mul j i i')
    obtain ⟨ρ, e⟩ := univ T (Sum.elim (fun i => d i.1 i.2.1 i.2.2) fun i => u i.1 i.2.1 i.2.2) (Sum.forall.2 ⟨fun _ => deg .., fun _ => hu ..⟩)
    have image j : (D j).map (onSeries X ρ) = d j := Matrix.ext fun _ _ => e _
    refine ⟨T.Joint, T.pair.comap (.id k Λ) ρ, fun j F r => ?_, fun j i i' f l lt => ?_⟩
    · rw [corank j F r T.pair.symm ρ _ ((F.isMap ι).H 0) (by simp), special_map, image, ← same, map_cl ι (r.isSheaf amp)]
      exact congrArg _ ((realDim_cokernel_eq_product_part T.pair.symm (.of S.fromSpecial (residue k T)) (deg j) _).trans (dim j _ _ (Pres.presents _) _ (r.map ι)))
    have : ρ (coefficient f l (err j i i')) = 0 := by rw [← coefficient_map, error, image, image, e]; exact zero j i i' f l lt
    simp [this]
  refine ⟨E, ⟨fun j => (D j).map (onSeries X ρ), fun j i i' => Arrow.ring_mem (.of (.id X) _) (mem (.inl ⟨j, i, i'⟩)), fun j i i' =>
    ⟨_, sub_eq_zero.1 ((error ρ j i i').symm.trans (eq_zero_of_coefficients fun f l => ?_))⟩⟩, fun j => ⟨h, b j, amp, fun F r => ?_⟩⟩
  · have := forced (m := 1) (n := 1) (.of fun _ _ => 1 ⊗ₜ coefficient f l (err j i i')) 0
      ((eventually_gt_atTop l).mono fun m lt N ψ a => (mrank_eq_zero_iff _).2 (Matrix.ext fun _ _ => a.2 j i i' f l lt))
    rw [mrank_unique, Matrix.map_apply, Matrix.of_apply, val, map_one, map_one, one_mul, Neumann.norm_map] at this
    exact (coefficient_map ..).trans (Neumann.eq_zero this)
  have := forced (A j F r) _ (.of_forall fun _ _ _ a => a.1 j F r)
  rwa [corank j F r ((Pairing.sites k E).comap (.id k E) E.emb.alg) ρ φ (isMap_id _) val, special_map, sub_right_inj] at this

theorem exists_formal (flat : S.Flat X.A) : ∃ (n : ℕ → ℕ) (g : ℕ → X.G) (ℓ : X.G →₀ ℝ), ∀ (R : Type) [OpField R] [Algebra k R]
    (μ : ClassSpace S.special R →L[ℝ] ℝ), IsTest μ 1 → ∃ (E : Ext k R) (M : Lift.Formal S E n g) (ν : ℕ → ClassSpace S.special R →L[ℝ] ℝ),
      (∀ x, ν 0 x = (ℓ.sum fun a c => c * chi (twist (X := S.special) a x)) + μ x) ∧
      (∀ j x, ν j x + ν (j + 1) x = n j * chi (twist (X := S.special) (g j) x)) ∧ ∀ j, Represents E.emb (M.special j).rep (ν j) := by
  obtain ⟨n, g, ℓ, H⟩ := exists_complex flat
  refine ⟨n, g, ℓ, fun R _ _ μ test => ?_⟩
  obtain ⟨ν, num⟩ := exists_numbers (X := S.special) n g ℓ μ
  obtain ⟨E, M, dim⟩ := H R μ ν test num
  let θ := Arrow.of S.fromSpecial (residue k E)
  have c : Coranks (X := S.special) ((Pairing.sites k E).comap (.id k E) E.emb.alg) g (fun j => (M.d j).map θ.ring) ν :=
    ⟨fun j i i' => θ.ring_mem (M.mem j i i'), fun j => Matrix.map_mul.symm.trans (Matrix.ext fun i i' =>
      zero_dvd_iff.1 ((special_eqn S E).symm.dvd.trans (map_dvd θ.ring (M.dvd j i i')))), num.next, dim⟩
  refine ⟨E, M, ν, num.first, num.next, fun j => ?_⟩
  rw [show M.special j = c.pres j from Pres.ext rfl (Set.range_comp (fun (r : Fin (n j) → _) i => θ.ring (r i)) fun l i => M.d j l i).symm]
  exact ⟨c.isSheaf j, fun a => (chi_twist_cl (c.isSheaf j) a).symm.trans (c.chi_self j a), fun f _ _ s => c.isSheaf_times f s j, fun f _ => c.exists_operator f j⟩

end GaussianCohomology.Lift
