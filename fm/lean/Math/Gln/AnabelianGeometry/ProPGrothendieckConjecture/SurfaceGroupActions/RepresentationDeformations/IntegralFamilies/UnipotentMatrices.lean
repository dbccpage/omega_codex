import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V : Type} [Group V] [TopologicalSpace V]
theorem triangular_matrix_identities {R : Type} [CommRing R] (x y s t : R) : !![1 + x, s; 0, 1] * !![1 + y, t; 0, 1] = !![1, -y * s + x * t; 0, 1] * !![1 + y, t; 0, 1] * !![1 + x, s; 0, 1] ∧
    !![1, s + t; 0, 1] = !![1, s; 0, 1] * !![1, t; 0, 1] ∧ !![1 + x, s; 0, 1] - 1 = !![x, s; 0, 0] := by
  refine ⟨?_, by simp [add_comm], by ext k l; fin_cases k <;> fin_cases l <;> simp⟩
  ext k l
  fin_cases k <;> fin_cases l <;> simp <;> ring
theorem triangular_mul_entries {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (b : B 1 0 = 0 ∧ B 1 1 = 1) :
    (A * B) 0 0 = A 0 0 * B 0 0 ∧ (A * B) 0 1 = A 0 1 + A 0 0 * B 0 1 ∧ (A 1 0 = 0 ∧ A 1 1 = 1 → (A * B) 1 0 = 0 ∧ (A * B) 1 1 = 1) := by
  simp +contextual [mul_apply, b, add_comm]
theorem triangular_generators_entries {R : Type} [CommRing R] (x s : Fin g ⊕ Fin g → R) (h : ∀ i, IsUnit (1 + x i)) (h2 : ∑ i, (-x (.inr i) * s (.inl i) + x (.inl i) * s (.inr i)) = 0)
    {P : R → R → Prop} (h3 : ∀ i, P (1 + x i) (x i) ∧ P (s i) (s i) ∧ P 0 0 ∧ P 1 0) : ∃ α β : Fin g → GL (Fin 2) R, rel α β = 1 ∧ ∀ i, (∀ k l, P ((Sum.elim α β i).1 k l)
      (((Sum.elim α β i).1 - 1) k l)) ∧ ∀ A, A = (Sum.elim α β i).1 → A 0 0 = 1 + x i ∧ A 0 1 = s i ∧ A 1 0 = 0 ∧ A 1 1 = 1 := by
  obtain ⟨m, m1⟩ : ∃ m : _ → GL (Fin 2) R, ∀ i, (m i).1 = !![1 + x i, s i; 0, 1] := ⟨fun i => .mk'' !![1 + x i, s i; 0, 1] (by simp [h]), fun _ => rfl⟩
  obtain ⟨u, u1⟩ : ∃ u : Multiplicative R →* GL (Fin 2) R, ∀ t, (u t).1 = !![1, t.toAdd; 0, 1] :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun t => !![1, t.toAdd; 0, 1], one_fin_two.symm⟩, fun _ _ => (triangular_matrix_identities 0 0 _ _).2.1⟩, fun _ => rfl⟩
  refine ⟨m ∘ .inl, m ∘ .inr, ?_, fun i => ?_⟩
  · rw [← map_one u, ← ofAdd_zero, ← h2, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    congr 2; funext i
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp only [Function.comp, Units.val_mul, m1, u1]
    exact (triangular_matrix_identities _ _ _ _).1
  rw [Sum.elim_comp_inl_inr, m1, (triangular_matrix_identities _ 0 _ 0).2.2]
  exact ⟨by simpa [Fin.forall_fin_two, and_assoc] using h3 i, by rintro _ rfl; simp⟩
theorem exists_integral_cocycle_extending_generators (rv : FamiliesFromGenerators) [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b)
    (ξ : Fin g ⊕ Fin g → PS p (Fin g ⊕ Fin g)) (h1 : ∀ i, ξ i ∈ s3O p _ ∧ constantCoeff (ξ i) = 0) (h2 : ∑ i, fx p i * ξ i = 0) :
    ∃ (ch : V →* PS p _) (c : V → PS p _), ((∀ i, ch (Sum.elim a b i) = 1 + X i) ∧ ∀ I, (Continuous fun v => ch v I) ∧ ∀ v, ‖ch v I‖ ≤ 1 ∧ ch v 0 = 1) ∧
      (∀ x y, c (x * y) = c x + ch x * c y) ∧ (∀ I, (Continuous fun v => c v I) ∧ ∀ v, ‖c v I‖ ≤ 1 ∧ c v 0 = 0) ∧ ∀ k, c (Sum.elim a b k) = ξ k := by
  obtain ⟨α, β, e, m⟩ := triangular_generators_entries X ξ (fun i => by simp [isUnit_iff_constantCoeff]) (by rw [Finset.sum_add_distrib]; exact (Fintype.sum_sum_type _).symm.trans h2)
    (P := fun x y => x ∈ s3O p _ ∧ constantCoeff y = 0) fun i => ⟨⟨add_mem (one_mem _) (s3_X i), constantCoeff_X i⟩, h1 i, ⟨zero_mem _, map_zero _⟩, one_mem _, map_zero _⟩
  obtain ⟨ρ, r1, r2⟩ := rv p V g a b hP sf _ (Fin 2) α β e fun i k l I => ⟨((m i).1 k l).1 I, mk_c0 ((m i).1 k l).2⟩
  replace r2 := fun i => (m i).2 _ (r2 i)
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mk_ind hP sf ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => (r2 i).2.2
  have c : ∀ v k l, constantCoeff (ρ v k l) = constantCoeff ((1 : Matrix _ _ (PS p _)) k l) := fun v k l => sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((r1 k l 0).2 v).2)
  obtain ⟨ch, h⟩ : ∃ ch : V →* PS p _, ∀ v, ch v = ρ v 0 0 := ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, fun _ => rfl⟩
  refine ⟨ch, (ρ · 0 1), ?_⟩
  simp only [h]
  exact ⟨⟨fun i => (r2 i).1, fun I => ⟨(r1 0 0 I).1, fun v => ⟨((r1 0 0 I).2 v).1, (c v 0 0).trans (by simp)⟩⟩⟩, fun x y => by rw [map_mul]; exact (triangular_mul_entries _ _ (t y)).2.1,
    fun I => ⟨(r1 0 1 I).1, fun v => ⟨((r1 0 1 I).2 v).1, (c v 0 1).trans (by simp)⟩⟩, fun i => (r2 i).2.1⟩
theorem unipotent_matrix_property_of_filtration (rv : FamiliesFromGenerators) : UniversalKoszulDataExists := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf
  obtain ⟨ch, -, ⟨h1, h2⟩, -⟩ := exists_integral_cocycle_extending_generators rv hP sf 0 (fun _ => ⟨zero_mem _, map_zero _⟩) (by simp)
  have f : ∀ i : Fin g ⊕ Fin g, fx p i ∈ s3O p _ ∧ constantCoeff (fx p i) = 0 := by rintro (i | i) <;> simp [fx, s3_X]
  choose ch' c k1 k2 using fun i j => exists_integral_cocycle_extending_generators rv hP sf (fun k => (if k = i then fx p j else 0) - if k = j then fx p i else 0)
    (fun k => by split_ifs <;> simp [f, sub_mem]) (by simp [mul_sub, mul_comm (fx p i), -Fintype.sum_sum_type])
  exact ⟨ch, c, h1, h2, fun i j => (show ch' i j = ch from MonoidHom.ext (mk_ind hP sf ((ch' i j).eqLocusM ch)
    (mk_cl (fun I => ((k1 i j).2 I).1) fun I => (h2 I).1) fun k => ((k1 i j).1 k).trans (h1 k).symm)) ▸ k2 i j⟩
end ProPGrothendieck.SurfaceGroupOuterActions.M
