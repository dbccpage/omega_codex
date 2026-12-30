import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Module Polynomial TensorProduct
section
variable {Λ O : Type} [CommRing Λ] [IsDomain Λ] [AddCommGroup O] [Module Λ O] {π : Λ}
theorem exists_smul_eq_dual_of_forall_dvd (h : π ≠ 0) (g : Dual Λ O) (d : ∀ x, π ∣ g x) : ∃ g' : Dual Λ O, π • g' = g := by
  choose q hq using d
  exact ⟨⟨⟨q, fun x y => mul_left_cancel₀ h (by rw [mul_add, ← hq, ← hq, ← hq, map_add])⟩, fun c x => mul_left_cancel₀ h (by
    simp only [RingHom.id_apply, smul_eq_mul]; rw [mul_left_comm, ← hq, ← hq, map_smul, smul_eq_mul])⟩, LinearMap.ext fun x => (hq x).symm⟩
variable [WfDvdMonoid Λ] (hπ : Prime π)
include hπ
theorem exists_not_pow_dvd_of_ne_zero {a : Λ} (h : a ≠ 0) : ∃ m, ¬ π ^ m ∣ a := (FiniteMultiplicity.of_prime_left hπ h).elim fun _ h => ⟨_, h⟩
theorem exists_primitive_dual_smul_eq (g : Dual Λ O) (h : g ≠ 0) : ∃ (c : Λ) (g' : Dual Λ O), c ≠ 0 ∧ c • g' = g ∧ ∃ x, ¬ π ∣ g' x := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h
  obtain ⟨m, hm⟩ := exists_not_pow_dvd_of_ne_zero hπ hx
  clear h hx
  induction m generalizing g with
  | zero => simp at hm
  | succ m ih =>
    by_cases d : ∀ x, π ∣ g x
    · obtain ⟨g', rfl⟩ := exists_smul_eq_dual_of_forall_dvd hπ.ne_zero g d
      obtain ⟨c, g'', c0, rfl, e⟩ := ih g' fun q => hm (by rw [pow_succ']; exact mul_dvd_mul_left π q)
      exact ⟨π * c, g'', mul_ne_zero hπ.ne_zero c0, mul_smul _ _ _, e⟩
    · exact ⟨1, g, one_ne_zero, one_smul _ _, not_forall.1 d⟩
theorem exists_dual_independent_mod_of_det_ne_zero {k} (x : Fin k → O) (g : Fin k → Dual Λ O) (h : (Matrix.of fun i j => g i (x j)).det ≠ 0) :
    ∃ g : Fin k → Dual Λ O, ∀ a : Fin k → Λ, (∀ y, π ∣ ∑ i, a i * g i y) → ∀ i, π ∣ a i := by
  obtain ⟨m, hm⟩ := exists_not_pow_dvd_of_ne_zero hπ h
  clear h
  induction m generalizing g with
  | zero => simp at hm
  | succ m ih =>
    by_contra! n
    obtain ⟨a, d, i, hi⟩ := n g
    obtain ⟨g', e⟩ := exists_smul_eq_dual_of_forall_dvd hπ.ne_zero (∑ i, a i • g i) (by simpa using d)
    refine (ih (Function.update g i g') fun q => hm (hπ.pow_dvd_of_dvd_mul_left _ hi ?_)).elim fun g b => (n g).elim fun a c => c.2.elim fun j l => l (b a c.1 j)
    have : (Matrix.of fun i' j => Function.update g i g' i' (x j)) = (Matrix.of fun i j => g i (x j)).updateRow i fun j => g' (x j) := by
      ext i' j
      by_cases c : i' = i <;> simp [c, Matrix.updateRow_apply]
    rw [← smul_eq_mul, ← Matrix.det_updateRow_sum, pow_succ']
    convert mul_dvd_mul_left π q
    rw [this, ← Matrix.det_updateRow_smul]
    congr 2
    funext j
    simpa using (LinearMap.congr_fun e (x j)).symm
theorem exists_dual_independent_mod_and_smul_mem_span [Module.Finite Λ O] {ι : Type} (v : ι → O) (hv : Submodule.span Λ (Set.range v) = ⊤) : ∃ (k : ℕ) (g : Fin k → Dual Λ O) (x : Fin k → ι) (s : Λ), s ≠ 0 ∧
    (∀ y, s • y ∈ Submodule.span Λ (Set.range (v ∘ x))) ∧ ∀ a : Fin k → Λ, (∀ y, π ∣ ∑ i, a i * g i y) → ∀ i, π ∣ a i := by
  obtain ⟨I, l, hI⟩ := exists_maximal_linearIndepOn Λ v
  have : Finite I := LinearIndependent.finite l
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let x : Fin k → ι := fun i => e.symm i
  have l' : LinearIndependent Λ (v ∘ x) := l.comp e.symm e.symm.injective
  have r : Set.range (v ∘ x) = v '' I := by rw [Set.range_comp, show x = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]
  rw [← r] at hI
  set N := Submodule.span Λ (Set.range (v ∘ x))
  have t : Module.IsTorsion Λ (O ⧸ N) := by
    intro y
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    have : (Submodule.torsion Λ _).comap N.mkQ = ⊤ := top_le_iff.1 (hv.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      by_cases c : i ∈ I
      · have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (r ▸ ⟨i, c, rfl⟩))
        exact Submodule.mem_comap.2 (this ▸ zero_mem _)
      · obtain ⟨a, a0, ha⟩ := hI i c
        exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero a0⟩, (map_smul N.mkQ a _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ha)⟩)))
    exact (this.ge trivial : y ∈ _)
  obtain ⟨s, s1, s2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors t
  have hs : ∀ y, s • y ∈ N := fun y => (Submodule.Quotient.mk_eq_zero _).1 ((map_smul N.mkQ s y).trans (Submodule.mem_annihilator.1 s1 _ trivial))
  have s0 := nonZeroDivisors.ne_zero s2
  let b := Basis.span l'
  obtain ⟨g, hg⟩ := exists_dual_independent_mod_of_det_ne_zero hπ (v ∘ x) (fun i => b.coord i ∘ₗ (s • LinearMap.id).codRestrict N hs) (by
    convert pow_ne_zero (Fintype.card (Fin k)) s0
    rw [← mul_one (s ^ _), ← Matrix.det_one (n := Fin k), ← Matrix.det_smul]
    congr 1
    ext i j
    have : (s • LinearMap.id : O →ₗ[Λ] O).codRestrict N hs (v (x j)) = s • b j := Subtype.ext (by simp [b])
    simp [this, Matrix.one_apply, Finsupp.single_apply, eq_comm])
  exact ⟨k, g, x, s, s0, hs, hg⟩
theorem exists_dual_independent_mod_and_finrank_le {A P ι F : Type} [CommRing A] [AddCommGroup P] [Module A P] [Module.Finite A P] [Field F] (ρ : A →+* Λ) (φ : ι → P) (hv : Submodule.span A (Set.range φ) = ⊤) :
    ∃ (k : ℕ) (g : Fin k → P →ₛₗ[ρ] Λ) (s : Λ), s ≠ 0 ∧ (∀ a : Fin k → Λ, (∀ u, π ∣ ∑ i, a i * g i (φ u)) → ∀ i, π ∣ a i) ∧
      ∀ e : Λ →+* F, e s ≠ 0 → ∀ Z : Submodule F (ι → F), (∀ c ∈ Z, ∃ f : P →ₛₗ[e.comp ρ] F, f ∘ φ = c) → finrank F Z ≤ k := by
  let := ρ.toAlgebra
  have sp : Submodule.span Λ (Set.range fun u => (1 : Λ) ⊗ₜ[A] φ u) = ⊤ := by
    rw [← Submodule.baseChange_top (R := A), ← hv, Submodule.baseChange_span, ← Set.range_comp]; rfl
  obtain ⟨k, g, x, s, s0, hs, hg⟩ := exists_dual_independent_mod_and_smul_mem_span hπ _ sp
  refine ⟨k, fun i => ⟨⟨fun y => g i (1 ⊗ₜ y), by simp [tmul_add]⟩, fun a y => by
    dsimp only
    rw [tmul_smul, ← algebraMap_smul Λ, map_smul]; rfl⟩, s, s0, fun a h => hg a fun y => ?_, fun e es Z hZ => ?_⟩
  · have : Submodule.comap (∑ i, a i • g i) (Ideal.span {π}) = ⊤ := top_le_iff.1 (sp.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨u, rfl⟩
      simpa [Ideal.mem_span_singleton] using h u)))
    simpa [Ideal.mem_span_singleton] using (this.ge trivial : y ∈ _)
  · let := e.toAlgebra
    let := (e.comp ρ).toAlgebra
    have : IsScalarTower A Λ F := .of_algebraMap_eq fun _ => rfl
    refine (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.funLeft F F x ∘ₗ Z.subtype) ((injective_iff_map_eq_zero _).2 fun c h => ?_)).trans (by simp)
    obtain ⟨f, hf⟩ := hZ c.1 c.2
    let f' : Λ ⊗[A] P →ₗ[Λ] F := LinearMap.liftBaseChange Λ ⟨f.toAddHom, fun a y => f.map_smulₛₗ a y⟩
    have q u : f' (1 ⊗ₜ φ u) = c.1 u := by rw [← hf]; simp [f']
    ext u
    have : _ ∈ LinearMap.ker f' := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (q _).trans (congrFun h i)) (hs (1 ⊗ₜ φ u))
    rw [LinearMap.mem_ker, map_smul, q] at this
    exact (mul_eq_zero.1 this).resolve_left es
end
theorem exists_monic_generator_of_saturated_ideal {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (I : Ideal R[X]) (s : ∀ c ≠ 0, ∀ P, C c * P ∈ I → P ∈ I) {F : R[X]} (m : F.Monic) (h : F ∈ I) :
    ∃ Q ∈ I, Q.Monic ∧ ∀ P ∈ I, Q ∣ P := by
  let K := FractionRing R
  let := Polynomial.algebra R K
  have := Polynomial.isLocalization (nonZeroDivisors R) K
  have inj := IsFractionRing.injective R K
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (I.map (algebraMap R[X] K[X]))).1
  have d : ∀ P ∈ I, q ∣ P.map (algebraMap R K) := fun P a => Ideal.mem_span_singleton.1 (hq.le (Ideal.mem_map_of_mem _ a))
  obtain ⟨Q, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K m (d F h)
  have q0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_dvd_ne_zero (m.map _).ne_zero (d F h))
  have e' : Q.map (algebraMap R K) = q * C q.leadingCoeff⁻¹ := by
    conv_rhs => rw [← e]
    rw [mul_assoc, e, ← C_mul, mul_inv_cancel₀ q0, C_1, mul_one]
  have mo : Q.Monic := monic_of_injective inj (e' ▸ monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.1 q0))
  refine ⟨Q, ?_, mo, fun P a => (map_dvd_map _ inj mo).1 ((Dvd.intro _ e).trans (d P a))⟩
  obtain ⟨⟨a, _, c, c0, rfl⟩, z⟩ := (IsLocalization.mem_map_algebraMap_iff ((nonZeroDivisors R).map (C : R →+* R[X])) K[X]).1 (hq.ge (Ideal.mem_span_singleton.2 (Dvd.intro _ e'.symm)))
  refine s c (nonZeroDivisors.ne_zero c0) Q ?_
  rw [show C c * Q = a from map_injective _ inj (by rw [mul_comm, Polynomial.map_mul]; exact z)]
  exact a.2
theorem exists_semilinear_ne_zero_of_annihilator_le_ker {S N F : Type} [CommRing S] [AddCommGroup N] [Module S N] [Module.Finite S N] [Field F] (ε : S →+* F) (h : annihilator S N ≤ RingHom.ker ε) : ∃ f : N →ₛₗ[ε] F, f ≠ 0 := by
  let P : PrimeSpectrum S := ⟨_, RingHom.ker_isPrime ε⟩
  have := (mem_support_iff_nontrivial_residueField_tensorProduct P).1 (mem_support_iff_of_finite.2 h)
  have := P.2
  let j := Ideal.ResidueField.lift P.asIdeal ε le_rfl fun a b => IsUnit.mk0 _ b
  obtain ⟨l, hl⟩ := exists_ne (0 : Dual P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[S] N))
  refine ⟨⟨⟨fun y => j (l (1 ⊗ₜ y)), by simp [tmul_add]⟩, fun a y => by
    dsimp only
    rw [tmul_smul, ← algebraMap_smul P.asIdeal.ResidueField, map_smul, smul_eq_mul, map_mul]
    exact congrArg (· * _) (Ideal.ResidueField.lift_algebraMap _ _ _ _ _)⟩, fun q => hl ?_⟩
  ext y
  simpa using LinearMap.congr_fun q y
theorem aeval_eq_zero_of_aeval_pow_eq_zero_of_periodic {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] (J : End F V) (v : V) {n D : ℕ} (n0 : 0 < n) (h : (J ^ n) v = v) (m : F[X]) (e : aeval J (m ^ D) v = 0) : aeval J m v = 0 := by
  let I : Ideal F[X] := ⟨⟨⟨{P | aeval J P v = 0}, fun a b => by simp_all⟩, by simp⟩, fun c x a => by simp_all⟩
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal I).1
  have d : ∀ P, aeval J P v = 0 ↔ q ∣ P := fun P => (SetLike.ext_iff.1 hq P).trans Ideal.mem_span_singleton
  have s : Squarefree (X ^ n - C 1 : F[X]) := (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 n0.ne') one_ne_zero).squarefree
  exact (d m).2 ((s.squarefree_of_dvd ((d _).1 (by simp [h]))).isRadical D m ((d _).1 e))
theorem exists_scalar_of_forall_exists_smul {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (A B : V →ₗ[F] W) (i : Function.Injective A) (h : ∀ v, ∃ l : F, B v = l • A v) : ∃ l : F, ∀ v, B v = l • A v := by
  obtain ⟨ψ, hψ⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have k v (l : F) (e : B v = l • A v) : (ψ ∘ₗ B) v = l • v := by simpa [e] using congrArg (l • ·) (LinearMap.congr_fun hψ v)
  obtain ⟨l, hl⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := ψ ∘ₗ B) fun v q => by
    obtain ⟨l, e⟩ := h v
    have := (LinearIndependent.pair_iff.1 q l (-1) (by simp [k v l e])).2
    simp at this
  refine ⟨l, fun v => (h v).elim fun l' e => ?_⟩
  rw [e, ← map_smul, ← k v l' e, hl]
  simp
theorem linearIndependent_algebraMap_comp_fun {F L ι G : Type} [Field F] [Field L] [Algebra F L] [Fintype ι] {v : ι → G → F} (h : LinearIndependent F v) : LinearIndependent L fun i u => algebraMap F L (v i u) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  refine fun a e i => (forall_dual_apply_eq_zero_iff F _).1 fun l => h (fun i => l (a i)) (funext fun u => ?_) i
  have := congrArg l (congrFun e u)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum, map_zero] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
