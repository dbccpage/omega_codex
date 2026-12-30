import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.WordRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.LeadingMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.DualBasis

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw tv)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {Y : Fr p} {M : OnePunctureFrame Y} {o : Fin M.C.g} (L : CharacterLine M o)
theorem constantCoeff_character_pow_eq_one (ζ) (n : ℕ) (h : (ζ.1 : ℂ_[p]) ^ n = 1) (q) : constantCoeff (L.ch ζ q : ℂ_[p]⟦X⟧) ^ n = 1 :=
  mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{q | constantCoeff (L.ch ζ q : ℂ_[p]⟦X⟧) ^ n = 1}, fun {x y} a b => by
    simp only [Set.mem_ofPred_eq, map_mul, mul_pow] at *; rw [a, b, one_mul]⟩, by simp⟩ (isClosed_eq ((L.con ζ 0).1.pow n) continuous_const) (fun i => by
    obtain ⟨i, rfl⟩ := M.e.surjective i
    show constantCoeff (L.ch ζ (M.z i) : ℂ_[p]⟦X⟧) ^ n = 1
    rw [(L.val ζ i).1]; split_ifs
    · show constantCoeff (_ • (1 + X : ℂ_[p]⟦X⟧)) ^ n = 1
      simpa [smul_eq_C_mul] using h
    · simp) q
theorem constantCoeff_character_one (q) : constantCoeff (L.ch 1 q : ℂ_[p]⟦X⟧) = 1 := by simpa using constantCoeff_character_pow_eq_one L 1 1 (by simp) q
theorem exists_open_constantCoeff_character_eq_one : ∃ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) ∧ ∀ ζ, ∀ x ∈ O, constantCoeff (L.ch ζ x : ℂ_[p]⟦X⟧) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨⨅ ζ, ((constantCoeff (R := ℂ_[p])).toMonoidHom.comp (L.ch ζ)).ker, ?_, fun ζ x h => Subgroup.mem_iInf.1 h ζ⟩
  rw [Subgroup.coe_iInf]
  refine isOpen_iInter_of_finite fun ζ => ?_
  convert (((Polynomial.nthRootsFinset p (1 : ℂ_[p])).erase 1).finite_toSet.isClosed.isOpen_compl).preimage (L.con ζ 0).1 using 1
  ext q
  have : L.ch ζ q 0 ^ p = 1 := constantCoeff_character_pow_eq_one L ζ p ((mem_rootsOfUnity' _ _).1 ζ.2) q
  simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase, Polynomial.mem_nthRootsFinset (Fact.out : p.Prime).pos, this, and_true, not_not]
  rfl
theorem word_matrix_row_inr_eq_zero (an : LogarithmConvergenceBounds₂) (k0 : K0) (sk : LeadingTermCalculusVariant) (ζ) (w) (h : w ∈ L.W) (l k) (b : l.1 = .inr o) : L.A ζ w l k = 0 := by
  obtain ⟨O, u, v⟩ := exists_open_constantCoeff_character_eq_one L
  have g := (k0 p Y).2.2.1 w
  have n : ∀ j, HasGeometricDecay fun q => coeff j (L.c ζ k q : ℂ_[p]⟦X⟧) := fun j => mem_evS_of_unipotent an u (Pl_coeff_twisted_cocycle (L.cocycleIdentity₂ ζ k) (v ζ) j ((L.con ζ _).2 k))
  have m' : ∀ j, HasGeometricDecay fun q => coeff j (L.ch ζ q - 1 : ℂ_[p]⟦X⟧) := fun j => mem_evS_of_unipotent an u (Pl_coeff_twisted_cocycle (ch := L.ch ζ) (fun x y => by rw [map_mul]; ring) (v ζ) j ((L.con ζ _).1.sub continuous_const))
  have e : ∀ j, (fun q => coeff j (L.ch ζ q : ℂ_[p]⟦X⟧)) = (fun q => coeff j (L.ch ζ q - 1 : ℂ_[p]⟦X⟧)) + coeff j (1 : ℂ_[p]⟦X⟧) • 1 := fun j => funext fun q => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, map_sub, sub_add_cancel]
  have o1 : ∀ s : ℂ_[p], HasGeometricDecay (s • 1 : Y.F) := fun s => (evS Y).smul_mem s (hasGeometricDecay_one an)
  have z := cf_twisted_cocycle an g (ch := L.ch ζ) (fun j => e j ▸ (evS Y).add_mem (m' j) (o1 _)) (by
    rw [e, (g.2.1 _ _ (m' 0) (o1 _)).1, (g.2.2.1 _ (o1 _)).2.2.1 (IsLocallyConstant.const (coeff 0 (1 : ℂ_[p]⟦X⟧) • (1 : ℂ_[p]))), add_zero]
    refine h ζ _ ((L.con ζ _).1.sub continuous_const) fun x y => ?_
    show _ = _ + constantCoeff (L.ch ζ x : ℂ_[p]⟦X⟧) * _
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one]; ring)
    (fun f a b => h 1 f a fun x y => by rw [b, show L.ch 1 x 0 = 1 from constantCoeff_character_one L x, one_mul]) (L.cocycleIdentity₂ ζ k) n
  have r := cocycle_relator_eq_sum (Y.z ∘ M.e ∘ .inl) (Y.z ∘ M.e ∘ .inr) (L.ch ζ) z fun i => (L.val ζ (.inr i)).1.trans (by simp)
  rw [← M.lop.1, show SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) M.x = 0 from ext fun j => (sk p Y M).2.2.2.2.2 w _ (n j), Finset.sum_eq_single o (fun i _ n => by
    rw [show L.ch ζ ((Y.z ∘ M.e ∘ .inl) i) = 1 from (L.val ζ (.inl i)).1.trans (by simp [n]), sub_self, zero_mul]) (by simp)] at r
  show SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) (M.z l) = 0
  rw [b]
  refine (mul_eq_zero.1 r.symm).resolve_left fun t => ?_
  rw [show L.ch ζ ((Y.z ∘ M.e ∘ .inl) o) = _ from (L.val ζ (.inl o)).1, if_pos rfl] at t
  have : coeff 1 ((ζ.1 : ℂ_[p]) • (1 + X) - 1 : ℂ_[p]⟦X⟧) = coeff 1 0 := congrArg _ t
  simp [coeff_one] at this
variable (M o) in
def irM (k : M.J o) : GeneratorFreeAlgebra₂ Y →ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℂ_[p] := FreeAlgebra.lift ℚ_[p] fun i => !![if M.e.symm i = .inl o then 1 else 0, if M.e.symm i = k.1 then 1 else 0; 0, 0]
theorem triangular_model_sum_smul (k : M.J o) (v : M.C.I → ℚ_[p]) : irM M o k (∑ i, v i • M.ι i) = !![algebraMap _ _ (v (.inl o)), algebraMap _ _ (v k.1); 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [irM, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one, -Fintype.sum_sum_type]
theorem triangular_model_generator_inl (k : M.J o) : irM M o k (M.ι (.inl o)) = !![1, 0; 0, 0] := by simp [irM, k.2.symm]
theorem triangular_model_ad_iterate (k : M.J o) {t s} (h : irM M o k t = !![0, s; 0, 0]) (n : ℕ) : irM M o k ((fun t => ⁅M.ι (.inl o), t⁆)^[n] t) = !![0, s; 0, 0] := by
  induction n with
  | zero => exact h
  | succ n i => rw [Function.iterate_succ_apply', Ring.lie_def, map_sub, map_mul, map_mul, i, triangular_model_generator_inl]; ext a b; fin_cases a <;> fin_cases b <;> simp
theorem irM_dw_iterate_lie (k : M.J o) (δ : Y.I → GeneratorFreeAlgebra₂ Y) {t s} (h0 : irM M o k t = !![0, 0; 0, 0]) (h : irM M o k (dw δ t) = !![0, s; 0, 0]) (n : ℕ) :
    irM M o k (dw δ ((fun t => ⁅M.ι (.inl o), t⁆)^[n] t)) = !![0, s; 0, 0] := by
  induction n with
  | zero => exact h
  | succ n i =>
    have z : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ_[p]) = 0 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
    simp only [Function.iterate_succ_apply', Ring.lie_def (M.ι _) (_^[n] t), map_sub, A.freeAlgebraDerivation_mul, map_add, map_mul, i, triangular_model_generator_inl, triangular_model_ad_iterate k h0, z, mul_zero, zero_mul]; ext a b; fin_cases a <;> fin_cases b <;> simp
theorem triangularModel_matrix_mem_irL (an : LogarithmConvergenceBounds₂) (k0 : K0) (sk : LeadingTermCalculusVariant) {A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧} (x : X ∈ A) (θ : A →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧) (ζ) (t : ∀ w l k, ∃ h : L.A 1 w l k ∈ A, θ ⟨_, h⟩ = L.A ζ w l k)
    (N : ℕ → ℕ) (s : StrictMono N) (δ : ℕ → Y.I → GeneratorFreeAlgebra₂ Y) (d : ∀ n, IsHomogeneousLeadingTerm₂ (N n) (δ n)) :
    ∃ n, (of fun l k => irM M o k (δ n (M.e l.1)) 0 1) ∈ irL (fun l : M.J o => l.1 = .inr o) A x θ (NonUnitalAlgebra.adjoin _ (L.A ζ '' L.W)) := by
  obtain ⟨O, u, v⟩ := exists_open_constantCoeff_character_eq_one L
  choose w sy using fun n => (d n).1
  obtain ⟨S, g, ne, f⟩ := exists_nontrivial_word_relation an k0 u 2 w
  have m : ∑ i ∈ S, g i • w i ∈ L.W := fun η h a b => f h (degreeBelow_two_of_cocycle b (v η) a)
  have ⟨n1, n2⟩ := Nat.find_spec ne
  have n3 := fun i => Nat.find_min ne (m := i)
  generalize Nat.find ne = n at n1 n2 n3
  have y : ∀ i l (k : M.J o) j, j < N i + 1 → ev (w i) (fun q => coeff j (L.c 1 k q : ℂ_[p]⟦X⟧)) (M.z l) = coeff j (X ^ N i * C (irM M o k (δ i (M.e l)) 0 1)) := fun i l k j a =>
    ev_coeff_generator_eq_triangular_lift (L.cocycleIdentity₂ 1 k) (constantCoeff_character_one L) (fun _ => (L.con 1 _).2 k) (fun i => by
      obtain ⟨i, rfl⟩ := M.e.surjective i
      refine (L.val 1 i).1.trans ?_
      rw [Equiv.symm_apply_apply]; split_ifs
      · simp; rfl
      · simp) (fun i => by
      obtain ⟨i, rfl⟩ := M.e.surjective i
      refine ((L.val 1 i).2 k).trans ?_
      rw [Equiv.symm_apply_apply]; split_ifs <;> simp) (sy i) (d i) _ j a
  choose h e using t (∑ i ∈ S, g i • w i)
  have c : algebraMap ℚ_[p] ℂ_[p] (g n) ≠ 0 := by simpa using n2
  refine ⟨n, ?_⟩
  rw [← inv_smul_smul₀ c (of _)]
  refine SMulMemClass.smul_mem _ ⟨N n, of fun l k => ⟨_, h l k⟩, NonUnitalAlgebra.subset_adjoin _ ⟨_, m, Matrix.ext fun l k => (e l k).symm⟩,
    fun l k b => Subtype.ext (word_matrix_row_inr_eq_zero L an k0 sk 1 _ m l k b), fun l k => ?_⟩
  obtain ⟨r, r1, r2⟩ := B.exists_eq_X_pow_mul_of_coeff_eq (f := L.A 1 (∑ i ∈ S, g i • w i) l k) (g := C (algebraMap _ _ (g n) * irM M o k (δ n (M.e l)) 0 1)) (m := N n) fun j a => by
    show ev _ (fun q => coeff j (L.c 1 k q : ℂ_[p]⟦X⟧)) (M.z l) = _
    rw [word_eval_sum_smul, Finset.sum_apply, Finset.sum_eq_single_of_mem n n1 fun i b q => ?_, Pi.smul_apply, y n _ _ _ a, Algebra.smul_def, coeff_mul_C, coeff_mul_C, mul_left_comm]
    rcases lt_or_gt_of_ne q with q | q
    · rw [not_not.1 fun z => n3 i q ⟨b, z⟩, zero_smul]; rfl
    · have := s q
      rw [Pi.smul_apply, y i _ _ _ (by omega), coeff_mul_C, coeff_X_pow, if_neg (by omega), zero_mul, smul_zero]
  exact ⟨r, r1, r2.trans (by simp)⟩
theorem sum_elim_id_ne_iff {g : ℕ} {o : Fin g} {i : Fin g ⊕ Fin g} : i.elim id id ≠ o ↔ i ≠ .inl o ∧ i ≠ .inr o := by cases i <;> simp
theorem sum_swap_elim_id_id {g : ℕ} (i : Fin g ⊕ Fin g) : i.swap.elim id id = i.elim id id := by cases i <;> rfl
theorem exists_tv_eq_mul_swap {g : ℕ} (v : Fin g ⊕ Fin g → ℚ_[p]) (k) : ∃ e, e ≠ 0 ∧ ∀ i, tv v i k = e * v i * v k.swap :=
  let ⟨e, a, b⟩ := A.exists_J_mulVec_eq_mul_swap v k; ⟨e, a, fun i => by rw [tv, vecMulVec_apply, b]; ring⟩
theorem single_mem_of_row_ne_inr (S : NonUnitalSubalgebra ℂ_[p] (Matrix (M.J o) (M.J o) ℂ_[p]))
    (h : ∀ v : M.C.I → ℚ_[p], (∀ i, v i ≠ 0 → i.elim id id ≠ o) → (of fun i k => algebraMap _ _ (tv v i.1 k.1)) ∈ S)
    (h' : ∀ i k : M.J o, i.1 ≠ .inr o → k.1 = .inr o → ∃ B ∈ S, B i k ≠ 0) (i k : M.J o) (n : i.1 ≠ .inr o) : single i k 1 ∈ S := by
  have un : ∀ i k (c : ℂ_[p]), c ≠ 0 → single i k c ∈ S → ∀ d, single i k d ∈ S := fun i k c hc m d => by
    simpa [smul_single, hc] using SMulMemClass.smul_mem (d / c) m
  have a : ∀ i k : M.J o, i.1 ≠ .inr o → k.1.swap = i.1 → single i k (1 : ℂ_[p]) ∈ S := fun i k n e => by
    choose c hc q using exists_tv_eq_mul_swap (Pi.single i.1 (1 : ℚ_[p]))
    refine un i k (algebraMap _ _ (c k.1)) (by simpa using hc _) ?_ 1
    convert h (Pi.single i.1 1) fun j hj => (not_not.1 fun c => hj (Pi.single_eq_of_ne c _) : j = i.1) ▸ sum_elim_id_ne_iff.2 ⟨i.2, n⟩ using 1
    refine Matrix.ext fun j l => ?_
    rw [of_apply, q]
    by_cases x : i = j
    · subst x
      by_cases y : k = l
      · subst y
        rw [e]; simp
      · rw [Pi.single_eq_of_ne (i' := l.1.swap) fun z => y (Subtype.ext (Sum.swap_leftInverse.injective (e.trans z.symm)))]
        simp [y]
    · rw [Pi.single_eq_of_ne (i' := j.1) fun z => x (Subtype.ext z.symm)]
      simp [x]
  have b : ∀ i : M.J o, i.1 ≠ .inr o → single i i (1 : ℂ_[p]) ∈ S := fun i n => by
    have := sum_elim_id_ne_iff.1 ((sum_swap_elim_id_id i.1).trans_ne (sum_elim_id_ne_iff.2 ⟨i.2, n⟩))
    simpa using mul_mem (a i ⟨i.1.swap, this.1⟩ n (Sum.swap_swap _)) (a ⟨i.1.swap, this.1⟩ i this.2 rfl)
  have c : ∀ k : M.J o, k.1 ≠ .inr o → ∀ d, single i k d ∈ S := fun k n' => by
    have m := mul_mem (mul_mem (b i n) (h (fun i => if i.elim id id = o then 0 else 1) fun j hj z => hj (if_pos z))) (b k n')
    rw [single_mul_mul_single] at m
    refine un i k _ ?_ m
    obtain ⟨c, hc, q⟩ := exists_tv_eq_mul_swap (fun i : M.C.I => if i.elim id id = o then (0 : ℚ_[p]) else 1) k.1
    rw [of_apply, q, sum_swap_elim_id_id, if_neg (sum_elim_id_ne_iff.2 ⟨i.2, n⟩), if_neg (sum_elim_id_ne_iff.2 ⟨k.2, n'⟩)]
    simpa using hc
  by_cases e : k.1 = .inr o
  swap
  · exact c k e 1
  obtain ⟨B, m, z⟩ := h' i k n e
  refine un i k _ z ?_ 1
  have : single i i 1 * B = ∑ j, single i j (B i j) := by
    ext r s
    by_cases x : i = r <;> simp [Matrix.sum_apply, single_apply, mul_apply, x]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← sub_eq_iff_eq_add] at this
  exact this ▸ sub_mem (mul_mem (b i n) m) (sum_mem fun j t => c j (fun u => (Finset.mem_erase.1 t).1 (Subtype.ext (u.trans e.symm))) _)
theorem triangularModel_of_AN_K0_RP_SK1_N1_TL : LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → LeadingTermCalculusVariant → N1 → CentreChange → IR := by
  intro an k0 _ sk n1 tl p _ Y M
  obtain ⟨m, m1, -, o, η, η0, n1⟩ := n1 p Y M
  refine ⟨o, fun L ζ => ⟨word_matrix_row_inr_eq_zero L an k0 sk ζ, ?_⟩⟩
  obtain ⟨A, τ, t⟩ := tl p Y M o L
  replace t := t _ fun _ => Iff.rfl
  have x : (X : ℂ_[p]⟦X⟧) ∈ A := by
    obtain ⟨h, -⟩ := (t (M.z (.inl o)) 0).1 1
    have := sub_mem h A.one_mem
    simp only [(L.val 1 _).1] at this
    show MvPowerSeries.X () ∈ A
    simpa using this
  have ld := triangularModel_matrix_mem_irL L an k0 sk x (A.val.comp (τ ζ).toAlgHom) ζ fun w l k => let ⟨h, e⟩ := (t (M.z l) w).2.1 k 1; ⟨h, (e ζ).trans (by rw [mul_one]; rfl)⟩
  refine exists_ne_zero_smul_mem_of_single_mem _ A x (A.val.comp (τ ζ).toAlgHom) _ (Subtype.val_injective.comp (τ ζ).injective) ?_
  have z : ∀ v : M.C.I → ℚ_[p], (∀ i, v i ≠ 0 → i.elim id id ≠ o) → SurfaceGroupOuterActions.A.IsSupportedOffHandle o (tv v) := fun v h i k n => by
    obtain ⟨e, -, q⟩ := exists_tv_eq_mul_swap v k
    rw [q] at n
    exact ⟨h _ (right_ne_zero_of_mul (left_ne_zero_of_mul n)), sum_swap_elim_id_id k ▸ h _ (right_ne_zero_of_mul n)⟩
  have F : ∀ v : M.C.I → ℚ_[p], (∀ i, v i ≠ 0 → i.elim id id ≠ o) → ∀ n, ∃ δ, IsHomogeneousLeadingTerm₂ (m * (n + 1)) δ ∧ ∀ i ≠ .inr o, δ (M.e i) = (fun t => ⁅M.ι (.inl o), t⁆)^[m * (n + 1)] (∑ k, tv v i k • M.ι k) := fun v h n => by
    obtain ⟨δ, a, b, -⟩ := n1 1 (one_mem _) (fun _ _ => by simpa using η0.le) M.ι (fun i => by simp [one_apply, -Fintype.sum_sum_type]) (n + 1) (by omega) _ (SurfaceGroupOuterActions.A.tv_mem_sp v) (z v h)
    exact ⟨δ, a, fun i u => by simpa [one_apply, -Fintype.sum_sum_type] using b i u⟩
  have s : StrictMono fun n => m * (n + 1) := fun a b h => by simp only; nlinarith
  refine single_mem_of_row_ne_inr _ (fun v h => ?_) fun i k u e => ?_
  · choose δ a b using F v h
    obtain ⟨n, r⟩ := ld _ s δ a
    convert r using 1
    refine Matrix.ext fun l k => ?_
    by_cases q : l.1 = .inr o
    · rw [leading_matrix_row_eq_zero _ _ _ _ _ r l k q, of_apply, not_not.1 fun n => (sum_elim_id_ne_iff.1 (z v h _ _ n).1).2 q, map_zero]
    · rw [of_apply, of_apply, b n _ q, triangular_model_ad_iterate k (by rw [triangular_model_sum_smul, not_not.1 fun n => (sum_elim_id_ne_iff.1 (z v h _ _ n).2).1 rfl, map_zero])]; rfl
  have h : ∀ j, (Pi.single i.1 1 : M.C.I → ℚ_[p]) j ≠ 0 → j.elim id id ≠ o := fun j hj => (not_not.1 fun c => hj (Pi.single_eq_of_ne c _) : j = i.1) ▸ sum_elim_id_ne_iff.2 ⟨i.2, u⟩
  choose δ a b using F _ h
  let v : M.C.I → ℚ_[p] := fun j => if j = i.1.swap ∨ j = .inl o then 1 else 0
  obtain ⟨ν, n⟩ : ∃ ν : Y.I → GeneratorFreeAlgebra₂ Y, ∀ j, ν (M.e j) = ∑ k, tv v j k • M.ι k := ⟨fun j => ∑ k, tv v (M.e.symm j) k • M.ι k, fun j => by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨l, r⟩ := ld _ s _ fun l => zero_add (m * (l + 1)) ▸ (sk p Y M).2.2.2.1 _ _ _ _ ((sk p Y M).2.1 _ (SurfaceGroupOuterActions.A.tv_mem_sp v) ν n) (a l)
  refine ⟨_, r, ?_⟩
  choose c c0 q using exists_tv_eq_mul_swap v
  choose c' c0' q' using exists_tv_eq_mul_swap (Pi.single i.1 (1 : ℚ_[p]))
  have w := sum_elim_id_ne_iff.1 ((sum_swap_elim_id_id i.1).trans_ne (sum_elim_id_ne_iff.2 ⟨i.2, u⟩))
  have v1 : v i.1 = 0 := if_neg (by rintro (y | y); exacts [by rcases i with ⟨_ | _, _⟩ <;> simp at y, i.2 y])
  have v2 : v (.inr o) = 0 := if_neg (by rintro (y | y); exacts [w.2 y.symm, by simp at y])
  have y : ∑ k, tv (Pi.single i.1 (1 : ℚ_[p])) i.1 k • M.ι k = c' i.1.swap • M.ι i.1.swap := by
    rw [Finset.sum_eq_single i.1.swap (fun j _ y => by rw [q', Pi.single_eq_of_ne (i' := j.swap) fun e => y (by rw [← e, Sum.swap_swap]), mul_zero, zero_smul]) (by simp), q']; simp
  rw [of_apply, show ν (M.e i.1) = 0 by simp [n, q, v1], map_zero, sub_zero, b l _ u, irM_dw_iterate_lie k ν (s := algebraMap _ _ (c' i.1.swap * c (.inr o)))
    (by rw [triangular_model_sum_smul, not_not.1 fun n => (sum_elim_id_ne_iff.1 (z _ h _ _ n).2).1 rfl, not_not.1 fun n => (sum_elim_id_ne_iff.1 (z _ h _ _ n).2).2 e, map_zero])
    (by rw [y, map_smul, map_smul, show dw ν (M.ι _) = _ from SurfaceGroupOuterActions.A.dw_generator _ _, n, triangular_model_sum_smul, q, q, e]; ext a b; rw [Matrix.smul_apply]; fin_cases a <;> fin_cases b <;> simp [v2, v, Algebra.smul_def])]
  simp [c0, c0']
end ProPGrothendieck.SurfaceGroupOuterActions.K
