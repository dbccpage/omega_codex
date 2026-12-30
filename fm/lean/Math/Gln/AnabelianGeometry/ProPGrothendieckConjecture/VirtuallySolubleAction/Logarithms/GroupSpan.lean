import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module
section
variable (C : Type) [Field C] {K B B' : Type} [Group K] [Ring B] [Algebra C B] [Ring B'] [Algebra C B'] (ρ : K →* B)
def groupSpanSubalgebra : Subalgebra C B := (Submodule.span C (Set.range ρ)).toSubalgebra (Submodule.subset_span ⟨1, map_one ρ⟩) fun x y a b => by
  have := Submodule.mul_mem_mul a b
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact ⟨k * l, map_mul ρ k l⟩
theorem apply_mem_groupSpanSubalgebra (k : K) : ρ k ∈ groupSpanSubalgebra C ρ := Submodule.subset_span ⟨k, rfl⟩
def isNormalizingTriple (E F : B) : Prop := (∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) ∧ (∀ k, E * ρ k - ρ k * E ∈ groupSpanSubalgebra C ρ ∧ F * ρ k - ρ k * F ∈ groupSpanSubalgebra C ρ) ∧
  (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra C ρ ∧ (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ groupSpanSubalgebra C ρ
variable {C ρ} {P : Subalgebra C (B × B')} (fn : ∀ x, (0, x) ∈ P → x = 0)
theorem mem_submodule_of_mem_groupSpanSubalgebra {D : Submodule C B} (h : ∀ k, ρ k ∈ D) {x} (m : x ∈ groupSpanSubalgebra C ρ) : x ∈ D := (Submodule.span_le.2 (Set.range_subset_iff.2 h) : Submodule.span C (Set.range ρ) ≤ D) m
include fn
theorem snd_eq_of_pairs_mem {x : B} {y z : B'} (a : (x, y) ∈ P) (b : (x, z) ∈ P) : y = z := sub_eq_zero.1 (fn _ (by simpa using sub_mem a b))
theorem exists_monoidHom_pair_mem (h : ∀ k, ∃ y, (ρ k, y) ∈ P) : ∃ ρ' : K →* B', ∀ k, (ρ k, ρ' k) ∈ P := by
  choose r h using h
  exact ⟨⟨⟨r, snd_eq_of_pairs_mem fn (h 1) (by rw [map_one]; exact one_mem P)⟩, fun k l => snd_eq_of_pairs_mem fn (h _) (by rw [map_mul]; exact mul_mem (h k) (h l))⟩, h⟩
variable {ρ' : K →* B'} (h : ∀ k, (ρ k, ρ' k) ∈ P)
include h
theorem mem_groupSpanSubalgebra_of_pair_mem {x y} (m : x ∈ groupSpanSubalgebra C ρ) (a : (x, y) ∈ P) : y ∈ groupSpanSubalgebra C ρ' := by
  obtain ⟨z, ⟨b, c⟩, rfl⟩ := mem_submodule_of_mem_groupSpanSubalgebra (D := (P.toSubmodule ⊓ (groupSpanSubalgebra C ρ').toSubmodule.comap (LinearMap.snd C B B')).map (LinearMap.fst C B B')) (fun k => ⟨_, ⟨h k, apply_mem_groupSpanSubalgebra C ρ' k⟩, rfl⟩) m
  exact snd_eq_of_pairs_mem fn b a ▸ c
theorem isNilpotent_sub_one_of_pair_mem {c : K} (n : IsNilpotent (ρ c - 1)) : IsNilpotent (ρ' c - 1) := n.elim fun i e => ⟨i, fn _ (by rw [← e]; exact pow_mem (sub_mem (h c) (one_mem P)) i)⟩
theorem normalizingTriple_transfer_of_pairs_mem {E F E' F'} (o : isNormalizingTriple C ρ E F) (e : (E, E') ∈ P) (f : (F, F') ∈ P) : isNormalizingTriple C ρ' E' F' :=
  have g := sub_mem (mul_mem e f) (mul_mem f e)
  ⟨fun c m => isNilpotent_sub_one_of_pair_mem fn h (o.1 c m), fun k => ⟨mem_groupSpanSubalgebra_of_pair_mem fn h (o.2.1 k).1 (sub_mem (mul_mem e (h k)) (mul_mem (h k) e)), mem_groupSpanSubalgebra_of_pair_mem fn h (o.2.1 k).2 (sub_mem (mul_mem f (h k)) (mul_mem (h k) f))⟩,
    mem_groupSpanSubalgebra_of_pair_mem fn h o.2.2.1 (sub_mem (sub_mem (mul_mem g e) (mul_mem e g)) (nsmul_mem e 2)), mem_groupSpanSubalgebra_of_pair_mem fn h o.2.2.2 (add_mem (sub_mem (mul_mem g f) (mul_mem f g)) (nsmul_mem f 2))⟩
end
section
variable {C V V' : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup V'] [Module C V']
def intertwinedPairsInto (ι : V' →ₗ[C] V) : Subalgebra C (End C V × End C V') where
  carrier := {z | ∀ v, z.1 (ι v) = ι (z.2 v)}
  mul_mem' a b v := by simp [a _, b _]
  add_mem' a b v := by simp [a _, b _]
  algebraMap_mem' a v := by simp
def intertwinedPairsOutOf (π : V →ₗ[C] V') : Subalgebra C (End C V × End C V') where
  carrier := {z | ∀ v, π (z.1 v) = z.2 (π v)}
  mul_mem' a b v := by simp [a _, b _]
  add_mem' a b v := by simp [a _, b _]
  algebraMap_mem' a v := by simp
theorem eq_zero_of_zero_mem_intertwinedPairsInto {ι : V' →ₗ[C] V} (i : Function.Injective ι) (x) (m : (0, x) ∈ intertwinedPairsInto ι) : x = 0 := LinearMap.ext fun v => i (by simpa using (m v).symm)
theorem eq_zero_of_zero_pair_mem_intertwined_mkQ (S : Submodule C V) (x) (m : (0, x) ∈ intertwinedPairsOutOf S.mkQ) : x = 0 := LinearMap.ext fun v => by
  obtain ⟨v, rfl⟩ := S.mkQ_surjective v
  simpa using (m v).symm
theorem exists_pair_mem_intertwined_of_preserves_range {ι : V' →ₗ[C] V} (i : Function.Injective ι) {x : End C V} (h : ∀ v, ∃ w, x (ι v) = ι w) : ∃ y, (x, y) ∈ intertwinedPairsInto ι := by
  choose y h using h
  exact ⟨⟨⟨y, fun u v => i (by simp [← h])⟩, fun a v => i (by simp [← h])⟩, h⟩
theorem exists_mem_intertwinedPairsInto_subtype {S : Submodule C V} {x : End C V} (h : ∀ v ∈ S, x v ∈ S) : ∃ y, (x, y) ∈ intertwinedPairsInto S.subtype := ⟨x.restrict h, fun _ => rfl⟩
theorem exists_mem_intertwinedPairsOutOf_mkQ {S : Submodule C V} {x : End C V} (h : ∀ v ∈ S, x v ∈ S) : ∃ y, (x, y) ∈ intertwinedPairsOutOf S.mkQ := ⟨S.mapQ S x h, fun _ => rfl⟩
variable [IsAlgClosed C] [CharZero C] [FiniteDimensional C V] {K : Type} [Group K] {ρ : K →* End C V}
theorem exists_fixed_vector_of_unipotent₂ [Nontrivial V] (n : ∀ c, IsNilpotent (ρ c - 1)) : ∃ x ≠ 0, ∀ c, ρ c x = x := by
  obtain ⟨M, -, m⟩ := exists_minimal_le_of_wellFoundedLT (fun M : Submodule C V => M ≠ ⊥ ∧ ∀ g, ∀ x ∈ M, ρ g x ∈ M) ⊤ ⟨top_ne_bot, fun _ _ _ => trivial⟩
  obtain ⟨x, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.1.1
  have fn := eq_zero_of_zero_mem_intertwinedPairsInto M.injective_subtype
  obtain ⟨r, h⟩ := exists_monoidHom_pair_mem fn fun k => exists_mem_intertwinedPairsInto_subtype (m.1.2 k)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have t := auxiliaryStatement_holds₃ 2 C PUnit M 1 (groupSpanSubalgebra C r) (fun _ => ⟨0, rfl⟩) (fun _ _ o => by simpa using o) fun W s => (em _).imp_right fun o => eq_top_iff.2 fun y _ => by
    obtain ⟨z, c, d⟩ := m.2 (y := W.map M.subtype) ⟨fun q => o (Submodule.map_injective_of_injective M.injective_subtype (q.trans (Submodule.map_bot _).symm)), by
      rintro g _ ⟨z, c, rfl⟩
      exact ⟨_, (s z c).1 _ (apply_mem_groupSpanSubalgebra C r g), (h g z).symm⟩⟩ (Submodule.map_subtype_le _ _) y.2
    exact Subtype.ext d ▸ c
  have z : ∀ c, LinearMap.trace C M (r c - 1) = 0 := fun c => (LinearMap.isNilpotent_trace_of_isNilpotent (isNilpotent_sub_one_of_pair_mem fn h (n c))).eq_zero
  refine ⟨x, b, fun c => (h c ⟨x, a⟩).trans (congrArg M.subtype (show r c ⟨x, a⟩ = ⟨x, a⟩ from sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff C _).1 fun φ => ?_)))⟩
  have := mem_submodule_of_mem_groupSpanSubalgebra (D := LinearMap.ker (LinearMap.trace C M ∘ₗ LinearMap.mulLeft C (r c - 1))) (fun k => by
    have := congrArg₂ (· - ·) (z (c * k)) (z k)
    simpa [sub_mul] using this) (t.ge (trivial : φ.smulRight ⟨x, a⟩ ∈ _))
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, show (r c - 1) * φ.smulRight ⟨x, a⟩ = φ.smulRight (r c ⟨x, a⟩ - ⟨x, a⟩) from LinearMap.ext fun _ => map_smul (r c - 1) _ _, LinearMap.trace_smulRight] at this
  exact this
theorem exists_common_eigenvector_of_commutator_unipotent [Nontrivial V] (n : ∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) : ∃ x ≠ 0, ∀ k, ∃ a : C, ρ k x = a • x := by
  obtain ⟨x, b, a⟩ := exists_fixed_vector_of_unipotent₂ (ρ := ρ.comp (commutator K).subtype) fun c => n c c.2
  let M : Submodule C V := ⨅ c : commutator K, LinearMap.eqLocus (ρ c) 1
  have mm : ∀ y, y ∈ M ↔ ∀ c : commutator K, ρ c y = y := fun y => Submodule.mem_iInf _
  obtain ⟨r, h⟩ := exists_monoidHom_pair_mem (ρ := ρ) (eq_zero_of_zero_mem_intertwinedPairsInto M.injective_subtype) fun k => exists_mem_intertwinedPairsInto_subtype fun y m => (mm _).2 fun c => by
    have := congrArg (ρ k) ((mm _).1 m ⟨_, (inferInstance : (commutator K).Normal).conj_mem' _ c.2 k⟩)
    simpa [← End.mul_apply, ← map_mul, mul_assoc] using this
  obtain ⟨y, -, y0, e⟩ := exists_common_eigenvector_of_commute₄ (W := ⊤) r (fun g k => LinearMap.ext fun y => Subtype.ext <| by
    have := congrArg (ρ (k * g)) ((mm _).1 y.2 ⟨_, Subgroup.commutator_mem_commutator (trivial : g⁻¹ ∈ ⊤) (trivial : k⁻¹ ∈ ⊤)⟩)
    rw [← map_mul, ← map_mul]
    refine (h _ y).symm.trans (.trans ?_ (this.trans (h _ y)))
    simp [← End.mul_apply, ← map_mul, mul_assoc, commutatorElement_def]) (fun o => b (congrArg Subtype.val (o.le (trivial : (⟨x, (mm _).2 a⟩ : M) ∈ ⊤)))) fun _ _ _ => trivial
  exact ⟨y, fun o => y0 (Subtype.ext o), fun k => (e k).imp fun _ o => (h k y).trans (congrArg Subtype.val o)⟩
omit [IsAlgClosed C] in
theorem lie_weight_space_stable_of_normalizer (A : Subalgebra C (End C V)) (χ : A → C) {E : End C V} (n : ∀ a ∈ A, E * a - a * E ∈ A) {v : V} (h : ∀ a : A, a.1 v = χ a • v) (a : A) : a.1 (E v) = χ a • E v := by
  let := LieRing.ofAssociativeRing (A := End C V)
  let A' := lieSubalgebraOfSubalgebra C _ A
  let L := A'.normalizer
  let I : LieIdeal C L := { A.toSubmodule.comap L.toSubmodule.subtype with lie_mem := fun {x y} m => (A'.mem_normalizer_iff x.1).1 x.2 y.1 m }
  exact (LieModule.mem_weightSpace _ _).1 ((LieModule.weightSpaceOfIsLieTower C V (L := L) (A := I) fun y => χ ⟨y.1.1, y.2⟩).lie_mem (x := ⟨E, (A'.mem_normalizer_iff E).2 n⟩)
    ((LieModule.mem_weightSpace _ _).2 fun y => h ⟨y.1.1, y.2⟩)) ⟨⟨a.1, A'.le_normalizer a.2⟩, a.2⟩
omit [IsAlgClosed C] in
theorem eigenvalue_int_of_triple_mod_scalars (s2 : S2) {E F : End C V} {α β μ : C} (e : (E * F - F * E) * E - E * (E * F - F * E) - 2 • E = α • 1) (f : (E * F - F * E) * F - F * (E * F - F * E) + 2 • F = β • 1)
    (h : End.HasEigenvalue (E * F - F * E) μ) : ∃ a : ℤ, μ = a := by
  let b := finBasis C V
  let Φ := LinearMap.toMatrixAlgEquiv b
  obtain ⟨w, q, -⟩ := s2 C _ (Φ (E + (α / 2) • 1)) (Φ (F - (β / 2) • 1)) (Φ (E * F - F * E)) (by
    simp only [← map_mul, ← map_sub]; congr 1; simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module) (by
    simp only [← map_mul, ← map_sub, ← map_nsmul]; congr 1
    generalize E * F - F * E = H at *
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; linear_combination (norm := module) e) (by
    simp only [← map_mul, ← map_sub, ← map_nsmul, ← map_neg]; congr 1
    generalize E * F - F * E = H at *
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; linear_combination (norm := module) f)
  rw [End.hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix _ b] at h
  have : Polynomial.IsRoot _ μ := q ▸ h
  simp only [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at this
  exact this.elim fun i o => ⟨_, o.2⟩
end
theorem eigenvalue_int_of_isNormalizingTriple (s2 : S2) {C K : Type} [Field C] [IsAlgClosed C] [CharZero C] [Group K] (μ : C) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : K →* End C V) (E F : End C V),
    finrank C V = n → isNormalizingTriple C ρ E F → End.HasEigenvalue (E * F - F * E) μ → ∃ a : ℤ, μ = a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro V _ _ _ ρ E F rfl o h
  obtain ⟨v, hv, v0⟩ := h.exists_hasEigenvector
  rw [End.mem_eigenspace_iff] at hv
  have : Nontrivial V := ⟨⟨v, 0, v0⟩⟩
  obtain ⟨x, x0, e⟩ := exists_common_eigenvector_of_commutator_unipotent o.1
  choose χ e using fun a : groupSpanSubalgebra C ρ => Submodule.mem_span_singleton.1 (mem_submodule_of_mem_groupSpanSubalgebra (D := (C ∙ x).comap (LinearMap.applyₗ x)) (fun k => (e k).elim fun c q => Submodule.mem_span_singleton.2 ⟨c, q.symm⟩) a.2)
  let S : Submodule C V := ⨅ a : groupSpanSubalgebra C ρ, LinearMap.eqLocus a.1 (χ a • 1)
  have mm : ∀ y, y ∈ S ↔ ∀ a : groupSpanSubalgebra C ρ, a.1 y = χ a • y := fun y => Submodule.mem_iInf _
  have st : ∀ T : End C V, (∀ k, T * ρ k - ρ k * T ∈ groupSpanSubalgebra C ρ) → ∀ y ∈ S, T y ∈ S := fun T t y m => (mm _).2 (lie_weight_space_stable_of_normalizer _ χ (fun a q =>
    mem_submodule_of_mem_groupSpanSubalgebra (D := (groupSpanSubalgebra C ρ).toSubmodule.comap (LinearMap.mulLeft C T - LinearMap.mulRight C T)) t q) ((mm _).1 m))
  have sE := st E fun k => (o.2.1 k).1
  have sF := st F fun k => (o.2.1 k).2
  have sK : ∀ k, ∀ y ∈ S, ρ k y ∈ S := fun k y m => ((mm _).1 m ⟨_, apply_mem_groupSpanSubalgebra C ρ k⟩).symm ▸ S.smul_mem _ m
  by_cases m : v ∈ S
  · obtain ⟨E', e'⟩ := exists_mem_intertwinedPairsInto_subtype sE
    obtain ⟨F', f'⟩ := exists_mem_intertwinedPairsInto_subtype sF
    have g := sub_mem (mul_mem e' f') (mul_mem f' e')
    exact eigenvalue_int_of_triple_mod_scalars s2 (LinearMap.ext fun y => Subtype.ext ((sub_mem (sub_mem (mul_mem g e') (mul_mem e' g)) (nsmul_mem e' 2) y).symm.trans ((mm _).1 y.2 ⟨_, o.2.2.1⟩)))
      (LinearMap.ext fun y => Subtype.ext ((add_mem (sub_mem (mul_mem g f') (mul_mem f' g)) (nsmul_mem f' 2) y).symm.trans ((mm _).1 y.2 ⟨_, o.2.2.2⟩)))
      (End.hasEigenvalue_of_hasEigenvector (x := ⟨v, m⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext ((g _).symm.trans hv)), fun q => v0 (congrArg Subtype.val q)⟩)
  · obtain ⟨E', e'⟩ := exists_mem_intertwinedPairsOutOf_mkQ sE
    obtain ⟨F', f'⟩ := exists_mem_intertwinedPairsOutOf_mkQ sF
    obtain ⟨r, q⟩ := exists_monoidHom_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ S) fun k => exists_mem_intertwinedPairsOutOf_mkQ (sK k)
    have := Submodule.nontrivial_iff_ne_bot.2 (show S ≠ ⊥ from fun z => x0 (z.le ((mm x).2 fun a => (e a).symm)))
    exact ih _ (by have := S.finrank_quotient_add_finrank; have := finrank_pos (R := C) (M := S); omega) _ r E' F' rfl (normalizingTriple_transfer_of_pairs_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ S) q o e' f')
      (End.hasEigenvalue_of_hasEigenvector (x := S.mkQ v) ⟨End.mem_eigenspace_iff.2 ((sub_mem (mul_mem e' f') (mul_mem f' e') v).symm.trans ((congrArg _ hv).trans (map_smul _ _ _))), fun z => m ((Submodule.Quotient.mk_eq_zero S).1 z)⟩)
theorem trace_sq_int_of_isNormalizingTriple (s2 : S2) {C K V : Type} [Field C] [IsAlgClosed C] [CharZero C] [Group K] [AddCommGroup V] [Module C V] [FiniteDimensional C V] {ρ : K →* End C V} {E F : End C V}
    (o : isNormalizingTriple C ρ E F) : ∃ a : ℤ, LinearMap.trace C V ((E * F - F * E) ^ 2) = a := by
  classical
  rw [LinearMap.trace_eq_matrix_trace C (finBasis C V), Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  refine Exists.imp (fun _ => Eq.symm) (Subring.multiset_sum_mem (Int.castRingHom C).range _ fun μ m => ?_)
  have := End.hasEigenvalue_iff_mem_spectrum.1 ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots m))
  rw [spectrum.map_pow_of_pos _ two_pos] at this
  obtain ⟨l, h, rfl⟩ := this
  obtain ⟨a, rfl⟩ := eigenvalue_int_of_isNormalizingTriple s2 l _ V ρ E F rfl o (End.hasEigenvalue_iff_mem_spectrum.2 h)
  exact ⟨a ^ 2, by simp⟩
end ProPGrothendieck.VirtuallySolubleAction
