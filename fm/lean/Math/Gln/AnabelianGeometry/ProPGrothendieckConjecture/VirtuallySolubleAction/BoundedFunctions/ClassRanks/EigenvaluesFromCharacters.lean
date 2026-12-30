import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.KillingDirection

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MonoidAlgebra Function Module Submodule MatrixRepresentation
open scoped Classical
variable {Γ C E E' W ι : Type} [Monoid Γ] [Field C] [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] [AddCommGroup W] [Module C W] [Fintype ι]
theorem trace_eq_add_of_exact₃ [FiniteDimensional C E] {i : W →ₗ[C] E} {π : E →ₗ[C] E'} (a : Injective i) (b : Surjective π) (x : ∀ v, π v = 0 ↔ v ∈ LinearMap.range i) {g f h} (u : f ∘ₗ i = i ∘ₗ g) (v : π ∘ₗ f = h ∘ₗ π) :
    LinearMap.trace C E f = LinearMap.trace C W g + LinearMap.trace C E' h := by
  have := FiniteDimensional.of_injective i a
  have := Module.Finite.of_surjective π b
  obtain ⟨r, k⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 a)
  obtain ⟨s, l⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 b)
  replace k : ∀ w, r (i w) = w := LinearMap.congr_fun k
  replace l : ∀ w, π (s w) = w := LinearMap.congr_fun l
  replace u : ∀ w, f (i w) = i (g w) := LinearMap.congr_fun u
  have : f = i ∘ₗ (r ∘ₗ (f - s ∘ₗ h ∘ₗ π)) + s ∘ₗ (h ∘ₗ π) := LinearMap.ext fun y => by
    obtain ⟨w, e⟩ := (x (f y - s (h (π y)))).1 (by rw [map_sub, l, sub_eq_zero]; exact LinearMap.congr_fun v y)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, ← e, k]
    simp [e]
  rw [this, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (h ∘ₗ π)]
  congr 2 <;> ext y <;> simp [k, l, u, fun y => (x (i y)).2 ⟨y, rfl⟩]
theorem burnside_mem_subalgebra_of_irreducible [IsAlgClosed C] [FiniteDimensional C E] [Nontrivial E] (A : Subalgebra C (End C E)) (h : ∀ T : Submodule C E, (∀ a ∈ A, ∀ x ∈ T, a x ∈ T) → T = ⊥ ∨ T = ⊤) (f) : f ∈ A := by
  have : IsSimpleModule A E := { eq_bot_or_eq_top := fun T => (h (T.restrictScalars C) fun a m _ o => T.smul_mem ⟨a, m⟩ o).imp (by simp) (by simp) }
  have : Module.Finite (End A E) E := .of_restrictScalars_finite C _ _
  obtain ⟨a, e⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := E) ⟨f.toAddHom, fun u x => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed C).2 u
    exact map_smul f c x⟩
  exact (LinearMap.ext fun x => (DFunLike.congr_fun e x :) : a.1 = f) ▸ a.2
variable (a : Γ →* End C E)
def isStableSubmodule₂ (S : Submodule C E) : Prop := ∀ g, ∀ c ∈ S, a g c ∈ S
def isSimpleStableStep (S' S : Submodule C E) : Prop := isStableSubmodule₂ a S' ∧ isStableSubmodule₂ a S ∧ S' < S ∧ ∀ T, isStableSubmodule₂ a T → S' < T → T ≤ S → T = S
def t0t (S : Submodule C E) (g : Γ) : C := if h : isStableSubmodule₂ a S then LinearMap.trace C S ((a g).restrict (h g)) else 0
def actsIntoSubmodule (S' S : Submodule C E) (b : C[Γ]) : Prop := ∀ c ∈ S, lift C _ Γ a b c ∈ S'
variable {a} {S' S : Submodule C E}
theorem isStableSubmodule₂.k (h : isStableSubmodule₂ a S) (b) : actsIntoSubmodule a S S b := fun c m => by
  induction b using induction_linear with
  | single g => simpa using S.smul_mem _ (h g c m)
  | _ => simp_all [add_mem]
theorem t0_q [FiniteDimensional C S] (s' : isStableSubmodule₂ a S') (s : isStableSubmodule₂ a S) (l : S' ≤ S) {π : S →ₗ[C] E'} (b : Surjective π) (x : ∀ v, π v = 0 ↔ v.1 ∈ S') {g} {h : End C E'} (v : ∀ c, π ⟨_, s g c.1 c.2⟩ = h (π c)) :
    LinearMap.trace C E' h = (t0t a S - t0t a S') g := by
  simp only [Pi.sub_apply, t0t, dif_pos s, dif_pos s']
  rw [trace_eq_add_of_exact₃ (inclusion_injective l) b (by simpa [range_inclusion] using x) (g := (a g).restrict (s' g)) rfl (LinearMap.ext v), add_sub_cancel_left]
theorem t0_t1 [FiniteDimensional C S] (s : isStableSubmodule₂ a S) : t0t a S 1 = finrank C S := by
  rw [t0t, dif_pos s, ← LinearMap.trace_one]; congr; ext; simp
theorem t0_q2 {a' : Γ →* End C E'} {T : Submodule C E'} [FiniteDimensional C S] [FiniteDimensional C T] (s' : isStableSubmodule₂ a S') (s : isStableSubmodule₂ a S) (l : S' ≤ S) (t : isStableSubmodule₂ a' T) (f : E →ₗ[C] E') (e : ∀ g c, f (a g c) = a' g (f c))
    (x : ∀ c ∈ S, f c ∈ T ↔ c ∈ S') : isStableSubmodule₂ a' (T ⊔ S.map f) ∧ t0t a' (T ⊔ S.map f) - t0t a' T = t0t a S - t0t a S' := by
  have u : isStableSubmodule₂ a' (T ⊔ S.map f) := fun g => (sup_le (fun c m => mem_sup_left (t g c m)) (by rintro _ ⟨c, m, rfl⟩; exact mem_sup_right ⟨_, s g c m, e g c⟩) : _ ≤ comap (a' g) (T ⊔ S.map f))
  refine ⟨u, funext fun g => ?_⟩
  let h := mapQ (T.submoduleOf (T ⊔ S.map f)) (T.submoduleOf (T ⊔ S.map f)) ((a' g).restrict (u g)) fun c m => t g _ m
  refine (t0_q t u le_sup_left (mkQ_surjective _) (fun v => Quotient.mk_eq_zero (T.submoduleOf _)) (h := h) fun _ => rfl).symm.trans
    (t0_q s' s l (π := mkQ _ ∘ₗ f.restrict (q := T ⊔ S.map f) fun c m => mem_sup_right (mem_map_of_mem m)) ((mkQ_surjective _).forall.2 fun ⟨v, m⟩ => ?_) (fun v => (Quotient.mk_eq_zero (T.submoduleOf _)).trans (x _ v.2)) fun c => congrArg (mkQ _) (Subtype.ext (e g c)))
  obtain ⟨y, o, _, ⟨c, m', rfl⟩, rfl⟩ := mem_sup.1 m
  exact ⟨⟨c, m'⟩, (Submodule.Quotient.eq _).2 (show f c - (y + f c) ∈ T by simpa using o)⟩
variable [IsAlgClosed C] [FiniteDimensional C S]
theorem t0_p1 (h : isSimpleStableStep a S' S) : ∃ ρ : MatrixRepresentation Γ C, ρ.IsAbsolutelyIrreducible₂ ∧ ρ.ch = t0t a S - t0t a S' ∧ ∀ b, ρ.ev (.id C) b = 0 ↔ actsIntoSubmodule a S' S b := by
  let q : Γ →* End C (S ⧸ S'.submoduleOf S) := ⟨⟨fun g => mapQ _ _ ((a g).restrict (h.2.1 g)) fun c m => h.1 g _ m, linearMap_qext _ (LinearMap.ext fun c => congrArg (mkQ _) (Subtype.ext (by simp)))⟩,
    fun _ _ => linearMap_qext _ (LinearMap.ext fun c => congrArg (mkQ _) (Subtype.ext (by simp)))⟩
  let φ := LinearMap.toMatrixAlgEquiv (finBasis C (S ⧸ S'.submoduleOf S))
  let ρ : MatrixRepresentation Γ C := ⟨_, φ.toMonoidHom.comp q⟩
  have e : ∀ b, ρ.ev (.id C) b = φ (lift C _ Γ q b) := fun b => by
    induction b using induction_linear with
    | single => rw [ev_s, lift_single, map_smul]; rfl
    | _ => simp_all only [map_zero, map_add]
  have k : ∀ b c, lift C _ Γ q b (mkQ _ c) = mkQ _ ⟨_, h.2.1.k b c.1 c.2⟩ := fun b c => by
    induction b using induction_linear with
    | zero => simp only [map_zero]; rfl
    | add _ _ u v => simp only [map_add, LinearMap.add_apply, u, v]; rfl
    | single => simp only [lift_single]; rfl
  have : Nontrivial (S ⧸ S'.submoduleOf S) := Quotient.nontrivial_iff.2 fun o => h.2.2.1.not_ge fun c m => o.ge (x := ⟨c, m⟩) trivial
  refine ⟨ρ, ⟨finrank_pos.ne', φ.surjective.forall.2 fun f => (burnside_mem_subalgebra_of_irreducible (lift C _ Γ q).range (fun T t => ?_) f).imp fun b o => (e b).trans (congrArg φ o)⟩, funext fun g => ?_, fun b => ?_⟩
  · have l : S' ≤ (T.comap (mkQ _)).map S.subtype := fun c m => ⟨⟨c, h.2.2.1.le m⟩, mem_comap.2 (Set.mem_of_eq_of_mem ((Quotient.mk_eq_zero _).2 m) T.zero_mem), rfl⟩
    refine l.eq_or_lt.imp (fun o => eq_bot_iff.2 ((mkQ_surjective _).forall.2 fun c m => (Quotient.mk_eq_zero _).2 (o.ge ⟨c, m, rfl⟩))) fun o => eq_top_iff.2 ((mkQ_surjective _).forall.2 fun c _ => ?_)
    obtain ⟨d, m, e⟩ := (h.2.2.2 _ (by rintro g _ ⟨c, m, rfl⟩; exact ⟨⟨_, h.2.1 g _ c.2⟩, t (q g) ⟨_, lift_of q g⟩ _ m, rfl⟩) o (map_subtype_le _ _)).ge c.2
    exact Subtype.ext e ▸ m
  · exact (LinearMap.trace_eq_matrix_trace C _ (q g)).symm.trans (t0_q h.1 h.2.1 h.2.2.1.le (mkQ_surjective (S'.submoduleOf S)) (fun v => Quotient.mk_eq_zero (S'.submoduleOf S)) fun _ => rfl)
  · rw [e, map_eq_zero_iff _ φ.injective, LinearMap.ext_iff, (mkQ_surjective _).forall]
    simp only [k]
    exact ⟨fun o c m => (Quotient.mk_eq_zero (S'.submoduleOf S)).1 (o ⟨c, m⟩), fun o c => (Quotient.mk_eq_zero _).2 (o _ c.2)⟩
theorem t0_p2 (s' : isStableSubmodule₂ a S') (s : isStableSubmodule₂ a S) (l : S' ≤ S) : ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ C), (∀ j, (ρ j).IsAbsolutelyIrreducible₂ ∧ ∃ T' T, S' ≤ T' ∧ T ≤ S ∧ isSimpleStableStep a T' T ∧ (ρ j).ch = t0t a T - t0t a T') ∧
    t0t a S - t0t a S' = ∑ j, (ρ j).ch ∧ ∀ b, (∀ j, (ρ j).ev (.id C) b = 0) → ∀ n ≥ finrank C S, actsIntoSubmodule a S' S (b ^ n) := by
  induction r : finrank C S using Nat.strong_induction_on generalizing S with | _ r ih
  subst r
  obtain rfl | l := l.eq_or_lt
  · exact ⟨Empty, inferInstance, Empty.elim, by simp, by simp, fun _ _ _ _ => s.k _⟩
  obtain ⟨T, t, m⟩ := (measure fun T : Submodule C E => finrank C S - finrank C T).wf.has_min {T | isStableSubmodule₂ a T ∧ S' ≤ T ∧ T < S} ⟨S', s', le_rfl, l⟩
  have p : isSimpleStableStep a T S := ⟨t.1, s, t.2.2, fun T' s u v => by_contra fun n => m T' ⟨s, t.2.1.trans u.le, v.lt_of_ne n⟩ (by
    have := finiteDimensional_of_le v
    exact Nat.sub_lt_sub_left (finrank_lt_finrank_of_lt t.2.2) (finrank_lt_finrank_of_lt u))⟩
  have := finiteDimensional_of_le t.2.2.le
  have lt := finrank_lt_finrank_of_lt t.2.2
  obtain ⟨ι, _, ρ, h1, h2, h3⟩ := ih _ lt t.1 t.2.1 rfl
  obtain ⟨σ, k1, k2, k3⟩ := t0_p1 p
  refine ⟨Option ι, inferInstance, fun o => o.elim σ ρ, Option.rec ⟨k1, T, S, t.2.1, le_rfl, p, k2⟩ fun j => ⟨(h1 j).1, (h1 j).2.imp fun _ => .imp fun _ o => ⟨o.1, o.2.1.trans t.2.2.le, o.2.2⟩⟩, by simp [← h2, k2], fun b o n q c m => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (lt.trans_le q))
  rw [pow_succ, map_mul]
  exact h3 b (fun j => o (some j)) n (by omega) _ ((k3 b).1 (o none) c m)
theorem exists_irreducible_constituents (σ : MatrixRepresentation Γ C) : ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ C), (∀ j, (ρ j).IsAbsolutelyIrreducible₂) ∧ σ.ch = ∑ j, (ρ j).ch ∧ ∀ b, (∀ j, (ρ j).ev (.id C) b = 0) → IsNilpotent (σ.ev (.id C) b) := by
  let φ := Matrix.toLinAlgEquiv' (R := C) (n := Fin σ.d)
  have s' : isStableSubmodule₂ (φ.toMonoidHom.comp σ.r) ⊥ := fun g c m => by simp_all
  obtain ⟨ι, _, ρ, h1, h2, h3⟩ := t0_p2 (S := ⊤) s' (fun _ _ _ => trivial) bot_le
  have e : ∀ b, lift C _ Γ (φ.toMonoidHom.comp σ.r) b = φ (σ.ev (.id C) b) := fun b => by
    induction b using induction_linear with
    | single => rw [ev_s, lift_single, map_smul]; rfl
    | _ => simp_all only [map_zero, map_add]
  refine ⟨ι, inferInstance, ρ, fun j => (h1 j).1, funext fun g => ?_, fun b o => ⟨finrank C (⊤ : Submodule C (Fin σ.d → C)), φ.injective (LinearMap.ext fun c => by rw [← map_pow, ← e, map_zero]; exact h3 b o _ le_rfl c trivial)⟩⟩
  rw [← h2, ← t0_q (S := ⊤) s' (fun _ _ _ => trivial) bot_le (π := Submodule.subtype ⊤) (fun v => ⟨⟨v, trivial⟩, rfl⟩) (fun _ => .rfl) (h := φ (σ.r g)) fun _ => rfl]
  exact (Matrix.trace_toLin'_eq _).symm
variable [CharZero C]
omit [IsAlgClosed C] in
theorem t0_rad {ρ : ι → MatrixRepresentation Γ C} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) {x} (h : ∀ y, t0l (.id C) (∑ j, (ρ j).ch) (x * y) = 0) (j) : (ρ j).ev (.id C) x = 0 := by
  obtain ⟨b, u, v⟩ := t0_k1 I j
  obtain ⟨m, m0, e⟩ := t0_mu (ρ := ρ) C j
  refine Matrix.ext_iff_trace_mul_right.2 ((I j).2.forall.2 fun z => ?_)
  have := h (z * b)
  rw [semilinearExtension_sum, Finset.sum_congr rfl fun i _ => ?_, e ((ρ j).ev (.id C) x * (ρ j).ev (.id C) z).trace, smul_eq_zero_iff_right m0] at this
  · rw [this]; simp
  split_ifs with o
  · simp [o, tl, u]
  · simp [tl, v i o]
omit [IsAlgClosed C] [CharZero C] in
theorem matrixRepresentation_ev_aeval {R S : Type} [CommRing R] [CommRing S] (ρ : MatrixRepresentation Γ S) (f : R →+* S) (b) (q : Polynomial R) : ρ.ev f (q.aeval b) = (q.map f).aeval (ρ.ev f b) := by
  induction q using Polynomial.induction_on' with
  | add => simp_all
  | monomial => simp [Polynomial.aeval_monomial, ← Algebra.smul_def]
theorem isRoot_charpoly_of_character_eq_sum {R : Type} [CommRing R] {σ : MatrixRepresentation Γ C} {ρ : ι → MatrixRepresentation Γ C} (h : σ.ch = ∑ j, (ρ j).ch) (f : R →+* C) (b) {μ} (m : (σ.ev f b).charpoly.IsRoot μ) : ∃ j, ((ρ j).ev f b).charpoly.IsRoot μ := by
  obtain ⟨ι, _, τ, h1, h2, h3⟩ := exists_irreducible_constituents σ
  have a : ∀ (σ : MatrixRepresentation Γ C) q, σ.ev (.id C) (Polynomial.aeval (mapRingHom Γ f b) q) = q.aeval (σ.ev f b) := fun σ q => by rw [matrixRepresentation_ev_aeval, ev_map, Polynomial.map_id]; rfl
  have := h3 ((∏ j, ((ρ j).ev f b).charpoly).aeval (mapRingHom Γ f b)) (t0_rad h1 fun y => by
    rw [t0_tr (h2.symm.trans h)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, a, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp [Matrix.aeval_self_charpoly])
  by_contra! n
  refine spectrum.subset_polynomial_aeval _ (∏ j, ((ρ j).ev f b).charpoly) ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.2 m, rfl⟩ ?_
  rw [a] at this
  exact spectrum.mem_resolventSet_iff.2 (sub_eq_add_neg (G := Matrix _ _ C) .. ▸ this.neg.isUnit_add_left_of_commute ((IsUnit.mk0 _ (by simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff] using n)).map _) (Algebra.commutes ..).symm)
end ProPGrothendieck.VirtuallySolubleAction
