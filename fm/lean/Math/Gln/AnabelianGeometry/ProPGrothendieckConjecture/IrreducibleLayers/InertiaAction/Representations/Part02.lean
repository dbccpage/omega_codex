import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
section
variable {C W : Type} [Field C] [AddCommGroup W] [Module C W] (K : Submodule C W)
theorem exists_linear_restrict_end : ∃ A : End C W →ₗ[C] End C K, ∀ t : End C W, (∀ w ∈ K, t w ∈ K) → ∀ w, (A t w).1 = t w := by
  obtain ⟨r, e⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  exact ⟨LinearMap.llcomp C K W K r ∘ₗ LinearMap.lcomp C W K.subtype, fun t h w => congrArg Subtype.val (LinearMap.congr_fun e ⟨_, h w w.2⟩)⟩
theorem exists_linear_quotient_end : ∃ A : End C W →ₗ[C] End C (W ⧸ K), ∀ t : End C W, (∀ w ∈ K, t w ∈ K) → ∀ w, A t (K.mkQ w) = K.mkQ (t w) := by
  obtain ⟨r, e⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  refine ⟨LinearMap.llcomp C _ W _ K.mkQ ∘ₗ LinearMap.lcomp C W r, fun t h w => (Submodule.Quotient.eq K).2 ?_⟩
  exact map_sub t (r (K.mkQ w)) w ▸ h _ ((Submodule.Quotient.eq K).1 (LinearMap.congr_fun e (K.mkQ w)))
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {z : (End ℂ_[p] W)ˣ} {K : Submodule ℂ_[p] W}
theorem Tr_unique_of_Pz (h : IsSemisimplePoint ζ) {c c' d d' : X.F → W} (a : Tr ζ O c c') (b : Tr ζ O d d') (e : ∀ y ∈ O, c y = d y) : ∀ y ∈ O, c' y = d' y := fun y m =>
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
    rw [map_sub, a l y m, b l y m]
    exact sub_eq_zero.2 (point_apply_eq_of_eventuallyEq h ((eventually_action_mem_iff O).mono fun x o => congrArg l (e _ ((o y).2 m)))))
section
variable [Module.Finite ℂ_[p] Q] {A : End ℂ_[p] W →ₗ[ℂ_[p]] End ℂ_[p] Q} (a1 : A 1 = 1) (am : ∀ s t : End ℂ_[p] W, (∀ w ∈ K, s w ∈ K) → (∀ w ∈ K, t w ∈ K) → A (s * t) = A s * A t)
  (r : ∀ y ∈ O, ∀ w ∈ K, ρ y w ∈ K)
include a1 am r
theorem Rh_induced_end (h : IsAdmissibleRepresentation₂ O ρ) : IsAdmissibleRepresentation₂ O fun y => A (ρ y) := ⟨isAdmissibleFunction_map A h.1, (congrArg A h.2.1).trans a1, fun x a y b => (congrArg A (h.2.2 x a y b)).trans (am _ _ (r x a) (r y b))⟩
theorem exists_unit_Pr_induced_end (h : IsSemisimpleConjugatingPair ζ O ρ z) (z1 : ∀ w ∈ K, z.1 w ∈ K) (z2 : ∀ w ∈ K, z.inv w ∈ K) (s : (A z).IsSemisimple) : ∃ u : (End ℂ_[p] Q)ˣ, u.1 = A z ∧ IsSemisimpleConjugatingPair ζ O (fun y => A (ρ y)) u :=
  ⟨⟨A z, A z.inv, by rw [← am _ _ z1 z2, z.val_inv, a1], by rw [← am _ _ z2 z1, z.inv_val, a1]⟩, rfl, Rh_induced_end a1 am r h.1, s, fun l y m =>
    Eq.trans (congrArg l ((am (z.1 * ρ y) _ (fun w o => z1 (ρ y w) (r y m w o)) z2).trans (congrArg (· * A z.inv) (am _ _ z1 (r y m)))).symm) (isTransform_map A h.2.2 l y m)⟩
end
section
variable {A : End ℂ_[p] W →ₗ[ℂ_[p]] End ℂ_[p] K} (a : ∀ t : End ℂ_[p] W, (∀ w ∈ K, t w ∈ K) → ∀ w, (A t w).1 = t w)
include a
theorem induced_end_one_and_mul : A 1 = 1 ∧ ∀ s t : End ℂ_[p] W, (∀ w ∈ K, s w ∈ K) → (∀ w ∈ K, t w ∈ K) → A (s * t) = A s * A t :=
  ⟨LinearMap.ext fun w => Subtype.ext (a 1 (fun _ => id) w), fun s t b c => LinearMap.ext fun w => Subtype.ext (by
    rw [a (s * t) fun w o => b (t w) (c w o), End.mul_apply, End.mul_apply, a s b, a t c])⟩
theorem Si_of_minimal_finrank [Module.Finite ℂ_[p] W] (h : IsAdmissibleRepresentation₂ O ρ) (r : ∀ y ∈ O, ∀ w ∈ K, ρ y w ∈ K) (k0 : K ≠ ⊥)
    (m : ∀ O' ≤ O, ∀ T : Submodule ℂ_[p] W, T ≠ ⊥ → (∀ y ∈ O', ∀ w ∈ T, ρ y w ∈ T) → finrank ℂ_[p] K ≤ finrank ℂ_[p] T) : IsSimpleOnOpenSubgroups O fun y => A (ρ y) := by
  have q := Rh_induced_end (induced_end_one_and_mul a).1 (induced_end_one_and_mul a).2 r h
  have := Submodule.nontrivial_iff_ne_bot.2 k0
  refine ⟨this, q, fun O' l => span_eq_top_of_irreducible_monoid ⟨1, O'.one_mem, q.2.1⟩ ?_ fun T s => or_iff_not_imp_left.2 fun t => Submodule.eq_top_of_finrank_eq (T.finrank_le.antisymm ?_)⟩
  · rintro _ ⟨x, b, rfl⟩ _ ⟨y, c, rfl⟩
    exact ⟨x * y, mul_mem b c, q.2.2 x (l b) y (l c)⟩
  refine (m O' l (T.map K.subtype) (fun e => t (Submodule.map_injective_of_injective K.injective_subtype (e.trans (Submodule.map_bot _).symm))) ?_).trans_eq (Submodule.finrank_map_subtype_eq K T)
  rintro y b _ ⟨w, c, rfl⟩
  exact ⟨_, s _ ⟨y, b, rfl⟩ w c, a _ (r y (l b)) w⟩
end
theorem exists_nonzero_map_range_invariant [Module.Finite ℂ_[p] W] [Module.Finite ℂ_[p] Q] (pz : IsSemisimplePoint ζ) {σ : X.F → End ℂ_[p] Q} {u} (h : IsSemisimpleConjugatingPair ζ O ρ z) (k : IsSemisimpleConjugatingPair ζ O σ u) {i : Q →ₗ[ℂ_[p]] W} (i0 : i ≠ 0) (e : ∀ y ∈ O, i ∘ₗ σ y = ρ y ∘ₗ i) :
    ∃ φ : Q →ₗ[ℂ_[p]] W, φ ≠ 0 ∧ (∀ y ∈ O, ∀ w ∈ φ.range, ρ y w ∈ φ.range) ∧ (∀ w ∈ φ.range, z.1 w ∈ φ.range) ∧ ∀ w ∈ φ.range, z.inv w ∈ φ.range := by
  let H : Submodule ℂ_[p] (Q →ₗ[ℂ_[p]] W) := ⟨⟨⟨{φ | ∀ y ∈ O, φ ∘ₗ σ y = ρ y ∘ₗ φ}, fun a b y m => by rw [LinearMap.add_comp, LinearMap.comp_add, a y m, b y m]⟩, fun _ _ => by simp⟩,
    fun c _ a y m => by rw [LinearMap.smul_comp, LinearMap.comp_smul, a y m]⟩
  have : Nontrivial H := ⟨⟨i, e⟩, 0, fun o => i0 (congrArg Subtype.val o)⟩
  let T : End ℂ_[p] H := (LinearMap.llcomp _ Q W W z.inv ∘ₗ LinearMap.lcomp _ W u.1).restrict fun φ a y m => LinearMap.ext fun w => by
    have := LinearMap.congr_fun (Tr_unique_of_Pz pz (isTransform_map (LinearMap.llcomp _ Q Q W φ) k.2.2) (isTransform_map (LinearMap.lcomp _ W φ) h.2.2) a y m) (u.1 w)
    change φ (u.1 (σ y (u.inv (u.1 w)))) = z.1 (ρ y (z.inv (φ (u.1 w)))) at this
    show z.inv (φ (u.1 (σ y w))) = ρ y (z.inv (φ (u.1 w)))
    rw [unit_end_inv_apply_val] at this
    rw [this, unit_end_inv_apply_val]
  obtain ⟨c, a⟩ := End.exists_eigenvalue T
  obtain ⟨⟨φ, m⟩, b, n⟩ := a.exists_hasEigenvector
  replace b : ∀ w, z.inv (φ (u.1 w)) = c • φ w := LinearMap.congr_fun (congrArg Subtype.val (End.mem_eigenspace_iff.1 b))
  replace n : φ ≠ 0 := fun o => n (Subtype.ext o)
  have c0 : c ≠ 0 := fun o => n (LinearMap.ext fun w => by rw [← unit_end_val_apply_inv u w, ← unit_end_val_apply_inv z (φ _), b, o, zero_smul, map_zero]; rfl)
  refine ⟨φ, n, ?_, ?_, ?_⟩
  · rintro y o _ ⟨w, rfl⟩
    exact ⟨_, LinearMap.congr_fun (m y o) w⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨c⁻¹ • u.1 w, by rw [map_smul, ← unit_end_val_apply_inv z (φ (u.1 w)), b, map_smul, inv_smul_smul₀ c0]⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨c • u.inv w, by rw [map_smul, ← b, unit_end_val_apply_inv]⟩
theorem representationStatement_of_conjugatingPair (_ : K3) (_ : K4) (pk : ConjugatingPairFirstFacts) (v1 : V1) : SU := by
  classical
  intro p _ g n X O p2 ζ W _ _ pz ρ cf z h nt
  have := finite_of_module_finite_end h.1.1.1
  have dn := fun O' l => (((pk p g n X O p2 ζ W pz W ρ ρ h.1 h.1).2 z z h).2.2.1 O' l).1
  have ex : ∃ d, ∃ O' ≤ O, ∃ T : Submodule ℂ_[p] W, T ≠ ⊥ ∧ (∀ y ∈ O', ∀ w ∈ T, ρ y w ∈ T) ∧ finrank ℂ_[p] T = d := ⟨_, O, le_rfl, ⊤, top_ne_bot, fun _ _ _ _ => trivial, rfl⟩
  obtain ⟨O₁, l₁, K₁, n₁, r₁, d₁⟩ := Nat.find_spec ex
  have mn : ∀ O' ≤ O₁, ∀ T : Submodule ℂ_[p] W, T ≠ ⊥ → (∀ y ∈ O', ∀ w ∈ T, ρ y w ∈ T) → finrank ℂ_[p] K₁ ≤ finrank ℂ_[p] T := fun O' l T a b => d₁.trans_le (Nat.find_min' ex ⟨O', l.trans l₁, T, a, b, rfl⟩)
  obtain ⟨A₁, a₁⟩ := exists_linear_restrict_end K₁
  obtain ⟨O₂, l₂, u, k⟩ := (v1 p g n X O₁ p2 ζ K₁ pz _ cf (Si_of_minimal_finrank a₁ (dn O₁ l₁).1 r₁ n₁ mn)).1
  replace h := dn O₂ (l₂.trans l₁)
  obtain ⟨φ, n, r, z1, z2⟩ := exists_nonzero_map_range_invariant pz h k (i := K₁.subtype) (fun o => n₁ (K₁.range_subtype.symm.trans (LinearMap.range_eq_bot.2 o))) fun y m => LinearMap.ext (a₁ _ (r₁ y (l₂ m)))
  have f := φ.finrank_range_le
  replace n := mt LinearMap.range_eq_bot.1 n
  generalize φ.range = K at n r z1 z2 f
  obtain ⟨A, a⟩ := exists_linear_restrict_end K
  obtain ⟨B, b⟩ := exists_linear_quotient_end K
  have sq := h.2.1.minpoly_squarefree
  obtain ⟨u, e, q⟩ := exists_unit_Pr_induced_end (induced_end_one_and_mul a).1 (induced_end_one_and_mul a).2 r h z1 z2 (End.isSemisimple_of_squarefree_aeval_eq_zero sq (LinearMap.ext fun w => Subtype.ext
    ((map_aeval_of_intertwining₃ K.subtype (a _ z1) _ w).trans (by rw [minpoly.aeval]; rfl))))
  obtain ⟨t, e', q'⟩ := exists_unit_Pr_induced_end (A := B) (LinearMap.ext (K.mkQ_surjective.forall.2 (b 1 fun _ => id))) (fun s t c d => LinearMap.ext (K.mkQ_surjective.forall.2 fun w => by
    rw [b (s * t) fun w o => c (t w) (d w o), End.mul_apply, End.mul_apply, b t d, b s c])) r h z1 z2 (End.isSemisimple_of_squarefree_aeval_eq_zero sq (LinearMap.ext (K.mkQ_surjective.forall.2 fun w =>
    (map_aeval_of_intertwining₃ K.mkQ (fun w => (b _ z1 w).symm) _ w).symm.trans (by rw [minpoly.aeval]; rfl))))
  exact ⟨O₂, l₂.trans l₁, K, _, u, Si_of_minimal_finrank a h.1 r n fun O' l T c d => f.trans (mn O' (l.trans l₂) T c d), q, fun w => ⟨e ▸ a _ z1 w, fun y m => a _ (r y m) w⟩, _, t, q',
    fun w => ⟨e' ▸ b _ z1 w, fun y m => b _ (r y m) w⟩⟩
end ProPGrothendieck.IR.J2
