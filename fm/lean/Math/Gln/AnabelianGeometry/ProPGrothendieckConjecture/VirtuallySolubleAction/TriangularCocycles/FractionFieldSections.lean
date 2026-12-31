import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Uniqueness

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A P U S J : Type} [CommRing A] [TopologicalSpace A] [Group U] [TopologicalSpace U] {ev : P → A →+* ℂ_[p]} [Fintype S] [Fintype J] {r : S → ℕ} {o : S} {N : Set (U → U)}
abbrev pv (e : A →+* ℂ_[p]) (ρ : U → Matrix S S A) (x : U) : Matrix S S ℂ_[p] := (ρ x).map e
abbrev pc (e : A →+* ℂ_[p]) (θ : U →* A) : Pt p U := e.toMonoidHom.comp θ
structure TriangularFamily₂ (ev : P → A →+* ℂ_[p]) (ρ : U → Matrix S S A) (r : S → ℕ) (θ : S → U →* A) (x : J → U) : Prop where
  (rp : IsContinuousMatrixAction ρ) (tr : Tri r ρ) (dg : ∀ y T, ρ y T T = θ T y) (rq : ∀ T, IsRegularInEveryOrder (θ T ∘ x - 1)) (cd : 3 ≤ Fintype.card J) (dn : Dense (Subgroup.closure (Set.range x) : Set U))
  (gp : ∀ I : Ideal A, I.IsPrime → ∃ Ψ, RingHom.ker (ev Ψ) = I) (cv : ∀ Ψ, Continuous (ev Ψ)) (ex : ∀ a b, (∀ Ψ, ev Ψ a = ev Ψ b) → a = b)
def HasCocycleRelationMatrix (ev : P → A →+* ℂ_[p]) (ρ : U → Matrix S S A) (x : J → U) : Prop := ∃ (K : Type) (δ : Matrix K (J × S) A), (∀ w, δ *ᵥ w = 0 → ∃ b ∈ MatrixCocycles₃ ρ, (fun q => b (x q.1) q.2) = w) ∧ ∀ Ψ, ∀ b ∈ MatrixCocycles₃ (pv (ev Ψ) ρ), δ.map (ev Ψ) *ᵥ (fun q => b (x q.1) q.2) = 0
structure FractionFieldSection (ρ : U → Matrix S S A) (N : Set (U → U)) (o : S) (W : Submodule A (U → A)) (M : Submodule A (U → S → A)) : Prop where
  (bo : MatrixCoboundaries₂ ρ ≤ M) (zr : M ≤ MatrixCocycles₃ ρ) (w : ∀ b ∈ M, (b · o) ∈ W) (ij : ∀ b ∈ M, (b · o) = 0 → b ∈ MatrixCoboundaries₂ ρ) (st : ∀ b ∈ M, ∀ k ∈ N, b ∘ k ∈ M) (on : ∃ d ≠ (0 : A), ∀ c ∈ W, ∃ b ∈ M, (b · o) = d • c)
  (sa : ∀ a ≠ (0 : A), ∀ b ∈ MatrixCocycles₃ ρ, (b · o) ∈ W → a • b ∈ M → b ∈ M)
theorem comp_mem_vm {A C : Type} [CommRing A] [CommRing C] (e : A →+* C) {U S : Type} {M : Submodule A (U → S → A)} {b} (m : b ∈ M) : (e ∘ b ·) ∈ vm e M := subset_span ⟨b, m, rfl⟩
theorem specializedSpan_le_of_forall_mem {A C : Type} [CommRing A] [CommRing C] {e : A →+* C} {U S : Type} {M : Submodule A (U → S → A)} {P} (h : ∀ b ∈ M, (e ∘ b ·) ∈ P) : vm e M ≤ P := span_le.2 (Set.forall_mem_image.2 h)
theorem valueSpan_top {A C K : Type} [CommRing A] [Field C] [Fintype K] (e : A →+* C) : vs e (⊤ : Submodule A (K → A)) = ⊤ := top_unique fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ => smul_mem _ _ (by
  convert comp_mem_valueSpan e (mem_top (x := Pi.single i 1)) using 1; ext j; simp [Pi.single_apply])
theorem matrixCoboundaries_map_le_vm_of_field {A C U : Type} [CommRing A] [Field C] (e : A →+* C) (ρ : U → Matrix S S A) : MatrixCoboundaries₂ (fun x => (ρ x).map e) ≤ vm e (MatrixCoboundaries₂ ρ) := by
  rw [MatrixCoboundaries₂, ← Submodule.map_top, ← valueSpan_top e, map_le_iff_le_comap]
  exact span_le.2 (Set.forall_mem_image.2 fun a _ => subset_span ⟨_, ⟨a, rfl⟩, funext₂ fun x T => by simp [RingHom.map_mulVec, sub_mulVec]⟩)
variable [IsTopologicalRing A] [T2Space A] [IsDomain A] [IsNoetherianRing A] {ρ : U → Matrix S S A} {θ : S → U →* A} {x : J → U} (t : TriangularFamily₂ ev ρ r θ x) {W : Submodule A (U → A)} {M : Submodule A (U → S → A)}
include t
theorem TriangularFamily₂.ne {Ψ f} (k : RingHom.ker (ev Ψ) = Ideal.span {f}) (T) : ∃ i, ev Ψ (θ T (x i)) ≠ 1 :=
  have := Fintype.one_lt_card_iff_nontrivial.1 (show 1 < Fintype.card J by have := t.cd; omega); (exists_map_ne_zero_of_principal_ker (t.rq T) _ k).imp fun i n => by simpa [sub_eq_zero] using n
theorem TriangularFamily₂.md {Ψ f} (k : RingHom.ker (ev Ψ) = Ideal.span {f}) {b : U → S → A} (m : (ev Ψ ∘ b ·) ∈ MatrixCoboundaries₂ (pv (ev Ψ) ρ)) : ∃ c ∈ MatrixCoboundaries₂ ρ, ∀ i T, f ∣ (b - c) (x i) T := by
  obtain ⟨c, u, v⟩ := tri_sat (ρ := ρ ∘ x) (fun i => t.tr (x i)) (ev Ψ) (by simpa [t.dg] using t.ne k) (fun T => by simp only [Function.comp, t.dg]; exact exists_proportional_mod_principal_ker koszulExactAtEnds_holds (t.rq T) t.cd _ k) (b := b ∘ x) (mem_matrixCoboundaries_iff.2 ((mem_matrixCoboundaries_iff.1 m).imp fun _ o _ => o _))
  obtain ⟨a, u⟩ := mem_matrixCoboundaries_iff.1 u
  exact ⟨_, mem_matrixCoboundaries_iff.2 ⟨a, fun _ => rfl⟩, fun i T => Ideal.mem_span_singleton.1 (k.le (by simpa [u] using v i T))⟩
theorem TriangularFamily₂.g0 : ∃ Ψ : P, Function.Injective (ev Ψ) ∧ ∀ b ∈ MatrixCocycles₃ ρ, (ev Ψ ∘ b ·) ∈ MatrixCoboundaries₂ (pv (ev Ψ) ρ) → b ∈ MatrixCoboundaries₂ ρ := (t.gp ⊥ Ideal.isPrime_bot).imp fun Ψ k => ⟨(RingHom.injective_iff_ker_eq_bot _).2 k, fun b z m =>
  (t.md (k.trans Ideal.span_singleton_zero.symm) m).elim fun c u => (t.rp.z t.dn z (sub_eq_zero.1 (funext₂ fun i T => zero_dvd_iff.1 (u.2 i T) : b ∘ x - c ∘ x = 0) ▸ precomp_mem_matrixCoboundaries x u.1)).1⟩
theorem TriangularFamily₂.sa {a : A} (n : a ≠ 0) {b} (z : b ∈ MatrixCocycles₃ ρ) (m : a • b ∈ MatrixCoboundaries₂ ρ) : b ∈ MatrixCoboundaries₂ ρ := t.g0.elim fun Ψ h => h.2 b z
  ((smul_mem_iff _ ((map_ne_zero_iff _ h.1).2 n)).1 (by convert map_mem_matrixCoboundaries (ev Ψ) m using 1; ext; simp))
omit [IsDomain A] in
theorem TriangularFamily₂.fi : Module.Finite A (MatrixCocycles₃ ρ) := .of_injective (LinearMap.funLeft _ _ x ∘ₗ (MatrixCocycles₃ ρ).subtype) ((injective_iff_map_eq_zero _).2 fun b o => Subtype.ext ((t.rp.z t.dn b.2 ((show b.1 ∘ x = 0 from o) ▸ zero_mem _)).2 o))
theorem TriangularFamily₂.zv (v : HasCocycleRelationMatrix ev ρ x) : ∃ d ≠ 0, ∀ Ψ, ev Ψ d ≠ 0 → MatrixCocycles₃ (pv (ev Ψ) ρ) ≤ vm (ev Ψ) (MatrixCocycles₃ ρ) := by
  obtain ⟨K, δ, a, b⟩ := v
  refine (valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) ⊤ δ.mulVecLin).imp fun d h => ⟨h.1, fun Ψ n c m => ?_⟩
  obtain ⟨c', u, w⟩ := (span_le (p := (vm (ev Ψ) (MatrixCocycles₃ ρ)).map (.pi fun q : J × S => .proj q.2 ∘ₗ .proj (x q.1)))).2 (Set.forall_mem_image.2 fun w u => (a w u.2).elim fun b u => ⟨_, comp_mem_vm _ u.1, u.2 ▸ rfl⟩)
    ((h.2 _ n (δ.map (ev Ψ)).mulVecLin fun s _ => funext fun T => (RingHom.map_mulVec ..).symm).ge ⟨(valueSpan_top _).ge trivial, b Ψ c m⟩)
  have z : (c' - c) ∘ x = 0 := funext₂ fun i T => sub_eq_zero.2 (congrFun w (i, T))
  exact sub_eq_zero.1 (((t.rp.e _ (t.cv Ψ)).z t.dn (sub_mem (specializedSpan_le_of_forall_mem (fun _ => map_mem_matrixCocycles _ (t.cv Ψ)) u) m) (z ▸ zero_mem _)).2 z) ▸ u
omit [IsNoetherianRing A] in
theorem TriangularFamily₂.dv (v : HasCocycleRelationMatrix ev ρ x) {f} (n : f ≠ 0) {b} (m : b ∈ MatrixCocycles₃ ρ) (h : ∀ i T, f ∣ b (x i) T) : ∃ c ∈ MatrixCocycles₃ ρ, b = f • c := by
  obtain ⟨K, δ, u, v⟩ := v
  choose w e using h
  refine (u (fun q => w q.1 q.2) (smul_right_injective _ n (show f • _ = f • _ from funext fun T => t.ex _ _ fun Ψ => ?_))).imp fun c k => ⟨k.1, ?_⟩
  · rw [← mulVec_smul, smul_zero, RingHom.map_mulVec, Pi.zero_apply, map_zero]
    rw [show ev Ψ ∘ (f • fun q : J × S => w q.1 q.2) = fun q => (ev Ψ ∘ b (x q.1)) q.2 by ext q; simp [e], v Ψ _ (map_mem_matrixCocycles _ (t.cv Ψ) m)]; rfl
  have z : (b - f • c) ∘ x = 0 := funext₂ fun i T => sub_eq_zero.2 ((e i T).trans (congrArg _ (congrFun k.2 (i, T)).symm))
  exact sub_eq_zero.1 ((t.rp.z t.dn (sub_mem m (smul_mem _ _ k.1)) (z ▸ zero_mem _)).2 z)
end ProPGrothendieck.VirtuallySolubleAction
