import Mathlib

noncomputable section
namespace ProPGrothendieck.FreeCase
open Matrix Module
variable {k K n : Type} [Field k] [Field K] [Algebra k K] [Fintype n] [DecidableEq n]
def HasStableComplements₂ {V : Type} [AddCommGroup V] [Module K V] (G : Set (End K V)) : Prop := ∀ W : Submodule K V, (∀ M ∈ G, W.map M ≤ W) → ∃ W' : Submodule K V, (∀ M ∈ G, W'.map M ≤ W') ∧ IsCompl W W'
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W] (b : Basis n k V) (β : Basis n K W)
theorem hasStableComplements_iff_isSemisimpleRing (G : Set (Matrix n n K)) : HasStableComplements₂ (toLin β β '' G) ↔ IsSemisimpleRing (Algebra.adjoin K G) := by
  rw [((toLinAlgEquiv β).subalgebraMap _).toRingEquiv.isSemisimpleRing_iff, ← Algebra.adjoin_image]
  change _ ↔ IsSemisimpleRing (Algebra.adjoin K (toLin β β '' G))
  generalize toLin β β '' G = G
  have u (W : Submodule K W) : (∀ M ∈ G, W.map M ≤ W) ↔ ∃ U : Submodule (Algebra.adjoin K G) _, U.restrictScalars K = W := ⟨fun h => ⟨⟨W.toAddSubmonoid, fun x v m => Algebra.adjoin_induction (p := fun x _ => ∀ v ∈ W, x v ∈ W)
    (fun x o v m => h x o ⟨v, m, rfl⟩) (fun c v => W.smul_mem c) (fun _ _ _ _ a b v m => W.add_mem (a v m) (b v m)) (fun _ _ _ _ a b v m => a _ (b v m)) x.2 v m⟩, rfl⟩, by
      rintro ⟨U, rfl⟩ x o _ ⟨v, m, rfl⟩; exact U.smul_mem ⟨x, Algebra.subset_adjoin o⟩ m⟩
  refine ⟨fun h => ?_, fun h W w => ?_⟩
  · have : IsSemisimpleModule (Algebra.adjoin K G) W := (isSemisimpleModule_iff ..).2 ⟨fun U => let ⟨W, a, b⟩ := h _ ((u _).2 ⟨U, rfl⟩); ((u W).1 a).imp fun U' e => (Submodule.isCompl_restrictScalars_iff K).1 (e ▸ b)⟩
    exact .of_injective (LinearMap.pi fun i => LinearMap.toSpanSingleton _ W (β i)) fun x y e => Subtype.ext (β.ext (congrFun e))
  obtain ⟨U, rfl⟩ := (u W).1 w
  exact (exists_isCompl U).elim fun U' c => ⟨_, (u _).2 ⟨U', rfl⟩, (Submodule.isCompl_restrictScalars_iff K).2 c⟩
theorem map_mul_algebraMap_matrix (f : K →ₗ[k] k) (x : Matrix n n K) (y : Matrix n n k) : (y.map (algebraMap k K) * x).map f = y * x.map f ∧ (x * y.map (algebraMap k K)).map f = x.map f * y := by
  constructor <;> ext <;> simp [mul_apply, ← Algebra.smul_def, mul_comm (x _ _), mul_comm (f _)]
theorem cm_baseChange [CharZero k] {G : Set (Matrix n n k)} (h : HasStableComplements₂ (toLin b b '' G)) : HasStableComplements₂ (toLin β β '' ((algebraMap k K).mapMatrix '' G)) := by
  rw [hasStableComplements_iff_isSemisimpleRing] at h ⊢
  have := IsArtinianRing.of_finite K (Algebra.adjoin K ((algebraMap k K).mapMatrix '' G))
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 ((Submodule.eq_bot_iff _).2 fun x m => Subtype.ext (Matrix.ext fun i j => (forall_dual_apply_eq_zero_iff k _).1 fun f => ?_))
  have a : x.1.map f ∈ Algebra.adjoin k G := Submodule.span_induction (p := fun x _ => ∀ f : K →ₗ[k] k, x.map f ∈ Algebra.adjoin k G) (fun x o f => by
      obtain ⟨y, w, rfl⟩ := (MonoidHom.map_mclosure _ G).ge o
      exact Set.mem_of_eq_of_mem (by ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]) (SMulMemClass.smul_mem (f 1) ((Algebra.adjoin_eq_span k G).ge (Submodule.subset_span w)))) (fun f => by simp) (fun x y _ _ a b f => Matrix.map_add f f.map_add x y ▸ add_mem (a f) (b f)) (fun c x _ a f => a (f ∘ₗ .mulLeft k c)) ((Algebra.adjoin_eq_span K _).le x.2) f
  have b y (o : y ∈ Algebra.adjoin k G) : (y * x.1.map f).trace = 0 := by
    obtain ⟨N, e⟩ := IsSemiprimaryRing.isNilpotent (R := Algebra.adjoin K ((algebraMap k K).mapMatrix '' G))
    have := (isNilpotent_trace_of_isNilpotent (IsNilpotent.map ⟨N, e.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ ⟨y.map (algebraMap k K), Algebra.adjoin_le (S := ((Algebra.adjoin K ((algebraMap k K).mapMatrix '' G)).restrictScalars k).comap (Algebra.ofId k K).mapMatrix)
      (fun z o => Algebra.subset_adjoin (R := K) ⟨z, o, rfl⟩) o⟩ m) N)⟩ (Subalgebra.val _))).eq_zero
    rw [← (map_mul_algebraMap_matrix ..).1, ← AddMonoidHom.map_trace]
    exact (congrArg f this).trans f.map_zero
  obtain ⟨e, p, q⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨_, a⟩ : Algebra.adjoin k G)})
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (q.ge (Ideal.mem_span_singleton_self e))
  rw [show y * _ = 0 from Subtype.ext (toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (p.map (toLinAlgEquiv'.toAlgHom.comp (Subalgebra.val _)))).1 ((trace_toLin'_eq _).trans (b _ y.2)))), Ideal.span_singleton_zero, Ideal.span_singleton_eq_bot] at q
  exact congrFun₂ (congrArg Subtype.val q) i j
theorem mem_span_commutant_baseChange {G : Set (Matrix n n k)} {x : Matrix n n K} (h : ∀ y ∈ G, Commute x (y.map (algebraMap k K))) : x ∈ Submodule.span K ((·.map (algebraMap k K)) '' {z | ∀ y ∈ G, Commute z y}) := by
  classical
  let b := Basis.ofVectorSpace k K
  rw [show x = ∑ t ∈ Finset.univ.biUnion fun z : n × n => (b.repr (x z.1 z.2)).support, b t • (x.map (b.coord t)).map (algebraMap k K) from Matrix.ext fun i j => by
    rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun z : n × n => (b.repr (x z.1 z.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    simp [Matrix.sum_apply, Algebra.smul_def (R := k), mul_comm]]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun y o => (map_mul_algebraMap_matrix ..).2.symm.trans ((congrArg (Matrix.map · _) (h y o)).trans (map_mul_algebraMap_matrix ..).1), rfl⟩)
include b β in
theorem commutant_baseChange_mem_span [CharZero k] [Module k W] [IsScalarTower k K W] {u : V →ₗ[k] W} (e : ∀ i, β i = u (b i)) {S : Set (End k V × End K W)} (s : ∀ M ∈ S, ∀ v, M.2 (u v) = u (M.1 v)) : (HasStableComplements₂ (Prod.fst '' S) → HasStableComplements₂ (Prod.snd '' S)) ∧ (∀ N : End k V, ∃ B : End K W, ∀ v, B (u v) = u (N v)) ∧
    ∀ B, (∀ M ∈ S, Commute B M.2) → B ∈ Submodule.span K {B : End K W | ∃ N, (∀ M ∈ S, Commute N M.1) ∧ ∀ v, B (u v) = u (N v)} := by
  have p (x : Matrix n n k) : ∀ v, toLin β β (x.map (algebraMap k K)) (u v) = u (toLin b b x v) := LinearMap.congr_fun (b.ext (f₁ := (toLin β β (x.map (algebraMap k K))).restrictScalars k ∘ₗ u) (f₂ := u ∘ₗ toLin b b x) fun i => by simp [← e])
  have q M (m : M ∈ S) : toLin β β ((M.1.toMatrix b b).map (algebraMap k K)) = M.2 := β.ext fun i => by rw [e, p, s M m, toLin_toMatrix]
  refine ⟨fun h => ?_, fun N => ⟨_, toLin_toMatrix b b N ▸ p _⟩, fun B h => ?_⟩
  · have := cm_baseChange (K := K) b β (G := (·.1.toMatrix b b) '' S) (by simpa [Set.image_image])
    rw [Set.image_image, Set.image_image] at this
    exact Set.image_congr q ▸ this
  have := Submodule.mem_map_of_mem (f := (toLin β β).toLinearMap) (mem_span_commutant_baseChange (G := (·.1.toMatrix b b) '' S) (x := B.toMatrix β β) (Set.forall_mem_image.2 fun M m => (toLin β β).injective (by simpa only [toLin_mul β β β, q M m, toLin_toMatrix, ← End.mul_eq_comp] using (h M m).eq)))
  rw [Submodule.map_span, LinearEquiv.coe_coe, toLin_toMatrix] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨x, o, rfl⟩, rfl⟩
  exact ⟨_, fun M m => show _ * _ = _ * _ by simpa only [toLin_mul b b b, toLin_toMatrix, ← End.mul_eq_comp] using congrArg (toLin b b) (o _ ⟨M, m, rfl⟩).eq, p x⟩
theorem hasStableComplements_of_finite_index [CharZero K] {V Γ : Type} [AddCommGroup V] [Module K V] [Group Γ] (ρ : Γ →* End K V) (Δ : Subgroup Γ) [Finite (Γ ⧸ Δ)] (h : HasStableComplements₂ (ρ '' Δ)) : HasStableComplements₂ (Set.range ρ) := fun W w => by
  have := Fintype.ofFinite (Γ ⧸ Δ)
  obtain ⟨U, u, c⟩ := h W fun M m => w M (Set.image_subset_range _ _ m)
  obtain ⟨P, p1, p2, p3⟩ : ∃ P : End K V, (∀ v, P v ∈ W) ∧ (∀ v ∈ W, P v = v) ∧ ∀ v ∈ U, P v = 0 := ⟨W.subtype ∘ₗ .ofIsCompl c .id 0, fun v => Subtype.prop _,
    fun v o => congrArg Subtype.val (LinearMap.ofIsCompl_apply_left c ⟨v, o⟩), fun v o => congrArg Subtype.val (LinearMap.ofIsCompl_apply_right c ⟨v, o⟩)⟩
  have p d (m : d ∈ Δ) : P * ρ d = ρ d * P := LinearMap.ext_on_codisjoint c.codisjoint (fun v o => (p2 _ (w _ ⟨d, rfl⟩ ⟨v, o, rfl⟩)).trans (congrArg _ (p2 v o).symm))
    fun v o => (p3 _ (u _ ⟨d, m, rfl⟩ ⟨v, o, rfl⟩)).trans (by simp [p3 v o])
  let Q := (Fintype.card (Γ ⧸ Δ) : K)⁻¹ • ∑ t : Γ ⧸ Δ, ρ t.out * P * ρ t.out⁻¹
  have q g : Q * ρ g = ρ g * Q := by
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul Δ (g * t.out)
    rw [show (MulAction.toPerm g t).out = g * t.out * d from (congrArg Quotient.out (MulAction.Quotient.mk_smul_out Δ g t).symm).trans e, map_mul, mul_assoc _ _ P, ← p d d.2]
    simp [mul_assoc, ← map_mul, ← mul_assoc (ρ g)]
  refine ⟨Q.ker, by rintro _ ⟨g, rfl⟩ _ ⟨v, o, rfl⟩; exact (LinearMap.congr_fun (q g) v).trans ((congrArg (ρ g) o).trans (map_zero _)), LinearMap.IsProj.isCompl ⟨fun v => W.smul_mem _ ?_, fun v o => ?_⟩⟩
  · rw [LinearMap.sum_apply]; exact W.sum_mem fun t _ => w _ ⟨_, rfl⟩ ⟨_, p1 _, rfl⟩
  have (g : Γ) : (ρ g * P * ρ g⁻¹) v = v := by rw [End.mul_apply, End.mul_apply, p2 _ (w _ ⟨g⁻¹, rfl⟩ ⟨v, o, rfl⟩), ← End.mul_apply, ← map_mul]; simp
  simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K]
  exact inv_smul_smul₀ (by simp) v
end ProPGrothendieck.FreeCase
