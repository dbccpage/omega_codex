import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
variable {X Y : Bd} (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T)
def CoL (s : X.A) (s' : Y.A) (u : X.A) (u' : Y.A) : Prop := ∃ θ : ConstantFixingEndomorphisms X.T, (∀ z : X.T, s z = u (θ.1 z)) ∧ ∀ z : Y.T, s' z = u' ((B θ).1 z)
variable (e : ℕ → X.A) (e' : ℕ → Y.A)
def CoR (s : X.A) (s' : Y.A) : Prop := ∃ n, CoL B s s' (e n) (e' n)
def IsCofinalEmbeddingSequence : Prop := CoR B e e' 1 1 ∧ (∀ n m, n ≤ m → CoL B (e n) (e' n) (e m) (e' m)) ∧ (∀ φ : X.A, ∃ n, ∃ θ : ConstantFixingEndomorphisms X.T, ∀ z : X.T, φ z = e n (θ.1 z)) ∧ ∀ y, ∃ n, ∃ z : Y.T, e' n z = y
def IsCompatibleFractionMap (ψ : X.A) (f : Y.Ω → Y.Ω) : Prop := ∀ s s' t', CoR B e e' s s' → CoR B e e' (ψ * s) t' → ∀ z : Y.T, f (s' z) = t' z
variable {B e e'} {s t u ψ φ : X.A} {s' t' u' : Y.A} {f g : Y.Ω → Y.Ω}
theorem fractionRelation_refl : CoL B s s' s s' := ⟨1, fun _ => rfl, fun _ => by rw [map_one]; rfl⟩
theorem CoL.tr : CoL B s s' t t' → CoL B t t' u u' → CoL B s s' u u' := fun ⟨θ, a, b⟩ ⟨η, c, d⟩ => ⟨η * θ, fun z => (a z).trans (c _), fun z => by rw [map_mul]; exact (b z).trans (d _)⟩
theorem CoL.sy : CoL B s s' t t' → CoL B.symm s' s t' t := fun ⟨θ, a, b⟩ => ⟨B θ, b, by rwa [B.symm_apply_apply]⟩
theorem CoR.sy : CoR B e e' s s' → CoR B.symm e' e s' s := Exists.imp fun _ => CoL.sy
theorem co_res (w : W0) (ρ : X.A) (h : ∀ z ∈ X.T, ρ z ∈ X.T) : ∃ θ : ConstantFixingEndomorphisms X.T, ∀ z : X.T, ρ z = θ.1 z :=
  ⟨⟨(ρ.toRingEquiv.toRingHom.comp (algebraMap X.T X.Ω)).codRestrict X.T fun z => h z z.2, fun z a =>
    Subtype.ext (ρ.commutes ⟨z, (((w X).2.1 z).1).1 (a.algHom (algebraMap X.T X.Ω).toIntAlgHom)⟩)⟩, fun _ => rfl⟩
theorem co_step (w : W0) (o : TowerImagesDirected) (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T) (s : X.A) (s' : Y.A) (φ : X.A) (y : X.Ω) : ∃ u u', CoL B s s' u u' ∧ (∀ z ∈ X.T, u⁻¹ (φ z) ∈ X.T) ∧ u⁻¹ y ∈ X.T := by
  obtain ⟨ρ, a, b⟩ := o X s φ y
  obtain ⟨θ, hθ⟩ := co_res w (ρ * s) fun z m => (b z m).1
  obtain ⟨σ, hσ⟩ := ((w Y).2.2.2 (B θ)).1
  exact ⟨ρ⁻¹, s' * σ⁻¹, ⟨θ, fun z => by rw [← hθ]; exact (ρ.symm_apply_apply _).symm, fun z => by rw [← hσ]; exact congrArg s' (σ.symm_apply_apply _).symm⟩, fun z m => (b z m).2, a⟩
theorem CoL.mem (h : CoL B s s' u u') {y} (m : s⁻¹ y ∈ X.T) : u⁻¹ y ∈ X.T := by
  obtain ⟨θ, a, -⟩ := h
  have : u⁻¹ y = θ.1 ⟨_, m⟩ := u.symm_apply_eq.2 ((s.apply_symm_apply y).symm.trans (a ⟨_, m⟩))
  exact this ▸ (θ.1 _).2
theorem exists_factor_through_chain_and_cover (w : W0) (c : TowerImagesCountable) (X : Bd) : ∃ (φ : ℕ → X.A) (y : ℕ → X.Ω), ∀ e : ℕ → X.A, (∀ n, (∀ z ∈ X.T, (e (n + 1))⁻¹ (φ n z) ∈ X.T) ∧ (e (n + 1))⁻¹ (y n) ∈ X.T) →
    (∀ ψ : X.A, ∃ n, ∃ θ : ConstantFixingEndomorphisms X.T, ∀ z : X.T, ψ z = e n (θ.1 z)) ∧ ∀ y, ∃ n, ∃ z : X.T, e n z = y := by
  have := (w X).2.2.1
  obtain ⟨y, hy⟩ := exists_surjective_nat X.Ω
  obtain ⟨S, hS⟩ := (c X).exists_eq_range (Set.range_nonempty _)
  choose φ hφ using fun n => hS.ge ⟨n, rfl⟩
  refine ⟨φ, y, fun e h => ⟨fun ψ => ?_, hy.forall.2 fun n => ⟨n + 1, ⟨_, (h n).2⟩, (e _).apply_symm_apply _⟩⟩⟩
  obtain ⟨n, hn⟩ := hS.le ⟨ψ, rfl⟩
  obtain ⟨θ, hθ⟩ := co_res w ((e (n + 1))⁻¹ * ψ) fun z m => by
    obtain ⟨x, a, b⟩ := ((hφ n).trans hn).ge ⟨z, m, rfl⟩
    rw [AlgEquiv.mul_apply, ← b]
    exact (h n).1 x a
  exact ⟨n + 1, θ, fun z => by rw [← hθ]; exact ((e _).apply_symm_apply _).symm⟩
theorem co_seq (w : W0) (o : TowerImagesDirected) (c : TowerImagesCountable) (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T) : ∃ e e', IsCofinalEmbeddingSequence B e e' ∧ IsCofinalEmbeddingSequence B.symm e' e := by
  obtain ⟨φ, y, h⟩ := exists_factor_through_chain_and_cover w c X
  obtain ⟨φ', y', h'⟩ := exists_factor_through_chain_and_cover w c Y
  have : ∀ n (s : X.A × Y.A), ∃ u : X.A × Y.A, CoL B s.1 s.2 u.1 u.2 ∧ ((∀ z ∈ X.T, u.1⁻¹ (φ n z) ∈ X.T) ∧ u.1⁻¹ (y n) ∈ X.T) ∧ (∀ z ∈ Y.T, u.2⁻¹ (φ' n z) ∈ Y.T) ∧ u.2⁻¹ (y' n) ∈ Y.T := fun n s => by
    obtain ⟨t, t', a, b, d⟩ := co_step w o B s.1 s.2 (φ n) (y n)
    obtain ⟨u', u, a', b'⟩ := co_step w o B.symm t' t (φ' n) (y' n)
    exact ⟨(u, u'), a.tr a'.sy, ⟨fun z m => a'.sy.mem (b z m), a'.sy.mem d⟩, b'⟩
  choose F a b d using this
  let E : ℕ → X.A × Y.A := fun n => Nat.rec (1, 1) F n
  have mo : ∀ n m, n ≤ m → CoL B (E n).1 (E n).2 (E m).1 (E m).2 := fun n m l => by
    induction l with
    | refl => exact fractionRelation_refl
    | step _ ih => exact ih.tr (a _ _)
  have k := h (fun n => (E n).1) fun n => b n _
  have k' := h' (fun n => (E n).2) fun n => d n _
  exact ⟨_, _, ⟨⟨0, fractionRelation_refl⟩, mo, k.1, k'.2⟩, ⟨0, fractionRelation_refl⟩, fun n m l => (mo n m l).sy, k'.1, k.2⟩
theorem IsCofinalEmbeddingSequence.exists_common_bound_in_sequence (G : IsCofinalEmbeddingSequence B e e') : CoR B e e' s s' → CoR B e e' t t' → ∃ k, CoL B s s' (e k) (e' k) ∧ CoL B t t' (e k) (e' k) :=
  fun ⟨n, a⟩ ⟨m, b⟩ => ⟨max n m, a.tr (G.2.1 _ _ (le_max_left _ _)), b.tr (G.2.1 _ _ (le_max_right _ _))⟩
theorem IsCofinalEmbeddingSequence.key (G : IsCofinalEmbeddingSequence B e e') {θ : ConstantFixingEndomorphisms X.T} (h : ∀ z : X.T, s z = u (θ.1 z)) (a : CoR B e e' u u') (b : CoR B e e' s s') (z : Y.T) : s' z = u' ((B θ).1 z) := by
  obtain ⟨k, ⟨μ, c, c'⟩, ν, d, d'⟩ := G.exists_common_bound_in_sequence a b
  obtain rfl : ν = μ * θ := Subtype.ext (RingHom.ext fun z => Subtype.ext ((e k).injective ((d z).symm.trans ((h z).trans (c _)))))
  rw [d', c', map_mul]
  rfl
theorem IsCofinalEmbeddingSequence.tot (G : IsCofinalEmbeddingSequence B e e') (w : W0) (s : X.A) : ∃ s', CoR B e e' s s' := by
  obtain ⟨n, θ, h⟩ := G.2.2.1 s
  obtain ⟨σ, hσ⟩ := ((w Y).2.2.2 (B θ)).1
  exact ⟨e' n * σ, n, θ, h, fun z => congrArg (e' n) (hσ z)⟩
theorem IsCofinalEmbeddingSequence.cmp (G : IsCofinalEmbeddingSequence B e e') (w : W0) (a : IsCompatibleFractionMap B e e' ψ f) (b : IsCompatibleFractionMap B e e' φ g) : IsCompatibleFractionMap B e e' (ψ * φ) (f ∘ g) := fun s s' t' c d z => by
  obtain ⟨u', h⟩ := G.tot w (φ * s)
  exact (congrArg f (b s s' u' c h z)).trans (a _ u' t' h (mul_assoc ψ φ s ▸ d) z)
theorem IsCofinalEmbeddingSequence.uq (G : IsCofinalEmbeddingSequence B e e') (w : W0) (a : IsCompatibleFractionMap B e e' ψ f) (b : IsCompatibleFractionMap B e e' ψ g) : f = g := funext fun y => by
  obtain ⟨n, z, rfl⟩ := G.2.2.2 y
  obtain ⟨u', h⟩ := G.tot w (ψ * e n)
  rw [a _ _ _ ⟨n, fractionRelation_refl⟩ h, b _ _ _ ⟨n, fractionRelation_refl⟩ h]
theorem IsCofinalEmbeddingSequence.one (G : IsCofinalEmbeddingSequence B e e') : IsCompatibleFractionMap B e e' 1 id := fun s s' t' a b z => by
  have := G.key (θ := 1) (fun _ => rfl) b a z
  rwa [map_one] at this
theorem IsCofinalEmbeddingSequence.sy (G : IsCofinalEmbeddingSequence B e e') (G' : IsCofinalEmbeddingSequence B.symm e' e) (w : W0) {ψ' : Y.A} (a : IsCompatibleFractionMap B e e' ψ ψ') : IsCompatibleFractionMap B.symm e' e ψ' ψ := fun s' s t b c z => by
  obtain ⟨u', h⟩ := G.tot w (ψ * s)
  have := G'.key (θ := 1) (a s s' u' b.sy h) h.sy c z
  rw [map_one] at this
  exact this.symm
theorem IsCofinalEmbeddingSequence.hom (G : IsCofinalEmbeddingSequence B e e') (w : W0) (ψ : X.A) : ∃ f : Y.Ω →ₐ[Y.kb] Y.Ω, IsCompatibleFractionMap B e e' ψ f := by
  choose n z h using G.2.2.2
  choose T hT using G.tot w
  obtain ⟨f, C⟩ : ∃ f, IsCompatibleFractionMap B e e' ψ f := ⟨fun y => T (ψ * e (n y)) (z y), fun s s' t' a b x => by
    obtain ⟨k, ⟨μ, c, c'⟩, ν, d, d'⟩ := G.exists_common_bound_in_sequence a ⟨n (s' x), fractionRelation_refl⟩
    rw [G.key (s := ψ * s) (u := ψ * e k) (θ := μ) (fun z => (congrArg ψ (c z) :)) (hT _) b, ← show ((B ν).1 (z (s' x)) : Y.Ω) = (B μ).1 x from (e' k).injective ((d' _).symm.trans ((h _).trans (c' x)))]
    exact G.key (s := ψ * e (n (s' x))) (u := ψ * e k) (θ := ν) (fun z => (congrArg ψ (d z) :)) (hT _) (hT _) _⟩
  have v : ∀ k (x : Y.T), f (e' k x) = T (ψ * e k) x := fun k => C _ _ _ ⟨k, fractionRelation_refl⟩ (hT _)
  have two : ∀ a b, ∃ k, ∃ x y : Y.T, a = e' k x ∧ b = e' k y := fun a b => by
    obtain ⟨k, ⟨μ, -, c⟩, ν, -, d⟩ := G.exists_common_bound_in_sequence ⟨n a, fractionRelation_refl⟩ ⟨n b, fractionRelation_refl⟩
    exact ⟨k, _, _, (h a).symm.trans (c _), (h b).symm.trans (d _)⟩
  have fx : ∀ c : Y.kb, f c = c := fun c => by
    have := v 0 ⟨c, ((w Y).2.1 c).2 (((w Y).2.1 c).1.2 c.2)⟩
    rwa [show e' 0 c = c from (e' 0).commutes c, show T _ c = c from (T _).commutes c] at this
  refine ⟨⟨⟨⟨⟨f, fx 1⟩, fun a b => ?_⟩, fx 0, fun a b => ?_⟩, fx⟩, C⟩ <;> obtain ⟨k, x, y, rfl, rfl⟩ := two a b
  · show f _ = f _ * f _
    rw [← map_mul, v, v, ← map_mul]
    exact v k (x * y)
  · show f _ = f _ + f _
    rw [← map_add, v, v, ← map_add]
    exact v k (x + y)
theorem IsCofinalEmbeddingSequence.ex (G : IsCofinalEmbeddingSequence B e e') (w : W0) (ψ : X.A) : ∃ ψ' : Y.A, IsCompatibleFractionMap B e e' ψ ψ' := by
  obtain ⟨f, a⟩ := G.hom w ψ
  obtain ⟨g, b⟩ := G.hom w ψ⁻¹
  exact ⟨.ofBijective f ⟨f.injective, fun y => ⟨g y, congrFun (G.uq (g := id) w (G.cmp w a b) (by rw [mul_inv_cancel]; exact G.one)) y⟩⟩, a⟩
theorem IsCofinalEmbeddingSequence.fc (G : IsCofinalEmbeddingSequence B e e') (w : W0) {A : X.A ≃* Y.A} (h : ∀ ψ, IsCompatibleFractionMap B e e' ψ (A ψ)) : IsFractionMap B A := fun μ ν ψ φ k => by
  have : ∀ (φ : X.A) (ν : ConstantFixingEndomorphisms X.T), (∀ z : X.T, φ z = ν.1 z) → ∀ z : Y.T, A φ z = (B ν).1 z := fun φ ν k z => by
    obtain ⟨t', a⟩ := G.tot w (φ * 1)
    exact (h φ 1 1 t' G.1 a z).trans (G.key (u := 1) k G.1 a z)
  exact ⟨A φ, fun z => ⟨this φ ν (fun z => (k z).1) z, by rw [← this (φ * ψ) μ (fun z => (k z).2) z, map_mul]; rfl⟩⟩
theorem co_of (w : W0) (o : TowerImagesDirected) (c : TowerImagesCountable) : EndomorphismIsoGivesFractionMap := fun X Y B => by
  obtain ⟨e, e', G, G'⟩ := co_seq w o c B
  choose a ha using G.ex w
  choose b hb using G'.ex w
  exact ⟨⟨⟨a, b, fun ψ => DFunLike.coe_injective (G'.uq w (hb _) (G.sy G' w (ha ψ))), fun ψ => DFunLike.coe_injective (G.uq w (ha _) (G'.sy G w (hb ψ)))⟩,
    fun ψ φ => DFunLike.coe_injective (G.uq w (ha _) (G.cmp w (ha ψ) (ha φ)) :)⟩, G.fc w ha, G'.fc w hb⟩
end ProPGrothendieck.Birational₂
