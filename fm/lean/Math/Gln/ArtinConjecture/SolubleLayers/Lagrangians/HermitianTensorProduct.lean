import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Hermitian
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]

variable (F V) in
abbrev MaximalIsotropic := {B : Submodule F V // MaxIso B}
instance : Fintype (MaximalIsotropic F V) := have : Finite (Submodule F V) := .of_injective _ SetLike.coe_injective; .ofFinite _
instance : Nonempty (MaximalIsotropic F V) := let ⟨B, _, h⟩ := exists_maxIso (A := (⊥ : Submodule F V)) bot_le; ⟨B, h⟩
lemma mem_perp_map (g : Uni F V) (B : Submodule F V) (x : V) : g.1 x ∈ perp (B.map g.1.toLinearMap) ↔ x ∈ perp B :=
  ⟨fun h y hy => by simpa using h _ ⟨y, hy, rfl⟩, by rintro h _ ⟨y, hy, rfl⟩; simpa using h y hy⟩
lemma MaxIso.map {B : Submodule F V} (h : MaxIso B) (g : Uni F V) : MaxIso (B.map g.1.toLinearMap) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (mem_perp_map g B x).2 (h.iso hx), fun x hx h0 => ?_⟩
  obtain ⟨x, rfl⟩ := g.1.surjective x
  exact ⟨x, h.max x ((mem_perp_map g B x).1 hx) (by simpa using h0), rfl⟩
instance : MulAction (Uni F V) (MaximalIsotropic F V) where
  smul g B := ⟨_, B.2.map g⟩
  one_smul B := Subtype.ext B.1.map_id
  mul_smul g h B := Subtype.ext (B.1.map_comp h.1.toLinearMap g.1.toLinearMap)
lemma MaximalIsotropic.smul_val (g : Uni F V) (B : MaximalIsotropic F V) : (g • B).1 = B.1.map g.1.toLinearMap := rfl

lemma MaxIso.exists_aniso {A : Submodule F V} (h : MaxIso A) (ho : Odd (Module.finrank F V)) : ∃ y ∈ perp A, ⟪y, y⟫ ≠ 0 := by
  by_contra! k
  have h1 := finrank_perp A
  rw [← h.iso.antisymm fun y hy => h.max y hy (k y hy)] at h1; grind

variable (F W V E) in
structure Tens where
  t : W →ₗ[F] V →ₗ[F] E
  form : ∀ w v w' v', ⟪t w v, t w' v'⟫ = ⟪w, w'⟫ * ⟪v, v'⟫
  spans : ∀ x, (∀ w v, ⟪x, t w v⟫ = 0) → x = 0
attribute [simp] Tens.form

namespace Tens
variable (T : Tens F W V E) {A : Submodule F W} {B : Submodule F V}
def flip : Tens F V W E := ⟨T.t.flip, by simp [mul_comm], fun x h => T.spans x fun w v => h v w⟩
@[simp] lemma flip_t (v : V) (w : W) : T.flip.t v w = T.t w v := rfl
def sub (A : Submodule F W) (B : Submodule F V) : Submodule F E := Submodule.map₂ T.t A B
lemma mem_sub {a : W} {b : V} (ha : a ∈ A) (hb : b ∈ B) : T.t a b ∈ T.sub A B := Submodule.apply_mem_map₂ _ ha hb
lemma sub_le {S : Submodule F E} : T.sub A B ≤ S ↔ ∀ a ∈ A, ∀ b ∈ B, T.t a b ∈ S := Submodule.map₂_le
lemma sub_le_perp {A' : Submodule F W} {B' : Submodule F V} (h : A ≤ perp A' ∨ B ≤ perp B') : T.sub A B ≤ perp (T.sub A' B') :=
  T.sub_le.2 fun a ha b hb => mem_perp_iff_le.2 (T.sub_le.2 fun a' ha' b' hb' => by
    rcases h with h | h
    · simp [orth_symm (h ha a' ha')]
    · simp [orth_symm (h hb b' hb')])

lemma exists_con (w : W) : ∃ c : E →ₗ[F] V, ∀ x v, ⟪c x, v⟫ = ⟪x, T.t w v⟫ := by
  have h : ∀ x : E, ∃ y : V, ∀ v, ⟪y, v⟫ = ⟪x, T.t w v⟫ := fun x =>
    (riesz (hermitianFormLinearLeft x ∘ₗ T.t w)).imp fun y h v => star_injective (by simpa using h v)
  choose c hc using h
  exact ⟨⟨⟨c, fun _ _ => ext_left F (by simp [hc])⟩, fun _ _ => ext_left F (by simp [hc])⟩, hc⟩
def con (w : W) : E →ₗ[F] V := (T.exists_con w).choose
lemma form_con (w : W) (x : E) (v : V) : ⟪T.con w x, v⟫ = ⟪x, T.t w v⟫ := (T.exists_con w).choose_spec x v
@[simp] lemma con_t (w w' : W) (v : V) : T.con w (T.t w' v) = ⟪w', w⟫ • v := ext_left F (by simp [form_con])
def hat {k : ℕ} (f : Frame A k) (z : Fin k → V) : E := ∑ i, T.t (f.d i) (z i)
lemma form_hat {k : ℕ} (f : Frame A k) (x : E) {w : W} (hw : w ∈ A) (v : V) :
    ⟪x - T.hat f fun i => T.con (f.a i) x, T.t w v⟫ = 0 := by
  rw [sub_left, sub_eq_zero]; conv_lhs => rw [← f.sum w hw]
  simp [hat, form_con]
@[elab_as_elim] lemma induction {p : E → Prop} (x : E) (t : ∀ w v, p (T.t w v)) (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨f⟩ := exists_frame (S := (⊤ : Submodule F W)) rfl
  rw [sub_eq_zero.1 (T.spans _ fun w v => T.form_hat f x trivial v)]
  exact sum_induction _ p add (by simpa using t 0 0) fun _ _ => t _ _
lemma perp_top_le : perp (T.sub ⊤ B) ≤ T.sub ⊤ (perp B) := fun x hx => by
  obtain ⟨f⟩ := exists_frame (S := (⊤ : Submodule F W)) rfl
  rw [sub_eq_zero.1 (T.spans _ fun w v => T.form_hat f x trivial v)]
  exact Submodule.sum_mem _ fun i _ => T.mem_sub trivial fun v hv => (T.form_con _ _ _).trans (hx _ (T.mem_sub trivial hv))

def lag (A : Submodule F W) (B : Submodule F V) : Submodule F E := T.sub ⊤ B ⊔ T.sub A (perp B)
lemma tensor_mem_lagrangian (w : W) {b : V} (hb : b ∈ B) : T.t w b ∈ T.lag A B := Submodule.mem_sup_left (T.mem_sub trivial hb)
lemma tensor_mem_lagrangian_of_perp {a : W} {b : V} (ha : a ∈ A) (hb : b ∈ perp B) : T.t a b ∈ T.lag A B := Submodule.mem_sup_right (T.mem_sub ha hb)
lemma lagrangian_eq_of_even_finrank (hB : MaxIso B) (he : Even (finrank F V)) : T.lag A B = T.sub ⊤ B := by
  rw [lag, hB.perp_eq he, sup_eq_left]; exact Submodule.map₂_le_map₂_left le_top
lemma maxIsotropic_lagrangian (hA : MaxIso A) (hB : MaxIso B) : MaxIso (T.lag A B) := by
  have hi : T.lag A B ≤ perp (T.lag A B) :=
    iso_sup (T.sub_le_perp (.inr hB.iso)) (T.sub_le_perp (.inl hA.iso)) (T.sub_le_perp (.inr le_rfl))
  refine ⟨hi, fun x hx h0 => ?_⟩
  obtain ⟨y, hy, hg⟩ := hB.exists_gen
  have h1 : T.sub ⊤ (perp B) ≤ T.lag A B ⊔ LinearMap.range (T.t.flip y) := T.sub_le.2 fun w _ v hv =>
    let ⟨c, hc⟩ := hg v hv; Submodule.mem_sup.2 ⟨_, T.tensor_mem_lagrangian w hc, _, ⟨c • w, rfl⟩, by simp⟩
  obtain ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h1 (T.perp_top_le (perp_anti le_sup_left hx)))
  have hw : T.t w y ∈ perp (T.lag A B) := (Submodule.add_mem_iff_right _ (hi hu)).1 hx
  refine add_mem hu ?_
  by_cases k : ⟪y, y⟫ = 0
  · exact T.tensor_mem_lagrangian w (hB.max y hy k)
  refine T.tensor_mem_lagrangian_of_perp (hA.max w (fun a ha => ?_) ?_) hy
  · simpa [k] using hw _ (T.tensor_mem_lagrangian_of_perp ha hy)
  · simpa [hi hu u hu, hw u hu, orth_symm (hw u hu), k] using h0

lemma uni_ext {g g' : Uni F E} (h : ∀ w v, g.1 (T.t w v) = g'.1 (T.t w v)) : g = g' :=
  Uni.ext fun x => T.induction x h fun _ _ a b => by simp [a, b]
lemma exists_map (g : Uni F W × Uni F V) : ∃ u : Uni F E, ∀ w v, u.1 (T.t w v) = T.t (g.1.1 w) (g.2.1 v) := by
  obtain ⟨f⟩ := exists_frame (S := (⊤ : Submodule F W)) rfl
  obtain ⟨u, hu⟩ : ∃ u : E →ₗ[F] E, ∀ w v, u (T.t w v) = T.t (g.1.1 w) (g.2.1 v) :=
    ⟨∑ i, T.t (g.1.1 (f.a i)) ∘ₗ g.2.1.toLinearMap ∘ₗ T.con (f.d i), fun w v => by
      conv_rhs => rw [← f.sum w trivial]
      simp⟩
  exact ⟨Uni.of u fun x y => T.induction x (fun _ _ => T.induction y (by simp [hu]) fun _ _ a b => by simp [a, b])
    fun _ _ a b => by simp [a, b], hu⟩
def map : Uni F W × Uni F V →* Uni F E :=
  .mk' (fun g => (T.exists_map g).choose) fun g h => T.uni_ext fun w v => by
    rw [Subgroup.coe_mul, LinearEquiv.mul_apply, (T.exists_map _).choose_spec, (T.exists_map _).choose_spec, (T.exists_map _).choose_spec]; rfl
@[simp] lemma map_t (g : Uni F W × Uni F V) (w : W) (v : V) : (T.map g).1 (T.t w v) = T.t (g.1.1 w) (g.2.1 v) :=
  (T.exists_map g).choose_spec w v
lemma map_lagrangian (g : Uni F W × Uni F V) (A : MaximalIsotropic F W) (B : MaximalIsotropic F V) :
    (T.lag A B).map (T.map g).1.toLinearMap = T.lag (g.1 • A).1 (g.2 • B).1 := by
  refine ((T.maxIsotropic_lagrangian A.2 B.2).map _).eq_of_le (T.maxIsotropic_lagrangian (g.1 • A).2 (g.2 • B).2).iso
    (Submodule.map_le_iff_le_comap.2 (sup_le (T.sub_le.2 fun a _ b hb => ?_) (T.sub_le.2 fun a ha b hb => ?_))) <;>
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, map_t]
  · exact T.tensor_mem_lagrangian _ ⟨b, hb, rfl⟩
  · exact T.tensor_mem_lagrangian_of_perp ⟨a, ha, rfl⟩ ((mem_perp_map _ _ _).2 hb)
end Tens

section
variable (F) (M : Type) [AddCommGroup M] [Module F M] [StarAddMonoid M] [StarModule F M]
include F
lemma card_skew : Nat.card (skewAdjoint M) = Nat.card (selfAdjoint M) := by
  obtain ⟨δ, h0, h⟩ := Quad.imag (F := F)
  refine Nat.card_congr ((Equiv.smulRight h0).subtypeEquiv fun x => ?_)
  rw [skewAdjoint.mem_iff, selfAdjoint.mem_iff, Equiv.smulRight_apply, star_smul, h, neg_smul, ← smul_neg, smul_right_inj h0, neg_eq_iff_eq_neg]
lemma card_self_sq : Nat.card (selfAdjoint M) ^ 2 = Nat.card M := by
  have h2 := Quad.two (F := F)
  rw [sq]; nth_rw 2 [← card_skew F]
  rw [← Nat.card_prod]
  refine Nat.card_congr ⟨fun x => x.1.1 + x.2.1, fun x => (⟨(2⁻¹ : F) • (x + star x), by simp [selfAdjoint.mem_iff, add_comm]⟩,
    ⟨(2⁻¹ : F) • (x - star x), by simp [skewAdjoint.mem_iff, smul_sub]⟩), fun x => ?_, fun x => ?_⟩
  · ext <;> simp <;> match_scalars <;> field_simp <;> ring
  · dsimp only; match_scalars <;> field_simp <;> ring
end

lemma card_opposite (A : MaximalIsotropic F W) {b : ℕ} (hb : finrank F W / 2 = b) :
    Nat.card {A' : MaximalIsotropic F W // A.1 ⊓ A'.1 = ⊥} * Nat.card (skewAdjoint F) ^ (b * b) = Nat.card (Fin b → perp A.1) := by
  have h2 := Quad.two (F := F)
  obtain ⟨f⟩ := exists_frame (A.2.finrank.trans hb)
  have hH : Nat.card (selfAdjoint (Matrix (Fin b) (Fin b) F)) = Nat.card (skewAdjoint F) ^ (b * b) := by
    refine Nat.pow_left_injective two_ne_zero ?_
    dsimp only; rw [card_self_sq F, pow_right_comm, card_skew F, card_self_sq F, Matrix, Nat.card_fun, Nat.card_fun, pow_mul]; simp
  have haa : ∀ i j, ⟪f.a i, f.a j⟫ = 0 := fun i j => A.2.iso (f.mem i) _ (f.mem j)
  let Dual (d : Fin b → W) : Prop := ∀ i j, ⟪d i, f.a j⟫ = if i = j then 1 else 0
  have gram : ∀ d, Dual d → ∀ (G : Matrix (Fin b) (Fin b) F) i j,
      ⟪d i + ∑ k, G i k • f.a k, d j + ∑ k, G j k • f.a k⟫ = ⟪d i, d j⟫ + G i j + star (G j i) := fun d hd G i j => by
    have hd' : ∀ k, ⟪f.a k, d j⟫ = if j = k then 1 else 0 := fun k => by rw [← Herm.conj, hd]; split_ifs <;> simp
    simp [haa, hd _ _, hd']
  have hmax : ∀ d, Dual d → (∀ i j, ⟪d i, d j⟫ = 0) → MaxIso (Submodule.span F (Set.range d)) := fun d hd h0 => by
    refine maxIso_of_finrank (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => mem_perp_span.2 (Set.forall_mem_range.2 (h0 i)))) ?_
    rw [finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc j => by simpa [hd _ _] using congrArg (⟪·, f.a j⟫) hc)]
    simp [hb]
  have hex : ∀ (A' : {A' : MaximalIsotropic F W // A.1 ⊓ A'.1 = ⊥}) i, ∃ x ∈ A'.1.1, ∀ j, ⟪x, f.a j⟫ = if i = j then 1 else 0 := fun A' i => by
    have h : f.d i ∈ perp (perp A'.1.1 ⊓ A.1) := fun y hy => by
      have k : y = 0 := A'.2.le ⟨hy.2, A'.1.2.max y hy.1 (A.2.iso hy.2 y hy.2)⟩
      simp [k]
    rw [perp_inf, perp_perp] at h
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 h
    exact ⟨x, hx, fun j => by simp [← f.dual, ← e, hy _ (f.mem j)]⟩
  choose d hm hd using hex
  have h0 : ∀ A' i j, ⟪d A' i, d A' j⟫ = 0 := fun A' i j => A'.1.2.iso (hm A' i) _ (hm A' j)
  have hs : ∀ A', Submodule.span F (Set.range (d A')) = A'.1.1 := fun A' =>
    (hmax _ (hd A') (h0 A')).eq_of_le A'.1.2.iso (Submodule.span_le.2 (Set.range_subset_iff.2 (hm A')))
  rw [← hH, ← Nat.card_prod]
  refine Nat.card_eq_of_bijective (fun x i => ⟨d x.1 i + ∑ k, x.2.1 i k • f.a k - f.d i, f.mem_perp.2 fun j => by simp [hd, haa, f.dual]⟩) ⟨?_, ?_⟩
  · rintro ⟨A₁, G₁⟩ ⟨A₂, G₂⟩ e
    simp only [funext_iff, Subtype.mk.injEq, sub_left_inj] at e
    obtain rfl : G₁ = G₂ := by
      ext i j
      have k := gram _ (hd A₁) G₁.1 i j
      rw [e, e, gram _ (hd A₂), h0, h0, Matrix.IsHermitian.apply G₁.2, Matrix.IsHermitian.apply G₂.2] at k
      exact mul_left_cancel₀ h2 (by linear_combination -k)
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl
    rw [← hs, ← hs, show d A₁ = d A₂ from funext fun i => add_right_cancel (e i)]
  · intro y
    obtain ⟨x, hx, hD⟩ : ∃ x : Fin b → W, (∀ i, x i - f.d i = y i) ∧ Dual x :=
      ⟨fun i => y i + f.d i, by simp, fun i j => by simp [f.dual, (y i).2 _ (f.mem j)]⟩
    let u (i : Fin b) : W := x i + ∑ k, (-(⟪x i, x k⟫ / 2)) • f.a k
    have hu : Dual u := fun i j => by simp [u, hD _ _, haa]
    have hM := hmax u hu fun i j => (gram x hD (fun i k => -(⟪x i, x k⟫ / 2)) i j).trans (by simp; field_simp; ring)
    have hz : ∀ v ∈ Submodule.span F (Set.range u), (∀ j, ⟪v, f.a j⟫ = 0) → v = 0 := fun v hv h => by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
      simp [hu _ _] at h; simp [h]
    let A' : {A' : MaximalIsotropic F W // A.1 ⊓ A'.1 = ⊥} := ⟨⟨_, hM⟩, eq_bot_iff.2 fun v hv => hz v hv.2 fun j => A.2.iso hv.1 _ (f.mem j)⟩
    refine ⟨(A', ⟨Matrix.of fun i k => ⟪x i, x k⟫ / 2, Matrix.IsHermitian.ext (by simp)⟩), funext fun i => Subtype.ext ?_⟩
    have e : d A' i = u i := sub_eq_zero.1 (hz _ (sub_mem (hm A' i) (Submodule.subset_span ⟨i, rfl⟩)) fun j => by simp [hd, hu _ _])
    simp [e, u, hx]
end ArtinSoluble.T.Weil
