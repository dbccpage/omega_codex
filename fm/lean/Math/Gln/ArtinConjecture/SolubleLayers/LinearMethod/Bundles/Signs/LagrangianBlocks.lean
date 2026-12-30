import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.LagrangianSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.GramDeterminant
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Lagrangian
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Charts Function Matrix Module
set_option linter.unusedSectionVars false
variable {ι G R κ : Type} [Fintype ι] [DecidableEq ι] [Group G] [Fintype G] [DecidableEq G] [CommRing R] [Field κ] [Algebra κ R]
  {W V : Submodule κ (ι × G ⊕ ι × G → κ)} {x : ι → κ} (η : G →* R) {χ : G →* κ}

abbrev tr (g : G) (v : ι × G ⊕ ι × G → κ) := v ∘ Sum.map (Prod.map id (g * ·)) (Prod.map id (g * ·))

@[simps -isSimp] def proj : (ι × G ⊕ ι × G → κ) →ₗ[κ] ι ⊕ ι → R where
  toFun v k := ∑ g, η g⁻¹ * algebraMap κ R (v (k.map (·, g) (·, g)))
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Algebra.smul_def, Finset.mul_sum, mul_left_comm]

theorem sum_left (f : G → R) (h) : ∑ g, η g⁻¹ * f (h * g) = η h * ∑ g, η g⁻¹ * f g := by
  rw [Finset.mul_sum]; exact Fintype.sum_equiv (.mulLeft h) _ _ fun g => by rw [← mul_assoc, mul_comm (η h), ← map_mul]; simp

theorem sum_right (f : G → R) (h) : ∑ g, η g⁻¹ * f (g * h) = η h * ∑ g, η g⁻¹ * f g := by
  rw [Finset.mul_sum]; exact Fintype.sum_equiv (.mulRight h) _ _ fun g => by simp only [← mul_assoc, ← map_mul]; simp

theorem proj_tr (g) (v : ι × G ⊕ ι × G → κ) : proj η (tr g v) = η g • proj η v := by
  ext k; exact Eq.trans (by cases k <;> rfl) (sum_left η (fun g => algebraMap κ R (v (k.map (·, g) (·, g)))) g)

@[simps] def emb : (ι ⊕ ι → R) →ₗ[R] ι × G ⊕ ι × G → R where
  toFun v := Sum.elim (fun z => η z.2 * v (.inl z.1)) fun z => η z.2 * v (.inr z.1)
  map_add' _ _ := by ext (k | k) <;> simp [mul_add]
  map_smul' _ _ := by ext (k | k) <;> simp [mul_left_comm]

theorem emb_proj (v : ι × G ⊕ ι × G → κ) : emb η (proj η v) = ∑ g, η g⁻¹ • (algebraMap κ R ∘ tr g v) := by
  ext (⟨q, h⟩ | ⟨q, h⟩) <;> simp [proj_apply, ← sum_right]

variable (W) in
def blk : Submodule R (ι ⊕ ι → R) := .span R (proj η '' (W : Set (ι × G ⊕ ι × G → κ)))

theorem proj_mem {v} (h : v ∈ W) : proj η v ∈ blk W η := Submodule.subset_span ⟨v, h, rfl⟩

abbrev mat (v : ι → ι × G ⊕ ι × G → κ) : Matrix (ι ⊕ ι) ι R := of fun k j => proj η (v j) k

variable (W x) in
structure Bas (v : ι → ι × G ⊕ ι × G → κ) : Prop where
  stable : ∀ g, ∀ u ∈ W, tr g u ∈ W
  inj : ∀ u ∈ W, sl (x ∘ Prod.fst) u = 0 → u = 0
  mem : ∀ j, v j ∈ W
  val : ∀ j q g, v j (.inl (q, g)) + x q * v j (.inr (q, g)) = if g = 1 then if q = j then 1 else 0 else 0

namespace Bas
variable {v : ι → ι × G ⊕ ι × G → κ} (h : Bas W x v)
include h

theorem blk_eq : blk W η = colSpan (mat η v) := by
  rw [colSpan, range_mulVecLin]
  refine Submodule.span_eq_span (Set.forall_mem_image.2 fun u m => ?_) (Set.forall_mem_range.2 fun j => proj_mem η (h.mem j))
  obtain ⟨a, e⟩ : ∃ a, sl (x ∘ Prod.fst) u = a := ⟨_, rfl⟩
  rw [sub_eq_zero.1 (h.inj (u - ∑ j, ∑ g, a (j, g) • tr g⁻¹ (v j))
    (sub_mem m (sum_mem fun j _ => sum_mem fun g _ => W.smul_mem _ (h.stable _ _ (h.mem j)))) (by
      simp only [map_sub, map_sum, _root_.map_smul, e]; ext ⟨q, g⟩; simp [h.val, inv_mul_eq_one]))]
  simp only [map_sum, _root_.map_smul, proj_tr]
  exact sum_mem fun j _ => sum_mem fun g _ => Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem slM_mat_eq_one : slM (algebraMap κ R ∘ x) (mat η v) = 1 := by
  ext q j
  trans ∑ g, η g⁻¹ * algebraMap κ R (v j (.inl (q, g)) + x q * v j (.inr (q, g)))
  · simp [slM, proj_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  · simp [h.val, apply_ite (algebraMap κ R), Matrix.one_apply]

theorem sl_eq (y) : sl (algebraMap κ R ∘ x) (mat η v *ᵥ y) = y := by rw [sl_mulVec, h.slM_mat_eq_one, one_mulVec]

theorem mem_blk {u} : u ∈ blk W η ↔ ∃ y, mat η v *ᵥ y = u := by rw [h.blk_eq]; rfl

theorem exists_ne (π : R →+* κ) : ∃ J, π (pluckerVector₂ (mat η v) (sel J)) ≠ 0 := by
  by_contra! n
  simpa [h.slM_mat_eq_one, phi, n] using congrArg π (phi_pluck (mat η v) (algebraMap κ R ∘ x))

theorem iso (iso : ∀ u ∈ W, ∀ u' ∈ W, form (Prod.map id (·⁻¹)) u u' = 0) : ∀ u ∈ blk W η, ∀ u' ∈ blk W η, form id u u' = 0 := by
  have form_eq : ∀ {α : Type} [Fintype α] {c : α → α}, Involutive c → ∀ v v' : α ⊕ α → R, form c v v' = ∑ k, v k * v' (dual c k) := fun hc v v' => by
    rw [form, Finset.sum_add_distrib, Fintype.sum_sum_type]
    exact congrArg _ (Fintype.sum_bijective _ hc.bijective _ _ fun i => by simp [dual, hc i])
  have c : Involutive (Prod.map id (·⁻¹) : ι × G → _) := fun ⟨_, _⟩ => by simp
  have : ∀ i j, form id (proj η (v i)) (proj η (v j)) = 0 := fun i j => by
    trans form (Prod.map id (·⁻¹)) (algebraMap κ R ∘ v i) (emb η (proj η (v j)))
    · generalize proj η (v j) = u
      rw [form_eq c, form_eq (c := id) fun _ => rfl]
      simp [proj_apply, dual, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [emb_proj, form_eq c]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun g _ => by rw [← Finset.smul_sum, ← form_eq c, form_map, iso _ (h.mem i) _ (h.stable g _ (h.mem j))]; simp
  simp only [h.mem_blk η]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [form_mulVec]
  exact Finset.sum_eq_zero fun j _ => by rw [form_comm, form_mulVec]; simp [this]

theorem eig_inj {u} (m : emb χ u ∈ W) (z : sl x u = 0) : u = 0 := by
  have := h.inj _ m (funext fun k => by have := congrFun z k.1; simp at this ⊢; linear_combination χ k.2 * this)
  ext k; have := congrFun this (k.map (·, 1) (·, 1)); cases k <;> simpa

variable {η} in
theorem red (π : R →ₐ[κ] κ) (e : ∀ g, π (η g) = χ g) {u} : emb χ u ∈ W ↔ ∃ a ∈ blk W η, π ∘ a = u := by
  have key : ∀ y, emb χ (π ∘ (mat η v *ᵥ y)) ∈ W := fun y => by
    rw [show π ∘ (mat η v *ᵥ y) = ∑ j, π (y j) • proj χ (v j) by ext; simp [mulVec, dotProduct, proj_apply, e, mul_comm]]
    simp only [map_sum, _root_.map_smul, emb_proj]
    exact sum_mem fun j _ => W.smul_mem _ (sum_mem fun g _ => W.smul_mem _ (h.stable g _ (h.mem j)))
  simp only [h.mem_blk η, exists_exists_eq_and]
  refine ⟨fun m => ⟨algebraMap κ R ∘ sl x u, sub_eq_zero.1 (h.eig_inj (χ := χ) (by rw [map_sub]; exact sub_mem (key _) m) ?_)⟩, fun ⟨y, e⟩ => e ▸ key y⟩
  rw [map_sub, sub_eq_zero]; ext q
  simpa using congrArg (fun f => π (f q)) (h.sl_eq η (algebraMap κ R ∘ sl x u))

theorem eig : blk W χ = W.comap (emb χ) := by ext; simp [h.red (η := χ) (χ := χ) (.id κ κ) fun _ => rfl]

theorem finrank : finrank κ (blk W χ) = Fintype.card ι := by
  rw [h.blk_eq, colSpan, LinearMap.finrank_range_of_inj (f := (mat χ v).mulVecLin) (LeftInverse.injective (g := sl x) (h.sl_eq χ))]; simp

theorem mem_of_blk (η : Bool → G →* R) (sep : ∀ a : G → κ, (∀ b, ∑ g, η b g⁻¹ * algebraMap κ R (a g) = 0) → a = 0) {u u'}
    (m : u' ∈ W) (e : sl (x ∘ Prod.fst) u' = sl (x ∘ Prod.fst) u) (k : ∀ b, proj (η b) u ∈ blk W (η b)) : u ∈ W := by
  suffices u' - u = 0 from sub_eq_zero.1 this ▸ m
  rw [← sub_eq_zero, ← map_sub] at e
  replace k := fun b => sub_mem (proj_mem (η b) m) (k b)
  simp only [← map_sub] at k
  generalize u' - u = a at *
  have : ∀ b, proj (η b) a = 0 := fun b => by
    obtain ⟨y, hy⟩ := (h.mem_blk _).1 (k b)
    have z : ∀ z, a (.inl z) = -(x z.1 * a (.inr z)) := fun z => eq_neg_of_add_eq_zero_left (congrFun e z)
    rw [← hy, show y = 0 by rw [← h.sl_eq (η b) y, hy]; ext; simp [proj_apply, z, Finset.mul_sum, mul_left_comm], mulVec_zero]
  have := fun k => congrFun (sep (fun g => a (Sum.map (·, g) (·, g) k)) fun b => congrFun (this b) k)
  ext (k | k); exacts [this (.inl k.1) k.2, this (.inr k.1) k.2]

end Bas

theorem Bas.drops {P : Type} [DecidableEq P] {Q Q' : Finset P} (s : Q ⊆ Q') {W : Submodule κ (Q' × G ⊕ Q' × G → κ)} {V x v} (h : Bas W x v)
    (k : Bas V (x ∘ inc s) fun j => v (inc s j) ∘ Sum.map (Prod.map (inc s) id) (Prod.map (inc s) id)) (z : ∀ q : Q', q.1 ∉ Q → x q = 0) :
    Drops s (blk V η) (blk W η) := by
  have val : ∀ y (q : Q'), q.1 ∉ Q → (mat η v *ᵥ y) (.inl q) = y q := fun y q n => by simpa [z q n] using congrFun (h.sl_eq η y) q
  have res : ∀ y, Unr Q (mat η v *ᵥ y) →
      mat η (fun j => v (inc s j) ∘ Sum.map (Prod.map (inc s) id) (Prod.map (inc s) id)) *ᵥ (y ∘ inc s) = rs s (mat η v *ᵥ y) := fun y u =>
    funext fun i => Fintype.sum_of_injective (inc s) (fun _ _ => by simp) _ _ (fun q n => by
      have n : q.1 ∉ Q := fun m => n ⟨⟨q, m⟩, rfl⟩
      exact mul_eq_zero_of_right _ ((val y q n).symm.trans (u q n))) fun q => by cases i <;> rfl
  constructor <;> simp only [h.mem_blk η, k.mem_blk η, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and]
  · exact fun y u => ⟨_, res y u⟩
  · intro y u e
    have := k.sl_eq η (y ∘ inc s)
    rw [res y u, e, map_zero] at this
    rw [show y = 0 from funext fun q => if m : q.1 ∈ Q then congrFun this.symm ⟨q, m⟩ else (val y q m).symm.trans (u q m), mulVec_zero]
  · intro y
    have u : Unr Q (mat η v *ᵥ fun q => if m : q.1 ∈ Q then y ⟨q, m⟩ else 0) := fun q n => by rw [val _ q n, dif_neg n]
    exact ⟨_, u, by rw [← res _ u]; congr 1; ext; simp⟩
  · exact fun a => ⟨a, val a⟩

theorem same_minors {M N : Matrix (ι ⊕ ι) ι R} {β : Finset ι → R} (u : ∃ J, IsUnit (β J)) (uM : ∃ J, IsUnit (pluckerVector₂ M (sel J)))
    (hM : ∀ J I, pluckerVector₂ M (sel J) * β I = pluckerVector₂ M (sel I) * β J) (hN : ∀ J I, pluckerVector₂ N (sel J) * β I = pluckerVector₂ N (sel I) * β J) (J B)
    (e : colSpan N = Charts.graph J B) : ∃ A, colSpan M = Charts.graph J A ∧ ∀ I, pminor A I = pminor B I := by
  have b : IsUnit (β J) := u.elim fun I u => isUnit_of_mul_isUnit_right (hN J I ▸ (exists_chart_iff.1 ⟨B, e⟩).mul u)
  obtain ⟨A, f⟩ := (exists_chart_iff (M := M) (J := J)).2 (uM.elim fun I u => isUnit_of_mul_isUnit_left (hM I J ▸ u.mul b))
  have key : ∀ {M A}, colSpan M = Charts.graph J A → (∀ I, pluckerVector₂ M (sel J) * β I = pluckerVector₂ M (sel I) * β J) → ∀ I, pminor A I * β J = β (symmDiff J I) :=
    fun e h I => (exists_chart_iff.1 ⟨_, e⟩).mul_left_cancel (by
      rw [h, congrFun (pluckerVector₂_eq_of_le e.le) (sel (symmDiff J I)), Pi.smul_apply, pluckerVector₂_frame_symmDiff, smul_eq_mul, mul_assoc])
  exact ⟨A, f, fun I => b.mul_right_cancel ((key f (hM J) I).trans (key e (hN J) I).symm)⟩

theorem finrank_split (h2 : (2 : κ) ≠ 0) (χ : Bool → G →* κ) {σ : G} (hσ : σ ≠ 1) (h0 : ∀ g, χ false g = 1) (h1 : ∀ g ≠ 1, χ true g = -1)
    (st : ∀ g, ∀ u ∈ W, tr g u ∈ W) : ∑ b, finrank κ (W.comap (emb (χ b))) = finrank κ W := by
  rw [Fintype.sum_bool, ← finrank_prod]
  refine (LinearEquiv.ofBijective (((emb (χ true)).submoduleComap W).coprod ((emb (χ false)).submoduleComap W))
    ⟨(injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ e => ?_, fun u => ?_⟩).finrank_eq
  · have : ∀ g k, χ true g * a.1 k + b.1 k = 0 := fun g k => by
      have := congrArg (·.1 (k.map (·, g) (·, g))) e; cases k <;> simpa [h0] using this
    have x := this 1; have y := this σ
    rw [map_one] at x; rw [h1 σ hσ] at y
    ext k <;> apply mul_left_cancel₀ h2 <;> change _ = 2 * 0
    exacts [by linear_combination x k - y k, by linear_combination x k + y k]
  have m : ∀ b, emb (χ b) (proj (χ b) u.1) ∈ W := fun b => by rw [emb_proj]; exact sum_mem fun g _ => W.smul_mem _ (st g _ u.2)
  refine ⟨(2 : κ)⁻¹ • (⟨_, m true⟩, ⟨_, m false⟩), ?_⟩
  rw [_root_.map_smul, inv_smul_eq_iff₀ h2, two_smul]
  refine Subtype.ext (?_ : emb _ (proj _ u.1) + emb _ (proj _ u.1) = u.1 + u.1)
  rw [emb_proj, emb_proj, ← Finset.sum_add_distrib, Fintype.sum_eq_single 1 fun g n => by rw [h0, h1 _ (inv_ne_one.2 n)]; simp]
  ext (⟨_, _⟩ | ⟨_, _⟩) <;> simp

end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
