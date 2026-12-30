import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Defs
open CategoryTheory Limits Opposite Simplicial ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A S : Type} [CommGroup A] [MulAction A S] {m n : SimplexCategoryᵒᵖ} {k : ℕ}

lemma Stuck.smul {s : S} (h : Stuck A s) (a : A) : Stuck A (a • s) := h.map (a • ·) (smul_comm a)

variable (A S) in
structure Reps where
  J : Type
  rep : J → S
  inj : Function.Injective fun x : A × J => x.1 • rep x.2
  cases : ∀ s, Stuck A s ∨ ∃ (a : A) (j : J), a • rep j = s

variable (A S) in
lemma nonempty_reps : Nonempty (Reps A S) := by
  refine ⟨{o : MulAction.orbitRel.Quotient A S // ¬ Stuck A o.out}, (·.1.out), ?_, fun s => or_iff_not_imp_left.2 fun h => ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ (h : a • i.1.out = b • j.1.out)
    have h : (a⁻¹ * b) • j.1.out = i.1.out := by rw [mul_smul, ← h, inv_smul_smul]
    obtain rfl : i = j := Subtype.ext (Quotient.out_equiv_out.1 ⟨_, h⟩)
    exact Prod.ext (inv_mul_eq_one.1 (by_contra fun e => i.2 ⟨_, e, h⟩)) rfl
  · obtain ⟨a, ha⟩ := (MulAction.orbitRel A S).symm (Quotient.mk_out s)
    exact ⟨a, ⟨⟦s⟧, fun e => h (ha ▸ e.smul a)⟩, ha⟩

lemma Reps.not_stuck (r : Reps A S) (a : A) (j : r.J) : ¬ Stuck A (a • r.rep j) := fun ⟨b, hb, h⟩ =>
  hb (by simpa using @r.inj (b * a, j) (a, j) ((mul_smul ..).trans h))

lemma Reps.extend (r : Reps A S) {T : Type} (f : A → r.J → T) (t : T) :
    ∃ F : S → T, (∀ a j, F (a • r.rep j) = f a j) ∧ ∀ s, Stuck A s → F s = t :=
  ⟨Function.extend (fun x : A × r.J => x.1 • r.rep x.2) f.uncurry fun _ => t, fun a j => r.inj.extend_apply _ _ (a, j),
    fun _ h => Function.extend_apply' _ _ _ fun ⟨x, e⟩ => r.not_stuck x.1 x.2 (e ▸ h)⟩

section dim
variable {Z Z' : SSet.{0}}

variable (Z) in
def dm (x : Z.obj n) : ℕ := sInf {k | ∃ (α : op ⦋k⦌ ⟶ n) (y : Z _⦋k⦌), Z.map α y = x}

lemma exists_map_eq_of_simplexDim_eq {x : Z.obj n} (h : dm Z x = k) : ∃ (α : op ⦋k⦌ ⟶ n) (y : Z _⦋k⦌), Z.map α y = x :=
  h ▸ Nat.sInf_mem (s := {k | ∃ (α : op ⦋k⦌ ⟶ n) (y : Z _⦋k⦌), Z.map α y = x}) ⟨n.unop.len, 𝟙 n, x, Z.map_id_apply n x⟩

lemma simplexDim_map_le_len (α : m ⟶ n) (y : Z.obj m) : dm Z (Z.map α y) ≤ m.unop.len := Nat.sInf_le ⟨α, y, rfl⟩

lemma simplexDim_map_le (θ : m ⟶ n) (x : Z.obj m) : dm Z (Z.map θ x) ≤ dm Z x := by
  obtain ⟨α, y, h⟩ := exists_map_eq_of_simplexDim_eq (rfl : dm Z x = _)
  exact Nat.sInf_le ⟨α ≫ θ, y, by simp [h]⟩

lemma dm_app_le (f : Z ⟶ Z') (x : Z.obj n) : dm Z' (f.app n x) ≤ dm Z x := by
  obtain ⟨α, y, h⟩ := exists_map_eq_of_simplexDim_eq (rfl : dm Z x = _)
  exact Nat.sInf_le ⟨α, f.app _ y, by rw [← NatTrans.naturality_apply, h]⟩

lemma simplexDim_lt_of_hasDimensionLT (h : Z.HasDimensionLT k) (x : Z.obj n) : dm Z x < k := by
  obtain ⟨j, f, _, y, rfl⟩ := Z.exists_nonDegenerate (n := n.unop.len) x
  exact (simplexDim_map_le_len _ _).trans_lt (Z.dim_lt_of_nonDegenerate y k)

lemma epi_of_le_simplexDim {α : op ⦋k⦌ ⟶ n} {y : Z _⦋k⦌} (h : k ≤ dm Z (Z.map α y)) : Epi α.unop := by
  rw [SimplexCategory.epi_iff_surjective]
  rcases k with _ | k
  · exact fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  by_contra e
  obtain ⟨i, β, e⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ e
  obtain rfl : α = (SimplexCategory.δ i).op ≫ β.op := Quiver.Hom.unop_inj e
  rw [Z.map_comp_apply] at h
  exact k.not_succ_le_self (h.trans (simplexDim_map_le_len _ _))

lemma exists_retr (α : m ⟶ n) (_ : Epi α.unop) : ∃ β : n ⟶ m, ∀ y, Z.map β (Z.map α y) = y := by
  obtain ⟨⟨s, h⟩⟩ := isSplitEpi_of_epi α.unop
  exact ⟨s.op, fun y => by rw [← Z.map_comp_apply, show α ≫ s.op = 𝟙 _ from Quiver.Hom.unop_inj h, Z.map_id_apply]⟩

lemma dm_map_of_epi (α : m ⟶ n) (h : Epi α.unop) (y : Z.obj m) : dm Z (Z.map α y) = dm Z y := by
  obtain ⟨β, h⟩ := exists_retr (Z := Z) α h
  exact (simplexDim_map_le _ _).antisymm (by simpa only [h] using simplexDim_map_le β (Z.map α y))

lemma eq_and_eq_of_le_dm_map {α β : op ⦋k⦌ ⟶ n} {y z : Z _⦋k⦌} (h : k ≤ dm Z (Z.map α y)) (e : Z.map α y = Z.map β z) : y = z ∧ α = β := by
  have nd {α : op ⦋k⦌ ⟶ n} {y} (h : k ≤ dm Z (Z.map α y)) : y ∈ Z.nonDegenerate k := by
    rintro ⟨j, hj, f, z, rfl⟩
    exact hj.not_ge (h.trans ((simplexDim_map_le _ _).trans (simplexDim_map_le_len _ _)))
  obtain ⟨⟨n⟩⟩ := n
  have := epi_of_le_simplexDim h
  exact ⟨congrArg Subtype.val (Z.unique_nonDegenerate_simplex _ α.unop ⟨y, nd h⟩ rfl β.unop ⟨z, nd (e ▸ h)⟩ e),
    Quiver.Hom.unop_inj (Z.unique_nonDegenerate_map _ α.unop ⟨y, nd h⟩ rfl β.unop ⟨z, nd (e ▸ h)⟩ e)⟩

end dim

variable {X Y : Space A}

variable (X k) in
abbrev sk : Space A :=
  spaceMk (fun n => {x : X.V.obj n // dm X.V x < k}) (fun θ x => ⟨X.V.map θ x.1, (simplexDim_map_le _ _).trans_lt x.2⟩)
    (fun a x => ⟨a • x.1, (dm_app_le _ _).trans_lt x.2⟩) (by simp) (by simp) (by simp) (by simp [mul_smul]) (by simp [face_smul])

variable (X k) in
def skι : sk k X ⟶ X := homMk (fun _ x => x.1) (fun _ _ => rfl) fun _ _ _ => rfl

variable (A S k) in
abbrev cells : Space A :=
  spaceMk (fun n => S × (op ⦋k⦌ ⟶ n)) (fun θ x => (x.1, x.2 ≫ θ)) (fun a x => (a • x.1, x.2)) (by simp) (by simp) (by simp)
    (by simp [mul_smul]) (by simp)

unseal SimplexCategory.Hom in
lemma dm_cells_lt_iff_not_epi (x : (cells A S k).V.obj n) : dm _ x < k ↔ ¬ Epi x.2.unop := by
  rw [← not_le, not_iff_not]
  refine ⟨epi_of_le_simplexDim (Z := (cells A S k).V) (α := x.2) (y := (x.1, 𝟙 _)), fun h => ?_⟩
  obtain ⟨α, y, e⟩ := exists_map_eq_of_simplexDim_eq (rfl : dm _ x = _)
  have : Epi (α.unop ≫ y.2.unop) := by rwa [← e] at h
  have := epi_of_epi α.unop y.2.unop
  exact (SimplexCategory.len_le_of_epi y.2.unop :)

structure Attach (k : ℕ) (u : Y ⟶ X) : Prop where
  low : ∀ {n} (y : Y.V.obj n), dm X.V (u.hom.app n y) < k → dm Y.V y < k
  inj : ∀ {n} (y y' : Y.V.obj n), u.hom.app n y = u.hom.app n y' → ¬ dm X.V (u.hom.app n y) < k → y = y'
  surj : ∀ {n} (x : X.V.obj n), dm X.V x < k ∨ ∃ y, u.hom.app n y = x

lemma exists_attach (h : ∀ n (x : X.V.obj n), dm X.V x < k + 1) : ∃ (S : Type) (_ : MulAction A S) (u : cells A S k ⟶ X), Attach k u := by
  let S : SubMulAction A (X.V _⦋k⦌) := ⟨{y | k ≤ dm X.V y}, fun a y h =>
    le_trans h ((congrArg (dm X.V) (inv_smul_smul a y)).ge.trans (dm_app_le _ _))⟩
  refine ⟨S, inferInstance, homMk (fun _ x => X.V.map x.2 x.1.1) (fun θ x => X.V.map_comp_apply x.2 θ x.1.1) fun _ a x => face_smul x.2 a x.1.1,
    fun y h => (dm_cells_lt_iff_not_epi y).2 fun e => h.not_ge (le_trans y.1.2 (dm_map_of_epi y.2 e y.1.1).ge), fun y y' e h => ?_,
    fun x => (Nat.lt_succ_iff_lt_or_eq.1 (h _ x)).imp_right fun e => ?_⟩
  · have := eq_and_eq_of_le_dm_map (α := y.2) (β := y'.2) (y := y.1.1) (z := y'.1.1) (not_lt.1 h) e
    exact Prod.ext (Subtype.ext this.1) this.2
  · obtain ⟨α, y, rfl⟩ := exists_map_eq_of_simplexDim_eq e
    exact ⟨(⟨y, e.ge.trans (simplexDim_map_le _ _)⟩, α), rfl⟩

@[simp] lemma dm_aut_smul (g : Aut X) (x : X.V.obj n) : dm X.V (g • x) = dm X.V x :=
  (dm_app_le _ _).antisymm ((congrArg (dm X.V) (inv_smul_smul g x)).ge.trans (dm_app_le _ _))

@[simp] lemma simplexDim_smul (g : A) (x : X.V.obj n) : dm X.V (g • x) = dm X.V x :=
  (dm_app_le _ _).antisymm ((congrArg (dm X.V) (inv_smul_smul g x)).ge.trans (dm_app_le _ _))

lemma exists_col {G : Type} [CommGroup G] (ρ : G →* Aut X) : ∃ c : ∀ n, X.V.obj n → G, (∀ n (a : A) x, c n (a • x) = c n x) ∧
    (∀ m n (θ : m ⟶ n) x, dm X.V (X.V.map θ x) = dm X.V x → c n (X.V.map θ x) = c m x) ∧
    ∀ n g x, ∃ a : A, ρ (c n (ρ g • x) / (g * c n x)) • x = a • x := by
  obtain ⟨nd, hnd⟩ : ∃ nd : ∀ n, X.V.obj n → Σ k, X.V _⦋k⦌,
      ∀ n k (α : op ⦋k⦌ ⟶ n) y, dm X.V (X.V.map α y) = k → nd n (X.V.map α y) = ⟨k, y⟩ := by
    have (n) (x : X.V.obj n) : ∃ t : Σ k, X.V _⦋k⦌, ∀ k (α : op ⦋k⦌ ⟶ n) y, dm X.V x = k → X.V.map α y = x → t = ⟨k, y⟩ := by
      obtain ⟨α, y, e⟩ := exists_map_eq_of_simplexDim_eq (rfl : dm _ x = _)
      refine ⟨⟨_, y⟩, ?_⟩
      rintro _ β z rfl h
      rw [(eq_and_eq_of_le_dm_map (congrArg (dm _) e).ge (e.trans h.symm)).1]
    choose nd h using this
    exact ⟨nd, fun n k α y e => h n _ k α y e rfl⟩
  have spec {n} (x : X.V.obj n) : ∃ k, dm X.V x = k ∧ ∃ (α : op ⦋k⦌ ⟶ n) (y : _), X.V.map α y = x := ⟨_, rfl, exists_map_eq_of_simplexDim_eq rfl⟩
  obtain ⟨c, h1, h2⟩ : ∃ c : (Σ k, X.V _⦋k⦌) → G, (∀ (a : A) t, c (a • t) = c t) ∧ ∀ g t, ∃ a : A, ρ (c (ρ g • t) / (g * c t)) • t = a • t := by
    let T := Σ k, X.V _⦋k⦌
    let _ : MulAction (G × A) T :=
      { smul x t := ρ x.1 • x.2 • t
        one_smul t := show ρ 1 • (1 : A) • t = t by simp
        mul_smul x y t := show ρ (x.1 * y.1) • (x.2 * y.2) • t = ρ x.1 • x.2 • ρ y.1 • y.2 • t by
          rw [map_mul, mul_smul, mul_smul, smul_comm (ρ y.1)] }
    obtain ⟨o, o1, o2⟩ : ∃ o : T → T, (∀ g (a : A) t, o (ρ g • a • t) = o t) ∧ ∀ t, ∃ (g : G) (a : A), ρ g • a • o t = t :=
      ⟨fun t => (⟦t⟧ : MulAction.orbitRel.Quotient (G × A) T).out, fun g a t => congrArg _ (_root_.Quotient.sound ⟨(g, a), rfl⟩),
        fun t => ((MulAction.orbitRel (G × A) T).symm (Quotient.mk_out t)).elim fun x h => ⟨x.1, x.2, h⟩⟩
    refine ⟨fun t => Classical.epsilon fun g => ∃ a : A, ρ g • a • o t = t, fun a t => congrArg _ (funext fun g => propext ?_), fun g t => ?_⟩
    · rw [show o (a • t) = o t by simpa using o1 1 a t, (Equiv.mulLeft a).surjective.exists]
      simp [mul_smul, smul_comm (ρ g) a]
    · have key (u v : G) : (∃ a : A, ρ u • a • o (ρ g • t) = ρ g • t) → (∃ a : A, ρ v • a • o t = t) → ∃ a : A, ρ (u / (g * v)) • t = a • t := by
        rw [show o (ρ g • t) = o t by simpa using o1 g 1 t]
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨b / a, smul_left_cancel (ρ g) ?_⟩
        rw [smul_comm (ρ g) (b / a), ← ha, ← smul_comm (ρ u), smul_smul (b / a), div_mul_cancel]
        nth_rw 1 [← hb]
        rw [smul_smul, smul_smul, ← map_mul, ← map_mul, mul_right_comm, mul_div_cancel]
      exact key _ _ (Classical.epsilon_spec (o2 _)) (Classical.epsilon_spec (o2 _))
  refine ⟨fun n x => c (nd n x), fun n a x => ?_, fun m n θ x h => ?_, fun n g x => ?_⟩ <;> obtain ⟨k, e, α, y, rfl⟩ := spec x <;> dsimp only
  · rw [← face_smul, hnd _ _ _ _ e, hnd _ _ _ _ (by rwa [face_smul, simplexDim_smul])]; exact h1 a ⟨k, y⟩
  · rw [← X.V.map_comp_apply] at h ⊢
    rw [hnd _ _ _ _ e, hnd _ _ _ _ (h.trans e)]
  · rw [← face_aut _ (ρ g), hnd _ _ _ _ e, hnd _ _ _ _ (by rwa [face_aut, dm_aut_smul])]
    refine (h2 g ⟨k, y⟩).imp fun a h => ?_
    rw [← face_aut, ← face_smul]
    exact congrArg _ (sigma_mk_injective (β := fun k => X.V _⦋k⦌) h)

end ArtinAllFields.GammaSpaceModel.Dual
