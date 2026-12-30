import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.FreeBasis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
open Function SurfaceGroup

variable {g n : ℕ} (x y : Letter g n)

@[simp] def annulusBoundary : Letter g n → SurfaceGroup g (n + 1)
  | .inl i => gen (.inl i) * τ
  | .inr (.inl i) => τ⁻¹ * gen (.inr (.inl i))
  | .inr (.inr j) => gen (.inr (.inr j)) * τ

def left : SurfaceGroup g (n + 1) :=
  if block y < block x then annulusBoundary x else if block x < block y then τ * annulusBoundary x * τ⁻¹
  else if x = y then gen x else if x.isLeft then τ * annulusBoundary x * τ⁻¹ else annulusBoundary x

def right : SurfaceGroup g (n + 1) := if block x = block y then gen x else left x y

theorem left_right_mem {S : Subgroup (SurfaceGroup g (n + 1))} (hx : gen x ∈ S) (ht : τ ∈ S) :
    left x y ∈ S ∧ right x y ∈ S := by
  have hr : annulusBoundary x ∈ S := by rcases x with i | i | i <;> simp [mul_mem, hx, ht]
  have hl : left x y ∈ S := by unfold left; split_ifs <;> simp [mul_mem, hr, hx, ht, -annulusBoundary]
  exact ⟨hl, by unfold right; split_ifs <;> assumption⟩

def pushEnd (k : ℤˣ) : SurfaceGroup g (n + 1) →* SurfaceGroup g (n + 1) :=
  ofValues fun y => left x y ^ k.1 * gen y * (right x y ^ k.1)⁻¹

theorem pushEnd_τ (k : ℤˣ) : pushEnd x k τ = τ := by
  rw [pushEnd, ofValues_τ, prefixWord_split (v := gen) (MulAut.conj (annulusBoundary x ^ k.1)).toMonoidHom
    (MulAut.conj ((τ * annulusBoundary x * τ⁻¹) ^ k.1)).toMonoidHom (block_lt x)
    (fun y h => by simp only [left, right, h, h.ne', ↓reduceIte]; rfl)
    (fun y h => by simp only [left, right, h, h.ne, h.not_gt, ↓reduceIte]; rfl), prefixWord_gen]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rcases Int.units_eq_one_or k with rfl | rfl <;> rcases x with i | i | i <;> simp [left, right, mul_assoc]

theorem pushEnd_gen (k : ℤˣ) : pushEnd x k (gen y) = left x y ^ k.1 * gen y * (right x y ^ k.1)⁻¹ :=
  ofValues_gen ..

theorem pushEnd_left_and_right (k : ℤˣ) : pushEnd x k (left x y) = left x y ∧ pushEnd x k (right x y) = right x y :=
  left_right_mem x y (S := (pushEnd x k).eqLocus (.id _))
    (show pushEnd x k (gen x) = gen x by simp [pushEnd_gen, left, right]; group) (pushEnd_τ x k)

def push : MulAut (SurfaceGroup g (n + 1)) :=
  (pushEnd x 1).toMulEquiv (pushEnd x (-1))
    (MonoidHom.ext (ext_gen fun y => by simp [pushEnd_gen, pushEnd_left_and_right, mul_assoc]))
    (MonoidHom.ext (ext_gen fun y => by simp [pushEnd_gen, pushEnd_left_and_right, mul_assoc]))

@[simp] theorem push_τ : push x τ = τ := pushEnd_τ x 1

@[simp] theorem push_symm_τ : (push x).symm τ = τ := pushEnd_τ x (-1)

theorem push_gen : push x (gen y) = left x y * gen y * (right x y)⁻¹ := (pushEnd_gen x y 1).trans (by simp)

theorem push_symm_gen : (push x).symm (gen y) = (left x y)⁻¹ * gen y * right x y :=
  (pushEnd_gen x y (-1)).trans (by simp)

@[simp] theorem push_self : push x (gen x) = gen x := by simp [push_gen, left, right]

theorem push_pow_gen (k : ℕ) : (push x ^ k) (gen y) = left x y ^ k * gen y * (right x y ^ k)⁻¹ := by
  have : push x (left x y) = left x y ∧ push x (right x y) = right x y := pushEnd_left_and_right x y 1
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; simp [this, push_gen, pow_succ, mul_assoc]

theorem left_eq : ∃ e : ℤ, left x y = τ ^ e * gen x ∨ left x y = gen x * τ ^ e := by
  have : ∃ e ∈ [0, 1, (-1 : ℤ)], left x y = τ ^ e * gen x ∨ left x y = gen x * τ ^ e := by
    unfold left; split_ifs <;> rcases x with i | i | i <;> simp [mul_assoc]
  exact this.imp fun _ => And.right

theorem left_eq_mul_right : ∃ e : ℤ, left x y = τ ^ e * right x y := by
  suffices ∃ e ∈ [0, 1, (-1 : ℤ)], left x y = τ ^ e * right x y from this.imp fun _ => And.right
  by_cases h : block x = block y
  · rcases x with i | i | i
    · rcases block_eq_handle.1 h.symm with rfl | rfl <;> simp [left, right, mul_assoc]
    · rcases block_eq_handle.1 h.symm with rfl | rfl <;> simp [left, right]
    · obtain rfl := block_eq_cusp.1 h.symm; simp [left, right]
  · simp [right, h]

theorem map_left_right_eq_map_gen {G : Type} [Group G] (f : SurfaceGroup g (n + 1) →* G) (h : f τ = 1) :
    f (left x y) = f (gen x) ∧ f (right x y) = f (gen x) := by
  obtain ⟨k, hk⟩ := left_eq_mul_right x y
  have : f (left x y) = f (gen x) := by obtain ⟨e, he | he⟩ := left_eq x y <;> simp [he, h]
  exact ⟨this, by simpa [hk, h] using this⟩

def pushHom : SurfaceGroup g (n + 1) →* MulAut (SurfaceGroup g (n + 1)) := ofValues push

@[simp] theorem pushHom_gen : pushHom (gen x) = push x := ofValues_gen ..

@[simp] theorem pushHom_apply_τ : ∀ w : SurfaceGroup g (n + 1), pushHom w τ = τ :=
  mem_of_gen ((MulAction.stabilizer _ (τ (g := g) (n := n))).comap pushHom) (by simp)

theorem pushHom_mem : ∀ w, pushHom w ∈ PureAut g (n + 1) := by
  refine mem_of_gen ((PureAut g (n + 1)).comap pushHom) fun x => Fin.lastCases ?_ fun j => ?_
  · change IsConj τ (pushHom _ τ); rw [pushHom_apply_τ]
  · refine isConj_iff.2 ⟨left x (.inr (.inr j)), ?_⟩
    change _ * gen (.inr (.inr j)) * _ = pushHom _ (gen (.inr (.inr j)))
    rw [pushHom_gen, push_gen, right]
    split_ifs with h
    · simp [block_eq_cusp.1 h, left]
    · rfl

theorem map_pushHom {G : Type} [Group G] (f : SurfaceGroup g (n + 1) →* G) (h : f τ = 1) :
    ∀ w z, f (pushHom w z) = f w * f z * (f w)⁻¹ :=
  mem_of_gen
    { carrier := {w | ∀ z, f (pushHom w z) = f w * f z * (f w)⁻¹}
      one_mem' := by simp
      mul_mem' := fun hv hw z => by simp [hv _, hw _, mul_assoc]
      inv_mem' := fun {w} hw => (pushHom w).surjective.forall.2 fun z => by simp [hw z, mul_assoc] }
    fun x => ext_gen (f := f.comp (pushHom (gen x)).toMonoidHom)
      (f' := (MulAut.conj (f (gen x))).toMonoidHom.comp f) fun y => by simp [push_gen, map_left_right_eq_map_gen _ _ f h]

theorem pushHom_blockWord (k : Fin (g + n)) : ∃ e : ℤ, ∀ y : Letter g n, pushHom (blockWord gen k) (gen y) =
    MulAut.conj (τ ^ e * (if k < block y then τ else 1) * blockWord gen k *
      (if block y < k then τ else 1)) (gen y) := by
  simp only [MulAut.conj_apply]
  refine Fin.addCases (fun i => ⟨1, fun y => ?_⟩) (fun j => ⟨0, fun y => ?_⟩) k
  · rcases eq_or_ne (block y) i with h | h
    · rcases block_eq_handle.1 h with rfl | rfl <;> simp [push_gen, push_symm_gen, left, right, mul_assoc]
    · rcases h.lt_or_gt with l | l <;>
        simp [push_gen, push_symm_gen, left, right, mul_assoc, h.symm, l, l.not_gt]
  · rcases eq_or_ne (block y) (g + j) with h | h
    · simp [block_eq_cusp.1 h]
    · rcases h.lt_or_gt with l | l <;> simp [push_gen, left, right, mul_assoc, h.symm, l, l.not_gt]

theorem pushHom_prefixWord {k : ℕ} (hk : k ≤ g + n) : ∃ e : ℤ, ∀ y : Letter g n,
    pushHom (prefixWord gen k) (gen y) =
      MulAut.conj (τ ^ e * (if block y < k then τ⁻¹ else 1) * prefixWord gen k) (gen y) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih (by omega)
    obtain ⟨d, hd⟩ := pushHom_blockWord ⟨k, hk⟩
    have hB : pushHom (prefixWord gen k) (blockWord (g := g) (n := n) gen k) =
        MulAut.conj (τ ^ e * prefixWord gen k) (blockWord gen k) :=
      (map_blockWord (pushHom _).toMonoidHom fun y hy => (he y).trans (by simp [hy])).trans
        (map_blockWord (MulAut.conj _).toMonoidHom fun _ _ => rfl).symm
    refine ⟨d + e + 1, fun y => ?_⟩
    rw [prefixWord_succ, map_mul pushHom, MulAut.mul_apply, hd]
    simp only [MulAut.conj_apply] at he hB ⊢
    simp only [map_mul, map_inv, map_zpow, apply_ite (pushHom _), map_one, pushHom_apply_τ, he, hB]
    split_ifs <;> first | omega | group

theorem pushHom_τ : ∃ e : ℤ, pushHom (τ : SurfaceGroup g (n + 1)) = MulAut.conj (τ ^ e) := by
  obtain ⟨e, he⟩ := pushHom_prefixWord (le_refl (g + n))
  simp only [block_lt, prefixWord_gen, ↓reduceIte] at he
  refine ⟨2 - e, inv_injective ?_⟩
  rw [← map_inv, ← map_inv, aut_ext he]
  group

def dual : Letter g n → SurfaceGroup g (n + 1)
  | .inl i => gen (.inl i) * (gen (.inr (.inl i)))⁻¹ * (gen (.inl i))⁻¹
  | .inr (.inl i) => gen (.inl i) * gen (.inr (.inl i)) * gen (.inl i) * (gen (.inl i) * gen (.inr (.inl i)))⁻¹
  | .inr (.inr j) => (gen (.inr (.inr j)))⁻¹

theorem pushHom_dual : let z := if block y < block x then τ * gen y * τ⁻¹ else gen y
    MulAut.conj (τ * (dual x)⁻¹) (pushHom (dual x) z) = if y = x then crossed τ x else z := by
  simp only [MulAut.conj_apply]
  rcases eq_or_ne (block y) (block x) with h | h
  · rcases x with i | i | i <;>
      first | obtain rfl | rfl := block_eq_handle.1 h | obtain rfl := block_eq_cusp.1 h
    all_goals simp [dual, crossed, push_gen, push_symm_gen, left, right, mul_assoc]
  · simp only [mt (congrArg block) h, ↓reduceIte]
    rcases x with i | i | i <;> simp only [block_a, block_b, block_c] at h <;>
      rcases h.lt_or_gt with l | l <;>
      simp [dual, push_gen, push_symm_gen, left, right, mul_assoc, h.symm, l, l.not_gt]

theorem mul_conj {G : Type} [Group G] (f : MulAut G) (γ : G) : f * MulAut.conj γ = MulAut.conj (f γ) * f := by
  ext; simp

theorem isCrossing_pushHom : ∃ γ, IsCrossing x
    (MulAut.conj γ * pushHom (prefixWord gen (block x) * dual x * (prefixWord gen (block x))⁻¹)) := by
  obtain ⟨e, he⟩ := pushHom_prefixWord (block_lt x).le
  unfold IsCrossing
  generalize prefixWord (g := g) (n := n) gen (block x) = P at he ⊢
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = MulAut.conj (τ ^ e * P)⁻¹ * pushHom P := ⟨_, rfl⟩
  have ht : Φ τ = P⁻¹ * τ * P := by rw [hΦ, MulAut.mul_apply, MulAut.conj_apply, pushHom_apply_τ]; group
  have hz (y) : Φ (if block y < block x then τ * gen y * τ⁻¹ else gen y) = gen y := by
    simp only [hΦ, MulAut.mul_apply, MulAut.conj_apply] at he ⊢
    split_ifs with h <;> simp only [map_mul, map_inv, he, h, ↓reduceIte, pushHom_apply_τ] <;> group
  have hy (y) (h : block y = block x) : Φ (gen y) = gen y := by simpa [h] using hz y
  obtain ⟨γ, hγ⟩ : ∃ γ, MulAut.conj γ * pushHom (P * dual x * P⁻¹) * Φ =
      Φ * MulAut.conj (τ * (dual x)⁻¹) * pushHom (dual x) := by
    refine ⟨Φ (τ * (dual x)⁻¹) * (τ ^ e * P)⁻¹ * pushHom (P * dual x * P⁻¹) (τ ^ e * P), ?_⟩
    ext z
    simp [hΦ, mul_assoc, MulAut.conj_apply, -map_zpow]
  have key (y) := congr($hγ (if block y < block x then τ * gen y * τ⁻¹ else gen y))
  simp only [MulAut.mul_apply, hz, pushHom_dual x] at key
  refine ⟨γ, fun y h => (key y).trans (by simpa only [h, ↓reduceIte] using hz y), (key x).trans ?_⟩
  rcases x with i | i | i
  · simp [crossed, ht, hy (.inl i) rfl]
  · simp [crossed, ht, hy (.inl i) rfl, hy (.inr (.inl i)) rfl]
  · simp [crossed, ht, hy (.inr (.inr i)) rfl]

theorem exists_isCrossing : ∃ f, IsCrossing x f := ⟨_, (isCrossing_pushHom x).choose_spec⟩

theorem mem_crossings {f} : f ∈ crossings g n ↔ ∃ γ w, f = MulAut.conj γ * pushHom w := by
  have inner (γ) : MulAut.conj γ ∈ crossings g n := Subgroup.subset_closure (.inl ⟨γ, rfl⟩)
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem f h =>
      obtain ⟨γ, rfl⟩ | ⟨x, hx⟩ := h
      · exact ⟨γ, 1, by simp⟩
      obtain ⟨γ, hγ⟩ := isCrossing_pushHom x
      exact ⟨γ, _, aut_ext fun y => if h : y = x then h ▸ hx.2.trans hγ.2.symm
        else (hx.1 y h).trans (hγ.1 y h).symm⟩
    | one => exact ⟨1, 1, by simp⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨⟨γ, v, rfl⟩, δ, w, rfl⟩ := And.intro h h'
      exact ⟨γ * pushHom v δ, v * w, by ext; simp [mul_assoc]⟩
    | inv _ _ h =>
      obtain ⟨γ, w, rfl⟩ := h
      exact ⟨pushHom w⁻¹ γ⁻¹, w⁻¹, by rw [← mul_conj]; simp⟩
  · rintro ⟨γ, w, rfl⟩
    set S := (crossings g n).comap pushHom
    refine mul_mem (inner γ) (mem_of_gen S (fun x => ?_) w)
    induction hk : block x using Nat.strong_induction_on generalizing x with | _ k ih
    have hP : prefixWord gen k ∈ S := prefixWord_mem fun y hy => ih _ hy y rfl
    have hd (y) (hy : block y = k) : dual y ∈ S := by
      obtain ⟨δ, hδ⟩ := isCrossing_pushHom y
      rw [← S.mul_mem_cancel_left hP, ← S.mul_mem_cancel_right (inv_mem hP), ← hy]
      exact (mul_mem_cancel_left (inner δ)).1 (Subgroup.subset_closure (.inr ⟨y, hδ⟩))
    have ha (i : Fin g) (hi : i = k) : gen (.inl i) ∈ S := by
      simpa [dual, mul_assoc] using
        mul_mem (mul_mem (hd (.inl i) hi) (hd (.inr (.inl i)) hi)) (inv_mem (hd (.inl i) hi))
    rcases x with i | i | i
    · exact ha i hk
    · simpa [dual, mul_assoc] using mul_mem (mul_mem (inv_mem (ha i hk)) (hd (.inl i) hk)) (ha i hk)
    · simpa [dual] using hd _ hk

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
