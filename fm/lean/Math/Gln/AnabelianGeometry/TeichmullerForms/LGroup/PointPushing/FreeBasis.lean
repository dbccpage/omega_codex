import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
open Function SurfaceGroup

variable {G H : Type} [Group G] [Group H] {g n : ℕ}

variable (g n) in
abbrev Letter := Fin g ⊕ Fin g ⊕ Fin n

def τ : SurfaceGroup g (n + 1) := c (.last n)

def gen : Letter g n → SurfaceGroup g (n + 1) := Sum.elim a (Sum.elim b fun j => c j.castSucc)

def block : Letter g n → ℕ := Sum.elim (↑) (Sum.elim (↑) (g + ·))

@[simp] theorem block_a (i : Fin g) : block (n := n) (.inl i) = i := rfl

@[simp] theorem block_b (i : Fin g) : block (n := n) (.inr (.inl i)) = i := rfl

@[simp] theorem block_c (j : Fin n) : block (g := g) (.inr (.inr j)) = g + j := rfl

theorem block_eq_handle {x : Letter g n} {i : Fin g} : block x = i ↔ x = .inl i ∨ x = .inr (.inl i) := by
  rcases x with j | j | j <;> simp <;> omega

theorem block_eq_cusp {x : Letter g n} {i : Fin n} : block x = g + i ↔ x = .inr (.inr i) := by
  rcases x with j | j | j <;> simp <;> omega

theorem block_lt (x : Letter g n) : block x < g + n := by
  rcases x with i | i | i <;> simp <;> omega

def blockWord (v : Letter g n → G) (k : ℕ) : G :=
  if h : k < g then
    v (.inl ⟨k, h⟩) * v (.inr (.inl ⟨k, h⟩)) * (v (.inl ⟨k, h⟩))⁻¹ * (v (.inr (.inl ⟨k, h⟩)))⁻¹
  else if h : k - g < n then v (.inr (.inr ⟨k - g, h⟩)) else 1

@[simp] theorem blockWord_handle (v : Letter g n → G) (i : Fin g) :
    blockWord v i = v (.inl i) * v (.inr (.inl i)) * (v (.inl i))⁻¹ * (v (.inr (.inl i)))⁻¹ := by
  simp [blockWord]

@[simp] theorem blockWord_cusp (v : Letter g n → G) (j : Fin n) :
    blockWord v (g + j) = v (.inr (.inr j)) := by simp [blockWord]

theorem map_blockWord (f : G →* H) {v : Letter g n → G} {w : Letter g n → H} {k : ℕ}
    (h : ∀ x, block x = k → f (v x) = w x) : f (blockWord v k) = blockWord w k := by
  unfold blockWord
  split_ifs with hk
  · simp [h (.inl ⟨k, hk⟩) rfl, h (.inr (.inl ⟨k, hk⟩)) rfl]
  · exact h _ (by simp; omega)
  · simp

def prefixWord (v : Letter g n → G) (k : ℕ) : G := ((List.range k).map (blockWord v)).prod

@[simp] theorem prefixWord_zero (v : Letter g n → G) : prefixWord v 0 = 1 := rfl

theorem prefixWord_succ (v : Letter g n → G) (k : ℕ) :
    prefixWord v (k + 1) = prefixWord v k * blockWord v k := List.prod_range_succ ..

theorem map_segment (f : G →* H) {v : Letter g n → G} {w : Letter g n → H} {k l : ℕ} (hl : k ≤ l)
    (h : ∀ x, k ≤ block x → block x < l → f (v x) = w x) :
    prefixWord w l = prefixWord w k * f ((prefixWord v k)⁻¹ * prefixWord v l) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [prefixWord_succ, prefixWord_succ, ih fun x h₁ h₂ => h x h₁ (by omega),
      ← map_blockWord f fun x hx => h x (by omega) (by omega)]
    simp [mul_assoc]

theorem map_prefixWord (f : G →* H) {v : Letter g n → G} {w : Letter g n → H} {k : ℕ}
    (h : ∀ x, block x < k → f (v x) = w x) : f (prefixWord v k) = prefixWord w k := by
  simpa using (map_segment f k.zero_le fun x _ => h x).symm

theorem prefixWord_split (f f' : G →* H) {v : Letter g n → G} {w : Letter g n → H} {k : ℕ} (hk : k < g + n)
    (h : ∀ x, block x < k → f (v x) = w x) (h' : ∀ x, k < block x → f' (v x) = w x) :
    prefixWord w (g + n) = f (prefixWord v k) * blockWord w k *
      f' ((prefixWord v k * blockWord v k)⁻¹ * prefixWord v (g + n)) := by
  rw [map_segment f' hk fun x hx _ => h' x hx, prefixWord_succ, prefixWord_succ, map_prefixWord f h]

theorem prefixWord_eq_surfaceWord (v : Letter g n → G) : prefixWord v (g + n) =
    AnabelianReciprocityLaw.surfaceWord (v <| .inl ·) (v <| .inr <| .inl ·) (v <| .inr <| .inr ·) := by
  have : (List.range (g + n)).map (blockWord v) = List.ofFn fun k : Fin (g + n) => blockWord v k :=
    List.ext_getElem (by simp) (by simp)
  simp [prefixWord, this, List.ofFn_add, AnabelianReciprocityLaw.surfaceWord]

theorem prefixWord_gen : prefixWord (gen (g := g) (n := n)) (g + n) = τ⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [prefixWord_eq_surfaceWord]; exact (surfaceWord_succ a b c).symm.trans relation

theorem map_τ (f : SurfaceGroup g (n + 1) →* G) : f τ = (prefixWord (f <| gen ·) (g + n))⁻¹ := by
  simp [← map_prefixWord f fun _ _ => rfl, prefixWord_gen]

def ofValues (v : Letter g n → G) : SurfaceGroup g (n + 1) →* G :=
  lift (v <| .inl ·) (v <| .inr <| .inl ·) (Fin.snoc (v <| .inr <| .inr ·) (prefixWord v (g + n))⁻¹)
    (by simp [surfaceWord_succ, prefixWord_eq_surfaceWord])

@[simp] theorem ofValues_gen (v : Letter g n → G) (x : Letter g n) : ofValues v (gen x) = v x := by
  rcases x with i | i | i <;> simp [ofValues, gen]

theorem ofValues_τ (v : Letter g n → G) : ofValues v τ = (prefixWord v (g + n))⁻¹ := by simp [map_τ]

theorem prefixWord_mem {S : Subgroup G} {v : Letter g n → G} {k : ℕ} (h : ∀ x, block x < k → v x ∈ S) :
    prefixWord v k ∈ S := by
  rw [← map_prefixWord S.subtype (v := fun x => if hx : block x < k then ⟨_, h x hx⟩ else 1)
    fun x hx => by simp [hx]]
  exact Subtype.prop _

theorem mem_of_gen (S : Subgroup (SurfaceGroup g (n + 1))) (h : ∀ x, gen x ∈ S) : ∀ w, w ∈ S :=
  mem_of_generators S (h <| .inl ·) (h <| .inr <| .inl ·) <|
    Fin.lastCases (S.inv_mem_iff.1 (show τ⁻¹ ∈ S from prefixWord_gen ▸ prefixWord_mem fun x _ => h x))
      (h <| .inr <| .inr ·)

theorem ext_gen {f f' : SurfaceGroup g (n + 1) →* G} (h : ∀ x, f (gen x) = f' (gen x)) : ∀ w, f w = f' w :=
  mem_of_gen (f.eqLocus f') h

theorem aut_ext {f f' : MulAut (SurfaceGroup g (n + 1))} (h : ∀ x, f (gen x) = f' (gen x)) : f = f' :=
  MulEquiv.ext (ext_gen (f := f.toMonoidHom) (f' := f'.toMonoidHom) h)

def crossed (s : SurfaceGroup g (n + 1)) : Letter g n → SurfaceGroup g (n + 1)
  | .inl i => s * gen (.inl i)
  | .inr (.inl i) => (gen (.inl i))⁻¹ * s * gen (.inl i) * gen (.inr (.inl i))
  | .inr (.inr j) => s * gen (.inr (.inr j)) * s⁻¹

def IsCrossing (x : Letter g n) (f : MulAut (SurfaceGroup g (n + 1))) : Prop :=
  (∀ y ≠ x, f (gen y) = gen y) ∧
    f (gen x) = crossed ((prefixWord gen (block x))⁻¹ * τ * prefixWord gen (block x)) x

variable (g n) in
def crossings : Subgroup (MulAut (SurfaceGroup g (n + 1))) :=
  .closure (Set.range MulAut.conj ∪ {f | ∃ x, IsCrossing x f})

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
