import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.FreeBasis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
open Function SurfaceGroup

variable {E G C : Type} [Group E] [Group G] [Group C] {g n : ℕ}

@[simps!] def constant : E →* E ≀ᵣ C := .mk' (fun e => ⟨fun _ => e, 1⟩) fun _ _ => by ext <;> simp

def liesOver (π : E →* G) : Subgroup (E ≀ᵣ C × G) where
  carrier := {p | ∀ s, π (p.1.left s) = p.2}
  one_mem' := by simp
  mul_mem' h h' s := by simp [h _, h' _]
  inv_mem' h s := by simp [h _]

variable [Finite E] (π : E →* G)

theorem exists_conj_shift (u u' w : E) (h : π w * π u * (π w)⁻¹ = π u') :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (z : C) (f : C → E), (∀ s, π (f s) = π w) ∧
      ∀ s, f (z⁻¹ * s) = u'⁻¹ * f s * u := by
  refine ⟨((MulAut.conj (π w)).toMonoidHom.comp (π.comp (.fst E E))).eqLocus (π.comp (.snd E E)),
    inferInstance, inferInstance, ⟨(u, u'), h⟩, fun s => s.1.2 * w * s.1.1⁻¹, fun s => ?_,
    fun s => show u'⁻¹ * s.1.2 * w * (u⁻¹ * s.1.1)⁻¹ = _ by simp [mul_assoc]⟩
  have : π w * π s.1.1 * (π w)⁻¹ = π s.1.2 := s.2
  simp [← this]

theorem exists_blockWord (v : Letter g n → E) (x : Letter g n) (B : E) (h : π B = π (blockWord v (block x))) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (z : C) (f : C → E), (∀ s, π (f s) = π (v x)) ∧
      blockWord (G := E ≀ᵣ C) (fun y => if y = x then ⟨f, 1⟩
        else ⟨fun _ => v y, if block y = block x then z else 1⟩) (block x) = constant B := by
  rcases x with i | i | i
  · obtain ⟨C, _, hC, z, f, hf, e⟩ := exists_conj_shift π (v (.inr (.inl i))) (B * v (.inr (.inl i)))
      (v (.inl i)) (by simp [h])
    refine ⟨C, inferInstance, hC, z, f, hf, ?_⟩
    ext <;> simp [e, mul_assoc]
  · obtain ⟨C, _, hC, z, f, hf, e⟩ := exists_conj_shift π (v (.inl i)) (B⁻¹ * v (.inl i))
      (v (.inr (.inl i))) (by simp [h, mul_assoc])
    refine ⟨C, inferInstance, hC, z, f, hf, ?_⟩
    ext <;> simp [e, mul_assoc]
  · exact ⟨Unit, inferInstance, inferInstance, 1, fun _ => B, by simpa using h, by simp; rfl⟩

theorem exists_lift (q : SurfaceGroup g (n + 1) →* G) (v : Letter g n → E) (t : E)
    (hv : ∀ y, π (v y) = q (gen y)) (ht : π t = q τ) (x : Letter g n) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (φ : SurfaceGroup g (n + 1) →* E ≀ᵣ C), φ τ = constant t ∧
      (∀ y, block y ≠ block x → φ (gen y) = constant (v y)) ∧ (∀ y ≠ x, ∀ s, (φ (gen y)).left s = v y) ∧
      ∀ w s, π ((φ w).left s) = q w := by
  obtain ⟨C, _, hC, z, f, hf, e⟩ := exists_blockWord π v x ((prefixWord v (block x))⁻¹ *
    (prefixWord v (g + n) * t)⁻¹ * prefixWord v (block x) * blockWord v (block x))
    (by simp [ht, map_τ, map_prefixWord π (k := g + n) fun y _ => hv y])
  set w : Letter g n → E ≀ᵣ C := fun y => if y = x then ⟨f, 1⟩
    else ⟨fun _ => v y, if block y = block x then z else 1⟩
  have hw (y) (h : block y ≠ block x) : constant (v y) = w y := by
    ext <;> simp [w, h, mt (congrArg block) h]
  refine ⟨C, _, hC, ofValues w, ?_, fun y h => by simp [hw y h], fun y h => by simp [w, h],
    mem_of_gen ((liesOver π).comap ((ofValues w).prod q)) fun y s => ?_⟩
  · rw [ofValues_τ, prefixWord_split constant constant (block_lt x) (fun y h => hw y h.ne)
      (fun y h => hw y h.ne'), e]
    simp [mul_assoc]
  · by_cases h : y = x <;> simp [w, h, hf, hv]

theorem exists_letter (hyp : 2 < 2 * g + n) (x y : Letter g n) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := .univ)
    (Finset.card_le_two.trans_lt (by simp; omega))
  exact ⟨z, by simpa using hz⟩

theorem exists_block (hyp : 2 < 2 * g + n) (x : Letter g n) : ∃ z : Letter g n, block z ≠ block x := by
  rcases x with i | i | i <;>
    simp only [block_a, block_b, block_c, ne_eq, block_eq_handle, block_eq_cusp, not_or]
  exacts [exists_letter hyp .., exists_letter hyp .., (exists_letter hyp _ (.inr (.inr i))).imp fun _ => And.left]

theorem free_injective (hyp : 2 < 2 * g + n) {x y : Letter g n} (h : y ≠ x) :
    Injective (hat (FreeGroup.lift ![gen x, gen y, τ])) := by
  refine fun w w' e => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_
  obtain ⟨z, hx, hy⟩ := exists_letter hyp x y
  obtain ⟨C, _, _, φ, ht, -, hv, -⟩ := exists_lift (1 : Q →* Unit) 1
    (fun l => q (η (.of (if l = x then 0 else 1)))) (q (η (.of 2))) (fun _ => rfl) rfl z
  let : TopologicalSpace (Q ≀ᵣ C) := ⊥
  have : DiscreteTopology (Q ≀ᵣ C) := ⟨rfl⟩
  have key (w) : ∀ s, (φ (FreeGroup.lift ![gen x, gen y, τ] w)).left s = q (η w) := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i => fin_cases i <;> simp [hv x hx.symm, hv y hy.symm, ht, h]
    | inv_of i ih => simpa using fun s => ih _
    | mul _ _ h h' => simp [h, h']
  have : ∀ w, (Completion.lift φ (hat (FreeGroup.lift ![gen x, gen y, τ]) w)).left 1 = q w :=
    Completion.ext (by simp [key]) ((continuous_of_discreteTopology (f := fun p : Q ≀ᵣ C => p.left 1)).comp
      (by fun_prop))
  rw [← this, e, this]

theorem exists_centraliser [Finite G] (A : Subgroup G) : ∃ (E : Type) (_ : Group E) (_ : Finite E)
    (π : E →* G) (ι : G →* E) (m : E), (∀ x, π (ι x) = x) ∧ π m = 1 ∧ m ^ Nat.card G = m⁻¹ ∧
      ∀ e, Commute m e ↔ π e ∈ A := by
  classical
  have : Fact (1 < Nat.card G + 1) := ⟨by simp⟩
  let Z := Multiplicative (ZMod (Nat.card G + 1))
  let j : (G → Z) →* Z ≀ᵣ G := .mk' (⟨·, 1⟩) fun _ _ => by ext <;> simp
  refine ⟨Z ≀ᵣ G, inferInstance, inferInstance, RegularWreathProduct.rightHom, RegularWreathProduct.inl,
    j fun x => .ofAdd (if x ∈ A then 1 else 0), fun _ => rfl, rfl, ?_, fun e => ?_⟩
  · rw [eq_inv_iff_mul_eq_one, ← pow_succ, ← map_pow, ← map_one j]
    exact congrArg j (funext fun x => by simpa [Z] using pow_card_eq_one' (G := Z))
  · have : Commute (j fun x => .ofAdd (if x ∈ A then 1 else 0)) e ↔ ∀ x,
        (if x ∈ A then 1 else 0 : ZMod (Nat.card G + 1)) = if e.right⁻¹ * x ∈ A then 1 else 0 := by
      simp [commute_iff_eq, RegularWreathProduct.ext_iff, j, funext_iff, mul_comm (e.left _), Z]
    rw [this]
    exact ⟨fun h => by simpa using h e.right, fun h x => by
      simp [A.mul_mem_cancel_left (inv_mem (show e.right ∈ A from h))]⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
