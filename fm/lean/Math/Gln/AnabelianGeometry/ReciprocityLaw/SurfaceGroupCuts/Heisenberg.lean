import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Heisenberg
open Function Subgroup Layers.Cusps

variable {G W Q C : Type} [Group G] [Group W] [Group Q] [Group C] {g n : ℕ}

@[simps!] def constant : W →* W ≀ᵣ C := .mk' (fun w => ⟨fun _ => w, 1⟩) fun _ _ => by ext <;> simp

theorem constant_injective : Injective (constant : W →* W ≀ᵣ C) := fun _ _ h => congr(($h).left 1)

def liesOver (π : W →* Q) : Subgroup (W ≀ᵣ C × Q) where
  carrier := {p | ∀ s, π (p.1.left s) = p.2}
  one_mem' := by simp
  mul_mem' h h' s := by simp [h _, h' _]
  inv_mem' h s := by simp [h _]

variable [Finite W] (π : W →* Q)

theorem exists_heisenberg_relation {u v w : W} (h : π (u * v * u⁻¹ * v⁻¹ * w) = 1) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (U V : W ≀ᵣ C), (∀ s, π (U.left s) = π u) ∧
      (∀ s, π (V.left s) = π v) ∧ U * V * U⁻¹ * V⁻¹ * constant w = 1 := by
  obtain ⟨C, hC⟩ : ∃ C : Subgroup (W × W), ∀ s, s ∈ C ↔ π s.1 = π v * π s.2 * (π v)⁻¹ :=
    ⟨(π.comp (.fst W W)).eqLocus ((MulAut.conj (π v)).toMonoidHom.comp (π.comp (.snd W W))),
      fun _ => .rfl⟩
  rw [map_mul, mul_eq_one_iff_inv_eq] at h
  refine ⟨C, inferInstance, inferInstance, ⟨fun _ => u, (w * u, u), by simp [hC, ← h, mul_assoc]⟩,
    ⟨fun s => s.1.1 * v * s.1.2⁻¹, 1⟩, fun _ => rfl, fun s => by simp [(hC _).1 s.2], ?_⟩
  ext <;> simp [mul_assoc]

theorem exists_solution (hgn : 2 < 2 * g + n) {u v : Fin g → W} {w : Fin n → W}
    (h : π (surfaceWord u v w) = 1) (i j : Fin n) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (U V : Fin g → W ≀ᵣ C) (z : Fin n → W),
      surfaceWord U V (constant ∘ z) = 1 ∧ (∀ l s, π ((U l).left s) = π (u l)) ∧
      (∀ l s, π ((V l).left s) = π (v l)) ∧ (∀ l, π (z l) = π (w l)) ∧ z i = w i ∧ z j = w j := by
  obtain _ | g := g
  · obtain ⟨k, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    obtain ⟨A, B, e⟩ : ∃ A B, ∀ z, surfaceWord u v (update w k z) = A * z * B := by
      have (z : W) : List.ofFn (update w k z) = (List.ofFn w).set k z :=
        List.ext_getElem (by simp) fun l _ _ => by
          simp [List.getElem_set, update_apply, Fin.ext_iff, eq_comm (a := l)]
      simp only [surfaceWord, this, List.prod_set, List.length_ofFn, k.2, ite_true, ← mul_assoc]
      exact ⟨_, _, fun _ => rfl⟩
    rw [← update_eq_self k w, e, map_mul, mul_eq_one_iff_inv_eq] at h
    refine ⟨Unit, inferInstance, inferInstance, constant ∘ u, constant ∘ v, update w k (A⁻¹ * B⁻¹),
      by simp [← map_surfaceWord, e], fun _ _ => rfl, fun _ _ => rfl, fun l => ?_,
      by simp [hi.symm, hj.symm]⟩
    by_cases hl : l = k <;> simp [hl, ← h]
  have head {P : Type} [Group P] (u v : Fin (g + 1) → P) (w : Fin n → P) : surfaceWord u v w =
      u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹ * surfaceWord (Fin.tail u) (Fin.tail v) w := by
    simp [surfaceWord, Fin.tail, mul_assoc]
  obtain ⟨C, _, hC, U, V, hU, hV, e⟩ := exists_heisenberg_relation π (head u v w ▸ h)
  exact ⟨C, _, hC, Fin.cons U (constant ∘ Fin.tail u), Fin.cons V (constant ∘ Fin.tail v), w,
    by simpa [head, map_surfaceWord] using e, Fin.cases hU fun _ _ => rfl,
    Fin.cases hV fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem exists_lift [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {a b : Fin g → G} {c : Fin n → G} (h : IsSurfacePresentation a b c)
    (hgn : 2 < 2 * g + n) (hπ : Surjective π) {q : G →* Q} (hq : IsLocallyConstant q)
    {w : Fin n → W} (hw : ∀ l, π (w l) = q (c l)) (i j : Fin n) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (f : G →* W ≀ᵣ C), IsLocallyConstant f ∧
      (∀ x s, π ((f x).left s) = q x) ∧ f (c i) = constant (w i) ∧ f (c j) = constant (w j) := by
  choose σ hσ using hπ
  obtain ⟨C, _, hC, U, V, z, e, hU, hV, hz, hi, hj⟩ := exists_solution π hgn (u := σ ∘ q ∘ a)
    (v := σ ∘ q ∘ b) (w := w) (by simpa [map_surfaceWord, comp_def, hσ, hw] using congrArg q h.1) i j
  obtain ⟨f, ⟨hf, rfl, rfl, hc⟩, -⟩ := h.2 _ _ _ _ e
  have hc : ∀ l, f (c l) = constant (z l) := congrFun hc
  refine ⟨C, _, hC, f, hf, fun x => ?_, by simp [hc, hi, hj]⟩
  exact ((liesOver π).comap (f.prod q)).topologicalClosure_minimal le_rfl
    ⟨hf.prodMk hq (liesOver (C := C) π : Set (W ≀ᵣ C × Q))ᶜ⟩ <|
    (topologicalClosure_eq_top h (H := (liesOver π).comap (f.prod q))
      (fun l s => (hU l s).trans (hσ _)) (fun l s => (hV l s).trans (hσ _))
      fun l s => by simp [hc, hz, hw]).ge (mem_top x)

theorem exists_malnormal_lifts [Finite Q] (z : Fin n → Q) (i : Fin n) :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (π : W →* Q) (w : Fin n → W), Surjective π ∧
      (∀ j, π (w j) = z j) ∧ ∀ j δ (k l : ℕ), z i ^ k ≠ 1 → SemiconjBy δ (w j ^ l) (w i ^ k) →
        j = i ∧ π δ ∈ zpowers (z i) := by
  classical
  let d : Multiplicative (ZMod (Nat.card Q * Nat.card Q)) := .ofAdd 1
  let w j (k : ℕ) : Multiplicative (ZMod (Nat.card Q * Nat.card Q)) ≀ᵣ Q :=
    ⟨fun t => if j = i ∧ t ∈ zpowers (z j) then d ^ k else 1, z j ^ k⟩
  have hw j (k : ℕ) : w j 1 ^ k = w j k := by
    induction k with
    | zero => refine RegularWreathProduct.ext (funext fun t => ?_) ?_ <;> simp [w]
    | succ k ih =>
      rw [pow_succ, ih]
      refine RegularWreathProduct.ext (funext fun t => ?_) (by simp [w, pow_succ])
      by_cases hj : j = i <;> simp +contextual [w, hj, pow_succ, mul_mem_cancel_left]
  refine ⟨Multiplicative (ZMod (Nat.card Q * Nat.card Q)) ≀ᵣ Q, inferInstance, inferInstance,
    RegularWreathProduct.rightHom, (w · 1), fun t => ⟨⟨1, t⟩, rfl⟩, fun _ => pow_one _,
    fun j δ k l hk hδ => by_contra fun hn => ?_⟩
  have e := hδ.pow_right (Nat.card Q)
  rw [← pow_mul, ← pow_mul, hw, hw] at e
  have hn : ¬ (j = i ∧ δ.right ∈ zpowers (z j)) := fun h => hn ⟨h.1, h.1 ▸ h.2⟩
  have : d ^ (k * Nat.card Q) = 1 := by simpa [w, hn, pow_mul (z _)] using congr(($e.eq).left 1)
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at this
  exact hk (orderOf_dvd_iff_pow_eq_one.1
    ((_root_.orderOf_dvd_natCard _).trans (Nat.dvd_of_mul_dvd_mul_right Nat.card_pos this)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Heisenberg
