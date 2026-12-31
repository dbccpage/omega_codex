import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.SpacesToField
import Gln.GaussianModel.QuaternionForms.Length.Packing.Rank

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Symbols

variable {K J : Type} [OpField K] (B : Set K) (O : Set Site) (z : J → ℝ) (Rel : K → J → J → J → J → Prop)

def across : Subring K where
  carrier := {x | ∀ b ∈ B, Across O x b}
  zero_mem' _ _ e _ _ _ := by simp [← moveHom_apply]
  one_mem' _ _ e _ _ _ := by simp [← moveHom_apply]
  neg_mem' h b m e f p q := by simpa [← moveHom_apply] using h b m e f p q
  add_mem' h k b m e f p q := by simpa only [← moveHom_apply, map_add] using (h b m e f p q).add_left (k b m e f p q)
  mul_mem' h k b m e f p q := by simpa only [← moveHom_apply, map_mul] using (h b m e f p q).mul_left (k b m e f p q)

structure Extension where
  K' : Type
  [field : OpField K']
  j : K →ₒ K'
  T : Site → across B O →+* K'
  e : Site → J → K'
  const (s x) : Lies Oᶜ x.1 → T s x = j x.1
  smul {g h : 𝔖} (s x y) : y.1 = g • x.1 → (∀ t ∈ O, g t = t) → (∀ t ∉ O, h t = g t) → h • T s x = T (h s) y
  lies (s x) {S : Set Site} : Lies (O ∪ S) x.1 → Lies (insert s S) (T s x)
  rk {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → Site) (x : κ → across B O) :
    Mx.rk (.of fun i k => T (s i) (x k)) = Mx.rk (.of fun i k => move (mixed O (s i)) (x k).1)
  lies_e (s t) : Lies {s} (QuaternionForms.img (e s t))
  norm_e (s t) : ‖e s t‖ = z t
  rule (s) {x a b c d} : Rel x.1 a b c d → QuaternionForms.img (T s x * e s a) ⊔ QuaternionForms.img (e s b) = QuaternionForms.img (e s d)

attribute [instance] Extension.field
variable {B O z Rel}

theorem exists_rk_eq {A ι κ : Type} [NRing A] [Fintype ι] [Fintype κ] (c : K →ᵣ A) (a : Matrix ι κ A) :
    ∃ (n : ℕ) (b : A), ∀ {L : Type} [OpField L] (φ : A →+* L), Mx.rk (a.map φ) = n * ‖φ b‖ := by
  classical
  obtain ⟨S, b, s, e⟩ := Mx.exists_scalar c fun _ : Unit => (Matrix.fromBlocks a 0 0 (0 : Matrix κ ι A)).submatrix (Equiv.refl _) (Equiv.sumComm ι κ)
  refine ⟨Fintype.card (ι ⊕ κ), b (), fun {L} _ φ => ?_⟩
  replace s := Mx.involution_map (Mx.involution_map s c) φ
  replace e := congr(Mx.rk (Matrix.map $(e ()) φ))
  rw [Matrix.map_mul, Matrix.map_mul] at e
  generalize (S.map c).map φ = S at s e
  have le (x : Matrix _ _ L) : Mx.rk (S * x * S) ≤ Mx.rk x := (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  rw [(le _).antisymm (le_trans (by simp [← mul_assoc, s]; simp [mul_assoc, s]) (le _)), ← Matrix.submatrix_map, Mx.rk_submatrix] at e
  simpa [Matrix.fromBlocks_map] using e

theorem move_copy (e : Site ↪ Site) (g : 𝔖) (x : K) : move e (g • x) = move (g.toEmbedding.trans e) x := by
  obtain ⟨T, c, o⟩ := exists_lies x
  obtain ⟨k, a⟩ := GaussianFoundations.Site.exists_extend (c.image g) e.injective.injOn
  rw [move_eq e (o.image g) a, smul_smul, move_eq _ o]
  exact fun t m => a _ ⟨t, m, rfl⟩

theorem nonempty_extension [Algebra ℚ K] (step : ∀ W ψ, Step B O z Rel W ψ) : Nonempty (Extension B O z Rel) := by
  let w : RankRelationData (Symbols B) J := {
    r x := ‖val x‖
    z
    Rel s x a b c d := Lies {s}ᶜ x ∧ b = a ∧ c = a ∧ d = a ∨ ∃ e y, Mixed O s e ∧ val x = move e y ∧ Rel y a b c d
    r_smul := by simp
    rel_smul g s x a b c d := .imp (.imp_left fun o => by simpa [Equiv.image_compl] using o.image g) fun ⟨e, y, m, k, r⟩ =>
      ⟨e.trans (big g).toEmbedding, y, ⟨fun t n => by simp [m.1 t n, slot_apply], fun t n => (m.2 t n).elim fun _ h => by simp [← h, outer_apply]⟩,
        by rw [val_smul, k]; exact smul_move (Nominal.lies y) fun _ _ => rfl, r⟩
    rel_apart _ o := .inl ⟨o, rfl, rfl, rfl⟩
    swaps }
  obtain ⟨K', _, T, e, sm, n, cp, ne, sq⟩ := w.exists_field (const B) const_smul fun I => Nonempty.some <| by
    obtain ⟨X⟩ := State.all step I
    obtain ⟨N, _, ψ, σ, r, im, pr⟩ := X.W.exists_lin
    refine ⟨N, ψ.comp (X.φ.comp (val.codRestrict _ (·.mem I))), fun s t => σ (X.Z s t), fun {S A} o => ?_, fun {s x a b c d} m h => ?_⟩
    · rw [← X.rel_sub o, ← r]; congr 1; clear o
      induction A with
      | ran x => exact .trans (by simp; rfl) ((im (X.φ ⟨_, x.mem I⟩) ⊤).symm.trans (by simp))
      | ker x => exact .trans (by ext; simp [unit_fun_eq]; rfl) (pr (X.φ ⟨_, x.mem I⟩) ⊥).symm
      | slot => rfl
      | inf _ _ a b => exact congr($a ⊓ $b).trans (map_inf σ ..).symm
      | sup _ _ a b => exact congr($a ⊔ $b).trans (map_sup σ ..).symm
    have : Induces (X.φ ⟨_, x.mem I⟩) (X.Z s a) (X.Z s b) (X.Z s c) (X.Z s d) := by
      obtain ⟨o, rfl, rfl, rfl⟩ | ⟨e, y, p, q, r⟩ := h; swap; exact X.rule _ m p q r
      have := X.stable d ⟨_, x.mem I⟩ m (off_slot o (by simp))
      exact ⟨inf_eq_left.2 this, sup_eq_right.2 (Submodule.map_le_iff_le_comap.2 this)⟩
    rw [← this.1, ← this.2, map_inf, map_sup, im, pr]; exact ⟨rfl, rfl⟩
  obtain ⟨i, v⟩ : ∃ i : Site → across B O →+* Symbols B, ∀ s x, val (i s x) = move (mixed O s) x.1 := by
    refine ⟨fun s => ((moveHom (mixed O s)).comp (across B O).subtype).codRestrict (symbols B) fun x =>
      ⟨mem_acting.2 fun u _ b m => ((x.2 b m).commute mixed_mixed u).symm, {s}, (lies_range ..).mono (range_subset_iff.2 fun t => ?_)⟩, fun _ _ => rfl⟩
    by_cases m : t ∈ O <;> simp [used, mixed_of_mem, mixed_of_not, m]
  refine ⟨K', ⟨T.comp (const B), by simp [const_smul, sm], RamanujanBound.norm_ringHom _⟩, fun s => T.comp (i s), e, fun s x o => congrArg T (Symbols.ext ?_),
    fun {g h} s x y k p q => (sm ..).symm.trans (congrArg T (Symbols.ext ?_)), fun s x S o => Lies.of (x := i s x) ?_ fun g k => by simp [← sm, k],
    fun s x => ?_, fun s t => (GaussianFoundations.Laurent.lies_iff (by simp)).2 fun g k => ?_, ne, fun s x a b c d r => ?_⟩
  · rw [v, ← one_smul 𝔖 (move _ _)]; exact smul_move o fun _ => mixed_of_not
  · rw [val_smul, v, v, k, move_copy]
    refine smul_move (Nominal.lies _) fun t _ => ?_
    by_cases m : t ∈ O
    · simp [p t m, mixed_of_mem m]
    · simp [q t m, mixed_of_not m, mixed_of_not (O := O) (t := g t) fun n => m (g.injective (p _ n) ▸ n)]
  · rw [Symbols.lies_iff, v]
    exact (lies_move _ o).mono (image_subset_iff.2 fun t n => by by_cases m : t ∈ O <;> simp [block, mixed_of_mem, mixed_of_not, m, n.resolve_left])
  · obtain ⟨_, b, h⟩ := exists_rk_eq ⟨const B, const_smul⟩ (.of fun a k => i (s a) (x k))
    simp only [← v]; exact (h T).trans ((congrArg (_ * ·) (n b)).trans (h val).symm)
  · have (g : 𝔖) (k : g s = s) : g • QuaternionForms.img (e s t) ≤ QuaternionForms.img (e s t) := by simpa [k, QuaternionForms.mem_img] using cp g s t
    exact (this g (k s rfl)).antisymm (by simpa using (RIdeal.copy_le_copy (g := g)).2 (this g⁻¹ (Equiv.Perm.inv_eq_iff_eq.2 (k s rfl).symm)))
  · obtain ⟨p, q, r⟩ := sq (.inr ⟨_, _, mixed_mixed, v s x, r⟩)
    exact (sup_le (img_le_img.2 p) (img_le_img.2 q)).antisymm (img_le.2 (mem_img_sup_img.2 r))

end Grand.Lift
