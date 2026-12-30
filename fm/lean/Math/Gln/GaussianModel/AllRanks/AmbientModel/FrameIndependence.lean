import Gln.GaussianModel.AllRanks.AmbientModel.OrdinaryMatrices

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {σ : Scale} {R : (σ → Qbar) → Prop} [PolyClosed R] {k : Lin} {Q Q' : Width σ}

omit [PolyClosed R] in
theorem RankTwoForms.Planes.Acts.oper_eq_act (𝒜 : Acts Q R k) (T) : 𝒜.oper Unit Unit T = 𝒜.act (operMatrix Q Q T) := by
  have (u : Unit) : (Finite.equivFin Unit u : ℕ) = 0 := by simpa using (Finite.equivFin Unit u).2
  ext x; simp [𝒜.oper_eq_blocks, blocks, this]; rfl

namespace Grand.Ordinary.Frame
variable [Tensor k] [Q.Linear] [Q'.Linear] {𝓜 : Ordinary R k} (F : 𝓜.Frame Q) (F' : 𝓜.Frame Q') {c : ℝ}

omit [Q.Linear] in
theorem on_op {ι ι' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {κ κ' : Type} [Finite κ] [Finite κ'] (A : Space Q ι κ) (B : Space Q ι' κ') {a}
    (h : Entries R a) : (On F.sites).HasMap (F.op A B a) := F.hasMap_op A B fun _ _ => F.on_act (h.part A B _ _)

theorem on_oper {κ κ' : Type} [Finite κ] [Finite κ'] {T} (h : IsOper R T) : (On F.sites).HasMap (F.oper κ κ' T) := F.on_op _ _ h.block

theorem on_polys {κ : Type} [Finite κ] {w} : On F.sites (F.polys κ w) := (F.on_oper (.jet .zero _)).image (On _).top

theorem on_model {α : Type} {w} {S : Finset α} {s ψ} (p : ∀ t ∈ S, Powers R (s t)) : On F.sites (F.model w S s ψ) :=
  (On _).inf F.on_polys ((On _).relPreimage (F.on_oper (IsMonic.model (Q := Q) p ψ).rem) (On _).bot)

theorem exists_swap (d : Disjoint F.sites F'.sites) (n : σ → ℕ) (l : ∀ i, n i ≤ Q i) (l' : ∀ i, n i ≤ Q' i) :
    ∃ u : k.Map Unit Unit, u * u = 1 ∧ (On (F.sites ∪ F'.sites)).HasMap u ∧ ∀ {S T}, IsOper R S → IsOper R T →
      letI cut (T : σ → Qbar[X] → Qbar[X]) i p := T i (p %ₘ X ^ n i) %ₘ X ^ n i
      u * (F.oper Unit Unit (cut S) * F'.oper Unit Unit (cut T)) = F.oper Unit Unit (cut T) * F'.oper Unit Unit (cut S) * u := by
  obtain ⟨G, e, t⟩ := F.exists_tens F' d
  let π (i) (x : Fin (Q i) × Fin (Q' i)) := if h : x.1 < n i ∧ x.2 < n i then (⟨x.2, h.2.trans_le (l i)⟩, ⟨x.1, h.1.trans_le (l' i)⟩) else x
  have inv (i) : (π i).Involutive := fun x => by by_cases h : x.1 < n i ∧ x.2 < n i <;> simp [π, h]
  let U (i) := (1 : Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar).submatrix (inv i).toPerm (Equiv.refl _)
  have m : Entries R U := Entries.one.submatrix _ _
  have left (i a) : U i * a = Matrix.submatrix (a : Matrix _ (Fin (Q i) × Fin (Q' i)) Qbar) (π i) id := Matrix.one_submatrix_mul ..
  have right (i a) : a * U i = Matrix.submatrix (a : Matrix (Fin (Q i) × Fin (Q' i)) _ Qbar) id (π i) := Matrix.mul_submatrix_one ..
  refine ⟨G.op (pairs Q Q') (pairs Q Q') U, ?_, e ▸ G.on_op _ _ m, fun {S T} s o => ?_⟩
  · have := t _ _ .one .one
    simp only [F.act_one, F'.act_one, Matrix.one_kronecker_one, mul_one] at this
    rw [Lin.Map.mul_eq_comp, G.op_comp _ _ _ m m, ← this]; congr 1; funext i
    rw [left]; exact Matrix.ext fun x y => congrArg ((1 : Matrix (Fin (Q i) × Fin (Q' i)) _ Qbar) · y) (inv i x)
  have a {T} (h : IsOper R T) (Q : Width σ) [q : Q.Linear] := ((IsOper.cut n).comp (h.comp (.cut n))).entries (k := Q) q.short
  have b {S T} (h : IsOper R S) (h' : IsOper R T) := (a h Q).kronecker (P'' := R) (a h' Q') fun _ _ => RingClosed.mul
  simp only [Acts.oper_eq_act]
  rw [← t _ _ (a s Q) (a o Q'), ← t _ _ (a o Q) (a s Q'), Lin.Map.mul_eq_comp, Lin.Map.mul_eq_comp, G.op_comp _ _ _ m (b s o), G.op_comp _ _ _ (b o s) m]
  congr 1; funext i
  rw [left, right]
  refine Matrix.ext fun x y => ?_
  have z {T} (h : IsOper R T) {j} (g : ¬j < n i) : T i (X ^ j %ₘ X ^ n i) = 0 := by
    rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow _ (not_lt.1 g)), (h.linear i).map_zero]
  by_cases h₁ : x.1 < n i <;> by_cases h₂ : x.2 < n i <;> by_cases h₃ : y.1 < n i <;> by_cases h₄ : y.2 < n i <;>
    simp [-not_lt, π, operMatrix, coeff_modByMonic_X_pow, h₁, h₂, h₃, h₄, z s, z o, mul_comm]

theorem exists_rescale_oper (d : Disjoint F.sites F'.sites) (r : Q'.Ratio Q c) (l : c ≤ 1) :
    ∃ u : k.Map Unit Unit, Function.Bijective u ∧ (On (F.sites ∪ F'.sites)).HasMap u ∧ ∀ {T}, IsOper R T → (∀ i p, (T i p).degree ≤ p.degree) →
      ∀ x ∈ F'.polys Unit c, F'.oper Unit Unit T (u x) = u (F.oper Unit Unit T x) := by
  let n (i) := min (Q i) (Q' i)
  obtain ⟨u, inv, on, h⟩ := F.exists_swap F' d n (fun _ => min_le_left ..) fun _ => min_le_right ..
  have a : Q.Ratio n 1 := by
    have := (r.max (tendsto_const_nhds (x := 1))).inv₀ (by positivity)
    rw [max_eq_right l, inv_one] at this
    refine this.congr fun i => ?_
    rcases le_total (Q i) (Q' i) with o | o
    · simp [n, o, (Q.pos i).ne', div_le_one (Q'.cast_pos i)]
    · simp [n, o, one_le_div (Q'.cast_pos i)]
  have b : Q'.Ratio n c := by
    simpa only [Width.Ratio, n, Nat.cast_min, min_eq_left l, min_div_div_right (Nat.cast_nonneg (α := ℝ) _)] using r.min Q'.ratio_self
  have one (x) : F.cut Unit 1 x = x := F.mem_polys.1 (by simp [F.polys_eq_top])
  have key {T} (o : IsOper R T) (g : ∀ i p, (T i p).degree ≤ p.degree) {x} (m : x ∈ F'.polys Unit c) :
      u (F.oper Unit Unit T x) = F'.oper Unit Unit T (F'.cut Unit c (u x)) := by
    have := DFunLike.congr_fun (h o .id) x
    simp only [cut_cut_eq, min_self, fun i p => cut_eq_self ((g i _).trans_lt (degree_cut_lt p (n i))), Lin.Map.mul_apply] at this
    rw [← F.oper_rem_X_pow o, ← F'.oper_rem_X_pow o, ← Acts.rem, ← Acts.rem] at this
    simpa only [F.rem_X_pow a, F'.rem_X_pow b, one, F'.mem_polys.1 m] using this
  refine ⟨u, Function.Involutive.bijective (DFunLike.congr_fun inv), on, fun o g x m => ?_⟩
  rw [key o g m]; congr 1
  simpa using key .id (fun _ _ => le_rfl) m

@[inherit_doc exists_rescale_oper]
theorem exists_rescale (d : Disjoint F.sites F'.sites) (r : Q'.Ratio Q c) (l : c ≤ 1) :
    ∃ u : k.Map Unit Unit, Function.Bijective u ∧ (On (F.sites ∪ F'.sites)).HasMap u ∧ ∀ {α : Type} (w) (S : Finset α) (s ψ), w ≤ 1 →
      (∀ t ∈ S, Powers R (s t)) → u.image (F.model w S s ψ ⊓ F'.polys Unit c) = F'.model (c * w) S s fun t => c * ψ t := by
  obtain ⟨u, b, on, h⟩ := F.exists_rescale_oper F' d r l
  have z := Q'.ratio_nonneg r
  have len {t} (p : 0 ≤ t) : Q'.Ratio (Q.len t) (c * t) := (r.mul (Q.ratio_len p)).congr fun i => by have := Q.cast_pos i; field_simp
  refine ⟨u, b, on, fun w S s ψ le p => eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_) ?_⟩
  · have q := IsMonic.model (Q := Q) p ψ
    rcases le_total w 0 with o | o
    · obtain rfl : x = 0 := by simpa [Acts.model, F.multiples_eq_bot q (o.trans q.nonneg)] using m
      simp
    rw [Lin.Sub.mem_inf, Acts.model, Acts.mem_multiples_iff, F.mem_polys, F.cut_eq] at m
    rw [← F'.multiples_eq_model p (n := fun t => Q.len (ψ t)) fun t _ => by simpa [Width.Ratio, mul_max_of_nonneg _ _ z] using len (le_max_right (ψ t) 0),
      Acts.mem_multiples_iff, F'.mem_polys, ← F'.rem_X_pow (len o)]
    exact ⟨(h (.cut _) (fun _ _ => degree_modByMonic_le_left) x m.2).trans (congrArg u m.1.1),
      (h q.rem (fun _ _ => degree_modByMonic_le_left) x m.2).trans ((congrArg u m.1.2).trans (map_zero u))⟩
  rw [Lin.Map.rk_image_eq _ _ b.1, (On.indep (F.on_model p) F'.on_polys d).rk_inf, F.rk_model_eq p, F'.rk_model_eq p, F'.rk_polys z (by simpa), mul_comm _ c,
    min_eq_left le]
  grw [min_le_left]
  simp only [mul_max_of_nonneg _ _ z, mul_sub, Finset.mul_sum, mul_zero, le_rfl]

theorem exists_turn (e : Q.scale = Q'.scale) (pos : 0 < Q.scale) : ∃ u : k.Map Unit Unit, Function.Bijective u ∧
    ∀ {α : Type} (w) (S : Finset α) (s ψ), (∀ t ∈ S, Powers R (s t)) → u.image (F.model w S s ψ) = F'.model w S s ψ := by
  obtain ⟨G, d⟩ := exists_fresh Q 𝓜 (F.finite.union F'.finite).countable
  rw [Set.disjoint_union_left] at d
  have r := Q.ratio_scale.div (e ▸ Q'.ratio_scale) pos.ne'
  rw [div_self pos.ne'] at r
  obtain ⟨u, a, -, h⟩ := F.exists_rescale G d.1 Q.ratio_self le_rfl
  obtain ⟨v, b, -, h'⟩ := G.exists_rescale F' d.2.symm (r.congr fun i => div_div_div_cancel_right₀ ((Width.N σ).cast_pos i).ne' ..) le_rfl
  refine ⟨v.comp u, b.comp a, fun w S s ψ p => ?_⟩
  specialize h _ S s ψ (min_le_right w 1) p
  specialize h' _ S s ψ (min_le_right w 1) p
  simp only [Acts.polys_eq_top (κ := Unit) (v := 1) _ (by simp), inf_top_eq, one_mul, Acts.model, Acts.multiples_min_one] at h h' ⊢
  rw [Lin.Map.image_comp, h, h']

end Grand.Ordinary.Frame
