import Gln.GaussianModel.FormsAsCovers.Cover.Model.TotalSpaceAction
import Gln.GaussianModel.FormsAsCovers.Cover.Model.Tropical

namespace FormsAsCovers.Cover.Model
open GaussianFoundations FormsAsCovers.Graph FormsAsCovers.Period Grand Grand.𝔸 Grand.Limit Filter NumberField
open Over (Wide val Total)
noncomputable section

section
variable {d : ℕ} {P : Type} [Meets d P]

theorem exists_weak_bound (pos : d ≠ 0) (x : Graph.Cycle P) : ∃ C, ∀ {D : P → ℝ} {a : ℝ}, 0 < a → IsDivisor D → (∀ p, |D p| ≤ a * weak p) → |deg (cl D * x)| ≤ a * C := by
  induction x using cycle_induction with
  | nef x n =>
    obtain _ | ⟨c, n⟩ := n
    · exact ⟨0, fun {D} _ _ _ _ => by simpa using Meets.graded (k := 1) (fun _ => D) (by omega)⟩
    obtain ⟨⟨C, -, b⟩, M, z, l⟩ := And.intro (exists_bound_two n) c.isDivisor.le_weak
    exact ⟨C * M, fun p h k => (b p z h c k l).trans_eq (mul_comm ..)⟩
  | add x y a b =>
    obtain ⟨⟨A, a⟩, B, b⟩ := a, b
    exact ⟨A + B, fun p h l => by grw [mul_add, map_add, abs_add_le, a p h l, b p h l, mul_add]⟩
  | smul c x a =>
    obtain ⟨A, a⟩ := a
    exact ⟨|c| * A, fun p h l => by grw [mul_smul_comm, map_smul, smul_eq_mul, abs_mul, a p h l, mul_left_comm]⟩

theorem deg_comp (pos : d ≠ 0) {F : P → P} {R : ℝ} (R0 : 0 < R) (le : ∀ p, weak (F p) ≤ R * weak p) (convex : ∀ {u : P → ℝ}, IsConvex u → IsConvex (u <| F ·))
    (poly : ∀ {j} {H : Fin j → P → ℝ}, (∀ i, IsPoly (H i)) → deg (∏ i, cl (H i <| F ·)) = deg (∏ i, cl (H i))) {ι : Type*} (s : Finset ι) {u : ι → P → ℝ}
    (div : ∀ i, IsDivisor (u i)) : deg (∏ i ∈ s, cl (u i <| F ·)) = deg (∏ i ∈ s, cl (u i)) := by
  let Same (x y : Graph.Cycle P) := ∀ {j} {H : Fin j → P → ℝ}, (∀ i, IsPoly (H i)) → deg (x * ∏ i, cl (H i <| F ·)) = deg (y * ∏ i, cl (H i))
  have step {x y} (h : Same x y) {u : P → ℝ} (c : IsConvex u) : Same (cl (u <| F ·) * x) (cl u * y) := fun {j H} p => by
    obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (exists_weak_bound pos (x * ∏ i, cl (H i <| F ·))) (exists_weak_bound pos (y * ∏ i, cl (H i)))
    refine eq_of_abs_sub_nonpos (le_zero_of_small (C := R * A + B) fun ε e _ => ?_)
    obtain ⟨K, q, near⟩ := Meets.dense c ε e
    replace a := a (mul_pos e R0) ((convex c).isDivisor.sub (convex q.convex).isDivisor) fun p => by grw [near, le, mul_assoc]
    replace b := b e (c.isDivisor.sub q.convex.isDivisor) near
    replace h := h (H := Fin.cons K H) (Fin.cases q p)
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_left_comm x, mul_left_comm y] at h
    rw [cl_sub, sub_mul, map_sub] at a b
    rw [mul_assoc, mul_assoc]; grind
  suffices Same (∏ i ∈ s, cl (u i <| F ·)) (∏ i ∈ s, cl (u i)) by simpa using this (H := Fin.elim0) (·.elim0)
  induction s using Finset.cons_induction with
  | empty => simpa [Same] using @poly
  | cons i s _ h =>
    obtain ⟨K, a, b⟩ := div i
    intro j H p
    replace a := step h a p
    replace b := step h b p
    simp only [cl_add, cl_sub, add_mul, sub_mul, map_add, map_sub, Finset.prod_cons] at a b ⊢
    linarith

theorem deg_poly {E : Type} [AddCommGroup E] {m : ℕ} {Y : Numbers E m} {val : P → Val E} (c : Computes Y val) (unit : ∀ u ∈ units P, ∃ φ, (val · φ) = u) {f : E →+ E}
    (same : ∀ z, Y.num (Chow.map f z) = Y.num z) {F : P → P} (orders : ∀ p, val (F p) = (val p).comp f) {j} {H : Fin j → P → ℝ} (p : ∀ i, IsPoly (H i)) :
    deg (∏ i, cl (H i <| F ·)) = deg (∏ i, cl (H i)) := by
  have this (i : Fin j) : ∃ Q, IsPolytope Q ∧ (fun p => Q (val p)) = H i := by
    obtain ⟨s, ne, m, e⟩ := p i
    choose! φ k using fun u (i : u ∈ s) => unit u (m u i)
    exact ⟨fun G => s.sup' ne (G <| φ ·), .fun_finsetSup' ne fun u _ => by fun_prop,
      funext fun p => (Finset.sup'_congr ne rfl fun u i => congrFun (k u i) p).trans (e p).symm⟩
  choose Q q k using this
  simp only [← k, orders]
  rw [c (q · |>.toric), ← same, map_prod (Chow.map f)]
  simp only [Chow.map_of _ (q _).toric]
  exact c fun i => (q i).toric.comp f

end

variable {n : ℕ} [HasField n] {P : Type} [Meets (2 * frank n - 1) P] {x : P → Pair n × (ℕ → ℝ)} {S : Set (Pair n × (ℕ → ℝ))}

def shift (g : Special n) : Pair n → Pair n := Pair.move ⟨_, restrictScalarsGL_mem n g.toGL⟩ 1 ((map_one _).trans (absDet_special g).symm)

@[simp] theorem shift_chain (g : Special n) (p) : (shift g p).chain = resGL n g.toGL • p.chain := rfl
@[simp] theorem shift_det (g : Special n) (p) : (shift g p).det = p.det := by simp [shift]

theorem val_shift (g : Special n) (q) : val (Prod.map (shift g) id q) = (val q).comp (move g⁻¹) :=
  AddMonoidHom.ext fun φ => by simp [val, Pair.val, move, Chain.smul_G]

variable (x) in
structure Moves [MulAction (Special n) P] : Prop where
  eq (g : Special n) (p) : x (g • p) = Prod.map (shift g) id (x p)
  bound (g : Special n) : ∃ C > 0, ∀ p : P, majorant (g • p) ≤ C * majorant p ∧ weak (g • p) ≤ C * weak p
  convex (g : Special n) {u : P → ℝ} : IsConvex u → IsConvex (u <| g • ·)
  deg (g : Special n) {ι : Type} (s : Finset ι) {u : ι → P → ℝ} : (∀ i, IsDivisor (u i)) → deg (∏ i ∈ s, cl (u i <| g • ·)) = deg (∏ i ∈ s, cl (u i))

variable {L : Lin} [World L] [Arith L] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {𝓒 : Powers.Factor}
  {f : (ℕ →₀ ℝ) →+ 𝓒.E} {J : Total 𝓖 𝓗 𝓒 f}

theorem Acts.exists_moves' {σ} (a : Acts J σ) (h : ArePlaces S J x) (stable : ∀ q ∈ S, ∀ g, (shift g q.1, q.2) ∈ S) :
    ∃ _ : MulAction (Special n) P, Moves x := by
  obtain ⟨K, sym⟩ := h.symmetry
  choose R first second using fun g : Special n => ((eventually_stretches (resGL n g.toGL)⁻¹).and (eventually_stretches (n := base n) 1)).exists
  choose F eq convex using fun g : Special n => @sym _ _ _ (shift g) (first g) (second g)
    (fun q m => ⟨stable q m.1 g, mapsTo_move ⟨_, restrictScalarsGL_mem n g.toGL⟩ 1 ((map_one _).trans (absDet_special g).symm) m.2⟩) (by simp [Chain.smul_G]) (by simp)
  have e (g p) := (eq g p).1
  have pos (g) : 0 < R g ^ K := pow_pos (one_pos.trans_le (first g).1) _
  have one (p) : F 1 p = p := h.injective (by rw [e]; ext : 2 <;> simp)
  have mul (g g' p) : F (g * g') p = F g (F g' p) := h.injective (by simp only [e]; ext : 2 <;> simp [mul_smul])
  let act : MulAction (Special n) P := { smul := F, one_smul := one, mul_smul := mul }
  exact ⟨act, e, fun g => ⟨_, pos g, (eq g · |>.2)⟩, @convex, fun g _ s _ => deg_comp (F := F g) (by have := fieldRank_pos n; omega)
    (pos g) (eq g · |>.2.2) (@convex g) (deg_poly h.computes (h.mem_units · |>.1) (a.numbers g⁻¹) fun p => by rw [e, val_shift]) s⟩

theorem Acts.exists_moves {σ} (a : Acts J σ) (h : ArePlaces S J x) (stable : ∀ q ∈ S, ∀ p : Pair n, p.det = q.1.det → (p, q.2) ∈ S) :
    ∃ _ : MulAction (Special n) P, Moves x := a.exists_moves' h fun q m _ => stable q m _ (shift_det ..)

end
end FormsAsCovers.Cover.Model
