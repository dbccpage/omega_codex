import Gln.GaussianModel.AllRanks.Line.RationalVectorSpace
import Gln.GaussianModel.AllRanks.Line.FreeOrbitDivisors

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Filter Function

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} [NoncompactSpace G] [Divisible G] {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve k G P}
  [C.IsLine] [Fact C.IsFull] {b : Origin C} {T T' V : Frame k G P} {U U' : Frame k G (Vec b)}

structure Lifts (T : Frame k G P) (U : Frame k G (Vec b)) : Prop where
  mem : T ∈ C.frames
  width : U.width = T.width
  unit : U.unit = T.unit
  sites : U.sites = T.sites
  K (ψ : Profile G) (x : Vec b) : U.K (ψ.about x) = x.pt.K T ψ

variable (b) in
theorem exists_lifts (m : T ∈ C.frames) : ∃ U : Frame k G (Vec b), Lifts T U := by
  have f := Vec.smul_injective (b := b)
  have key {E : Divisor G (Vec b)} {s : Finset (Vec b)} (c : ∀ y, 0 < E y → ∃ x ∈ s, ∃ g : G, g • x = y) :
      ⨅ x : Vec b, x.pt.K T (part f E x) = T.K 0 ⊓ s.inf fun x => x.pt.K T (part f E x) := by
    refine le_antisymm (le_inf (iInf_le_of_le 0 (Pt.K_le _ m _)) (Finset.le_inf fun x _ => iInf_le _ x)) (le_iInf fun y => ?_)
    obtain z | n := eq_or_ne (part f E y) 0
    · rw [z, y.pt.K_zero m]; exact inf_le_left
    obtain ⟨g, p⟩ := DFunLike.ne_iff.1 n
    obtain ⟨x, i, u, e⟩ := c (g • y) (Divisor.apply_pos.2 p)
    rw [← inv_smul_eq_iff.2 e, ← mul_smul, Vec.smul_pt, x.pt.smul_K m]
    exact inf_le_of_right_le ((Finset.inf_le i).trans_eq (congrArg _ (by ext; simp [mul_smul])))
  refine ⟨⟨fun E => ⨅ x : Vec b, x.pt.K T (part f E x), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun E => ?_, fun E => ?_, fun E E' => ?_⟩, m, rfl, rfl, rfl, fun ψ x => ?_⟩
  · obtain ⟨s, -, c⟩ := exists_orbits E
    exact key c ▸ (On _).inf (T.on_K 0) ((On _).finsetInf fun x _ => x.pt.on_K m _)
  · obtain ⟨s, d, c⟩ := exists_orbits E
    have := b.u.rk_inf_K (b.mem m) (y := fun x : s => x.1.pt.point) (fun _ => Pt.extends _) (ψ := (part f E ·))
      fun x y n _ _ _ _ h => d x.2 y.2 (Subtype.coe_ne_coe.2 n) _ (Vec.smul_eq h)
    rw [b.e.K_zero m, back_emb, b.e.unit_eq m, b.e.width_eq m, Finset.sum_coe_sort s fun x => (part f E x).mass] at this
    conv_rhs => rw [← sum_parts f d c]
    rw [key c, ← Finset.inf_attach]; simpa using! this
  · rw [← iInf_inf_eq]
    exact iInf_congr fun x => .trans (congrArg _ (by ext; simp)) (Curve.Var.point_K_sup x.pt.extends x.finite (b.mem m) (part f E x) (part f E' x) : x.pt.K T _ = _)
  · refine (key (s := {x}) fun y p => ⟨x, by simp, ψ.support_about x p.ne'⟩).trans ?_
    rw [Finset.inf_singleton, inf_of_le_right (x.pt.K_le m _)]; congr 1; ext; simp

namespace Lifts
variable (h : Lifts T U)
include h

theorem K_zero : U.K 0 = T.K 0 := by simpa [Pt.K_zero _ h.mem] using h.K 0 0
theorem K_of (ψ : Profile G) (y) : U.K (ψ.about (Vec.of b y)) = T.K (ψ.about y) := by rw [h.K, Vec.of_pt, Pt.actual_K h.mem]
theorem K_origin (ψ : Profile G) : U.K (ψ.about 0) = T.K (ψ.about b.o) := h.K_of ψ _

theorem move (g) : Lifts (T.move g) (U.move g) := ⟨C.move_mem h.mem g, h.width, h.unit, congrArg (g '' ·) h.sites, by simp [h.K, Pt.K_move _ h.mem]⟩

theorem plus (y : Vec b) : ∃ V, Lifts V (U.plus y) := (y.exists_shifts h.mem).imp fun _ ⟨m, s⟩ =>
  ⟨m, h.width.trans s.1.symm, h.unit.trans s.2.symm, h.sites.trans s.3.symm, by simp [h.K, Vec.add_K h.mem m s]⟩

theorem sub_origin (φ : Profile G) : Lifts (T.sub (φ.about b.o)) (U.sub (φ.about 0)) := ⟨C.sub_mem h.mem _, by simp [h.width], h.unit, h.sites, fun ψ x => by
  obtain ⟨g, rfl⟩ | n := exists_or_forall_not fun g : G => g • 0 = x
  · rw [Vec.smul_zero_pt, Pt.actual_K (C.sub_mem h.mem _)]; simp only [Frame.sub_K, ← Divisor.about_about, ← Divisor.about_add, h.K_origin]
  rw [Frame.sub_K, U.K_add (disjoint_about n φ ψ), h.K_origin, h.K, x.pt.K_sub h.mem fun y p g e => ?_]
  obtain ⟨u, -, rfl⟩ := Divisor.about_pos.1 p
  exact n (g * u) (Vec.ext (by rw [mul_smul, Vec.smul_pt, Vec.smul_zero_pt, e]))⟩

theorem sub (E) : ∃ V, Lifts V (U.sub E) := by
  obtain ⟨n, α, y, -, rfl⟩ := E.exists_cells univ_mem
  induction (.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => exact ⟨T, by simpa⟩
  | cons a s _ ih =>
    obtain ⟨_, h⟩ := ih; obtain ⟨_, h⟩ := h.plus (y a)
    convert (h.sub_origin (α a)).plus (-y a) using 3
    apply Frame.ext <;> simp [funext_iff, sub_sub, add_comm ((α a).about _), add_assoc, -Finset.cons_eq_insert]

variable (h' : Lifts T' U') (d : Disjoint T.sites T'.sites)
include h' d

theorem D_eq (ψ) : T.D T' ψ = U.D U' ψ := by
  have l := h.K_zero ▸ h'.K_zero ▸ T.D_le T' ψ
  refine eq_D (h.sites ▸ h'.sites ▸ d) l (fun A B box => ?_) (by rw [Curve.IsAdditive.rk_D h.mem h'.mem d, h.unit, h'.unit, h.width, h'.width])
  obtain rfl | a := eq_or_ne A 0
  · exact l.trans (inf_le_left.trans le_sup_left)
  obtain rfl | e := eq_or_ne B 0
  · exact l.trans (inf_le_right.trans le_sup_right)
  obtain ⟨x, φ, β, rfl, rfl⟩ := exists_about_of_isBox box a e
  have := point_box x.pt.extends (b.mem h.mem) (b.mem h'.mem) (by rwa [b.e.sites_eq h.mem, b.e.sites_eq h'.mem])
    ((isBox_about b.C'.smul_injective).2 ((isBox_about Vec.smul_injective).1 box))
  rw [← C.lineFamily.value_D (valueAt_ext b.e h.mem b.o) (valueAt_ext b.e h'.mem _) h.mem h'.mem (b.e.mem h.mem) (b.e.mem h'.mem) d] at this
  simpa [h.K, h'.K, Pt.K] using this

theorem meet : Meet U U' := by
  have s : Disjoint U.sites U'.sites := h.sites ▸ h'.sites ▸ d
  have M := Curve.meet h.mem h'.mem d
  refine ⟨s, fun ψ => ?_, fun {α A E} margin l l' => ?_⟩ <;> rw [← h.D_eq h' d, h.unit, h'.unit, h.width, h'.width]
  · exact M.le_rk ψ
  have f := Vec.smul_injective (b := b)
  let Q (A E : Divisor G (Vec b)) := ∀ φ χ : Profile G, Margin α φ χ → φ.mass + A.mass < T'.width →
    exc (U.box U' (χ.about 0 + E) (φ.about 0 + A)) (T.D T' α) ≤ T.unit * T'.unit * (α.mass * (T.width + T'.width - (φ.mass + A.mass)))
  suffices Q A E by simpa using this 0 0 (by simp [Margin]) (by simpa [h'.width] using l')
  have step {A E} {β ψ : Profile G} (n : Margin α β ψ) (q : Q A E) (x : Vec b) : Q (β.about x + A) (ψ.about x + E) := fun φ χ margin l => by
    obtain ⟨V, v⟩ := h.sub (χ.about 0 + E); obtain ⟨V', v'⟩ := h'.sub (φ.about 0 + A)
    have box (y : Vec b) : U.box U' (χ.about 0 + (ψ.about y + E)) (φ.about 0 + (β.about y + A)) =
        y.pt.val ((b.e.frame V).K (ψ.about b.u.pt) ⊓ b.e.emb (U'.K 0)) ⊔ y.pt.val (b.e.emb (U.K 0) ⊓ (b.e.frame V').K (β.about b.u.pt)) := by
      rw [y.pt.val.map_inf_of_indep (On.indep (Frame.on_K ..) (b.e.emb.on (U'.on_K 0)) (by rwa [b.e.sites_eq v.mem, ← v.sites])),
        y.pt.val.map_inf_of_indep (On.indep (b.e.emb.on (U.on_K 0)) (Frame.on_K ..) (by rwa [b.e.sites_eq v'.mem, ← v'.sites])), ← Pt.K, ← Pt.K, ← v.K, ← v'.K]
      simp [Frame.box, add_assoc, add_comm E, add_comm A]
    rw [exc, sub_le_iff_le_add]
    conv_lhs => rw [box, ← x.pt.val_emb (T.D T' α)]
    refine x.rk_le fun g => ?_
    have := q (φ + β.about g) (χ + ψ.about g) (margin_add margin fun u y => by simpa [mul_assoc] using n u (y * g⁻¹)) (by simpa [add_assoc] using l)
    rw [← box, Pt.val_emb]
    simpa only [exc, sub_le_iff_le_add, Divisor.about_add, Divisor.about_about, add_assoc, Copying.rk_box s, Frame.rk_K, Divisor.mass_add, Divisor.mass_about] using this
  obtain ⟨t, p, c⟩ := exists_orbits (A ⊔ E)
  rw [← sum_parts f p (E := A) fun y h => c y (lt_max_of_lt_left h), ← sum_parts f p (E := E) fun y h => c y (lt_max_of_lt_right h)]
  clear p c
  induction t using Finset.cons_induction with
  | cons x t _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact step (fun u g => by simpa [mul_smul] using margin u (g • x)) ih x
  | empty =>
    intro φ χ margin l'
    have : Margin α (φ.about b.o) (χ.about b.o) := fun u y p q => by
      obtain ⟨g, z, rfl⟩ := Divisor.about_pos.1 q; rw [← mul_smul, C.about_smul_eq, C.about_smul_eq]; exact margin u g p z
    simpa [Frame.box, h.K_origin, h'.K_origin, h.K_zero, h'.K_zero] using M.exc_le this (h.width ▸ l) (by simpa using l')

end Lifts

variable (b) in
theorem exists_complete : ∃ (C' : Maass.Curve k G (Vec b)) (e : C.Ext C'), C'.nhd = C.nhd ∧ C'.IsLine ∧ C'.IsAffine ∧ C'.IsFull ∧ e.emb = .id k ∧ e.pt b.o = 0 ∧
    ∀ T ∈ C.frames, Lifts T (e.frame T) := by
  have : Nonempty (Frame k G (Vec b)) := let ⟨_, m, _⟩ := C.unbounded 0; (exists_lifts b m).nonempty
  choose! U h using fun T => exists_lifts (T := T) b
  obtain ⟨C', n, z, f, mem⟩ := exists_curve_nhd C.nhd_mem (J := {U : Frame k G (Vec b) // ∃ T, Lifts T U}) Subtype.val
    (fun w => let ⟨T, m, l⟩ := C.unbounded w; ⟨⟨_, T, h T m⟩, l.trans (h T m).width.ge⟩)
    fun ⟨U, _, h⟩ ⟨U', _, h'⟩ => (Site.exists_disjoint U'.countable U.countable).imp fun g d E E' =>
      let ⟨_, h⟩ := h.sub E; let ⟨_, h'⟩ := (h'.move g).sub E'; h.meet h' (h.sites ▸ h'.sites ▸ d)
  let e : C.Ext C' := ⟨.id k, Vec.of b, Vec.of_injective, U, fun m => mem ⟨_, _, h _ m⟩, fun m =>
    Frame.ext (K_ext C.smul_injective (by simp [(h _ m).K_of])) (h _ m).width (h _ m).unit (h _ m).sites⟩
  exact ⟨C', e, n, e.isLine (z.trans Curve.IsAdditive.bound_eq.symm), .of_wide f fun w => let ⟨T, m, l⟩ := C.unbounded w
    ⟨_, e.mem m, l.trans (h T m).width.ge, fun y => mem ⟨_, (h T m).plus y⟩⟩, f, rfl, rfl, h⟩

end Grand.Line
