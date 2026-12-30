import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.ThickPieces
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.LocalPolynomialNorm

noncomputable section

namespace FormsAsCovers.Infinity.Thickness

section
open Tests

variable {P : Type} (T : Sheaves P) (Q : T.Ob → Prop)

structure Subtheory : Prop extends T.IsThick Q where
  cone (D) {M} : Q M → Q (T.cone D M)
  cut {R M} {k : ℕ} {D : ℕ → P → ℝ} : Q M → 1 ≤ R → D 0 = 0 → Monotone D → (∀ i ≤ k, T.Dom R (D i)) → T.Kills (D k) M →
    T.Built (fun N => Q N ∧ ∃ i < k, T.Kills (D (i + 1) - D i) N) (T.cost R * T.mass M) M
  layers {A M} : Q M → -A ∈ T.Nef → -A ⊔ 0 ∈ T.Nef → T.LiesOn A M → T.Built (fun N => Q N ∧ T.Kills A N) (T.cost 1 * T.mass M) M
  glue {D D' t t'} : T.Eff D → T.Eff D' → T.Additive (fun M => Q M ∧ T.LiesOn D M) t → T.Additive (fun M => Q M ∧ T.LiesOn D' M) t' →
    (∀ M, Q M → T.LiesOn D M → T.LiesOn D' M → t M = t' M) →
    ∃ s, T.Additive (fun M => Q M ∧ T.LiesOn (D + D') M) s ∧ (∀ M, Q M → T.LiesOn D M → s M = t M) ∧ ∀ M, Q M → T.LiesOn D' M → s M = t' M

variable {T Q} (q : Subtheory T Q)

abbrev Subtheory.objects : Objects P := ⟨Subtype Q, fun A B C => T.Ext A B C, fun M => T.mass M, fun D M => T.Kills D M,
  fun u M => ⟨_, q.twist u M.2⟩, fun D M => ⟨_, q.cone D M.2⟩, T.Nef, T.H, T.C⟩

theorem Subtheory.built {Q' : T.Ob → Prop} {c M} (h : T.Built (fun N => Q N ∧ Q' N) c M) : ∃ m, q.objects.Built (fun N => Q' N.1) c ⟨M, m⟩ := by
  induction h with
  | zero z l => exact ⟨q.zero z, .zero z l⟩
  | of m l => exact ⟨m.1, .of m.2 l⟩
  | ext t _ _ l a c => exact ⟨q.ext₂ t a.1 c.1, .ext (by exact t) a.2 c.2 l⟩

def Subtheory.sheaves : Sheaves P where
  T := q.objects
  one_le := T.one_le
  nef := T.nef
  absorbs := T.absorbs
  rotate {_ B C} t := let ⟨A, h⟩ := T.rotate t; ⟨⟨A, q.ext₃ h.1 B.2 C.2⟩, h⟩
  mass_nonneg _ := T.mass_nonneg _
  mass_ext := T.mass_ext
  ext_zero z := (T.ext_zero z).trans Subtype.val_inj
  kills_zero := T.kills_zero
  kills_mono := T.kills_mono
  kills_ext := T.kills_ext
  kills_inf := T.kills_inf
  twist_zero _ := Subtype.ext (T.twist_zero _)
  twist_add a b _ := Subtype.ext (T.twist_add a b _)
  ext_twist := T.ext_twist
  kills_twist := T.kills_twist
  koszul h M := let ⟨N, e, z, t⟩ := T.koszul h M.1
    ⟨fun k => ⟨N k, Nat.rec (motive := fun k => Q (N k)) (e ▸ M.2) (fun k m => q.ext₃ (t k) (q.twist _ m) m) k⟩, Subtype.ext e, z, t⟩
  mass_twist p a b e := T.mass_twist p a b (congrArg Subtype.val e)
  ext_cone e _ := T.ext_cone e _
  kills_cone e _ := T.kills_cone e _
  cone_add a b _ := T.cone_add a b _
  cone_twist a b _ := Subtype.ext (T.cone_twist a b _)
  cone_comm a b _ := Subtype.ext (T.cone_comm a b _)
  cone_ext := T.cone_ext
  cut {_ M _ _} p z m d h := (q.built (q.cut M.2 p z m d h)).2
  layers {_ M} a b l := (q.built (q.layers M.2 a b l)).2
  glue {D D' t t'} e e' a a' same := by
    obtain ⟨t, rfl⟩ := Subtype.val_injective.surjective_comp_right t
    obtain ⟨t', rfl⟩ := Subtype.val_injective.surjective_comp_right t'
    obtain ⟨s, add, u, u'⟩ := q.glue (t := t) (t' := t') e e' (fun A B C h x y z => @a ⟨A, x.1⟩ ⟨B, y.1⟩ ⟨C, z.1⟩ h x.2 y.2 z.2)
      (fun A B C h x y z => @a' ⟨A, x.1⟩ ⟨B, y.1⟩ ⟨C, z.1⟩ h x.2 y.2 z.2) fun M m => same ⟨M, m⟩
    exact ⟨fun M => s M.1, fun A B C h x y z => add h ⟨A.2, x⟩ ⟨B.2, y⟩ ⟨C.2, z⟩, fun M => u M.1 M.2, fun M => u' M.1 M.2⟩

theorem Subtheory.op (ζ) (χ : T.Ob → ℝ) (M : Subtype Q) : q.sheaves.op ζ (fun N => χ N.1) M = T.op ζ χ M.1 := by
  have e (x : T.Ring) : q.sheaves.act x (fun N => χ N.1) M = T.act x χ M.1 := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact congr($(map_zero q.sheaves.act) _ M).trans (by simp; rfl)
    | add x y a b => exact congr($(map_add q.sheaves.act x y) _ M).trans ((congrArg₂ (· + ·) a b).trans (by simp))
    | single u c => exact (Sheaves.act_single (T := q.sheaves) u).trans (Sheaves.act_single u).symm
  exact e (MvPolynomial.aeval T.log ζ)

end

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter Topology

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n₀ : ℕ} {M X Y W : 𝔸.Mod R} {ξ : ℝ → Form 𝒜}

open Cox

variable [Module ℝ G] [NeZero r] [Algebra ℚ R] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (γ : G)

variable (R) in
theorem subtheory : Subtheory (K.sheaves reg R) fun M => Thick (fun δ => K.form (δ • γ)) (IsomorphismClass.out M) := by
  set ξ := fun δ : ℝ => K.form (δ • γ)
  have deg (δ) : (ξ δ).g = δ • γ := rfl
  have out {M : 𝔸.Mod R} : Thick ξ (ob M).out ↔ Thick ξ M := ⟨isTriClass_thick.iso (outIso M), isTriClass_thick.iso (outIso M).symm⟩
  refine ⟨⟨fun z => isTriClass_thick.zero (FinPart.isNorm.eq_zero.1 z), fun u h => out.2 (h.twist K.toAmple _), isTriClass_thick.ext₂, isTriClass_thick.ext₃⟩,
    fun D M h => out.2 ((out.2 (isTriClass_thick.ext₃ (ext_res ..) h (h.twist K.toAmple _))).twist K.toAmple _),
    fun {x M n D} t p z m d h => ?_, fun {A M} t h h' l => ?_, fun {D D' t t'} e e' a a' same => ?_⟩
  · induction M using IsomorphismClass.ind with | _ M =>
    have := thick_cut reg deg (out.1 t) K p z m d h
    rwa [← mass_isoClass (M := M)] at this
  · induction M using IsomorphismClass.ind with | _ M =>
    have := Objects.Built.mono (T := K.sheaves reg R) (thick_layers reg deg (out.1 t) K h h' l) fun _ => And.imp_right And.left
    rwa [← mass_isoClass (M := M)] at this
  obtain ⟨g, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) e
  obtain ⟨g', p', rfl⟩ := K.of_eff (R := R) (C := const r n₀) e'
  have l {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := K.liesOn_ord (C := const r n₀) (M := M) p
  have up {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := And.imp (out (M := M)).2 (l (M := M) p).2
  have down {g} {M : IsomorphismClass 𝔸 R} (p : 0 ≤ K.ord g) (h : (K.objects R (const r n₀)).LiesOn (K.ord g) M) := (l (M := M.out) p).1 (by rwa [isoClass_out])
  obtain ⟨s, add, u, u'⟩ := (meet (ξ := ξ) K (K.form g) (K.form g')).glue (t := fun M => t (ob M)) (t' := fun M => t' (ob M))
    (fun _ _ _ e x y z => a (ext_ob_iff_isExt.2 e) (up p x) (up p y) (up p z)) (fun _ _ _ e x y z => a' (ext_ob_iff_isExt.2 e) (up p' x) (up p' y) (up p' z))
    fun _ x y => same _ (out.2 x.1) (up p x).2 (up p' y).2
  have sp {M : IsomorphismClass 𝔸 R} (t : Thick ξ M.out) (h : (K.objects R (const r n₀)).LiesOn (K.ord g + K.ord g') M) :=
    Thickness.splits reg deg t K (K.form_add p p' ▸ down (by simpa using add_nonneg p p') (by rwa [map_add]))
  exact ⟨fun M => s (IsomorphismClass.out M), fun _ _ _ e x y _ => add e (sp x.1 x.2) (sp y.1 y.2), fun M k h => (u _ ⟨k, down p h⟩).trans (congrArg t (isoClass_out M)),
    fun M k h => (u' _ ⟨k, down p' h⟩).trans (congrArg t' (isoClass_out M))⟩

theorem thickAlong (pos : 0 ≤ K.ord γ) : Norm.ThickAlong (K.ord γ) (subtheory R K reg γ).sheaves := by
  rintro ⟨M, thick⟩ - x ε e
  obtain ⟨c, p, mild⟩ := exists_mild r n₀
  obtain ⟨σ, -, le⟩ := mild reg R
  let b := (K.sheaves reg R).cost (x ⊔ 1)
  have : 0 < b := Sheaves.cost_cut_constant_pos le_sup_right
  obtain ⟨δ, small, d⟩ := (((Tendsto.const_mul (b * (c * (c * (b + 1)))) thick).eventually_le_const (by simpa using e)).and self_mem_nhdsWithin).exists
  refine ⟨δ / 2, half_pos d, fun D (dom : (K.sheaves reg R).Dom x D) nonneg l => le_trans ?_ small⟩
  obtain ⟨g, q, rfl⟩ := K.of_eff (R := R) (C := const r n₀) ⟨dom.div, nonneg⟩
  have twist {g} (dom : (K.sheaves reg R).Dom x (K.ord g)) (N : 𝔸.Mod R) : ‖(tw g).obj N‖ ≤ b * ‖N‖ := by
    have : ((ob N).twist (K.deg (K.ord g))).mass ≤ b * (ob N).mass := (dom.mono le_sup_left).mass_le le_sup_right (ob N)
    simpa using this
  have kill : Kills (K.form (δ • γ)) (𝟙 (res (K.form g) (IsomorphismClass.out M)).obj) := (Mods.kills_cone ..).of_dvd ⟨_, by
    rw [← K.form_add q q, K.form_sub (g' := δ • γ) (by simpa using add_nonneg q q) fun a => by have := l a; simp at this ⊢; linarith]⟩
  obtain ⟨u, v, one⟩ := exists_factor kill
  have i := FinPart.shiftIso (res (K.form (δ • γ)) (res (K.form g) (IsomorphismClass.out M))) (-1)
  have retract := σ.mass_retract (A := res (K.form g) (IsomorphismClass.out M)) (B := (res (K.form (δ • γ)) (res (K.form g) (IsomorphismClass.out M)))⟦(-1 : ℤ)⟧)
    ⟨ObjectProperty.homMk (u ≫ i.inv), ObjectProperty.homMk (i.hom ≫ v), ObjectProperty.hom_ext _ (by simpa using one)⟩
  show (IsomorphismClass.cone (K.form (K.deg (K.ord g))) M).mass ≤ _
  simp only [IsomorphismClass.cone, deg_ord, twist_isoClass, mass_isoClass]
  grw [twist (g := -(K.form g).g) (by simpa using dom.neg), (le (res (K.form g) _)).2, retract, (le _).1, FinPart.isNorm.shift,
    FinPart.isNorm.le_add (ext_of (K.form (δ • γ)) (ext_res (K.form g) (IsomorphismClass.out M))).rot, FinPart.isNorm.shift, norm_res_tw, twist (g := (K.form g).g) dom]
  linarith

end FormsAsCovers.Infinity.Thickness
