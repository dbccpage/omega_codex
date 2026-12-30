import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.PatchNorm

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Space Sheaves Filter FormsAsCovers.Near
open MvPolynomial (X aeval rename)
variable {P Q : Type} {T : Sheaves P} {u v : Q → ℝ} {R a : ℝ}

variable (T Q) in
structure Push where
  φ : P → Q
  c : ℝ
  H : Q → ℝ
  pos : 0 < c
  eq : c • H ∘ φ = T.H

namespace Push
variable (π : Push Q T)

def map : (Q → ℝ) →ₗ[ℝ] P → ℝ := π.c • LinearMap.funLeft ℝ ℝ π.φ

theorem map_eq : π.map u = π.c • u ∘ π.φ := rfl

theorem map_apply (p) : π.map u p = π.c * u (π.φ p) := rfl

@[simp] theorem map_H : π.map π.H = T.H := π.eq

theorem mono : Monotone π.map := fun _ _ l _ => mul_le_mul_of_nonneg_left (l _) π.pos.le

theorem nonneg (l : 0 ≤ u) : 0 ≤ π.map u := by simpa using π.mono l

@[simp] theorem map_inf : π.map (u ⊓ v) = π.map u ⊓ π.map v := funext fun _ => mul_min_of_nonneg _ _ π.pos.le

@[simp] theorem map_sup : π.map (u ⊔ v) = π.map u ⊔ π.map v := funext fun _ => mul_max_of_nonneg _ _ π.pos.le

abbrev objects : Objects Q :=
  ⟨T.Ob, T.Ext, T.mass, fun D => T.Kills (π.map D), fun u => T.twist (π.map u), fun D => T.cone (π.map D), T.Nef.comap π.map, π.H, T.C⟩

variable {π}

theorem dom : π.objects.Dom R u ↔ T.Dom R (π.map u) := by simp [Objects.Dom]

theorem div : u ∈ π.objects.Div ↔ π.map u ∈ T.Div := by
  refine ⟨fun h => ?_, fun h => let ⟨_, _, d⟩ := exists_dom h; mem_span_cone.2 ⟨_, cone_mid (dom.2 d), (dom.2 d).1⟩⟩
  obtain ⟨v, a, b⟩ := mem_span_cone.1 h
  exact mem_span_cone.2 ⟨_, a, by simpa using b⟩

theorem eff (e : π.objects.Eff u) : T.Eff (π.map u) := ⟨div.1 e.1, π.nonneg e.2⟩

theorem liesOn : π.objects.LiesOn u = T.LiesOn (π.map u) := by ext; simp [Objects.LiesOn]

theorem built {S M} (h : T.Built S a M) : π.objects.Built S a M := by
  induction h with
  | zero a b => exact .zero a b
  | of a b => exact .of a b
  | ext t _ _ l a b => exact .ext t a b l

variable (π) in
abbrev sheaves : Sheaves Q where
  T := π.objects
  one_le := T.one_le
  nef := by simpa using T.nef
  absorbs h := by simpa using T.absorbs h
  rotate t := (T.rotate t).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩
  mass_nonneg := T.mass_nonneg
  mass_ext := T.mass_ext
  ext_zero := T.ext_zero
  kills_zero := by simpa using @T.kills_zero
  kills_mono k l := T.kills_mono k fun _ q => mul_le_mul_of_nonneg_left (l _ (pos_of_mul_pos_right q π.pos.le)) π.pos.le
  kills_ext t p q k l := by simpa using T.kills_ext t (π.nonneg p) (π.nonneg q) k l
  kills_inf e f d k l := by simpa using T.kills_inf (eff e) (eff f) (by simpa using div.1 d) k l
  twist_zero := by simpa using T.twist_zero
  twist_add d e := by simpa using T.twist_add (div.1 d) (div.1 e)
  ext_twist _ := T.ext_twist _
  kills_twist _ := T.kills_twist _
  koszul h := by simpa using T.koszul h
  mass_twist l h k := T.mass_twist l (by simpa using h) (by simpa using k)
  ext_cone e := by simpa using T.ext_cone (eff e)
  kills_cone e := by simpa using T.kills_cone (eff e)
  cone_add e f := by simpa using T.cone_add (eff e) (eff f)
  cone_twist e d := T.cone_twist (eff e) (div.1 d)
  cone_comm e f := T.cone_comm (eff e) (eff f)
  cone_ext e := T.cone_ext (eff e)
  cut {R M k D} l z m d x := built (by
    simpa [Objects.cost] using T.cut (D := fun i => π.map (D i)) l (by rw [z, map_zero]) (π.mono.comp m) (fun i l => dom.1 (d i l)) x)
  layers h k l := built (T.layers (by simpa using h) (by simpa using k) (liesOn ▸ l))
  glue e f := by simp only [liesOn, map_add]; exact T.glue (eff e) (eff f)

theorem isTest {S c χ} : π.sheaves.IsTest S c χ ↔ T.IsTest S c χ := ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2, t.3⟩⟩

open Infinity.True in
theorem layered {K C} (h : Layered T K C) : Layered π.sheaves K C := by
  have fades {z S b δ ψ} (f : HasNormsOnClassAndDivisor π.sheaves z S b δ ψ) : HasNormsOnClassAndDivisor T (π.map z) S b δ ψ := ⟨f.1, f.2, f.3, fun s on => f.4 s (liesOn ▸ on)⟩
  refine ⟨fun a b on => built ((h.thin (by simpa using a) (by simpa using b) (liesOn ▸ on)).mono fun _ => And.imp_left fun i G p d => i (π.nonneg p) (dom.1 d)),
    fun {z A G M R} n nef p le two concavity a b c on => ?_⟩
  obtain ⟨B, l, near⟩ := h.flat (z := π.map z) n nef (π.nonneg p) (π.mono le) two (by simpa using concavity) (by simpa using dom.1 a) (dom.1 b)
    (fun j l => by simpa using dom.1 (c j l)) (liesOn ▸ on)
  rw [show π.map A ⊔ 0 = π.map (A ⊔ 0) by simp] at l near
  rw [← map_sub, ← map_inf] at l
  refine ⟨fun u => B (π.map u), ⟨fun p le d => by simpa only [liesOn, map_smul] using l.1 (π.nonneg p) (π.mono le) (dom.1 d),
    fun p q e a b f => l.2 (π.nonneg p) (π.nonneg q) (by rw [← map_add, e]) (dom.1 a) (dom.1 b) (liesOn ▸ fades f),
    fun p q e a b f => l.3 (π.nonneg p) (π.nonneg q) (map_add π.map .. ▸ π.mono e) (dom.1 a) (dom.1 b) (by simpa only [liesOn, map_smul] using fades f)⟩,
    fun φ a f => near φ a (liesOn ▸ fades f)⟩

variable (π) in
theorem subtheory {S} (q : Infinity.Thickness.Subtheory T S) : Infinity.Thickness.Subtheory π.sheaves S :=
  ⟨⟨q.1.1, fun _ => q.1.2 _, q.1.3, q.1.4⟩, fun _ => q.cone _, fun {R M k D} s one z m d kills => built (by
      simpa using! q.cut (D := (π.map <| D ·)) s one (by simp [z]) (fun _ _ l => π.mono (m l)) (fun i l => dom.1 (d i l)) kills),
    fun s a b on => built (q.layers s (by simpa using a) (by simpa using b) (liesOn ▸ on)), fun {D D' t t'} e e' => by
      simp only [liesOn, map_add]; exact q.glue (eff e) (eff e')⟩

variable (π) in
theorem fit_directImage {κ} (f : Fit κ T) : Fit κ π.sheaves := by
  have r := f.rules
  have inh {M N} (i : Inherits T M N) : Inherits π.sheaves M N := fun G p d => i (π.nonneg p) (dom.1 d)
  refine ⟨⟨r.const, r.one_le, fun h k l => r.segre h k (by simpa using l), fun e => r.summand (eff e), fun {ι _ D M} p d k => built ?_,
    fun p d n a add x y => r.even (π.nonneg p) (dom.1 d) n a add (fun N i l => x N (inh i) (liesOn ▸ l)) fun N i => by simpa using y N (inh i)⟩,
    fun {E} e => ⟨fun M on R ε p => ?_, fun A M t c a n n' on test pa cover => ?_⟩, layered f.layered, fun G Z t M a b k n concavity p d pk pn pb test off on => by
      simpa using f.quiet (G := π.map G) (by simpa using concavity) (π.nonneg p) (dom.1 d) pk pn pb (isTest.1 test) (fun N on => by simpa using off N (liesOn ▸ on)) (liesOn ▸ on),
    fun {C k} concavity p a b => by simp only [liesOn]; exact π.subtheory (f.sub (by simpa using concavity) (π.nonneg p) a (by simpa [π.map_H] using b)),
    fun Z t M a b k n p d pk pn pb test off on => by simpa using f.calm (M := M) (π.nonneg p) (dom.1 d) pk pn pb (isTest.1 test) (fun N on => by simpa using off N on) on⟩
  · exact (r.cut (fun i => π.nonneg (p i)) (fun s => by simpa using dom.1 (d s)) (by simpa using k)).mono fun _ => And.imp_left inh
  · obtain ⟨δ, pos, h⟩ := (f.thick (eff e)).1 M (liesOn ▸ on) R ε p
    exact ⟨δ, pos, fun D d n le => h _ (dom.1 d) (π.nonneg n) (by simpa using π.mono le)⟩
  · refine (f.thick (eff e)).2 (A := π.map A) (by simpa using n) (by simpa using n') (liesOn ▸ on) (isTest.1 test) pa fun l => ?_
    obtain ⟨ι, _, D, d, x, y, h⟩ := cover l
    exact ⟨ι, ‹_›, fun i => π.map (D i), fun i => eff (d i), by simpa using π.mono x, by simpa using π.mono y, fun i N on k => h i N (liesOn ▸ on) (inh k)⟩

theorem op_eq (ζ : Tests.Poly Q) : π.sheaves.op ζ = T.op (rename π.map ζ) := by
  have e u : π.sheaves.act (π.sheaves.shift u) = T.act (T.shift (π.map u)) := by
    by_cases h : u ∈ π.sheaves.Div
    · exact LinearMap.ext fun χ => funext fun M => (act_shift h).trans (act_shift (div.1 h)).symm
    · simp only [Sheaves.shift, h, mt div.2 h, ↓reduceDIte, map_one]
  refine congr($(MvPolynomial.algHom_ext (f := π.sheaves.op) (g := T.op.comp (rename π.map)) fun u => ?_) ζ)
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, op_X, Sheaves.log, todd, map_mul, ← Polynomial.aeval_algHom_apply, map_sub, map_one, e, map_neg]

theorem liesOn_comp : π.sheaves.LiesOn u = T.LiesOn (u ∘ π.φ) := liesOn.trans <|
  funext fun _ => propext ⟨fun h => Objects.LiesOn.of_smul (c := π.c) h π.pos.le, fun h => h.of_le π.c⁻¹ (by simp [map_apply, π.pos.ne']) (inv_pos.2 π.pos).le⟩

theorem op_homogeneous {ζ : Tests.Poly Q} {d c χ} (h : ζ.IsHomogeneous d) (m : ∀ u ∈ ζ.vars, u ∘ π.φ ∈ T.Div) (t : T.IsTest (fun _ => True) c χ) :
    π.sheaves.op ζ χ = π.c ^ d • T.op (rename (· ∘ π.φ) ζ) χ := by
  have one {u : Q → ℝ} (d : u ∘ π.φ ∈ T.Div) : Ideal.Quotient.mk T.thick_top.null (X (π.map u)) = Ideal.Quotient.mk _ (.C π.c) * Ideal.Quotient.mk _ (X (u ∘ π.φ)) := by
    rw [← map_mul, Ideal.Quotient.eq, IsThick.mem_null]
    intro _ χ t M m
    simp [map_eq, thick_top.op_X_smul t m d]
  have all : rename π.map ζ - .C (π.c ^ d) * rename (· ∘ π.φ) ζ ∈ T.thick_top.null := by
    rw [← Ideal.Quotient.eq, ζ.as_sum]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a mem => ?_
    have deg : ∑ u ∈ a.support, a u = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 mem)
    simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X]
    rw [Finset.prod_congr rfl fun u i => by rw [one (m u ((MvPolynomial.mem_vars_iff_mem_support u).2 ⟨a, mem, i⟩)), mul_pow],
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deg]
    ring
  ext M
  have := thick_top.mem_null.1 all t (M := M) trivial
  rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul, op_C, ← op_eq] at this

end Push
end FormsAsCovers.Summit.Exact
