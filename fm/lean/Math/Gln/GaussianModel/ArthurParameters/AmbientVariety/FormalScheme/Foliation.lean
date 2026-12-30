import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Sheet
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.SectionDerivatives
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound.Tube (Test Locally Leaves)
open RamanujanBound Legs
open TopologicalSpace MvPolynomial Display
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] [CommRing T] [Algebra 𝔖.k T]
  [Algebra.FiniteType 𝔖.k T] {U V : Opens 𝔅.Z} {x y : 𝔖.Display S}

def val₀ (x : 𝔖.Display S) (o : 𝔅.Over U x) : 𝔅.deg U 0 →ₐ[𝔖.k] S := (val x o).comp (SetLike.GradeZero.subalgebra (𝔅.deg U)).val

@[simp] theorem val₀_apply (o : 𝔅.Over U x) (f) : val₀ x o f = val x o f := rfl

theorem val₀_map (o : 𝔅.Over U x) (a : S →ₐ[𝔖.k] T) : val₀ (x.map a) (o.map a) = a.comp (val₀ x o) := AlgHom.ext fun _ => val_map o a _

theorem val₀_eq (o : 𝔅.Over U x) (o' : 𝔅.Over U y) {γ} (m : γ ∈ 𝔅.Γ) {h : 𝔖.Gauge S} (e : y = γ • h • x) : val₀ y o' = val₀ x o := by
  subst e; ext f; simp [val_sl (o.smul h) m, val_smul o f.2]

theorem val₀_of_pt {x y : 𝔖.Display 𝔖.k} (o : 𝔅.Over U x) (o' : 𝔅.Over U y) (e : 𝔅.pt x.pair = 𝔅.pt y.pair) : val₀ y o' = val₀ x o :=
  let ⟨_, m, _, e⟩ := 𝔅.exists_eq_of_pt e; val₀_eq o o' m e

variable (U) in
def vanishing : Ideal (𝔅.deg U 0) := ⨅ (x : 𝔖.Display 𝔖.k) (o), RingHom.ker (val₀ x o)

theorem mem_vanishing {f} : f ∈ vanishing U ↔ ∀ (x : 𝔖.Display 𝔖.k) o, val x o f.1 = 0 := by simp [vanishing]

namespace Sheet
variable (C : 𝔅.Sheet U)

def e : ℕ := (Algebra.FiniteType.iff_quotient_mvPolynomial''.1 C.B.finiteType).choose
def π : MvPolynomial (Fin C.e) 𝔖.k →ₐ[𝔖.k] C.B := (Algebra.FiniteType.iff_quotient_mvPolynomial''.1 C.B.finiteType).choose_spec.choose
theorem onto : Function.Surjective C.π := (Algebra.FiniteType.iff_quotient_mvPolynomial''.1 C.B.finiteType).choose_spec.choose_spec
attribute [irreducible] e π

abbrev P : Type := Tube.Leaves.Ring 𝔖.k C.e 𝔖.d
def proj : C.P →ₐ[𝔖.k] C.B := aeval (Sum.elim (fun i => C.π (X i)) 0)

@[simp] theorem proj_comp : C.proj.comp (rename .inl) = C.π := by ext; simp [proj]
@[simp] theorem proj_left (f) : C.proj (rename .inl f) = C.π f := congr($C.proj_comp f)
@[simp] theorem proj_right (i) : C.proj (X (.inr i)) = 0 := by simp [proj]
theorem proj_onto : Function.Surjective C.proj := C.onto.forall.2 fun f => ⟨_, C.proj_left f⟩

abbrev Near (a : C.P →ₐ[𝔖.k] S) : Prop := ∀ f, C.proj f = 0 → IsNilpotent (a f)

variable {C} {a b : C.P →ₐ[𝔖.k] S}

def displayAtNearPoint (a : C.P →ₐ[𝔖.k] S) (h : C.Near a) : 𝔖.Display S :=
  (C.x.near C.π C.onto (a.comp (rename .inl)) fun _ z => h _ (by simpa)).shift (fun i => a (X (.inr (𝔖.number i)))) fun _ => h _ (by simp)

theorem map_displayAtNearPoint (h : C.Near a) (c : S →ₐ[𝔖.k] T) : (displayAtNearPoint a h).map c = displayAtNearPoint (c.comp a) fun f z => (h f z).map c := by
  rw [displayAtNearPoint, map_shift, map_near, displayAtNearPoint]; simp only [AlgHom.comp_assoc, AlgHom.comp_apply]

@[simp] theorem displayAtNearPoint_comp_proj (b : C.B →ₐ[𝔖.k] S) (h) : displayAtNearPoint (b.comp C.proj) h = C.x.map b := by
  rw [displayAtNearPoint, shift_eq_self _ _ _ (by simp)]; simp only [AlgHom.comp_assoc, proj_comp, near_comp]

omit [Algebra.FiniteType 𝔖.k S] in
theorem exists_comp (h : ∀ f, C.proj f = 0 → a f = 0) : ∃ b : C.B →ₐ[𝔖.k] S, b.comp C.proj = a :=
  ⟨_, AlgHom.liftOfSurjective_comp _ C.proj_onto a h⟩

theorem exists_point (h : C.Near a) (s : S →ₐ[𝔖.k] 𝔖.k) : ∃ t : C.B →ₐ[𝔖.k] 𝔖.k, t.comp C.proj = s.comp a ∧ (displayAtNearPoint a h).map s = C.x.map t :=
  (exists_comp (a := s.comp a) fun f z => apply_nil s (h f z)).imp fun t e => ⟨e, by simp only [map_displayAtNearPoint, ← e, displayAtNearPoint_comp_proj]⟩

theorem over_displayAtNearPoint (h : C.Near a) : 𝔅.Over U (displayAtNearPoint a h) := fun s => let ⟨t, _, e⟩ := exists_point h s; e ▸ C.above t

variable (C) in
theorem exists_displayAtNearPoint_eq_shift (a : _ →ₐ[𝔖.k] S) (h v n) : ∃ b k, (∀ i, b (X (.inl i)) = a (X i)) ∧ C.displayAtNearPoint b k = (C.x.near C.π C.onto a h).shift v n := by
  let b : C.P →ₐ[𝔖.k] S := aeval (Sum.elim (fun i => a (X i)) (v ∘ 𝔖.number.symm))
  have e : b.comp (rename .inl) = a := by ext; simp [b]
  refine ⟨b, fun f z => nil_of_points (k := 𝔖.k) fun s => ?_, by simp [b], by simp only [displayAtNearPoint, e]; simp [b]⟩
  have : s.comp b = (C.π.liftOfSurjective C.onto (s.comp a) fun f z => apply_nil s (h f z)).comp C.proj := by
    ext (i | i) <;> simp [b, proj, apply_nil s (n _)]
  simpa [z] using congr($this f)

variable (C) in
def leaves : Leaves 𝔖.k C.e 𝔖.d where
  I := RingHom.ker C.proj
  Rel {S _ _ _} a b := ∃ m n, ∃ h : 𝔖.Gauge S, C.displayAtNearPoint b n = h • C.displayAtNearPoint a m
  rel_self := ⟨fun h => h.1, fun h => ⟨h, h, 1, (one_smul ..).symm⟩⟩
  symm := fun ⟨m, n, h, e⟩ => ⟨n, m, h⁻¹, by rw [e, inv_smul_smul]⟩
  trans := fun ⟨m, _, g, e⟩ ⟨_, n, h, e'⟩ => ⟨m, n, h * g, by rw [e', e, mul_smul]⟩
  map c := fun ⟨m, n, h, e⟩ => ⟨fun f z => (m f z).map c, fun f z => (n f z).map c, Gauge.map c h, by rw [← map_displayAtNearPoint n c, e, Display.map_smul, map_displayAtNearPoint]⟩
  nil := fun ⟨m, n, h, e⟩ f => nil_of_points (k := 𝔖.k) fun s => by
    obtain ⟨t, a, u⟩ := exists_point m s
    obtain ⟨t', b, v⟩ := exists_point n s
    obtain rfl : t = t' := C.injective (by simp only [← u, ← v, e, Display.map_smul, pair_smul])
    rw [map_sub, sub_eq_zero]; exact congr($(a.symm.trans b) f)
  exists_rel {S _ _ _ a ξ} := fun ⟨m, _⟩ n => by
    let q := Ideal.Quotient.mkₐ 𝔖.k (nilradical S)
    have z {f} : q f = 0 ↔ IsNilpotent f := Ideal.Quotient.eq_zero_iff_mem
    let c := aeval (R := 𝔖.k) fun i => a (X (.inl i)) + ξ i
    have e : q.comp c = q.comp (a.comp (rename .inl)) := by ext; simp [c, z, n]
    have k (f) (h : C.π f = 0) : IsNilpotent (c f) := z.1 (congr($e f).trans (z.2 (m _ (by simpa))))
    obtain ⟨v, w, h, u⟩ := exists_shift (x := C.x.near _ C.onto c k) (y := displayAtNearPoint a m) (g := 1) q Ideal.Quotient.mk_surjective (fun _ => z.1) (by
      rw [displayAtNearPoint, map_shift, shift_eq_self _ _ _ fun _ => z.2 (m _ (by simp)), map_near, map_near]; simp only [one_smul, e])
    obtain ⟨b, l, i, j⟩ := C.exists_displayAtNearPoint_eq_shift c k v fun i => z.1 (w i)
    exact ⟨b, ⟨m, l, h⁻¹, by rw [u, j, inv_smul_smul]⟩, by simp [i, c]⟩
  unique {S _ _ _ a b} := fun ⟨m, n, h, e⟩ l => by
    have : a.comp (rename .inl) = b.comp (rename .inl) := by ext; simp [l]
    simp only [displayAtNearPoint, this] at e
    ext (i | i)
    exacts [l i, by simpa using congrFun (shift_unique e.symm).1 (𝔖.number.symm i)]
  radicial := by
    refine (C.x.exists_radicial fun s t h e => C.injective (by simp [e])).imp ?_
    rintro Q r S _ _ _ a b ⟨m, n, h, e⟩ z z' f
    obtain ⟨a, rfl⟩ := exists_comp z
    obtain ⟨b, rfl⟩ := exists_comp z'
    exact r S a b h⁻¹ (by rw [displayAtNearPoint_comp_proj, displayAtNearPoint_comp_proj] at e; rw [e, inv_smul_smul]) _

variable (C)

theorem locally (o : 𝔅.Over U y) : Locally 𝔖.k S fun T c => ∃ a n, ∃ γ ∈ 𝔅.Γ, ∃ h : 𝔖.Gauge T, y.map c = γ • h • C.displayAtNearPoint a n := by
  choose ξ e using fun s => C.mem.1 (o s)
  choose d r k using fun i => Affine.mem_spec.1 (C.regular (S := .of S) (C.π (X i)) e)
  obtain ⟨D, l⟩ := Finite.exists_le d
  obtain ⟨T, _, _, _, c, f, h⟩ := 𝔖.exists_roots S D
  choose t h using h
  let a := aeval (R := 𝔖.k) fun i => t (r i) ^ 𝔖.F.p ^ (D - d i)
  have w (s : T →ₐ[𝔖.k] 𝔖.k) : s.comp a = (ξ (s.comp c)).comp C.π := by
    ext i; apply iterateFrobenius_inj 𝔖.k 𝔖.F.p (d i)
    simp [iterateFrobenius_def, a, ← k, ← h, ← pow_mul, ← pow_add, l]
  have n (f) (z : C.π f = 0) : IsNilpotent (a f) := nil_of_points (k := 𝔖.k) fun s => by simpa [z] using congr($(w s) f)
  refine (Tube.Locally.of_cover (C := fun _ c => ∃ a n, ∀ s, 𝔅.pt ((C.x.near _ C.onto a n).map s).pair = 𝔅.pt ((y.map c).map s).pair) f
    ⟨a, n, fun s => by simp only [map_near, w, near_comp, e, Display.map_map]⟩).bind fun T c ⟨a, n, e⟩ => (locally_of_pt e).mono ?_
  rintro P b ⟨γ, m, v, z, h, e⟩
  obtain ⟨a, l, -, j⟩ := C.exists_displayAtNearPoint_eq_shift (b.comp a) (fun f z => (n f z).map b) v z
  exact ⟨a, l, γ, m, h, by rw [← Display.map_map, e, j, map_near]⟩

def invariants : C.leaves.Invariants (𝔅.deg U 0) where
  ev _ h := val₀ _ (over_displayAtNearPoint h.1)
  ev_comp g _ h _ f := by simp only [val₀_apply, ← val_map, map_displayAtNearPoint]
  ev_eq _ _ := fun ⟨_, _, _, e⟩ => (val₀_eq _ _ 𝔅.Γ.one_mem (e.trans (one_smul ..).symm)).symm
  eq_zero {f} z := Subtype.ext <| ext_val fun S x o => Tube.Locally.eq <| (C.locally o).mono fun T c ⟨a, n, γ, m, h, e⟩ => by
    simpa [val_map o] using congr($(val₀_eq (over_displayAtNearPoint n) (o.map c) m e) f).trans (z T a (C.leaves.rel_self.2 n))
  exists_eq φ k := by
    obtain ⟨f, m, e⟩ := extend (U := U) (n := 0) (fun S x r => ∃ a n, ∃ γ ∈ 𝔅.Γ, ∃ h : 𝔖.Gauge S, x = γ • h • C.displayAtNearPoint a n.1 ∧ φ S a n = r)
      (by
        rintro S _ _ _ ⟨a, n, γ, m, h, rfl, rfl⟩ ⟨b, n', δ, m', g, e, rfl⟩
        obtain _ | _ := subsingleton_or_nontrivial S
        · exact Subsingleton.elim ..
        obtain ⟨s, -⟩ := Affine.exists_algHom (k := 𝔖.k) (I := ⊥) (r := (1 : S)) (by simp [Ideal.mem_radical_iff])
        obtain ⟨t, -, u⟩ := exists_point n.1 s
        obtain ⟨t', -, v⟩ := exists_point n'.1 s
        have p := congr((($e).map s).pair)
        simp only [map_sl, Display.map_smul, pair_sl, pair_smul, u, v] at p
        obtain rfl : t = t' := C.injective (by simpa only [𝔅.pt_smul m, 𝔅.pt_smul m'] using congr(𝔅.pt $p))
        obtain ⟨B, o⟩ := (γ • (C.x.map t).pair).exists_on
        obtain rfl := o.unique (p ▸ o) m m'
        exact (k S S (.id _ _) a b n n' ⟨n.1, n'.1, g⁻¹ * h, by rw [mul_smul, eq_inv_smul_iff]; exact (smul_left_cancel _ e).symm⟩).symm)
      (by
        rintro S T _ _ c ⟨a, n, γ, m, h, rfl, rfl⟩
        exact ⟨_, C.leaves.map c n, γ, m, Gauge.map c h, by rw [map_sl, Display.map_smul, map_displayAtNearPoint], k _ _ _ _ _ _ _ (C.leaves.map c n)⟩)
      (by
        rintro S _ _ g δ m' ⟨a, n, γ, m, h, rfl, rfl⟩
        exact ⟨a, n, _, mul_mem m' m, g * h, by rw [mul_smul, mul_smul, smul_sl], by simp⟩)
      fun S x o => (C.locally o).mono fun T c ⟨a, n, γ, m, h, e⟩ => ⟨_, a, C.leaves.rel_self.2 n, γ, m, h, e, rfl⟩
    exact ⟨⟨f, m⟩, fun S _ _ _ a n => e (.of S) _ _ _ ⟨a, n, 1, one_mem _, 1, by rw [one_smul, one_smul], rfl⟩⟩

theorem rel_comp (b : C.B →ₐ[𝔖.k] S) : C.leaves.Rel (b.comp C.proj) (b.comp C.proj) :=
  C.leaves.rel_self.2 fun f (z : _ = 0) => by simp [show C.proj f = 0 from z]

theorem ev_comp (b : C.B →ₐ[𝔖.k] S) (h) : C.invariants.ev (b.comp C.proj) h = val₀ _ (C.above.map b) := by simp only [invariants, displayAtNearPoint_comp_proj]

theorem exists_ev {x : 𝔖.Display 𝔖.k} (o : 𝔅.Over U x) : ∃ s, val₀ x o = val₀ _ (C.above.map s) :=
  (C.mem.1 (over_iff.1 o)).imp fun _ => val₀_of_pt _ _

theorem ideal_eq : C.invariants.ideal = vanishing U :=
  le_antisymm (le_iInf₂ fun _ o => let ⟨s, e⟩ := C.exists_ev o; iInf₂_le_of_le _ (C.rel_comp s) (by rw [e, ev_comp])) (le_iInf₂ fun _ h => iInf₂_le _ (over_displayAtNearPoint h.1))

theorem jac_comp (f) (s : C.B →ₐ[𝔖.k] 𝔖.k) (h) : C.invariants.jac f (s.comp C.proj) h = val _ (C.above.map s) (jac U f) := by
  rw [val_jac, Tube.Leaves.Invariants.jac]; congr 2; ext j i
  have a : (Tube.Leaves.tangent (s.comp C.proj) i).comp (rename .inl) = ((Algebra.ofId _ _).comp s).comp C.π := by ext1; simp [Leaves.tangent, proj]
  have b (l) : Tube.Leaves.tangent (s.comp C.proj) i (X (.inr (𝔖.number l))) = if l = 𝔖.number.symm i then DualNumber.eps else 0 := by
    simp [Leaves.tangent, Equiv.eq_symm_apply]
  simp only [invariants, val₀_apply, displayAtNearPoint, a, b, near_comp]
  simp only [← Display.map_map s]
  rw [val_shift (C.above.map s) _ (by simp)]; simp [-Fintype.sum_sum_type, TrivSqZeroExt.algebraMap_eq_inl]

include C

theorem noetherian : IsNoetherianRing (𝔅.deg U 0) := C.invariants.noetherian 𝔖.F.p
theorem complete {J} (h : Ideal.radical J = vanishing U) : IsAdicComplete J (𝔅.deg U 0) := C.invariants.complete 𝔖.F.p (C.ideal_eq ▸ h)
theorem finiteType {J} (h : vanishing U ≤ Ideal.radical J) : Algebra.FiniteType 𝔖.k (_ ⧸ J) := C.invariants.finiteType 𝔖.F.p (C.ideal_eq ▸ h)

theorem exists_pow {φ} (m : φ ∈ (Affine.spec 𝔖.k 𝔖.F.p C.B).ring) : ∃ n : ℕ, ∃ f ∈ 𝔅.deg U 0, ∀ s, val _ (C.above.map s) f = φ s ^ 𝔖.F.p ^ n := by
  obtain ⟨e, g, h⟩ := Affine.mem_spec.1 m
  obtain ⟨g, rfl⟩ := C.proj_onto g
  obtain ⟨n, f, k⟩ := C.invariants.exists_pow 𝔖.F.p g
  exact ⟨e + n, f, f.2, fun s => by simpa [ev_comp, h, pow_add, pow_mul] using k _ (C.rel_comp s)⟩

theorem exists_display (φ : 𝔅.deg U 0 →ₐ[𝔖.k] S) (n : ∀ f ∈ vanishing U, IsNilpotent (φ f)) :
    Locally 𝔖.k S fun _ c => ∃ x o, val₀ x o = c.comp φ :=
  let ⟨_, _, _, _, _, f, _, h, e⟩ := C.invariants.exists_cover 𝔖.F.p φ (C.ideal_eq ▸ n); .of_cover f ⟨_, over_displayAtNearPoint h.1, e⟩

theorem locally_eq {o : 𝔅.Over U x} {o' : 𝔅.Over U y} (e : val₀ x o = val₀ y o') :
    Locally 𝔖.k S fun T c => ∃ γ ∈ 𝔅.Γ, ∃ h : 𝔖.Gauge T, y.map c = γ • h • x.map c := by
  refine (C.locally o).bind fun T c ⟨a, n, γ, m, h, u⟩ => (C.locally (o'.map c)).mono fun P d ⟨b, n', δ, m', g, v⟩ => ?_
  replace u := congr(($u).map d)
  rw [map_sl, Display.map_smul, map_displayAtNearPoint] at u
  rw [Display.map_map] at u v
  obtain ⟨_, _, l, w⟩ := C.invariants.rel_of_eq 𝔖.F.p (h := C.leaves.map d (C.leaves.rel_self.2 n)) (h' := C.leaves.rel_self.2 n') <|
    (val₀_eq _ (o.map _) m u).symm.trans <| .trans (by rw [val₀_map o, val₀_map o', e]) (val₀_eq _ (o'.map _) m' v)
  exact ⟨_, mul_mem m' (inv_mem m), g * l * (Gauge.map d h)⁻¹, by simp only [u, v, w, mul_smul, smul_sl, inv_smul_smul]⟩

theorem exists_jac {z} (m : z ∈ U) : ∃ f x o, 𝔅.pt (pair x) = z ∧ val x o (jac U f) ≠ 0 := by
  obtain ⟨s, e⟩ := C.mem.1 m
  obtain ⟨f, n⟩ := C.invariants.exists_jac 𝔖.F.p _ (C.rel_comp s)
  exact ⟨f, _, _, e, C.jac_comp .. ▸ n⟩

theorem isPBasis {f} (u : IsUnit (jac U f)) : Formal.IsPBasis 𝔖.F.p f := C.invariants.isPBasis _ fun a h => by
  obtain ⟨s, rfl⟩ := exists_comp fun f z => (h.1 f z).eq_zero
  rw [jac_comp]; exact (u.map _).ne_zero

end Sheet
end ArthurParameters.Ambient.Setup.Base
