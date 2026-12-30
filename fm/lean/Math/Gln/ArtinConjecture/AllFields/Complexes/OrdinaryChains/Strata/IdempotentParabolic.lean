import Mathlib
namespace ArtinAllFields.Cx.FlagStrata
variable {k M : Type} [CommRing k] [Ring M] [Algebra k M] {e D D' x y : M} {b c : Mˣ} {u : k}

theorem ra {a b c : M} (h : a * b = c) : a * b = c ∧ ∀ z, a * (b * z) = c * z := ⟨h, fun z => by rw [← h, mul_assoc]⟩
theorem ra3 {a b c d : M} (h : a * (b * c) = d) : a * (b * c) = d ∧ ∀ z, a * (b * (c * z)) = d * z := ⟨h, fun z => by simp only [← h, mul_assoc]⟩

scoped macro "nc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one,
  mul_smul_comm, smul_mul_assoc, Units.val_mul, Units.val_one, _root_.mul_inv_rev, inv_inv, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left,
  Units.inv_mul_cancel_left, smul_add, smul_sub, $ts,*] <;> abel))

def IsAdapted₃ (e D : M) (b : Mˣ) : Prop := e * (b * D) = b * D ∧ D * (b⁻¹.1 * e) = b⁻¹.1 * e

theorem IsAdapted₃.inv (h : IsAdapted₃ e D b) : IsAdapted₃ D e b⁻¹ := ⟨h.2, h.1⟩
theorem IsAdapted₃.mul (h : IsAdapted₃ e D b) (k : IsAdapted₃ D D' c) : IsAdapted₃ e D' (b * c) := by
  simp only [IsAdapted₃, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  exact ⟨by rw [← k.1, (ra3 h.1).2, mul_assoc], by rw [← h.2, (ra3 k.2).2, mul_assoc]⟩

def IsScalarOnImage (D : M) (u : k) (x : M) : Prop := x * D = u • D ∧ D * x = x - 1 + D

theorem IsAdapted₃.sc (h : IsAdapted₃ e D b) (s : IsScalarOnImage D u x) : IsScalarOnImage e u (b * x * b⁻¹.1) := by
  constructor
  · rw [mul_assoc, ← h.2, mul_assoc, (ra s.1).2]; nc [h.2]
  · obtain ⟨y, rfl⟩ : ∃ y, x = 1 + D * y := ⟨x - 1, by nc [s.2]⟩
    nc [ra3 h.1]

theorem IsScalarOnImage.mul (s : IsScalarOnImage D (1 : k) x) (t : IsScalarOnImage D (1 : k) y) : x * y = x + y - 1 := by
  obtain ⟨y, rfl⟩ : ∃ z, y = 1 + D * z := ⟨y - 1, by nc [t.2]⟩
  nc [ra s.1, one_smul]

variable (hD : D * D = D)

def parab : Subgroup Mˣ where
  carrier := {b | IsAdapted₃ D D b}
  one_mem' := by simp [IsAdapted₃, hD]
  mul_mem' := IsAdapted₃.mul
  inv_mem' := IsAdapted₃.inv

def lev : parab hD →* parab hD := (MonoidHom.toHomUnits
  { toFun (x : parab hD) := x.1.1 - D * x.1.1 + x.1.1 * D
    map_one' := by simp
    map_mul' x y := by
      have := (x * y).2.1
      simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc] at this
      nc [Subgroup.coe_mul, ra hD, ra3 x.2.1, ra3 y.2.1, this] }).codRestrict _ fun x =>
  have (x : parab hD) : D * ((x.1.1 - D * x.1.1 + x.1.1 * D) * D) = (x.1.1 - D * x.1.1 + x.1.1 * D) * D := by nc [ra hD, ra3 x.2.1]
  ⟨this x, this x⁻¹⟩

theorem val_lev (x) : (lev hD x).1.1 = x.1.1 - D * x.1.1 + x.1.1 * D := rfl
theorem val_lev' (x) : (lev hD x).1.1 = x.1.1 - D * x.1.1 + D * (x.1.1 * D) := by rw [x.2.1]; rfl
theorem lev_lev (x) : lev hD (lev hD x) = lev hD x := by ext; nc [val_lev, ra hD, ra3 x.2.1]

def un : AddChar M (parab hD) where
  toFun m := ⟨⟨1 + (D * m - D * (m * D)), 1 - (D * m - D * (m * D)), by nc [ra hD], by nc [ra hD]⟩, by nc [ra hD], by nc [Units.inv_mk, ra hD]⟩
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' x y := by ext; nc [Subgroup.coe_mul, ra hD]

theorem val_unipotent₂ (m) : (un hD m).1.1 = 1 + (D * m - D * (m * D)) := rfl
theorem levi_unipotent (m) : lev hD (un hD m) = 1 := by ext; nc [val_lev, val_unipotent₂, Subgroup.coe_one, ra hD]

theorem sc_iff (x : parab hD) : IsScalarOnImage D u x.1.1 ↔ (lev hD x).1.1 = u • D + 1 - D := by
  refine ⟨fun s => by nc [val_lev, s.1, s.2], fun h => ?_⟩
  have : x.1.1 * D = u • D := by convert congrArg (· * D) h using 1 <;> nc [val_lev, hD, x.2.1]
  rw [val_lev, this] at h
  exact ⟨this, by linear_combination (norm := abel) -h⟩

variable (k) in
theorem lev_eq_one (x : parab hD) : lev hD x = 1 ↔ IsScalarOnImage D (1 : k) x.1.1 := by simp [sc_iff hD]
theorem IsScalarOnImage.un (s : IsScalarOnImage D (1 : k) x) : (un hD x).1.1 = x := by nc [val_unipotent₂, s.1, s.2, one_smul, hD]
theorem exists_unipotent_of_levi_eq_one {x} (h : lev hD x = 1) : ∃ m, un hD m = x := ⟨_, Subtype.ext (Units.ext (((lev_eq_one ℤ hD x).1 h).un hD))⟩

theorem lev_comm {z : parab hD} (h : z.1.1 = u • D + 1 - D) (x) : z * lev hD x = lev hD x * z := by
  ext; nc [Subgroup.coe_mul, h, val_lev, ra hD, ra3 x.2.1]

theorem conj_unipotent {z : parab hD} (h : z.1.1 = u • D + 1 - D) (m) : z * un hD m * z⁻¹ = un hD (u • m) := by
  rw [mul_inv_eq_iff_eq_mul]; ext; nc [Subgroup.coe_mul, h, val_unipotent₂, ra hD]

include hD in
theorem exists_sc (u : kˣ) : ∃ z : Mˣ, IsScalarOnImage D u.1 z.1 :=
  by
  obtain ⟨f, e⟩ : ∃ f : k →* M, ∀ u, f u = u • D + 1 - D := ⟨⟨⟨fun u => u • D + 1 - D, by simp⟩, fun a b => by rw [mul_comm a]; nc [hD, mul_smul]⟩, fun _ => rfl⟩
  refine ⟨Units.map f u, ?_, ?_⟩ <;> nc [Units.coe_map, e, hD]

end ArtinAllFields.Cx.FlagStrata
