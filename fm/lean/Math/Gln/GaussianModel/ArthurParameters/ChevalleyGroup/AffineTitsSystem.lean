import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Iwahori
import Mathlib.RingTheory.DiscreteValuationRing.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (ν : ι → ℤ) (D : Disc Δ L) (s : C.Node) (a : C.AffRoot) (v w : C.AffWeyl)
  {H : Subgroup (GL n L)} {g i : GL n L}

def affLift : GL n L := G.cochar w.shift D.τ * G.lift w.lin

theorem affLift_mem : G.affLift D w ∈ G.scheme L := G.points_le_scheme (mul_mem (G.cochar_mem _ _) (G.lift_mem _))

theorem affTorus_mul_affLift (z) : G.affTorus D z * G.affLift D w = G.affLift D w * G.affTorus D (weylAct z w.lin⁻¹) := by
  have : Commute (G.affTorus D z) (G.cochar w.shift D.τ) := by rw [affTorus_eq, cochar_eq]; exact (Commute.all _ _).map _
  rw [affLift, this.left_comm, mul_assoc]
  simpa [affTorus, map_lift] using congr(GeneralLinearGroup.map (algebraMap Δ L) $(G.torus_mul_lift w.lin z))

theorem affLift_mul : ∃ z, G.affLift D v * G.affLift D w = G.affLift D (v * w) * G.affTorus D z := (G.lift_mul_lift w.lin v.lin).imp fun z e => by
  rw [affLift, affLift, mul_assoc, ← mul_assoc (G.lift _), lift_mul_cochar]
  simpa [affLift, cochar_add, mul_assoc, affTorus, map_lift] using congr(GeneralLinearGroup.map (algebraMap Δ L) $e)

theorem affLift_shift : ∃ z, G.affLift D ⟨ν, 1⟩ = G.cochar ν D.τ * G.affTorus D z := G.lift_one.imp fun z e => by simp [affLift, affTorus, ← e, map_lift]
theorem affLift_one : G.affLift D 1 ∈ G.I D := by obtain ⟨z, e : G.affLift D 1 = _⟩ := G.affLift_shift 0 D; simp [e, affTorus_mem]

theorem affLift_inv : G.affLift D w * G.affLift D w⁻¹ ∈ G.I D := by
  obtain ⟨z, e⟩ := G.affLift_mul D w w⁻¹
  rw [e, mul_inv_cancel]; exact mul_mem (G.affLift_one D) (G.affTorus_mem D z)

theorem affLift_mul_upper : ∃ ε : Δˣ, ∀ c, G.affLift D w * G.affineRootSL2 D a (SL2.upper c) = G.affineRootSL2 D (w • a) (SL2.upper (ε * c)) * G.affLift D w := by
  obtain ⟨ε, e⟩ := G.lift_mul_x (R := L) a.root w.lin
  refine ⟨Units.map (Int.castRingHom Δ) ε, fun c => ?_⟩
  rw [affineRootSL2_upper, affineRootSL2_upper, affLift, mul_assoc, e, ← mul_assoc, cochar_eq, torus_mul_x, mul_assoc (G.x _ _)]
  congr 2; simp [_root_.zpow_add]; ring

theorem affineRootSL2_weyl : ∃ z, G.affineRootSL2 D a SL2.weyl = G.affLift D a.refl * G.affTorus D z := (G.sl_weyl_eq a.root).imp fun z e => by
  have (u : Lˣ) : SL2.twist u SL2.weyl = SL2.diag u * SL2.weyl := by apply SL2.ext <;> simp
  simpa [affineRootSL2, this, sl_diag, affLift, cochar_eq, _root_.zpow_mul, mul_assoc, affTorus, map_lift, map_sl] using
    congr(GeneralLinearGroup.map (algebraMap Δ L) $e)

theorem affLift_mul_weyl : ∃ z, G.affLift D w * G.affineRootSL2 D a SL2.weyl = G.affLift D (w * a.refl) * G.affTorus D z := by
  obtain ⟨⟨y, e⟩, z, f⟩ := And.intro (G.affineRootSL2_weyl D a) (G.affLift_mul D w a.refl)
  exact ⟨z * y, by rw [e, ← mul_assoc, f, map_mul, mul_assoc]⟩

theorem lift_mem_hyper (w) : G.lift w ∈ G.hyper D := G.hyper_eq D ▸ ⟨_, G.points_le_scheme (G.lift_mem w), G.map_lift _ _⟩

theorem exists_affineRootSL2_mul_iwahori (h : i ∈ G.I D) (m) : ∃ m', ∃ j ∈ G.I D, i * G.affineRootSL2 D s.aff m = G.affineRootSL2 D s.aff m' * j := by
  obtain ⟨u, p, z, rfl⟩ := (G.mem_I D).1 h
  obtain ⟨c, h⟩ := G.iwahori_mul_affineRootSL2 D s p
  obtain ⟨u', q, e⟩ := h z m
  exact ⟨_, _, mul_mem (G.proUnipotentIwahori_le D (G.radical_le D s q)) (G.affTorus_mem D z), e⟩

def InCell (H : Subgroup (GL n L)) (w : C.AffWeyl) (g : GL n L) : Prop := ∃ u ∈ H, ∃ i ∈ G.I D, g = u * G.affLift D w * i

def HasRoot (H : Subgroup (GL n L)) (a : C.AffRoot) : Prop := ∀ c, ∃ d, G.affineRootSL2 D a (SL2.upper (c + D.t * d)) ∈ H

theorem inCell_self : G.InCell D H w (G.affLift D w) := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem hasRoot_I {a : C.AffRoot} (p : a.Pos) : G.HasRoot D (G.I D) a := fun _ => ⟨0, G.proUnipotentIwahori_le D (G.upper_mem_proUnipotentIwahori D p _)⟩

class Disc.IsField : Prop where
  not_isUnit : ¬IsUnit D.t
  exists_unit (c : L) : c ≠ 0 → ∃ (k : ℤ) (u : Δˣ), c = (D.τ ^ k).1 * algebraMap Δ L u

def Disc.ofIrreducible {O : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {t : O} (h : Irreducible t) : Disc O K :=
  ⟨t, .mk0 (algebraMap O K t) (by simpa using h.ne_zero), rfl, IsFractionRing.injective O K, fun c => by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (t * -c) (mul_mem_nonunits_left h.1)⟩

instance {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {t : O}
    (h : Irreducible t) : (Disc.ofIrreducible K h).IsField := ⟨h.1, fun c ne => by
  obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible h ne
  exact ⟨k, u, by simp [e, Disc.ofIrreducible, Units.smul_def, Algebra.smul_def, mul_comm]⟩⟩

variable [D.IsField]

namespace Disc
theorem zpow_mem_iff {j k : ℤ} : (D.τ ^ k).1 ∈ D.pow j ↔ j ≤ k := by
  refine ⟨fun h => not_lt.1 fun l => IsField.not_isUnit (D := D) ?_, (D.pow_anti · (D.zpow_mem k))⟩
  simpa [isUnit_iff_dvd_one] using (D.mul_map_mem (k := k) 1 (c := 1)).1 (by simpa using D.pow_anti l h)

theorem exists_mem_pow (c : L) : ∃ k, c ∈ D.pow k := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact (IsField.exists_unit (D := D) c ne).imp fun k ⟨u, e⟩ => D.mem_pow.2 ⟨u, e.symm⟩

theorem isUnit_iff {c} : IsUnit c ↔ ¬D.t ∣ c := by
  refine ⟨fun u d => IsField.not_isUnit (isUnit_of_dvd_unit d u), fun no => ?_⟩
  obtain ⟨k, u, e⟩ := IsField.exists_unit (D := D) (algebraMap Δ L c) ((map_ne_zero_iff _ D.injective).2 fun e => no (e ▸ dvd_zero _))
  have p : 0 ≤ k := D.zpow_mem_iff.1 (by simpa [e, mul_assoc, ← map_mul _ u.1] using D.mul_mem (D.map_mem c) (D.map_mem u⁻¹.1) le_rfl)
  have q : ¬1 ≤ k := fun l => no (by simpa using (D.map_mem_iff 1).1 (D.pow_anti l (D.mem_pow.2 ⟨u, e.symm⟩)))
  exact ⟨u, D.injective (by simp [e, show k = 0 by omega])⟩

include D in
theorem isField : _root_.IsField L := by
  have : Nontrivial Δ := nontrivial_of_ne D.t 1 fun e => IsField.not_isUnit (D := D) (e ▸ isUnit_one)
  refine ⟨D.injective.nontrivial.1, mul_comm, fun ne => ?_⟩
  obtain ⟨k, u, rfl⟩ := IsField.exists_unit (D := D) _ ne
  exact ((Units.isUnit _).mul (u.isUnit.map _)).exists_right_inv
end Disc

@[elab_as_elim] theorem affine_induction {P : GL n L → Prop} (m : g ∈ G.scheme L) (one : P 1) (I : ∀ g, ∀ i ∈ G.I D, P g → P (g * i))
    (sl : ∀ g (s : C.Node) m, P g → P (g * G.affineRootSL2 D s.aff m)) : P g := by
  let H : Subgroup (GL n L) :=
    { carrier := {k | ∀ g, P g ↔ P (g * k)}
      mul_mem' := fun p q g => mul_assoc g _ _ ▸ (p g).trans (q _)
      one_mem' := by simp
      inv_mem' := fun {k} h g => by simpa using (h (g * k⁻¹)).symm }
  have I {i} (m : i ∈ G.I D) : i ∈ H := fun g => ⟨I g i m, by simpa using I (g * i) _ (inv_mem m)⟩
  have sl (s : C.Node) (m) : G.affineRootSL2 D s.aff m ∈ H := fun g => ⟨sl g s m, by simpa using sl (g * G.affineRootSL2 D s.aff m) s m⁻¹⟩
  have lift (w) : G.affLift D w ∈ H := AffWeyl.induction (I (G.affLift_one D)) (fun w s _ h =>
    have ⟨z, e⟩ := G.affLift_mul_weyl D s.aff w
    (mul_mem_cancel_right (I (G.affTorus_mem D z))).1 (e ▸ mul_mem h (sl s _))) w
  have x (a : C.AffRoot) (h : ∀ c, G.affineRootSL2 D a (SL2.upper c) ∈ H) (c) : G.x a.root c ∈ H := by
    obtain ⟨k, m⟩ := D.exists_mem_pow c
    let w : C.AffWeyl := ⟨((k - a.level) / 2) • a.root.co, 1⟩
    obtain ⟨c, rfl⟩ := D.mem_pow.1 (D.pow_anti (j := (w • a).level) (by simp [w]; omega) m)
    obtain ⟨ε, e⟩ := G.affLift_mul_upper D a w
    have := mul_mem (lift w) (h (ε⁻¹.1 * c))
    rwa [e, mul_mem_cancel_right (lift w), Units.mul_inv_cancel_left, affineRootSL2_upper] at this
  let := D.isField.toField
  have := G.points_le (H := H) (fun i c => ⟨x _ (fun _ => sl (.inl i) _) c, x (-Node.aff (.inl i)) (fun _ => by rw [← affineRootSL2_lower]; exact sl _ _) c⟩)
    (G.scheme_eq_points (R := L) ▸ m)
  simpa using (this 1).1 one

namespace InCell
variable {G D v w}

omit [D.IsField] in
theorem mul (h : G.InCell D H w g) (m : i ∈ G.I D) : G.InCell D H w (g * i) :=
  have ⟨u, p, _, q, e⟩ := h; ⟨u, p, _, mul_mem q m, by rw [e, mul_assoc]⟩

omit [D.IsField] in
theorem mul_left (h : G.InCell D H w g) (m : i ∈ H) : G.InCell D H w (i * g) :=
  have ⟨_, p, j, q, e⟩ := h; ⟨_, mul_mem m p, j, q, by simp [e, mul_assoc]⟩

theorem stay (h : G.HasRoot D H (-(w • s.aff))) {m : SL(2, Δ)} (u : ¬D.t ∣ m 0 0) : G.InCell D H w (G.affLift D w * G.affineRootSL2 D s.aff m) := by
  obtain ⟨z, f⟩ := D.isUnit_iff.2 u
  obtain ⟨ε, e⟩ := G.affLift_mul_upper D (-s.aff) w
  obtain ⟨d, p⟩ := h (ε * (m 1 0 * z⁻¹.1))
  obtain ⟨c, k⟩ : ∃ c, ε * (m 1 0 * z⁻¹.1) + D.t * d = ε * c := Units.coe_dvd
  refine ⟨_, p, _, (G.affineRootSL2_mem_iwahori_iff D s (m := SL2.lower (-c) * m)).2 ⟨-(d * z * ε⁻¹.1), ?_⟩, ?_⟩
  · have := z.mul_inv; have := ε.mul_inv
    rw [SL2.mul_apply]; simp; grind only
  · rw [k, ← AffRoot.smul_neg, ← e, ← affineRootSL2_lower, mul_assoc, ← map_mul, ← mul_assoc (SL2.lower _), ← SL2.lower_add]; simp

omit [D.IsField] in
variable (G D w) in
theorem swap (m : SL(2, Δ)) : ∃ m' : SL(2, Δ), (D.t ∣ m' 0 0 ↔ D.t ∣ m 1 0) ∧ (D.t ∣ m' 1 0 ↔ D.t ∣ m 0 0) ∧ ∃ i ∈ G.I D,
    G.affLift D w * G.affineRootSL2 D s.aff m = G.affLift D (w * s.refl) * G.affineRootSL2 D s.aff m' * i := by
  obtain ⟨z, e⟩ := G.affLift_mul_weyl D s.aff w
  obtain ⟨m, rfl⟩ := mul_left_surjective SL2.weyl m
  refine ⟨SL2.twist (char s.aff.root.wt z) m, by simp only [SL2.mul_apply]; simp, by simp only [SL2.mul_apply]; simp, _, G.affTorus_mem D z, ?_⟩
  rw [map_mul, ← mul_assoc, e, mul_assoc, affTorus_mul_affineRootSL2, mul_assoc]

theorem up (h : G.InCell D H w g) (r : G.HasRoot D H (w • s.aff)) {m : SL(2, Δ)} (u : ¬D.t ∣ m 1 0) :
    G.InCell D H (w * s.refl) (g * G.affineRootSL2 D s.aff m) := by
  obtain ⟨b, p, i, q, rfl⟩ := h
  obtain ⟨m', j, q', e⟩ := G.exists_affineRootSL2_mul_iwahori D s q m
  rw [← G.affineRootSL2_mem_iwahori_iff D s, ← mul_mem_cancel_left q, e, mul_mem_cancel_right q', affineRootSL2_mem_iwahori_iff] at u
  obtain ⟨m'', d, -, k, q'', f⟩ := swap G D s w m'
  convert (((stay s (w := w * s.refl) (by simpa [mul_smul]) (mt d.1 u)).mul q'').mul q').mul_left p using 1
  rw [← f]; simp [mul_assoc, e]

theorem step (h : G.InCell D H w g) (r : ∀ a, G.HasRoot D H a ∨ G.HasRoot D H (-a)) (m) :
    G.InCell D H w (g * G.affineRootSL2 D s.aff m) ∨ G.InCell D H (w * s.refl) (g * G.affineRootSL2 D s.aff m) := by
  obtain r | r := r (w • s.aff)
  · exact (em _).imp (fun d => h.mul ((G.affineRootSL2_mem_iwahori_iff D s).2 d)) (h.up s r)
  obtain ⟨b, p, i, q, rfl⟩ := h
  obtain ⟨m', j, q', e⟩ := G.exists_affineRootSL2_mul_iwahori D s q m
  rw [mul_assoc, e, mul_assoc, ← mul_assoc _ _ j]
  refine (em' _).imp (fun u => ((stay s r u).mul q').mul_left p) fun d => ?_
  obtain ⟨m'', -, d', k, q'', f⟩ := swap G D s w m'
  exact f ▸ ((((G.inCell_self D _).mul ((G.affineRootSL2_mem_iwahori_iff D s).2 (d'.2 d))).mul q'').mul q').mul_left p

theorem unique {F : Gauge ι L} (diag : ∀ c ∈ F 0, c + 1 ∉ D.pow 1) (hv : G.InCell D (G.group F) v g) (hw : G.InCell D (G.group F) w g) : v = w := by
  obtain ⟨⟨u, p, i, p', rfl⟩, u', q, j, q', e⟩ := And.intro hv hw
  rw [← inv_mul_eq_one]
  obtain ⟨k, m, d⟩ : ∃ k ∈ G.I D, ∀ b, (G.affLift D (v⁻¹ * w) * k) b b ∉ D.pow 1 := by
    obtain ⟨z, f⟩ := G.affLift_mul D v⁻¹ w
    refine ⟨_, mul_mem (G.affTorus_mem D z) (mul_mem q' (inv_mem (mul_mem (G.affLift_inv D v⁻¹) p'))), fun b => ?_⟩
    have c := (G.conj_lift_mem v.lin⁻¹ (F := F) (F' := ⟨fun μ => F (v.lin.wt μ), fun p q => by simpa using F.mul p q⟩) (by simp) (mul_mem (inv_mem q) p)).2 b b
    obtain ⟨X, x⟩ : ∃ X, X = G.lift v.lin⁻¹ * (u'⁻¹ * u) * (G.lift v.lin⁻¹)⁻¹ := ⟨_, rfl⟩
    have : G.affLift D (v⁻¹ * w) * (G.affTorus D z * (j * (G.affLift D v⁻¹ * G.affLift D v⁻¹⁻¹ * i)⁻¹)) = G.cochar v⁻¹.shift D.τ * X * G.cochar (-v⁻¹.shift) D.τ := by
      rw [← mul_assoc, ← f, x, ← mul_inv_eq_of_eq_mul (mul_inv_eq_of_eq_mul e), cochar_neg, inv_inv, affLift, AffWeyl.inv_lin]; group
    rw [← x, sub_self] at c
    rw [this]
    simpa [coe_cochar, mul_right_comm _ (X b b)] using diag (X b b - 1) (by simpa using c)
  generalize v⁻¹ * w = w at *
  have key (b) : G.wt b ⬝ᵥ w.shift + (if 0 ≤ G.wt b ⬝ᵥ (w.lin.co C.reg - C.reg) then 0 else 1) < 1 := not_le.1 fun l => d b <| sum_mem fun a _ => by
    simp only [affLift, Units.val_mul, coe_cochar, diagonal_mul]
    by_cases z : (G.lift w.lin : GL n L) b a = 0
    · simp [z]
    exact D.mul_mem (D.mul_mem (D.zpow_mem _) (((G.mem_group D.one_mem).1 (G.lift_mem_hyper D _)).2 b a) le_rfl)
      (((G.mem_group (by simpa [Disc.gauge] using D.one_mem)).1 m).2 a b) (by simpa [G.wt_lift _ b a z] using l)
  have z : w.shift = 0 := neg_eq_zero.1 (G.eq_zero_of_nonneg fun b => by have := key b; rw [dotProduct_neg]; omega)
  exact AffWeyl.ext z (C.isRegular_reg.eq_one (sub_eq_zero.1 (G.eq_zero_of_nonneg fun b => by have := key b; rw [z, dotProduct_zero] at this; omega)))

theorem unique_I (p : G.InCell D (G.I D) v g) (q : G.InCell D (G.I D) w g) : v = w := by
  have key {w} : G.InCell D (G.I D) w g → G.InCell D (G.ProUnipotentIwahori D) w g := fun ⟨u, p, i, q, e⟩ => by
    obtain ⟨u, m, z, rfl⟩ := (G.mem_I D).1 p
    exact ⟨u, m, _, mul_mem (G.affTorus_mem D (weylAct z w.lin⁻¹)) q, by rw [e, mul_assoc u, affTorus_mul_affLift]; simp only [mul_assoc]⟩
  refine (key p).unique (fun c m k => ?_) (key q)
  exact one_pos.not_ge (D.zpow_mem_iff.1 (by simpa using sub_mem k (show c ∈ D.pow 1 by simpa [Disc.gauge] using m)))
end InCell

theorem exists_inCell (r : ∀ a, G.HasRoot D H a ∨ G.HasRoot D H (-a)) (m : g ∈ G.scheme L) : ∃ w, G.InCell D H w g :=
  G.affine_induction D m ⟨1, by simpa using (G.inCell_self D 1).mul (inv_mem (G.affLift_one D))⟩ (fun _ _ m ⟨w, h⟩ => ⟨w, h.mul m⟩)
    fun _ s m ⟨_, h⟩ => (h.step s r m).elim (⟨_, ·⟩) (⟨_, ·⟩)

omit [D.IsField] in
theorem half_I (a) : G.HasRoot D (G.I D) a ∨ G.HasRoot D (G.I D) (-a) := (em a.Pos).imp (G.hasRoot_I D) fun p => G.hasRoot_I D (AffRoot.neg_pos.2 p)

def pos (g : GL n L) : C.AffWeyl := Classical.epsilon fun w => G.InCell D (G.I D) w g

theorem inCell_pos (m : g ∈ G.scheme L) : G.InCell D (G.I D) (G.pos D g) g := Classical.epsilon_spec (G.exists_inCell D (G.half_I D) m)
theorem InCell.pos_eq {G : Chevalley C n} {D : Disc Δ L} [D.IsField] {w} (h : G.InCell D (G.I D) w g) : G.pos D g = w :=
  InCell.unique_I (Classical.epsilon_spec (p := fun w => G.InCell D (G.I D) w g) ⟨w, h⟩) h

theorem pos_eq_iff (m : g ∈ G.scheme L) {w} : G.pos D g = w ↔ ∃ i ∈ G.I D, ∃ j ∈ G.I D, g = i * G.affLift D w * j :=
  ⟨(· ▸ G.inCell_pos D m), InCell.pos_eq⟩

@[simp] theorem pos_affLift : G.pos D (G.affLift D w) = w := (G.inCell_self D w).pos_eq
theorem pos_mul_I (m : g ∈ G.scheme L) (h : i ∈ G.I D) : G.pos D (g * i) = G.pos D g := ((G.inCell_pos D m).mul h).pos_eq
theorem pos_I_mul (m : g ∈ G.scheme L) (h : i ∈ G.I D) : G.pos D (i * g) = G.pos D g := ((G.inCell_pos D m).mul_left h).pos_eq

theorem pos_cochar : G.pos D (G.cochar ν D.τ) = ⟨ν, 1⟩ := by
  obtain ⟨z, e⟩ := G.affLift_shift ν D
  rw [← G.pos_mul_I D (G.points_le_scheme (G.cochar_mem _ _)) (G.affTorus_mem D z), ← e, pos_affLift]

theorem pos_eq_one (m : g ∈ G.scheme L) : G.pos D g = 1 ↔ g ∈ G.I D := (G.pos_eq_iff D m).trans
  ⟨fun ⟨_, p, _, q, e⟩ => e ▸ mul_mem (mul_mem p (G.affLift_one D)) q, fun p => ⟨g, p, _, inv_mem (G.affLift_one D), by simp⟩⟩

theorem pos_inv (m : g ∈ G.scheme L) : G.pos D g⁻¹ = (G.pos D g)⁻¹ := by
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos D m
  generalize G.pos D g = w at *
  exact InCell.pos_eq ⟨_, inv_mem q, _, inv_mem (mul_mem p (G.affLift_inv D w)), by simp [e, mul_assoc]⟩

theorem pos_mul_affineRootSL2 (m : g ∈ G.scheme L) (h) :
    G.pos D (g * G.affineRootSL2 D s.aff h) = G.pos D g ∨ G.pos D (g * G.affineRootSL2 D s.aff h) = G.pos D g * s.refl :=
  ((G.inCell_pos D m).step s (G.half_I D) h).imp InCell.pos_eq InCell.pos_eq

theorem pos_up (m : g ∈ G.scheme L) (p : (G.pos D g • s.aff).Pos) {h : SL(2, Δ)} (u : ¬D.t ∣ h 1 0) :
    G.pos D (g * G.affineRootSL2 D s.aff h) = G.pos D g * s.refl := ((G.inCell_pos D m).up s (G.hasRoot_I D p) u).pos_eq

theorem exists_pos_mul (m : g ∈ G.scheme L) : ∃ h, G.pos D (g * G.affineRootSL2 D s.aff h) = G.pos D g * s.refl := by
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos D m
  generalize G.pos D g = w at *
  obtain ⟨⟨h, k, r, f⟩, z, l⟩ := And.intro (G.exists_affineRootSL2_mul_iwahori D s (inv_mem q) SL2.weyl) (G.affLift_mul_weyl D s.aff w)
  refine ⟨h, InCell.pos_eq ⟨i, p, _, mul_mem (G.affTorus_mem D z) (inv_mem r), ?_⟩⟩
  rw [← mul_inv_eq_of_eq_mul f, ← mul_inv_eq_of_eq_mul l, e]; simp [mul_assoc]

theorem iwasawa (r : C.IsRegular ν) (m : g ∈ G.scheme L) : ∃! ξ, ∃ u ∈ G.U L ν, ∃ k ∈ G.hyper D, g = u * G.cochar ξ D.τ * k := by
  have has (a : C.AffRoot) (p : 0 < a.root.wt ⬝ᵥ ν) : G.HasRoot D (G.U L ν) a := fun _ => ⟨0, by rw [affineRootSL2_upper]; exact G.x_mem_U _ _ p _⟩
  obtain ⟨w, u, p, i, q, rfl⟩ := G.exists_inCell D (fun a => (r a.root).symm.lt_or_gt.imp (has a) fun l => has _ (by simpa)) m
  have k := mul_mem (G.lift_mem_hyper D w.lin) (G.I_le_hyper D q)
  refine ⟨w.shift, ⟨u, p, _, k, by simp [affLift, mul_assoc]⟩, fun ξ ⟨u', p', k', q', e⟩ => sub_eq_zero.1 (G.eq_zero_of_nonneg fun a => ?_)⟩
  have : G.cochar (-w.shift) D.τ * (u⁻¹ * u') * G.cochar ξ D.τ ∈ G.hyper D := by
    convert mul_mem k (inv_mem q') using 1
    rw [← inv_mul_eq_of_eq_mul e]; simp [affLift, mul_assoc, cochar_neg]
  have h := ((G.mem_group D.one_mem).1 this).2 a a
  rw [Units.val_mul, Units.val_mul, coe_cochar, coe_cochar, mul_diagonal, diagonal_mul, ((G.mem_U ν).1 (mul_mem (inv_mem p) p')).2.diag, mul_one,
    ← Units.val_mul, ← _root_.zpow_add] at h
  simpa using D.zpow_mem_iff.1 h

theorem shift_mul_hyper (m : g ∈ G.scheme L) {k} (h : k ∈ G.hyper D) : (G.pos D (g * k)).shift = (G.pos D g).shift := by
  obtain ⟨w, i, p, j, q, rfl⟩ := G.exists_inCell D (G.half_I D) h.1
  rw [mul_mem_cancel_right (G.I_le_hyper D q), mul_mem_cancel_left (G.I_le_hyper D p), affLift, mul_mem_cancel_right (G.lift_mem_hyper D _)] at h
  have z : w.shift = 0 := G.eq_zero_of_nonneg fun a => D.zpow_mem_iff.1 (by simpa [coe_cochar, Disc.gauge] using ((G.mem_group D.one_mem).1 h).2 a a)
  have key (l) : ∀ g ∈ G.scheme L, (G.pos D (g * G.word l)).shift = (G.pos D g).shift := by
    induction l with
    | nil => simp
    | cons i l ih =>
      intro g m
      rw [word_cons, show G.N i = G.affineRootSL2 D (Node.aff (.inl i)) SL2.weyl by simp [affineRootSL2, Node.aff, sl_weyl], ← mul_assoc, ih _ (mul_mem m (G.affineRootSL2_mem_scheme D _ _))]
      obtain e | e := G.pos_mul_affineRootSL2 D (.inl i) m SL2.weyl <;> rw [e]; simp [Node.aff]
  rw [← mul_assoc, G.pos_mul_I D (mul_mem m (mul_mem p.1 (G.affLift_mem D w))) q, ← mul_assoc, affLift, z, cochar_zero, one_mul, lift,
    key _ _ (mul_mem m p.1), G.pos_mul_I D m p]

theorem shift_hyper_mul (m : g ∈ G.scheme L) {k} (h : k ∈ G.hyper D) : ∃ w : C.Weyl, (G.pos D (k * g)).shift = w.co (G.pos D g).shift := by
  have := G.shift_mul_hyper D (inv_mem m) (inv_mem h)
  rw [← _root_.mul_inv_rev, G.pos_inv D m, G.pos_inv D (mul_mem h.1 m), AffWeyl.inv_shift, AffWeyl.inv_shift, neg_inj] at this
  exact ⟨(G.pos D (k * g)).lin * (G.pos D g).lin⁻¹, by simp [← this]⟩

theorem cartan (m : g ∈ G.scheme L) : ∃! ξ, C.IsDominant ξ ∧ ∃ k ∈ G.hyper D, ∃ k' ∈ G.hyper D, g = k * G.cochar ξ D.τ * k' := by
  refine existsUnique_of_exists_of_unique ?_ fun ξ η ⟨d, k, p, k', q, e⟩ ⟨d', j, p', j', q', f⟩ => ?_
  · obtain ⟨w, i, p, j, q, rfl⟩ := G.exists_inCell D (G.half_I D) m
    obtain ⟨v, d⟩ := C.exists_dominant w.shift
    refine ⟨_, d, _, mul_mem (G.I_le_hyper D p) (inv_mem (G.lift_mem_hyper D v)), _,
      mul_mem (G.lift_mem_hyper D v) (mul_mem (G.lift_mem_hyper D w.lin) (G.I_le_hyper D q)), ?_⟩
    rw [← mul_inv_eq_of_eq_mul (G.lift_mul_cochar v _ _)]; simp [affLift, mul_assoc]
  have c := G.points_le_scheme (G.cochar_mem η D.τ)
  obtain ⟨w, h⟩ := G.shift_hyper_mul D c (mul_mem (inv_mem p) p')
  have : k⁻¹ * j * G.cochar η D.τ * (j' * k'⁻¹) = G.cochar ξ D.τ := by simpa [mul_assoc] using congr(k⁻¹ * $(f.symm.trans e) * k'⁻¹)
  rw [← G.shift_mul_hyper D (mul_mem (mul_mem (inv_mem p) p').1 c) (mul_mem q' (inv_mem q)), this, pos_cochar, pos_cochar] at h
  obtain rfl : ξ = w.co η := h
  exact d'.co_eq w d

end ArthurParameters.Chevalley
