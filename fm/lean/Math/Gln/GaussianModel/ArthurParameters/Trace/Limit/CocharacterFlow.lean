import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PluckerWeights

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Matrix Cartan Chevalley Word Function
open scoped MatrixGroups LaurentSeries
variable {ι n R S K : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [CommRing K] {C : Cartan ι}
  (G : Chevalley C n) (ξ : (ι → ℤ) × ℤ →+ ℤ) (w : List C.Node) {g h : GL n R⸨X⸩}

def along (f : R →+* S) : GL n R⸨X⸩ →* GL n S⸨X⸩ := GeneralLinearGroup.map (Loop.map f)

@[simp] theorem coeff_along (f : R →+* S) (g : GL n R⸨X⸩) (a b j) : (along f g a b).coeff j = f ((g a b).coeff j) := rfl
theorem along_along (f : R →+* S) (e : S →+* K) (g : GL n R⸨X⸩) : along e (along f g) = along (e.comp f) g := by ext; simp
@[simp] theorem along_chamber (f : R →+* S) (m j) : along f (G.chamber w m j) = G.chamber w (m.map f) j := G.map_chamber ..

theorem coeff_one (a b : n) (j) : ((1 : Matrix n n R⸨X⸩) a b).coeff j = if a = b ∧ j = 0 then 1 else 0 := by by_cases e : a = b <;> simp [e, one_apply]

def Same (g h : GL n R⸨X⸩) : Prop := g⁻¹ * h ∈ G.I (loop R)

namespace Same
variable {G}

theorem iff_eq : Same G g h ↔ (g : _ ⧸ G.I (loop R)) = h := QuotientGroup.eq.symm
@[refl] theorem refl (g : GL n R⸨X⸩) : Same G g g := iff_eq.2 rfl
theorem symm (p : Same G g h) : Same G h g := iff_eq.2 (iff_eq.1 p).symm
theorem trans {l} (p : Same G g h) (q : Same G h l) : Same G g l := iff_eq.2 ((iff_eq.1 p).trans (iff_eq.1 q))
theorem mul (p : Same G g h) (l) : Same G (l * g) (l * h) := by simpa [Same, mul_assoc] using p
theorem map (p : Same G g h) (f : R →+* S) : Same G (along f g) (along f h) := by rw [Same, ← map_inv, ← map_mul]; exact (Loop.maps f).mem_group G p

theorem of_maps {J : Type} (f : J → R →+* S) (inj : ∀ c, (∀ j, f j c = 0) → c = 0) (p : ∀ j, Same G (along (f j) g) (along (f j) h)) : Same G g h := by
  simp only [Same, ← map_inv, ← map_mul] at p ⊢
  generalize g⁻¹ * h = g at p
  refine ⟨G.mem_scheme_of_maps (fun j => Loop.map (f j)) (fun c z => by ext i; exact inj _ fun j => congr(($(z j)).coeff i)) fun j => (p j).1,
    fun a b => Loop.mem_pow.2 fun i l => inj _ fun j => ?_⟩
  simpa [coeff_one] using Loop.mem_pow.1 ((p j).2 a b) i l

theorem of_map {f : R →+* S} (inj : Injective f) (p : Same G (along f g) (along f h)) : Same G g h :=
  of_maps (fun _ : Unit => f) (fun _ z => (map_eq_zero_iff f inj).1 (z ())) fun _ => p

end Same

@[simps] def power (τ : Rˣ) : AddChar (Degree ι) R := ⟨fun g => (τ ^ ξ g.2).1, by simp, by simp [_root_.zpow_add]⟩

def flow (τ : Rˣ) : Gal R → Gal R := Word.scale (degrees (Chevalley.slope w)) (power ξ τ)

def turn (τ : Rˣ) : GL n R⸨X⸩ →* GL n R⸨X⸩ := (MulAut.conj (G.loopTorus (shiftAt ([] : List C.Node) (power ξ τ) 0))⁻¹).toMonoidHom.comp
  (GeneralLinearGroup.map (Loop.rotate ((power ξ τ).val_isUnit (0, 0, 1)).unit))

theorem same_flow (τ : Rˣ) (m j) : Same G (turn G ξ τ (G.chamber w m j)) (G.chamber w (flow ξ w τ m) j) := by
  have : shiftAt ([] : List C.Node) (power ξ τ) 0 = shiftAt w (power ξ τ) 0 := by ext; simp [shiftAt, charDeg]
  simp only [Same, flow, chamber_scale, turn, this, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact mul_mem (inv_mem (G.loopTorus_mem _)) (G.loopTorus_mem _)

theorem coeff_turn (τ : Rˣ) (g a b j) : (turn G ξ τ g a b).coeff j = (τ ^ ξ (G.wt a - G.wt b, j)).1 * (g a b).coeff j := by
  have t (z : ι → Rˣ) : (G.loopTorus z).1 = diagonal fun a => HahnSeries.single 0 (char (G.wt a) z).1 := by
    ext1 a b; rw [loopTorus_eq]; by_cases e : a = b <;> simp [coe_torus, e]
  have u (d) : ((power ξ τ).val_isUnit d).unit = τ ^ ξ d.2 := Units.ext rfl
  have : (G.wt a - G.wt b, j) = -(-G.wt a, 0) + j • (0, 1) + (-G.wt b, 0) := by simp [sub_eq_add_neg]
  simp only [turn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [← map_inv, Units.val_mul, Units.val_mul, t, t, mul_diagonal, diagonal_mul, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_single_zero_mul, this]
  simp only [map_inv, char_shiftAt, u, map_add, map_neg, map_zsmul, _root_.zpow_add, _root_.zpow_neg, smul_eq_mul, _root_.zpow_mul', Units.val_mul]
  simp [charDeg]; ring

theorem along_turn (f : R →+* S) (τ : Rˣ) (g) : along f (turn G ξ τ g) = turn G ξ (τ.map f) (along f g) := by ext; simp [coeff_turn, ← map_zpow]
theorem turn_turn (τ υ : Rˣ) (g) : turn G ξ τ (turn G ξ υ g) = turn G ξ (τ * υ) g := by ext; simp [coeff_turn, _root_.mul_zpow, mul_assoc]
@[simp] theorem turn_one (g : GL n R⸨X⸩) : turn G ξ 1 g = g := by ext; simp [coeff_turn]

variable {G ξ w}

theorem Same.rotate (p : Same G g h) (ρ : Rˣ) : Same G (.map (Loop.rotate ρ) g) (.map (Loop.rotate ρ) h) := by
  rw [Same, ← map_inv, ← map_mul]
  exact G.map_mem_group _ (fun _ c m => Loop.mem_pow.2 fun j l => by simp [Loop.mem_pow.1 m j l]) p

theorem same_torus (g : GL n R⸨X⸩) (z) : Same G g (g * G.loopTorus z) := by simpa [Same] using G.loopTorus_mem z

theorem Same.turn (p : Same G g h) (τ) : Same G (turn G ξ τ g) (turn G ξ τ h) := by
  simp only [Limit.turn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact (same_torus ..).symm.trans (((p.rotate _).mul _).trans (same_torus ..))

theorem Same.fixed {y} (p : Same G (G.affLift (loop R) y) g) (t z ρ) :
    Same G (G.affLift (loop R) y) ((G.loopTorus t)⁻¹ * GeneralLinearGroup.map (Loop.rotate ρ) g * G.loopTorus z) := by
  refine .trans (.trans ?_ ((p.rotate ρ).mul _)) (same_torus ..)
  have : GeneralLinearGroup.map (Loop.rotate ρ) (G.affLift (loop R) y) = G.loopTorus (fun i => ρ ^ y.shift i) * G.affLift (loop R) y := by
    have : (loop R).τ.map (Loop.rotate ρ : _ →* _) = ρ.map (HahnSeries.C : R →+* R⸨X⸩) * (loop R).τ := Units.ext (by simp [loop])
    rw [affLift, map_mul, map_lift, map_cochar, this, loopTorus_eq, ← cochar_eq, map_cochar, ← mul_assoc]
    simp only [cochar_eq, ← map_mul, _root_.mul_zpow]; rfl
  rw [this, ← mul_assoc _ (G.loopTorus _), ← map_inv, ← map_mul, loopTorus]
  simpa only [Same, MonoidHom.comp_apply, affTorus_mul_affLift, inv_mul_cancel_left] using G.affTorus_mem _ _

theorem turn_minus (m : g ∈ G.NegativeUnipotentIwahori R) (τ) : turn G ξ τ g ∈ G.NegativeUnipotentIwahori R :=
  ⟨mul_mem (mul_mem (inv_mem (G.loopTorus_mem _).1) (G.map_mem_scheme _ m.1)) (inv_mem (inv_mem (G.loopTorus_mem _).1)), fun a b j l => by
    have := m.2 a b j l
    by_cases d : a = b ∧ j = 0 <;> simp_all [coeff_turn, coeff_one, Prod.mk_zero_zero, -not_and]⟩

theorem minus_of_along {i : R →+* K} (inj : Injective i) (m : along i g ∈ G.NegativeUnipotentIwahori K) : g ∈ G.NegativeUnipotentIwahori R :=
  ⟨G.mem_scheme_of_map (Loop.map i) (fun _ _ e => by ext j; exact inj congr(($e).coeff j)) m.1, fun a b j l => inj (by simpa [coeff_one] using m.2 a b j l)⟩

def Near (τ : R) (g : GL n R⸨X⸩) : Prop := ∀ a b j, τ ∣ ((g.1 - 1) a b).coeff j

theorem Near.eq_one {τ} (p : Near τ g) {f : R →+* S} (z : f τ = 0) : along f g = 1 := by
  ext a b j; simpa [z, sub_eq_zero, coeff_one] using map_dvd f (p a b j)

theorem exists_near {i : R →+* K} (inj : Injective i) {τ : R} {u : Kˣ} (hu : i τ = u) (e : ℤ) (m : g ∈ G.scheme _)
    (pos : ∀ a b j, ((g.1 - 1) a b).coeff j ≠ 0 → 0 < e * ξ (G.wt a - G.wt b, j)) : ∃ h, Near (τ ^ e.natAbs) h ∧ along i h = turn G ξ (u ^ e) (along i g) := by
  let A : Matrix n n R⸨X⸩ := .of fun a b => ⟨fun j => τ ^ (e * ξ (G.wt a - G.wt b, j)).natAbs * ((g.1 - 1) a b).coeff j,
    ((g.1 - 1) a b).isPWO_support.mono fun _ => right_ne_zero_of_mul⟩
  have : (Loop.map i).mapMatrix (A + 1) = turn G ξ (u ^ e) (along i g) := by
    ext a b j
    have : i ((A a b).coeff j) = ((u ^ e) ^ ξ (G.wt a - G.wt b, j)).1 * i (((g.1 - 1) a b).coeff j) := by
      refine (map_mul ..).trans ?_
      by_cases z : ((g.1 - 1) a b).coeff j = 0
      · simp only [z, map_zero, mul_zero]
      · rw [map_pow, hu, ← Units.val_pow_eq_pow_val, ← _root_.zpow_natCast, Int.natAbs_of_nonneg (pos a b j z).le, _root_.zpow_mul]
    by_cases d : a = b ∧ j = 0 <;> simp_all [coeff_turn, coeff_one, Prod.mk_zero_zero, -not_and]
  have det : (A + 1).det = 1 := by
    have := (RingHom.map_det ..).trans (congrArg det this)
    have one : GeneralLinearGroup.det (turn G ξ (u ^ e) (along i g)) = 1 := by
      simp [turn, along, GeneralLinearGroup.map_det, show GeneralLinearGroup.det g = 1 from Units.ext (G.det_eq_one m)]
    ext j; exact inj congr(($(this.trans ((congrArg Units.val one).trans (map_one (Loop.map i)).symm))).coeff j)
  refine ⟨(A + 1).nonsingInvUnit (det ▸ isUnit_one), fun a b j => ?_, Units.ext this⟩
  change _ ∣ ((A + 1 - 1) a b).coeff j
  rw [add_sub_cancel_right]
  by_cases z : ((g.1 - 1) a b).coeff j = 0
  · exact (z ▸ dvd_zero _ : _ ∣ ((g.1 - 1) a b).coeff j).mul_left _
  · exact (pow_dvd_pow τ (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right ..) (pos a b j z).ne')).mul_right _

section
variable (c : G.Contracts ξ) {i : R →+* K} (inj : Injective i) {τ : R} {u : Kˣ} (hu : i τ = u)
include c inj hu

theorem near_minus (m : g ∈ G.NegativeUnipotentIwahori R) {e : ℕ} (pos : 0 < e) : ∃ h, Near (τ ^ e) h ∧ along i h = turn G ξ (u ^ e) (along i g) := by
  simpa using exists_near (ξ := ξ) inj hu e m.1 fun a b j ne => mul_pos (mod_cast pos) (not_le.1 fun l => ne (m.2 a b j (c.entry.2 l)))

theorem near_plus (m : g ∈ G.ProUnipotentIwahori (loop R)) : ∃ h, Near τ h ∧ along i h = turn G ξ u⁻¹ (along i g) := by
  simpa using exists_near (ξ := ξ) inj hu (-1) m.1 fun a b j ne => by
    rw [neg_one_mul, ← map_neg, Prod.neg_mk, neg_sub, ← not_le, ← c.entry]
    have := mt (Loop.mem_pow.1 (m.2 a b) j) ne
    simp only [depth, sub_dotProduct] at this ⊢; omega

theorem limit_cell {y} (p : G.InCell (loop R) (G.I (loop R)) y g) (s : Same G (along i g) (turn G ξ u (along i h))) {f : R →+* S} (z : f τ = 0) :
    Same G (G.affLift (loop S) y) (along f h) := by
  obtain ⟨_, a, j, m, rfl⟩ := p
  obtain ⟨g, p, t, rfl⟩ := (G.mem_I _).1 a
  obtain ⟨l, near, e⟩ := near_plus c inj hu p
  have lift {S : Type} [CommRing S] (f : R →+* S) : along f (G.affLift (loop R) y) = G.affLift (loop S) y := (Loop.maps f).affLift G y
  have a : Same G (g * G.affLift (loop R) y) (g * G.affTorus (loop R) t * G.affLift (loop R) y * j) := by
    rw [mul_assoc g, affTorus_mul_affLift]; simpa [Same, mul_assoc] using mul_mem (G.affTorus_mem _ _) m
  have b := ((a.map i).trans s).turn (ξ := ξ) u⁻¹
  rw [turn_turn, inv_mul_cancel, turn_one, map_mul, map_mul, ← e, lift] at b
  suffices Same G (G.affLift (loop K) y) (turn G ξ u⁻¹ (G.affLift (loop K) y)) by
    simpa [near.eq_one z, lift] using (Same.of_map (g := l * G.affLift (loop R) y) inj (by simpa [lift] using (this.mul _).trans b)).map f
  simp only [turn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact (Same.refl _).fixed ..

theorem limit_frobenius {p} (b : G.Birkhoff g p) {σ : R →+* R} {σ' : K →+* K} (comm : σ'.comp i = i.comp σ) {q : ℕ} (lt : 1 < q) (pow : σ' u = u ^ q)
    (s : Same G (along σ' (turn G ξ u (along i g))) (turn G ξ u (along i h))) :
    ∃ l, Near (τ ^ (q - 1)) l ∧ Same G l h ∧ turn G ξ u (along i l) = along σ' (turn G ξ u (along i p)) := by
  obtain ⟨l, near, e⟩ := near_minus c inj hu (G.map_mem_negativeUnipotentIwahori σ b.1) (Nat.sub_pos_of_lt lt)
  have : turn G ξ u (along i l) = along σ' (turn G ξ u (along i p)) := by
    rw [e, turn_turn, along_turn, along_along i, comm, mul_pow_sub_one (by omega), show u.map (σ' : K →* K) = u ^ q from Units.ext pow, ← along_along]; rfl
  refine ⟨l, near, .of_map inj ?_, this⟩
  simpa [← this, turn_turn] using ((((Same.map b.2 i).turn u).map σ').trans s).turn (ξ := ξ) u⁻¹

end

end ArthurParameters.Limit
