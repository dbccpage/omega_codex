import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.ResidueFieldAction
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.CliffordTheory
section
open DefiniteUnitaryGroup IsUltrametricDist
namespace BaseChangeAndInduction.T
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (R : Res D κ)
  (hR : ∀ a, R.red (inc D a) = algebraMap F κ (r.red a))
set_option linter.unusedSectionVars false

theorem norm_sub_le_of_le₂ {x y : D} {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x - y‖ ≤ δ := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
theorem norm_sub_lt_of_lt {x y : D} {δ : ℝ} (hx : ‖x‖ < δ) (hy : ‖y‖ < δ) : ‖x - y‖ < δ := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))
theorem norm_add_lt_of_lt {x y : D} {δ : ℝ} (hx : ‖x‖ < δ) (hy : ‖y‖ < δ) : ‖x + y‖ < δ :=
  (norm_add_le_max _ _).trans_lt (max_lt hx hy)
theorem nmul_lt {x y : D} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x * y‖ < δ := by
  rw [norm_mul]
  exact (mul_le_mul hx hy (norm_nonneg _) h0.le).trans_lt (by nlinarith)
theorem norm_one_of {x : D} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
theorem norm_units_inv (g : Dˣ) : ‖((g⁻¹ : Dˣ) : D)‖ = ‖(g : D)‖⁻¹ := by
  rw [Units.val_inv_eq_inv_val, norm_inv]
theorem norm_units_conj (g : Dˣ) (x : D) : ‖g * x * (g⁻¹ : Dˣ)‖ = ‖x‖ := by
  rw [norm_mul, norm_mul, mul_right_comm, ← norm_mul]; simp
theorem norm_div_sub (a b : Dˣ) (hb : ‖(b : D)‖ = 1) : ‖((a * b⁻¹ : Dˣ) : D) - 1‖ = ‖(a : D) - b‖ := by
  have : ((a * b⁻¹ : Dˣ) : D) - 1 = (a - b) * (b⁻¹ : Dˣ) := by simp [sub_mul]
  rw [this, norm_mul, norm_units_inv, hb]; simp

variable (D) in
def U (δ : ℝ) (h : 0 ≤ δ) : Subgroup Dˣ where
  carrier := {g | ‖(g : D)‖ = 1 ∧ ‖(g : D) - 1‖ ≤ δ}
  one_mem' := by simpa using h
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by
    have : ((a * b : Dˣ) : D) - 1 = a * (b - 1) - (1 - a) := by simp [mul_sub]
    rw [this]
    exact norm_sub_le_of_le₂ (by simpa [ha.1] using hb.2) (by rw [norm_sub_rev]; exact ha.2)⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], by
    have := norm_div_sub 1 a ha.1
    rw [one_mul, norm_sub_rev ((1 : Dˣ) : D)] at this
    exact this.trans_le ha.2⟩

instance (δ : ℝ) (h : 0 ≤ δ) : (U D δ h).Normal := ⟨fun a ha g => ⟨(norm_units_conj g a).trans ha.1, by
  have : ((g * a * g⁻¹ : Dˣ) : D) - 1 = g * (a - 1) * (g⁻¹ : Dˣ) := by simp [mul_sub, sub_mul]
  rw [this, norm_units_conj]; exact ha.2⟩⟩

theorem comm_hom {G M : Type} [Group G] [CommMonoid M] (f : G →* M) {h : G} (hh : h ∈ commutator G) :
    f h = 1 := congrArg Units.val (Abelianization.commutator_subset_ker f.toHomUnits hh)

theorem norm_comm {h : Dˣ} (hh : h ∈ commutator Dˣ) : ‖(h : D)‖ = 1 :=
  comm_hom ((normHom : D →*₀ ℝ).toMonoidHom.comp (Units.coeHom D)) hh

theorem mem_comm {G : Type} [Group G] (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

include R in
theorem comm_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {a b : Dˣ} (ha : a ∈ U D δ h0.le) (hb : b ∈ U D δ h0.le) :
    ‖((a * b * (b * a)⁻¹ : Dˣ) : D) - 1‖ < δ := by
  rw [norm_div_sub _ _ (by simp [ha.1, hb.1])]
  rcases h1.lt_or_eq with h1 | rfl
  · have : ((a * b : Dˣ) : D) - (b * a : Dˣ) = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [this]
    exact norm_sub_lt_of_lt (nmul_lt h0 h1 ha.2 hb.2) (nmul_lt h0 h1 hb.2 ha.2)
  · exact (R.eq (x := ⟨a, ha.1.le⟩ * ⟨b, hb.1.le⟩) (y := ⟨b, hb.1.le⟩ * ⟨a, ha.1.le⟩)).1
      (by rw [map_mul, map_mul, mul_comm])

def Good (δ : ℝ) (g : Dˣ) : Prop := ∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ ≤ δ →
  ∃ b : D, ‖b‖ ≤ δ ∧ ‖(h : D) - 1 - (g * b * (g⁻¹ : Dˣ) - b)‖ < δ

theorem est {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (g : Dˣ) {a b e : D} (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ)
    (he : ‖e‖ ≤ δ) (h : ‖a - (g * b * (g⁻¹ : Dˣ) - b) - e‖ < δ) :
    ‖(1 + a) * (1 + b) - (1 + e) * (g * (1 + b) * (g⁻¹ : Dˣ))‖ < δ := by
  have : (1 + a) * (1 + b) - (1 + e) * (g * (1 + b) * (g⁻¹ : Dˣ)) =
      a - (g * b * (g⁻¹ : Dˣ) - b) - e + a * b - e * (g * b * (g⁻¹ : Dˣ)) := by
    rw [mul_add (g : D), add_mul _ _ ((g⁻¹ : Dˣ) : D), mul_one, Units.mul_inv]; noncomm_ring
  rw [this]
  exact norm_sub_lt_of_lt (norm_add_lt_of_lt h (nmul_lt h0 h1 ha hb)) (nmul_lt h0 h1 he (by rwa [norm_units_conj]))

theorem exists_u {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {b : D} (hb : ‖b‖ ≤ δ) :
    ∃ u ∈ U D δ h0.le, (u : D) = 1 + b := by
  have h2 : ‖1 + b‖ = 1 := norm_one_of (by simpa using hb.trans_lt h1)
  exact ⟨Units.mk0 (1 + b) (by rw [← norm_ne_zero_iff, h2]; simp), ⟨h2, by simpa using hb⟩, rfl⟩

theorem good_unit (w g : Dˣ) (hg : ‖(g : D)‖ = 1)
    (hne : R.red (cjD w ⟨g, hg.le⟩) ≠ R.red ⟨g, hg.le⟩) : Good ‖(w : D)‖ g := fun h _ hh => by
  have hw : 0 < ‖(w : D)‖ := norm_pos_iff.2 w.ne_zero
  let x : closedUnitBallSubring₉ D := ⟨(h - 1) * (w⁻¹ : Dˣ), by
    change ‖_‖ ≤ 1
    rw [norm_mul, norm_units_inv, ← div_eq_mul_inv, div_le_one hw]; exact hh⟩
  let g1 : closedUnitBallSubring₉ D := ⟨g, hg.le⟩
  let g2 : closedUnitBallSubring₉ D := ⟨(g⁻¹ : Dˣ), by change ‖_‖ ≤ 1; simp [hg]⟩
  have e1 : R.red (cjD w g1) * R.red (cjD w g2) = 1 := by
    rw [← map_mul, ← map_mul, show g1 * g2 = 1 from Subtype.ext g.mul_inv, map_one, map_one]
  have e2 : R.red g1 * R.red (cjD w g2) - 1 ≠ 0 := fun e => hne (by
    rw [← mul_one (R.red (cjD w g1)), ← sub_eq_zero.1 e, mul_left_comm, e1, mul_one])
  obtain ⟨y, hy⟩ := R.surj (R.red x / (R.red g1 * R.red (cjD w g2) - 1))
  have e3 := (R.eq (x := x) (y := g1 * y * cjD w g2 - y)).1 (by
    rw [map_sub, map_mul, map_mul, hy]; field_simp)
  refine ⟨y * w, by rw [norm_mul]; exact mul_le_of_le_one_left hw.le (norm_coe_closedUnitBallSubring_le_one y), ?_⟩
  have : (h : D) - 1 - (g * (y * w) * (g⁻¹ : Dˣ) - y * w) =
      ((x : D) - (g1 * y * cjD w g2 - y : closedUnitBallSubring₉ D)) * w := by
    simp [x, g1, g2, coe_unitBallConj, sub_mul, mul_assoc]
  rw [this, norm_mul]
  exact mul_lt_of_lt_one_left hw e3

include r in
theorem norm_pow_sub {c : ℕ} (hc : (c : F) ≠ 0) (z : k) (hz : ‖z - 1‖ < 1) : ‖z ^ c - 1‖ = ‖z - 1‖ := by
  let z' : closedUnitBallSubring₉ k := ⟨z, (norm_one_of hz).le⟩
  have h1 : r.red z' = 1 := by rw [← map_one r.red, r.eq]; exact hz
  have h2 : ‖((∑ i ∈ Finset.range c, z' ^ i : closedUnitBallSubring₉ k) : k)‖ = 1 := r.ne.1 (by simpa [h1] using hc)
  have h3 : ‖∑ i ∈ Finset.range c, z ^ i‖ = 1 := by simpa [z'] using h2
  rw [← geom_sum_mul, norm_mul, h3, one_mul]

variable (N : D →* k) {c : ℕ} (hNs : ∀ a, N (algebraMap k D a) = a ^ c)
  (hN2 : ∀ x, ‖x - 1‖ < 1 → ‖N x - 1‖ ≤ ‖x - 1‖)

include r hNs hN2 in
theorem cen_le (hc : (c : F) ≠ 0) (w : D) (hw : N w = 1) (z : k) (hz : ‖z - 1‖ < 1)
    (h : ‖w - algebraMap k D z‖ < 1) : ‖z - 1‖ ≤ ‖w - algebraMap k D z‖ := by
  have h1 := norm_one_of hz
  have h0 : z ≠ 0 := by rw [← norm_ne_zero_iff, h1]; simp
  have e : w * algebraMap k D z⁻¹ - 1 = (w - algebraMap k D z) * algebraMap k D z⁻¹ := by
    rw [sub_mul, ← map_mul, mul_inv_cancel₀ h0, map_one]
  have e2 : ‖w * algebraMap k D z⁻¹ - 1‖ = ‖w - algebraMap k D z‖ := by
    rw [e, norm_mul, norm_algebraMap', norm_inv, h1]; simp
  have := hN2 _ (e2.trans_lt h)
  rw [e2, map_mul, hw, hNs, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  have e3 : z⁻¹ ^ c - 1 = -(z ^ c - 1) * z⁻¹ ^ c := by
    rw [neg_sub, sub_mul, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [e3, norm_mul, norm_neg, norm_pow_sub r hc z hz]; simp [h1]

include hR hNs hN2 in
theorem good_cen (hc : (c : F) ≠ 0) (g : Dˣ)
    (hg : ∀ x : κ, ∃ a y, x = algebraMap F κ a + (R.red (cjD g y) - R.red y))
    (p : k) (h0 : 0 < ‖p‖) (h1 : ‖p‖ < 1) : Good ‖p‖ g := fun h hH hh => by
  have hp : p ≠ 0 := norm_pos_iff.1 h0
  let x : closedUnitBallSubring₉ D := ⟨p⁻¹ • ((h : D) - 1), by
    change ‖_‖ ≤ 1
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_one h0]; exact hh⟩
  obtain ⟨a, y, hy⟩ := hg (R.red x)
  obtain ⟨a, rfl⟩ := r.surj a
  have e3 := (R.eq (x := x) (y := inc D a + (cjD g y - y))).1 (by rw [hy, map_add, map_sub, hR])
  have hb : ‖p • (y : D)‖ ≤ ‖p‖ := by rw [norm_smul]; exact mul_le_of_le_one_right h0.le (norm_coe_closedUnitBallSubring_le_one y)
  have he : ‖algebraMap k D (p * a)‖ ≤ ‖p‖ := by
    rw [norm_algebraMap', norm_mul]; exact mul_le_of_le_one_right h0.le (norm_coe_closedUnitBallSubring_le_one a)
  have e4 : ‖(h : D) - 1 - (g * (p • (y : D)) * (g⁻¹ : Dˣ) - p • (y : D)) - algebraMap k D (p * a)‖ < ‖p‖ := by
    have : (h : D) - 1 - (g * (p • (y : D)) * (g⁻¹ : Dˣ) - p • (y : D)) - algebraMap k D (p * a) =
        p • ((x : D) - (inc D a + (cjD g y - y) : closedUnitBallSubring₉ D)) := by
      simp only [x, Subring.coe_add, AddSubgroupClass.coe_sub, coe_unitBallConj, inc_coe, smul_sub, smul_add,
        smul_inv_smul₀ hp, map_mul, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
      abel
    rw [this, norm_smul]
    exact mul_lt_of_lt_one_right h0 e3
  refine ⟨_, hb, ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_u h0 h1 hb
  have e5 := est h0 h1 g hh hb he e4
  have hv : ‖((g * u * g⁻¹ : Dˣ) : D)‖ = 1 := (norm_units_conj g u).trans hu.1
  have e6 : ‖((h * u * (g * u * g⁻¹)⁻¹ : Dˣ) : D) - algebraMap k D (1 + p * a)‖ < ‖p‖ := by
    rw [← mul_one ‖_ - _‖, ← hv, ← norm_mul, sub_mul, ← Units.val_mul, inv_mul_cancel_right]
    simpa [hu'] using e5
  have e7 := cen_le r N hNs hN2 hc ((h * u * (g * u * g⁻¹)⁻¹ : Dˣ) : D)
    (comm_hom (h := h * u * (g * u * g⁻¹)⁻¹) (N.comp (Units.coeHom D)) (by
    have := (commutator Dˣ).mul_mem hH (mem_comm u g)
    convert this using 1; group)) (1 + p * a)
    (by rw [norm_algebraMap'] at he; simpa using he.trans_lt h1) (e6.trans h1)
  rw [add_sub_cancel_left, ← norm_algebraMap' D] at e7
  simpa using norm_add_lt_of_lt e4 (e7.trans_lt e6)

end BaseChangeAndInduction.T
end
section
open DefiniteUnitaryGroup IsUltrametricDist Polynomial
open scoped TensorProduct
namespace BaseChangeAndInduction.T
section
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] {F : Type} [Field F] [Fintype F]
  (r : Res k F) (π : kˣ) (h1 : ‖(π : k)‖ < 1) (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖(π : k)‖ ^ m)
include h1 hπ

omit [IsUltrametricDist k] in
theorem exists_val : ∃ v : kˣ →* Multiplicative ℤ, ∀ z m, ‖((z : kˣ) : k)‖ = ‖(π : k)‖ ^ m ↔ (v z).toAdd = m := by
  have h0 : 0 < ‖(π : k)‖ := norm_pos_iff.2 π.ne_zero
  have hi := zpow_right_injective₀ h0 h1.ne
  choose v hv using fun z : kˣ => hπ z z.ne_zero
  refine ⟨MonoidHom.mk' (fun z => Multiplicative.ofAdd (v z)) fun a b => ?_, fun z m => ?_⟩
  · rw [← ofAdd_add]
    congr 1
    apply hi
    simp only
    rw [zpow_add₀ h0.ne', ← hv, ← hv, ← hv, Units.val_mul, norm_mul]
  · rw [hv]
    exact hi.eq_iff

theorem eta_unr (e : ℕ) (he : e.Prime) : ∃ η : kˣ →* ℂˣ, (∀ z, η z ^ e = 1) ∧ η ≠ 1 ∧
    ∀ z (m : ℤ), ‖((z : kˣ) : k)‖ = ‖(π : k)‖ ^ m → (e : ℤ) ∣ m → η z = 1 := by
  obtain ⟨v, hv⟩ := exists_val π h1 hπ
  have hω := (Complex.isPrimitiveRoot_exp e he.ne_zero).isUnit_unit he.ne_zero
  set ω := ((Complex.isPrimitiveRoot_exp e he.ne_zero).isUnit he.ne_zero).unit
  refine ⟨(zpowersHom _ ω).comp v, fun z => ?_, fun h => ?_, fun z m hm hd => ?_⟩
  · rw [MonoidHom.comp_apply, zpowersHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hω.pow_eq_one, one_zpow]
  · have := DFunLike.congr_fun h π
    rw [MonoidHom.comp_apply, zpowersHom_apply, (hv π 1).1 (by simp), zpow_one] at this
    exact hω.ne_one he.one_lt this
  · rw [MonoidHom.comp_apply, zpowersHom_apply, (hv z m).1 hm]
    exact (hω.zpow_eq_one_iff_dvd m).2 hd

include r in
theorem eta_ram (e : ℕ) (he : e.Prime) (hq : e ∣ Fintype.card F - 1) : ∃ η : kˣ →* ℂˣ,
    (∀ z, η z ^ e = 1) ∧ η ≠ 1 ∧ (∀ z : kˣ, ‖(z : k) - 1‖ < 1 → η z = 1) ∧ η π = 1 := by
  classical
  obtain ⟨v, hv⟩ := exists_val π h1 hπ
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F hq (Complex.isPrimitiveRoot_exp e he.ne_zero)
  let u : kˣ →* kˣ := MonoidHom.id _ * (zpowersHom _ π⁻¹).comp v
  have hu : ∀ z, u z = z * π ^ (-(v z).toAdd) := fun z => by simp [u]
  have hu1 : ∀ z, ‖(u z : k)‖ = 1 := fun z => by rw [hu]; exact unit_part π z _ ((hv _ _).2 rfl)
  let f : kˣ →* closedUnitBallSubring₉ k := ((Units.coeHom k).comp u).codRestrict (closedUnitBallSubring₉ k) fun z => (hu1 z).le
  let η : kˣ →* ℂˣ := (χ.toMonoidHom.comp (r.red.toMonoidHom.comp f)).toHomUnits
  have hη : ∀ z, (η z : ℂ) = χ (r.red (f z)) := fun _ => rfl
  have hf : ∀ z : kˣ, ‖(z : k)‖ = 1 → (f z : k) = z := fun z hz => by
    change (u z : k) = z
    rw [hu, (hv z 0).1 (by simpa using hz)]; simp
  refine ⟨η, fun z => Units.ext ?_, fun h => ?_, fun z hz => Units.ext ?_, Units.ext ?_⟩
  · have : IsUnit (r.red (f z)) := (r.ne.2 (hu1 z)).isUnit
    rw [Units.val_pow_eq_pow_val, hη, ← MulChar.pow_apply' _ he.ne_zero, ← hχ, pow_orderOf_eq_one,
      MulChar.one_apply this, Units.val_one]
  · have : χ = 1 := MulChar.ext fun a => by
      obtain ⟨x, hx⟩ := r.surj a
      have h2 : ‖(x : k)‖ = 1 := r.ne.1 (hx ▸ a.ne_zero)
      have h3 : (x : k) ≠ 0 := by rw [← norm_ne_zero_iff, h2]; simp
      have h4 := hη (Units.mk0 _ h3)
      rw [show f (Units.mk0 _ h3) = x from Subtype.ext (hf _ h2), hx, h] at h4
      rw [← h4]; simp
    rw [this, orderOf_one] at hχ
    exact he.one_lt.ne hχ
  · rw [hη, show r.red (f z) = r.red 1 from r.eq.2 (by rwa [hf z (norm_one_of hz)])]; simp
  · have : u π = 1 := by rw [hu, (hv π 1).1 (by simp)]; simp
    rw [hη, show f π = 1 from Subtype.ext (congrArg Units.val this)]; simp

omit h1 hπ in
theorem eta_cont (η : kˣ →* ℂˣ) (h : ∀ z : kˣ, ‖(z : k) - 1‖ < 1 → η z = 1) : Continuous η := by
  refine continuous_of_continuousAt_one η (continuousAt_const (y := (1 : ℂˣ)).congr ?_)
  have : IsOpen {z : kˣ | ‖(z : k) - 1‖ < 1} :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  filter_upwards [this.mem_nhds (by simp)] with z hz
  exact (h z hz).symm
end

theorem prod_near {L : Type} [Field L] (ν : L → ℝ) (h0 : ∀ x, 0 ≤ ν x) (hm : ∀ x y, ν (x * y) = ν x * ν y)
    (ha : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (hz : ν 0 = 0) {δ : ℝ} (h1 : 0 ≤ δ) (h2 : δ ≤ 1)
    (s : Multiset L) (hs : ∀ x ∈ s, ν (x - 1) ≤ δ) : ν (s.prod - 1) ≤ δ := by
  induction s using Multiset.induction_on with
  | empty => simpa [hz] using h1
  | cons a s ih =>
    have h3 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have h4 := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, show a * s.prod - 1 = (a - 1) * (s.prod - 1) + ((a - 1) + (s.prod - 1)) by ring]
    refine (ha _ _).trans (max_le ?_ ((ha _ _).trans (max_le h4 h3)))
    rw [hm]
    exact (mul_le_mul h4 (h3.trans h2) (h0 _) h1).trans_eq (mul_one _)

variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {n : ℕ}

theorem norm_reducedNorm_sub_one_le_spectralValue (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k)) {x : D} {q}
    (h : IsPrd n k x q) (h2 : spectralValue (minpoly k (x - 1)) ≤ 1) :
    ‖reducedNorm₂ n k x - 1‖ ≤ spectralValue (minpoly k (x - 1)) := by
  let L := AlgebraicClosure k
  have hs : (q.map (algebraMap k L)).Splits := IsAlgClosed.splits _
  have h1 := hs.coeff_zero_eq_prod_roots_of_monic (h.1.map _)
  rw [natDegree_map, natDegree_eq_of_isPrd hn hd h, coeff_map] at h1
  have h3 : algebraMap k L (reducedNorm₂ n k x - 1) = (q.map (algebraMap k L)).roots.prod - 1 := by
    rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, map_sub, map_mul, h1, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_mul]
  rw [← spectralNorm_extends (L := L), h3]
  refine prod_near (spectralNorm k L) (spectralNorm_nonneg) (fun a b => (spectralMulAlgNorm k L).map_mul' a b)
    isNonarchimedean_spectralNorm spectralNorm_zero (spectralValue_nonneg _) h2 _ fun l hl => le_of_eq ?_
  have h4 := minpoly_eq_of_isPrd_of_aeval_eq_zero hn h l (by rw [← eval_map_algebraMap]; exact (mem_roots'.1 hl).2)
  have hi : IsIntegral k (l - 1) := Algebra.IsIntegral.isIntegral _
  rw [spectralNorm]
  congr 1
  refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) ?_ (minpoly.monic hi)
  have := minpoly.sub_algebraMap l (1 : k)
  rw [map_one] at this
  rw [this, aeval_comp, h4]
  simp

variable [Algebra.IsCentral k D] [CharZero k] (hn : 0 < n) (hd : Module.finrank k D = n ^ 2)
include hn hd
omit [IsUltrametricDist k] [CompleteSpace k]

theorem exists_reducedCharpoly (b : D) : ∃ q, IsPrd n k b q := by
  obtain ⟨q, h⟩ := exists_isReducedCharpoly hn hd ((1 : k) ⊗ₜ[k] b)
  exact ⟨q, h.1, by rw [h.2, charpoly_mulLeft_one_tmul]; simp⟩

theorem aeval_reducedCharpoly (b : D) (q) (h : IsPrd n k b q) : aeval b q = 0 := by
  have := aeval_reducedCharpoly_eq_zero hn hd ((1 : k) ⊗ₜ[k] b) q ⟨h.1, by rw [h.2, charpoly_mulLeft_one_tmul]; simp⟩
  have h2 := congrArg (Algebra.TensorProduct.lid k D) this
  rwa [← aeval_algHom_apply, map_zero, Algebra.TensorProduct.lid_tmul, one_smul] at h2

theorem reducedNorm_mul₃ (x y : D) : reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y := by
  have := reducedNorm_mul_baseChange hn hd ((1 : k) ⊗ₜ[k] x) ((1 : k) ⊗ₜ[k] y)
  rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, reducedNorm_one_tmul hn hd, reducedNorm_one_tmul hn hd, reducedNorm_one_tmul hn hd] at this

theorem reducedNorm_algebraMap₂ (a : k) : reducedNorm₂ n k (algebraMap k D a) = a ^ n := by
  have := reducedNorm_algebraMap₃ (A := k) hn hd a
  rwa [Algebra.TensorProduct.algebraMap_apply' , reducedNorm_one_tmul hn hd] at this

end BaseChangeAndInduction.T
end
section
open DefiniteUnitaryGroup IsUltrametricDist WeilDeligneTheory
open scoped Matrix
namespace BaseChangeAndInduction.T
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] {κ : Type} [Field κ] [Fintype κ]
  (R : Res D κ)
  {d : ℕ} (ρ : Dˣ →* Mat d ℂ) (hi : Irred ρ) (hd : 1 < d)

include hi hd in
theorem level {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (ht : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = t ^ m)
    (ho : ∃ ε > 0, ∀ g : Dˣ, ‖(g : D) - 1‖ < ε → ρ g = 1) : ∃ j : ℕ,
    (∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ < t ^ j → ρ h = 1) ∧
    ¬ ∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ ≤ t ^ j → ρ h = 1 := by
  classical
  have hex : ∃ j : ℕ, ∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ ≤ t ^ j → ρ h = 1 := by
    obtain ⟨ε, h2, h3⟩ := ho
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h2 h1
    exact ⟨j, fun h _ hh => h3 h (hh.trans_lt hj)⟩
  have h2 := Nat.find_spec hex
  have h3 := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = j at h2 h3
  rcases j with _ | j
  · refine absurd (fun a b => ?_) (not_comm ρ hi hd)
    have := h2 _ (mem_comm a b) (norm_sub_le_of_le₂ (by rw [norm_comm (mem_comm a b), pow_zero]) (by simp))
    have h4 : a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    rw [Commute, SemiconjBy, ← map_mul, h4, map_mul, this, one_mul, map_mul]
  · refine ⟨j, fun h hH hh => h2 h hH ?_, h3 j j.lt_succ_self⟩
    rcases eq_or_ne ((h : D) - 1) 0 with e | e
    · rw [e, norm_zero]; positivity
    obtain ⟨m, hm⟩ := ht _ e
    rw [hm, ← zpow_natCast] at hh ⊢
    rw [zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1] at hh
    exact zpow_le_zpow_right_of_le_one₀ h0 h1.le (by push_cast; omega)

include R hi hd in
theorem exists_J {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (hk : ∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ < δ → ρ h = 1)
    (hn : ¬ ∀ h ∈ commutator Dˣ, ‖(h : D) - 1‖ ≤ δ → ρ h = 1) : ∃ J : Subgroup Dˣ,
    (∀ g, (∀ a, g * a = a * g) → g ∈ J) ∧ (∀ g, (∀ x, x * g * x⁻¹ ∉ J) → (ρ g).trace = 0) ∧
    (δ < 1 → ∀ g ∈ J, ¬ Good δ g) ∧
    (δ = 1 → ∀ P ∈ J, ¬ ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖(P : D)‖ ^ m) := by
  let A := U D δ h0.le
  have hc : ∀ a ∈ A, ∀ b ∈ A, Commute (ρ a) (ρ b) := fun a ha b hb => by
    have := hk _ (by have := mem_comm a b; rwa [mul_inv_rev b a, ← mul_assoc]) (comm_lt R h0 h1 ha hb)
    rw [Commute, SemiconjBy, ← map_mul, ← inv_mul_cancel_right (a * b) (b * a), map_mul, this, one_mul,
      map_mul]
  obtain ⟨v, Θ, hv, h⟩ := exists_eig ρ hi.1 A hc
  have hA : A.Normal := inferInstance
  let J : Subgroup Dˣ :=
    { carrier := {g | ∀ a ∈ A, Θ (g * a * g⁻¹) = Θ a}
      one_mem' := fun a _ => by simp
      mul_mem' := fun {g g'} hg hg' a ha => by
        rw [← hg' a ha, ← hg _ (hA.conj_mem a ha g')]; congr 1; group
      inv_mem' := fun {g} hg a ha => by
        rw [← hg _ (hA.conj_mem a ha g⁻¹)]; congr 1; group }
  refine ⟨J, fun g hg a _ => by rw [hg, mul_inv_cancel_right], fun g hg => trace_zero ρ hi hv h hc g hg,
    fun h2 g hg hG => hn fun a ha ha' => ?_, fun e P hP ht => not_comm ρ hi hd ?_⟩
  · have key : ∀ a ∈ commutator Dˣ, a ∈ A → Θ a = 1 := fun a ha ha' => by
      obtain ⟨b, hb, e4⟩ := hG a ha ha'.2
      obtain ⟨u, hu, hu'⟩ := exists_u h0 h2 hb
      have e5 := est h0 h2 g ha'.2 hb (e := 0) (by simpa using h0.le) (by rwa [sub_zero])
      have e6 := hk (a * u * (g * u * g⁻¹)⁻¹) (by
        have := (commutator Dˣ).mul_mem ha (mem_comm u g)
        convert this using 1; group) (by
        rw [norm_div_sub _ _ ((norm_units_conj g u).trans hu.1)]
        simpa [hu'] using e5)
      have e7 : ρ (a * u) = ρ (g * u * g⁻¹) := by
        rw [← inv_mul_cancel_right (a * u) (g * u * g⁻¹), map_mul, e6, one_mul]
      have e8 := th_congr ρ hv h (A.mul_mem ha' hu) (hA.conj_mem u hu g) e7
      rw [hg u hu, th_mul ρ hv h ha' hu] at e8
      have e9 := th_mul ρ hv h hu (A.inv_mem hu)
      rw [mul_inv_cancel, th_one ρ hv h] at e9
      rw [← mul_one (Θ a), e9, ← mul_assoc, e8]
    have haA : a ∈ A := ⟨norm_comm ha, ha'⟩
    rw [scalar_of ρ hi hv h a haA 1 fun x => key _ (Subgroup.Normal.conj_mem inferInstance a ha x)
      (hA.conj_mem a haA x), one_smul]
  · subst e
    have k1 : ∀ z : Dˣ, ∃ u ∈ A, ∃ m : ℤ, z = u * P ^ m := fun z => by
      obtain ⟨m, hm⟩ := ht z z.ne_zero
      have := unit_part P z m hm
      exact ⟨_, ⟨this, norm_sub_le_of_le₂ this.le (by simp)⟩, m, by group⟩
    have k2 : ∀ z, z ∈ J := fun z => by
      obtain ⟨u, hu, m, rfl⟩ := k1 z
      refine J.mul_mem (fun a ha => th_congr ρ hv h (hA.conj_mem a ha u) ha ?_) (J.zpow_mem hP m)
      rw [map_mul, map_mul, (hc u hu a ha).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have k3 : ∀ a ∈ A, ∀ M, Commute (ρ a) M := fun a ha M => by
      rw [scalar_of ρ hi hv h a ha _ fun x => k2 x a ha]
      exact (Commute.one_left M).smul_left _
    intro a b
    obtain ⟨u, hu, m, rfl⟩ := k1 a
    obtain ⟨u', hu', m', rfl⟩ := k1 b
    rw [map_mul, map_mul]
    exact (k3 u hu _).mul_left ((k3 u' hu' _).symm.mul_right ((Commute.zpow_zpow_self P m m').map ρ))

theorem int_sub (S : AddSubgroup ℤ) (c : ℕ) (hc : (c : ℤ) ∈ S) (h1 : (1 : ℤ) ∉ S) :
    ∃ e : ℕ, e.Prime ∧ e ∣ c ∧ ∀ m ∈ S, (e : ℤ) ∣ m := by
  obtain ⟨f, rfl⟩ := Int.subgroup_cyclic S
  simp only [← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff] at *
  have hf : f.natAbs ≠ 1 := fun e => h1 (by rw [← Int.natAbs_dvd, e]; simp)
  obtain ⟨e, he, h2⟩ := Nat.exists_prime_and_dvd hf
  exact ⟨e, he, Int.natCast_dvd_natCast.1 ((Int.natCast_dvd.2 h2).trans hc),
    fun m hm => (Int.natCast_dvd.2 h2).trans hm⟩

end BaseChangeAndInduction.T
end
section
open DefiniteUnitaryGroup IsUltrametricDist WeilDeligneTheory
namespace BaseChangeAndInduction.T
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (R : Res D κ)
  (hR : ∀ a, R.red (inc D a) = algebraMap F κ (r.red a))
  (N : D →* k) {c : ℕ} (hNs : ∀ a, N (algebraMap k D a) = a ^ c)
  (hN2 : ∀ x, ‖x - 1‖ < 1 → ‖N x - 1‖ ≤ ‖x - 1‖) (hN1 : ∀ x, ‖x‖ ^ c = ‖N x‖)
  (hz : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a) (hf : Module.finrank F κ = c)
  (hc : 0 < c) (hq : c ∣ Fintype.card F - 1)
  (π : kˣ) (h1 : ‖(π : k)‖ < 1) (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖(π : k)‖ ^ m)
set_option linter.unusedSectionVars false

include hq in
theorem cast_ne : (c : F) ≠ 0 := fun h => by
  obtain ⟨m, hm⟩ := hq
  have := congrArg (Nat.cast : ℕ → F) hm
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_mul, h, FiniteField.cast_card_eq_zero] at this
  simp at this

include hR hNs hN2 hN1 hz hf hc hq h1 hπ in
theorem ram_case (J : Subgroup Dˣ) (P : Dˣ) (hP : P ∈ J) (hPn : ‖(P : D)‖ ^ c = ‖(π : k)‖)
    (ht : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖(P : D)‖ ^ m) (j : ℕ) (hj : ‖(P : D)‖ ^ j < 1)
    (hG : ∀ g ∈ J, ¬ Good (‖(P : D)‖ ^ j) g) : ∃ (η : kˣ →* ℂˣ) (e : ℕ), e.Prime ∧ e ∣ c ∧
    (∀ z, η z ^ e = 1) ∧ η ≠ 1 ∧ (∀ z : kˣ, ‖(z : k) - 1‖ < 1 → η z = 1) ∧
    ∀ g ∈ J, η (Units.map N g) = 1 := by
  obtain ⟨s, hs⟩ := exists_sig r R hR
  have hfix := fixed_sig r R hR hz s hs P ht
  have ho : orderOf (s P) = c := (order_of_fix _ hfix).trans hf
  have hne : s P ^ j ≠ 1 := fun e => by
    obtain ⟨i, rfl⟩ := ho ▸ orderOf_dvd_of_pow_eq_one e
    have e2 : ‖(P : D)‖ ^ (c * i) = ‖(π : k) ^ i‖ := by rw [pow_mul, hPn, norm_pow]
    rw [e2] at hj hG
    refine hG P hP (good_cen r R hR N hNs hN2 (cast_ne hq) P (fun x => ?_) _
      (norm_pos_iff.2 (pow_ne_zero _ π.ne_zero)) hj)
    obtain ⟨a, y, h⟩ := add_split _ hfix c (cast_ne hq) (ho ▸ pow_orderOf_eq_one _) x
    obtain ⟨y, rfl⟩ := R.surj y
    exact ⟨a, y, by rw [← hs]; exact h⟩
  obtain ⟨e, he, h2⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hne)
  have h3 : e ∣ c := h2.trans (ho ▸ orderOf_pow_dvd j)
  have h4 : ‖((Units.map N P : kˣ) : k)‖ = ‖(π : k)‖ := by rw [← hPn, hN1]; rfl
  obtain ⟨η, k1, k2, k3, k4⟩ := eta_ram r (Units.map N P) (h4 ▸ h1) (h4 ▸ hπ) e he (h3.trans hq)
  refine ⟨η, e, he, h3, k1, k2, k3, fun g hg => ?_⟩
  obtain ⟨m, hm⟩ := ht g g.ne_zero
  have hu := unit_part P g m hm
  have huJ : g * P ^ (-m) ∈ J := J.mul_mem hg (J.zpow_mem hP _)
  rw [show g = g * P ^ (-m) * P ^ m by group, map_mul, map_mul, map_zpow, map_zpow, k4, one_zpow, mul_one]
  generalize g * P ^ (-m) = u at hu huJ
  have h5 : (s P ^ j) (R.red ⟨u, hu.le⟩) = R.red ⟨u, hu.le⟩ := by
    rw [← map_pow, hs]
    by_contra h
    exact hG u huJ (by simpa using good_unit R (P ^ j) u hu h)
  obtain ⟨y, hy⟩ := pow_of_fixed _ e h2 (h3.trans hq) _ h5
  obtain ⟨y, rfl⟩ := R.surj y
  have h6 : ‖(y : D)‖ = 1 := R.ne.1 fun h => R.ne.2 (show ‖((⟨u, hu.le⟩ : closedUnitBallSubring₉ D) : D)‖ = 1 from hu)
    (by rw [← hy, h, zero_pow he.ne_zero])
  let Y : Dˣ := Units.mk0 y (by rw [← norm_ne_zero_iff, h6]; simp)
  have h7 : ‖((u * (Y ^ e)⁻¹ : Dˣ) : D) - 1‖ < 1 := by
    rw [norm_div_sub _ _ (by simp [Y, h6])]
    rw [← map_pow] at hy
    simpa [Y] using R.eq.1 hy.symm
  rw [← inv_mul_cancel_right u (Y ^ e), map_mul, map_mul, map_pow, map_pow, k1, mul_one]
  exact k3 _ ((hN2 _ h7).trans_lt h7)

include hR hNs hN2 hN1 hz hf hc hq h1 hπ in
theorem core (P₀ : D) (hP : ‖P₀‖ ^ c = ‖(π : k)‖) {d : ℕ} (ρ : Dˣ →* Mat d ℂ) (hi : Irred ρ) (hd : 1 < d)
    (ho : IsOpen {g | ρ g = 1}) :
    ∃ (η : kˣ →* ℂˣ), Continuous η ∧ (orderOf η).Prime ∧ orderOf η ∣ c ∧ ∀ (g : Dˣ) (z : kˣ),
      (z : k) = N g → η z ≠ 1 → (ρ g).trace = 0 := by
  have hπ0 : 0 < ‖(π : k)‖ := norm_pos_iff.2 π.ne_zero
  have h0 : 0 < ‖P₀‖ := (norm_nonneg _).lt_of_ne fun e => by
    rw [← e, zero_pow hc.ne'] at hP; exact hπ0.ne hP
  have h2 : ‖P₀‖ < 1 := (pow_lt_one_iff_of_nonneg h0.le hc.ne').1 (hP ▸ h1)
  have hiff : ∀ (x : D) (m : ℤ), ‖x‖ = ‖P₀‖ ^ m ↔ ‖N x‖ = ‖(π : k)‖ ^ m := fun x m => by
    rw [← pow_left_inj₀ (norm_nonneg _) (zpow_nonneg h0.le _) hc.ne', hN1, ← hP,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have ht : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖P₀‖ ^ m := fun x hx => by
    simp only [hiff]
    apply hπ
    rw [← norm_ne_zero_iff, ← hN1]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  obtain ⟨j, hk, hn⟩ := level ρ hi hd h0 h2 ht (by
    obtain ⟨V, hV, e⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.1 ho
    have h1V : (1 : D) ∈ V := by
      have : (1 : Dˣ) ∈ {g | ρ g = 1} := map_one ρ
      rwa [← e] at this
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 1 h1V
    exact ⟨ε, hε, fun g hg => (Set.ext_iff.1 e g).1 (hb (by rwa [Metric.mem_ball, dist_eq_norm]))⟩)
  obtain ⟨J, j1, j2, j3, j4⟩ := exists_J R ρ hi hd (pow_pos h0 j) (pow_le_one₀ h0.le h2.le) hk hn
  obtain ⟨η, e, he, k0, k1, k2, k3, k4⟩ : ∃ (η : kˣ →* ℂˣ) (e : ℕ), e.Prime ∧ e ∣ c ∧
      (∀ z, η z ^ e = 1) ∧ η ≠ 1 ∧ (∀ z : kˣ, ‖(z : k) - 1‖ < 1 → η z = 1) ∧
      ∀ g ∈ J, η (Units.map N g) = 1 := by
    let S : AddSubgroup ℤ :=
      { carrier := {m | ∃ g ∈ J, ‖(g : D)‖ = ‖P₀‖ ^ m}
        zero_mem' := ⟨1, J.one_mem, by simp⟩
        add_mem' := fun ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ => ⟨a * b, J.mul_mem ha hb, by
          rw [Units.val_mul, norm_mul, ha', hb', zpow_add₀ h0.ne']⟩
        neg_mem' := fun ⟨a, ha, ha'⟩ => ⟨a⁻¹, J.inv_mem ha, by rw [norm_units_inv, ha', zpow_neg]⟩ }
    by_cases hS : (1 : ℤ) ∈ S
    · obtain ⟨P, hPJ, hPn⟩ := hS
      rw [zpow_one] at hPn
      rw [← hPn] at hP ht j3 j4 h0 h2
      have hj := (pow_le_one₀ (n := j) h0.le h2.le).lt_of_ne fun e => j4 e P hPJ ht
      exact ram_case r R hR N hNs hN2 hN1 hz hf hc hq π h1 hπ J P hPJ hP ht j hj (j3 hj)
    · obtain ⟨e, he, e1, e2⟩ := int_sub S c ⟨Units.map (algebraMap k D : k →* D) π,
        j1 _ fun a => Units.ext (Algebra.commutes (π : k) (a : D)), by
          rw [zpow_natCast, hP]; exact norm_algebraMap' D _⟩ hS
      obtain ⟨η, k1, k2, k3⟩ := eta_unr π h1 hπ e he
      refine ⟨η, e, he, e1, k1, k2, fun z hz => k3 z 0 (by simpa using norm_one_of hz) (by simp),
        fun g hg => ?_⟩
      obtain ⟨m, hm⟩ := ht g g.ne_zero
      exact k3 _ m ((hiff _ _).1 hm) (e2 m ⟨g, hg, hm⟩)
  have := Fact.mk he
  have h3 : orderOf η = e := orderOf_eq_prime (MonoidHom.ext k1) k2
  refine ⟨η, eta_cont η k3, h3 ▸ he, h3 ▸ k0, fun g z e1 e2 => j2 g fun x hx => e2 ?_⟩
  have := k4 _ hx
  rwa [map_mul, map_mul (Units.map N), mul_right_comm, map_inv, mul_inv_cancel, one_mul,
    show Units.map N g = z from Units.ext e1.symm] at this

end BaseChangeAndInduction.T
end
