import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section gen
variable {R : Type} [CommRing R] {n : ℕ}

theorem torusRatio_map (φ : Rˣ →* Rˣ) (t : Fin n → Rˣ) (i : Fin n) : rt (fun j => φ (t j)) i = φ (rt t i) := by
  unfold rt; split_ifs <;> simp [map_mul, map_inv]

theorem up_val (hm : MatApi R n) {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) (i j : Fin n) :
    (up h a).val i j = if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 :=
  (hm.up m h a).2.2.2.2 i j

theorem up_inv (hm : MatApi R n) {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) (i j : Fin n) :
    (up h a).inv i j = if e : i.val < m ∧ j.val < m then a.inv ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 := by
  have : (up h a).inv = (up h a⁻¹).val := by rw [map_inv]; rfl
  rw [this, up_val hm]; rfl

theorem uni_up (hm : MatApi R n) {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) (ha : Uni a) : Uni (up h a) := by
  intro i j hij
  rw [up_val hm]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, ha _ _ hij]; simp [Fin.ext_iff]
  · rw [dif_neg e]

theorem blockEmbed_diagonal_eq_extend_one (hm : MatApi R n) {m : ℕ} (h : m ≤ n) (t : Fin m → Rˣ) :
    up h (dg t) = dg (fun j : Fin n => if hj : j.val < m then t ⟨j, hj⟩ else 1) := by
  apply Units.ext; apply Matrix.ext; intro i j
  rw [up_val hm]
  by_cases hij : i = j
  · subst hij; by_cases hi : i.val < m <;> simp [dg, diagonal_apply, hi]
  · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [dg, diagonal_apply, hij, this]

theorem uni_mul (hm : MatApi R n) (y y' : GL (Fin n) R) (hy : Uni y) (hy' : Uni y') : Uni (y * y') :=
  ((hm.z0 _).1).2 (((hm.qs 0).2.1 _ _ (((hm.z0 _).1).1 hy) (((hm.z0 _).1).1 hy')))

theorem uni_inv' (hm : MatApi R n) (y : GL (Fin n) R) (hy : Uni y) : Uni y⁻¹ :=
  ((hm.z0 _).1).2 ((hm.qs 0).2.2 _ (((hm.z0 _).1).1 hy))

end gen

section selfDualEulerProduct_of_whittakerL1Bound
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def kU (e : Ad k) (he : e * e = e) : Ad k →* Ad k where
  toFun x := e * x + (1 - e)
  map_one' := by ring
  map_mul' x y := by linear_combination (-(x * y - x - y + 1)) * he

def idempotentCutMatrix (e : Ad k) (he : e * e = e) : Matrix (Fin n) (Fin n) (Ad k) →* Matrix (Fin n) (Fin n) (Ad k) where
  toFun g := e • g + (1 - e) • 1
  map_one' := by rw [← add_smul]; simp
  map_mul' g h := by
    have h2 : (1 - e) * (1 - e) = 1 - e := by linear_combination he
    have h3 : e * (1 - e) = 0 := by linear_combination -he
    have h4 : (1 - e) * e = 0 := by linear_combination -he
    simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul, he, h2, h3, h4, zero_smul,
      add_zero, zero_add]

def idempotentCutGL (e : Ad k) (he : e * e = e) : G k n →* G k n := Units.map (idempotentCutMatrix e he)
def idempotentCutUnits (e : Ad k) (he : e * e = e) : (Ad k)ˣ →* (Ad k)ˣ := Units.map (kU e he)

theorem idempotentCut_apply (e : Ad k) (he : e * e = e) (x : Ad k) : kU e he x = e * x + (1 - e) := rfl

theorem idempotentCutGL_val_apply (e : Ad k) (he : e * e = e) (g : G k n) (a b : Fin n) :
    (idempotentCutGL e he g).val a b = e * g.val a b + (1 - e) * (1 : Matrix (Fin n) (Fin n) (Ad k)) a b := by
  simp [idempotentCutGL, idempotentCutMatrix]

theorem idempotentCutGL_inv_apply (e : Ad k) (he : e * e = e) (g : G k n) (a b : Fin n) :
    (idempotentCutGL e he g).inv a b = e * g.inv a b + (1 - e) * (1 : Matrix (Fin n) (Fin n) (Ad k)) a b := by
  change (idempotentCutMatrix e he g.inv) a b = _
  simp [idempotentCutMatrix]

theorem localComponent_val₃ (v : Pl k) (g : G k n) (a b : Fin n) : (gv v g).val a b = pv v (g.val a b) := rfl
theorem localComponent_inv₂ (v : Pl k) (g : G k n) (a b : Fin n) : (gv v g).inv a b = pv v (g.inv a b) := rfl
theorem archComponent_val (g : G k n) (a b : Fin n) : (glInfiniteComponent g).val a b = pinf (g.val a b) := rfl

theorem gv_kG_of_pv_eq_one (e : Ad k) (he : e * e = e) (v : Pl k) (hv : pv v e = 1) (g : G k n) : gv v (idempotentCutGL e he g) = gv v g := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [localComponent_val₃, localComponent_val₃, idempotentCutGL_val_apply]; simp [hv]

theorem gv_kG_of_pv_eq_zero (e : Ad k) (he : e * e = e) (v : Pl k) (hv : pv v e = 0) (g : G k n) : gv v (idempotentCutGL e he g) = 1 := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [localComponent_val₃, idempotentCutGL_val_apply]; simp only [map_add, map_mul, map_sub, map_one, hv, zero_mul, zero_add, sub_zero, one_mul]
  simp only [Units.val_one, one_apply]; split_ifs <;> simp

theorem ginf_kG_of_pinf_eq_one (e : Ad k) (he : e * e = e) (hv : pinf e = 1) (g : G k n) : glInfiniteComponent (idempotentCutGL e he g) = glInfiniteComponent g := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [archComponent_val, archComponent_val, idempotentCutGL_val_apply]; simp [hv]

theorem ginf_kG_of_pinf_eq_zero (e : Ad k) (he : e * e = e) (hv : pinf e = 0) (g : G k n) : glInfiniteComponent (idempotentCutGL e he g) = 1 := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [archComponent_val, idempotentCutGL_val_apply]; simp only [map_add, map_mul, map_sub, map_one, hv, zero_mul, zero_add, sub_zero, one_mul]
  simp only [Units.val_one, one_apply]; split_ifs <;> simp

theorem unipotent_idempotentCut (e : Ad k) (he : e * e = e) (y : G k n) (hy : Uni y) : Uni (idempotentCutGL e he y) := by
  intro a b hab
  rw [idempotentCutGL_val_apply, hy a b hab, one_apply]; split_ifs <;> ring

theorem idempotentCut_mem_box (e : Ad k) (h0 : pinf e = 1) (h1 : ∀ v, pv v e = 0 ∨ pv v e = 1) {C : ℝ} {x : Ad k} (hx : x ∈ box C)
    (d : Ad k) (hd : IsIntegralAdele₂ d) : e * x + (1 - e) * d ∈ box C := by
  refine ⟨by simpa [h0] using hx.1, fun v => ?_⟩
  rcases h1 v with h | h <;> simp [h, hx.2 v, hd v]

theorem itg_one_apply (a b : Fin n) : IsIntegralAdele₂ ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
  intro v; rw [one_apply]; split_ifs <;> simp

theorem kG_mem_Om (e : Ad k) (he : e * e = e) (h0 : pinf e = 1) (h1 : ∀ v, pv v e = 0 ∨ pv v e = 1) {C : ℝ} {o : G k n}
    (ho : o ∈ (BoundedEntriesSet₂ C : Set (G k n))) : idempotentCutGL e he o ∈ (BoundedEntriesSet₂ C : Set (G k n)) := fun a b =>
  ⟨by rw [idempotentCutGL_val_apply]; exact idempotentCut_mem_box e h0 h1 (ho a b).1 _ (itg_one_apply a b),
   by rw [idempotentCutGL_inv_apply]; exact idempotentCut_mem_box e h0 h1 (ho a b).2 _ (itg_one_apply a b)⟩

theorem kG_dg_eq_dg_idempotentCutUnits (e : Ad k) (he : e * e = e) (t : Fin n → (Ad k)ˣ) : idempotentCutGL e he (dg t) = dg (fun j => idempotentCutUnits e he (t j)) := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [idempotentCutGL_val_apply]
  by_cases h : a = b
  · subst h; simp [dg, idempotentCutUnits, idempotentCut_apply]
  · simp [dg, h]

theorem up_kG_comm (hm : MatApi (Ad k) (n + 1)) (e : Ad k) (he : e * e = e) (g : G k n) :
    up n.le_succ (idempotentCutGL e he g) = idempotentCutGL e he (up n.le_succ g) := by
  apply Units.ext; ext i j
  rw [up_val hm, idempotentCutGL_val_apply, up_val hm]
  split_ifs with h1 h2
  · rw [idempotentCutGL_val_apply]; simp [one_apply, Fin.ext_iff]
  · subst h2; simp [one_apply]
  · simp [one_apply, h2]
end selfDualEulerProduct_of_whittakerL1Bound
