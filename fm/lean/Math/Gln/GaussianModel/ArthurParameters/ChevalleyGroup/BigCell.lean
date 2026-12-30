import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Bruhat
import Mathlib.RingTheory.Localization.Away.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (ν : ι → ℤ) (f : R →+* S) {X Y : Matrix n n R} {g : GL n R} {F : Gauge ι R} {l l' : List C.Root}

def cut (b : n) (X : Matrix n n R) : Matrix n n R := of fun a c => if G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν then X a c else (1 : Matrix n n R) a c

def minor (X : Matrix n n R) : R := ∏ b, (G.cut ν b X).det

theorem map_minor (X) : f (G.minor ν X) = G.minor ν (X.map f) := by
  simp only [minor, map_prod, RingHom.map_det]
  congr! 2; ext; simp [cut, apply_ite f, one_apply]

@[simp] theorem minor_one : G.minor ν (1 : Matrix n n R) = 1 := Finset.prod_eq_one fun b _ => by convert det_one (n := n) (R := R); ext; simp [cut]

theorem fits_cut (h : G.Fits F (X - 1)) (b) : G.Fits F (G.cut ν b X - 1) := fun a c => by
  simp only [cut, Matrix.sub_apply, of_apply]; split_ifs; exacts [h a c, by simp]

theorem isUnit_minor (h : G.Fits F (X - 1)) (u : ∀ c ∈ F 0, IsUnit (1 + c)) : IsUnit (G.minor ν X) :=
  IsUnit.prod_univ_iff.2 fun b => by simpa using u _ (G.fits_cut ν h b).det

theorem isUnit_minor_U {ν'} (h : g ∈ G.U R ν') : IsUnit (G.minor ν g.1) := G.isUnit_minor ν h.2 (by simp)

theorem isUnit_minor_mul {u} (p : u ∈ G.U R (-ν)) (q : g ∈ G.P R ν) : IsUnit (G.minor ν (u * g).1) := IsUnit.prod_univ_iff.2 fun b => by
  have e : G.cut ν b (u * g).1 = G.cut ν b u.1 * G.cut ν b g.1 := by
    ext a c
    by_cases h : G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν <;> simp only [cut, of_apply, Units.val_mul, mul_apply, h, ↓reduceIte]
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs; exacts [rfl, by simp [((G.mem_U _).1 p).2.of_sub a d (by simp; omega)]]
    · rw [Finset.sum_eq_single a] <;> simp +contextual [h, one_apply_ne']
  have f : g.1 = (of fun a c => if G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν then (1 : Matrix n n R) a c else g a c) * G.cut ν b g.1 := by
    ext a c
    by_cases h : G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν <;> simp only [cut, of_apply, mul_apply, h, ↓reduceIte]
    · rw [Finset.sum_eq_single a] <;> simp +contextual [h, one_apply_ne']
    · refine congr($(mul_one g.1) a c).symm.trans (Finset.sum_congr rfl fun d _ => ?_)
      split_ifs; exacts [by simp [((G.mem_P_iff _).1 q).2 a d (by simp; omega)], rfl]
  rw [e, det_mul]
  exact (IsUnit.prod_univ_iff.1 (G.isUnit_minor_U ν p) b).mul (isUnit_of_mul_isUnit_right (congr(det $f).trans (det_mul _ _) ▸ isUnits_det_units g))

theorem eq_one_of_above (p : G.Above (-ν) 1 (X - 1)) (q : G.Above ν 0 X) : X = 1 := by
  ext a b
  by_cases h : (G.wt a - G.wt b) ⬝ᵥ ν < 0
  · rw [q a b h, one_apply_ne (by rintro rfl; simp at h)]
  · exact sub_eq_zero.1 (p a b (by rw [dotProduct_neg]; omega))

theorem eq_one_of_mem (p : g ∈ G.U R (-ν)) (q : g ∈ G.P R ν) : g = 1 :=
  Units.ext (G.eq_one_of_above ν ((G.mem_U _).1 p).2 ((G.mem_P_iff _).1 q).2)

theorem above_mul_sub (p : G.Above ν 1 (X - 1)) (q : G.Above ν 1 (Y - 1)) : G.Above ν 1 (X * Y - 1) := by
  convert p.add (p.of_sub.mul q) using 1; noncomm_ring

theorem exists_lower (h : IsUnit (G.minor ν g.1)) :
    ∃ v : GL n R, (∀ a b, v a b = (G.cut ν b g.1)⁻¹ a b) ∧ G.Above ν 0 v.1 ∧ G.Above (-ν) 1 ((g * v).1 - 1) := by
  let V := of fun a b => (G.cut ν b g.1)⁻¹ a b
  have e (a b : n) : ∑ c, G.cut ν b g.1 a c * V c b = _ := congr($(mul_nonsing_inv _ (IsUnit.prod_univ_iff.1 h b)) a b)
  have p : G.Above (-ν) 1 (g.1 * V - 1) := fun a b l => sub_eq_zero.2 <| by
    simpa only [cut, of_apply, show G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν by simp at l; omega, ↓reduceIte, mul_apply] using e a b
  have d := Fits.det (G := G) (F := .only (0 < · ⬝ᵥ -ν) fun _ _ => by simp only [add_dotProduct]; omega) (X := g.1 * V)
    (fun a b l => p a b (by dsimp only at l; omega)) (by simp)
  rw [det_mul, sub_eq_zero] at d
  refine ⟨.mk'' V (.of_mul_eq_one_right _ d), fun _ _ => rfl, fun a b l => show V a b = 0 from ?_, p⟩
  have ne : a ≠ b := by rintro rfl; simp at l
  simpa [cut, show ¬G.wt b ⬝ᵥ ν ≤ G.wt a ⬝ᵥ ν by simp at l; omega, one_apply, ne] using e a b

variable {ν}
theorem lower_unique {u p v : GL n R} (hu : u ∈ G.U R (-ν)) (hp : p ∈ G.P R ν) (q : G.Above ν 0 v.1) (r : G.Above (-ν) 1 ((u * p * v).1 - 1)) : p * v = 1 :=
  Units.ext (G.eq_one_of_above ν (by simpa only [← Units.val_mul, mul_assoc, inv_mul_cancel_left] using G.above_mul_sub _ ((G.mem_U _).1 (inv_mem hu)).2 r)
    (((G.mem_P_iff _).1 hp).2.mul q))

theorem gauss_rat (r : C.IsRegular ν) {g v} (m : g ∈ G.points ℚ) (p : G.Above ν 0 v.1) (q : G.Above (-ν) 1 ((g * v).1 - 1)) :
    g * v ∈ G.points ℚ ⊓ G.U ℚ (-ν) ∧ ∃ z, v * G.torus z ∈ G.points ℚ ⊓ G.U ℚ ν := by
  obtain ⟨u, hu, w, z, u', hu', rfl⟩ := G.peels_rat.bruhat r.neg r m
  have P (z) := mul_mem (G.torus_mem_P ν z) (G.U_le_P ν hu'.2)
  obtain rfl : w = 1 := r.eq_one <| sub_eq_zero.1 <| G.eq_zero_of_nonneg fun b => by
    have := (G.above_mul_sub _ ((G.mem_U _).1 (inv_mem hu).2).2 q).diag b
    simp only [← Units.val_mul, mul_assoc, inv_mul_cancel_left] at this
    obtain ⟨a, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne one_ne_zero)
    simpa [G.wt_lift w b a (left_ne_zero_of_mul ne)] using
      mt (((G.mem_P_iff _).1 (P z)).2.mul p le_rfl a b) (by simpa only [Units.val_mul, mul_assoc] using right_ne_zero_of_mul ne)
  obtain ⟨y, e⟩ := G.lift_one (R := ℚ)
  rw [e, mul_assoc u, ← map_mul, mul_assoc u] at q ⊢
  have := G.lower_unique hu.2 (P _) p q
  exact ⟨by rwa [mul_assoc, this, mul_one], y * z, by rw [eq_inv_of_mul_eq_one_right this, _root_.mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hu'⟩

theorem exists_torus_coords : ∃ m : ι → n → ℤ, ∀ (R : Type) [CommRing R] (z : ι → Rˣ) i, ∏ a, char (G.wt a) z ^ m i a = z i := by
  choose m e using fun i : ι => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (G.span_wt.ge (Submodule.mem_top (x := Pi.single i 1)))
  refine ⟨m, fun R _ z i => ?_⟩
  have := congr((charHom z $(e i)).toMul)
  simp only [map_sum, map_zsmul] at this
  exact this.trans (char_single z i)

theorem gauss_of_maps {J : Type} (f : J → R →+* ℚ) (inj : ∀ c, (∀ j, f j c = 0) → c = 0) (r : C.IsRegular ν) (nd : l.Nodup)
    (h : ∀ α, α ∈ l ↔ 0 < α.wt ⬝ᵥ ν) (m : ∀ j, GeneralLinearGroup.map (f j) g ∈ G.points ℚ) (u : IsUnit (G.minor ν g.1)) :
    ∃ u ∈ G.U R (-ν), ∃ z c, g = u * G.torus z * G.prod l c := by
  obtain ⟨v, -, p, q⟩ := G.exists_lower ν u
  choose low z up using fun j => G.gauss_rat r (v := .map (f j) v) (m j) (fun a b l => by simp [p a b l])
    fun a b l => by simpa [one_apply, mul_apply] using congr(f j $(q a b l))
  have diag (j a) : f j (v⁻¹ a a) = char (G.wt a) (z j) ∧ f j (v a a) * char (G.wt a) (z j) = 1 := by
    have d := ((G.mem_U ν).1 (inv_mem (up j)).2).2.diag a
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, Units.val_mul, coe_torus, diagonal_mul, map_inv, Units.inv_mul_eq_one] at d
    exact ⟨d.symm, by simpa [coe_torus] using ((G.mem_U ν).1 (up j).2).2.diag a⟩
  let d (a) : Rˣ := .mkOfMulEqOne (v⁻¹ a a) (v a a) (sub_eq_zero.1 (inj _ fun j => by rw [map_sub, map_mul, (diag j a).1, mul_comm, (diag j a).2]; simp))
  obtain ⟨y, e⟩ : ∃ y, ∀ j, GeneralLinearGroup.map (f j) (G.torus y) = G.torus (z j) := by
    obtain ⟨m, e⟩ := G.exists_torus_coords
    have (j a : _) : Units.map (f j : R →* ℚ) (d a) = char (G.wt a) (z j) := Units.ext (diag j a).1
    exact ⟨fun i => ∏ a, d a ^ m i a, by simp [map_torus, this, e]⟩
  obtain ⟨c, e₁⟩ := G.exists_prod_of_maps (-ν) (g := g * v) f inj (C.nodup_roots _) (C.mem_roots _) (by simpa only [map_mul])
  obtain ⟨c', e₂⟩ := G.exists_prod_of_maps ν (g := (v * G.torus y)⁻¹) f inj nd h (by simpa only [map_mul, map_inv, e, inv_mem_iff])
  exact ⟨_, G.prod_mem_U _ (fun α => (C.mem_roots (-ν) α).1) c, y, c', by simp [e₁, e₂, mul_assoc]⟩

theorem gauss_prod (r : C.IsRegular ν) (nd : l.Nodup) (h : ∀ α, α ∈ l ↔ 0 < α.wt ⬝ᵥ ν) (m : g ∈ G.scheme R) (u : IsUnit (G.minor ν g.1)) :
    ∃ u ∈ G.U R (-ν), ∃ z c, g = u * G.torus z * G.prod l c := by
  let δ := (generic n).det * G.minor ν (generic n)
  have unit {R : Type} [CommRing R] {g : GL n R} (u : IsUnit (G.minor ν g.1)) : IsUnit (ev g.1 δ) := by simpa [δ, RingHom.map_det, map_minor]
  let B := Localization.Away δ
  let J := {k : GL n ℚ // k ∈ G.points ℚ ∧ IsUnit (G.minor ν k.1)}
  let φ (j : J) : B →+* ℚ := IsLocalization.Away.lift δ (unit j.2.2)
  let K := ⨅ j, RingHom.ker (φ j)
  let ψ : B ⧸ K →+* R := Ideal.Quotient.lift K (IsLocalization.Away.lift δ (unit u)) fun b k => by
    obtain ⟨j, P, e⟩ := IsLocalization.Away.surj δ b
    have : ev g.1 (G.minor ν (generic n) * P) = 0 := G.mem_scheme.1 m _ fun s ms => (Int.castRingHom ℚ).injective_int <| by
      rw [map_ev, map_zero, map_mul, map_minor, map_generic, mul_eq_zero, or_iff_not_imp_left]
      intro ne
      let i : J := ⟨_, G.map_mem_points (Int.castRingHom ℚ) ms, Ne.isUnit ne⟩
      have := congr(φ i $e)
      rwa [map_mul, show φ i b = 0 from Ideal.mem_iInf.1 k i, zero_mul, IsLocalization.Away.lift_eq, eq_comm] at this
    rw [map_mul, map_minor, map_generic, u.mul_right_eq_zero] at this
    simpa [this, ((unit u).pow j).mul_left_eq_zero] using congr(IsLocalization.Away.lift δ (unit u) $e)
  let π := (Ideal.Quotient.mk K).comp (algebraMap (MvPolynomial (n × n) ℤ) B)
  have : IsUnit (π δ) := (IsLocalization.Away.algebraMap_isUnit (S := B) δ).map (Ideal.Quotient.mk K)
  rw [map_mul, IsUnit.mul_iff, RingHom.map_det, map_minor] at this
  obtain ⟨v, p, z, c, e⟩ := G.gauss_of_maps (g := .mk'' ((generic n).map π) this.1)
    (fun j : J => Ideal.Quotient.lift K (φ j) fun b k => Ideal.mem_iInf.1 k j)
    (Ideal.Quotient.mk_surjective.forall.2 fun b k => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_iInf.2 k)) r nd h
    (fun j => by convert j.2.1; ext a b; exact (IsLocalization.Away.lift_eq δ (unit j.2.2) _).trans (ev_X _ _)) this.2
  have := congr(GeneralLinearGroup.map ψ $e)
  rw [map_mul, map_mul, map_torus, map_prod'] at this
  exact ⟨_, G.map_mem_U _ ψ p, _, _, .trans (by ext a b; exact ((IsLocalization.Away.lift_eq (S := B) δ (unit u) _).trans (ev_X _ (a, b))).symm) this⟩

theorem gauss (r : C.IsRegular ν) (m : g ∈ G.scheme R) (u : IsUnit (G.minor ν g.1)) :
    ∃ u ∈ G.U R (-ν), ∃ z, ∃ u' ∈ G.U R ν, g = u * G.torus z * u' :=
  have ⟨u, p, z, c, e⟩ := G.gauss_prod r (C.nodup_roots ν) (C.mem_roots ν) m u
  ⟨u, p, z, _, G.prod_mem_U _ (fun α => (C.mem_roots ν α).1) c, e⟩

theorem torus_mem_of_mul {z u} (p : u ∈ G.U R ν) (h : G.torus z * u ∈ G.group F) : G.torus z ∈ G.group F :=
  G.torus_mem_group fun a => by simpa [coe_torus, ((G.mem_U ν).1 p).2.diag a] using h.2 a a

theorem factor (r : C.IsRegular ν) (small : ∀ c ∈ F 0, ∃ d ∈ F.order 0, (1 + c) * d = 1) (m : g ∈ G.group F) :
    ∃ u ∈ G.U R (-ν) ⊓ G.group F, ∃ z, G.torus z ∈ G.group F ∧ ∃ u' ∈ G.U R ν ⊓ G.group F, g = u * G.torus z * u' := by
  have unit := G.isUnit_minor ν m.2 fun c h => have ⟨d, _, e⟩ := small c h; .of_mul_eq_one d e
  obtain ⟨v, e, p, q⟩ := G.exists_lower ν unit
  obtain ⟨u, hu, z, u', hu', f⟩ := G.gauss r m.1 unit
  have P := mul_mem (G.torus_mem_P ν z) (G.U_le_P ν hu')
  obtain rfl := eq_inv_of_mul_eq_one_right (G.lower_unique hu P p (by rwa [← mul_assoc, ← f]))
  have k : G.torus z * u' ∈ G.group F := inv_mem_iff.1 ⟨(inv_mem P).1, fun a b => by
    have fit := G.fits_cut ν m.2 b
    obtain ⟨d, k, f⟩ := small _ fit.det
    have w := IsUnit.prod_univ_iff.1 unit b
    rw [Matrix.sub_apply, e]
    exact Fits.inv (g := GeneralLinearGroup.mk'' _ w) fit (by convert k; exact w.mul_left_cancel ((Ring.mul_inverse_cancel _ w).trans (by simpa using f.symm))) a b⟩
  have t := G.torus_mem_of_mul hu' k
  exact ⟨u, ⟨hu, (mul_mem_cancel_right k).1 (by rwa [← mul_assoc, ← f])⟩, z, t, u', ⟨hu', (mul_mem_cancel_left t).1 k⟩, f⟩

variable (ν)
theorem mem_P (r : C.IsRegular ν) {g} : g ∈ G.P R ν ↔ ∃ u ∈ G.U R ν, ∃ z, g = u * G.torus z := by
  refine ⟨fun m => ?_, fun ⟨u, p, z, e⟩ => e ▸ mul_mem (G.U_le_P ν p) (G.torus_mem_P ν z)⟩
  obtain ⟨u, p, z, u', q, rfl⟩ := G.gauss r m.1 (by simpa using G.isUnit_minor_mul ν (one_mem _) m)
  rw [mul_mem_cancel_right (G.U_le_P ν q), mul_mem_cancel_right (G.torus_mem_P ν z)] at m
  exact ⟨_, G.conj_mem_U ν (G.torus_mem_P ν z) q, z, by simp [G.eq_one_of_mem ν p m]⟩

theorem exists_regular : ∃ ν', C.IsRegular ν' ∧ G.U R ν ≤ G.U R ν' ∧ ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → 0 < α.wt ⬝ᵥ ν' := by
  obtain ⟨M, h⟩ := Finite.exists_le (Sum.elim (fun α : C.Root => |α.wt ⬝ᵥ C.reg|) fun p : n × n => |(G.wt p.1 - G.wt p.2) ⬝ᵥ C.reg|)
  have key {μ} (h : |μ ⬝ᵥ C.reg| ≤ M) (p : 0 < μ ⬝ᵥ ν) : 0 < μ ⬝ᵥ ((M + 1) • ν + C.reg) := by
    rw [abs_le] at h; simp; nlinarith
  refine ⟨(M + 1) • ν + C.reg, fun α => ?_, fun g m => ⟨m.1, fun a b no => m.2 a b (mt (key (h (.inr (a, b)))) no)⟩, fun α => key (h (.inl α))⟩
  obtain l | e | l := lt_trichotomy (α.wt ⬝ᵥ ν) 0
  · simpa only [Root.neg_wt, neg_dotProduct, neg_ne_zero] using (key (h (.inl (-α))) (by simpa)).ne'
  · simpa [e] using C.isRegular_reg α
  · exact (key (h (.inl α)) l).ne'

theorem exists_prod {l : List C.Root} (nd : l.Nodup) (h : ∀ α, α ∈ l ↔ 0 < α.wt ⬝ᵥ ν) {g} (m : g ∈ G.U R ν) : ∃ c, G.prod l c = g := by
  obtain ⟨ν', r, le, pos⟩ := G.exists_regular (R := R) ν
  let k := (C.roots ν').filter (· ∉ l)
  have nd' : (l ++ k).Nodup := nd.append ((C.nodup_roots _).filter _) (by simp +contextual [k, List.Disjoint])
  have h' (α) : α ∈ l ++ k ↔ 0 < α.wt ⬝ᵥ ν' := by have := pos α; simp [k, h]; omega
  obtain ⟨u, p, z, c, rfl⟩ := G.gauss_prod r nd' h' m.1 (G.isUnit_minor_U ν' m)
  have q := G.prod_mem_U ν' (fun α => (h' α).1) c
  obtain rfl := G.eq_one_of_mem ν' p <|
    (mul_mem_cancel_right (G.torus_mem_P ν' z)).1 ((mul_mem_cancel_right (G.U_le_P ν' q)).1 (G.U_le_P _ (le m)))
  rw [one_mul] at m ⊢
  have t := G.eq_one_of_mem (-ν) (by rw [neg_neg]; exact G.torus_mem_of_mul q m) (G.torus_mem_P _ z)
  rw [t, one_mul] at m ⊢
  have : G.prod k c = 1 := G.prod_mem (H := ⊥) fun α a => by
    simp [(G.prod_mem_group ν' nd' fun α => (h' α).1).1 m α (by simp [a]) (by simp [k, h] at a; simpa using a.2)]
  exact ⟨c, by simpa [prod] using this⟩

theorem U_le {H : Subgroup (GL n R)} (h : ∀ α, 0 < α.wt ⬝ᵥ ν → ∀ c, G.x α c ∈ H) : G.U R ν ≤ H := fun _ m =>
  have ⟨_, e⟩ := G.exists_prod ν (C.nodup_roots ν) (C.mem_roots ν) m
  e ▸ G.prod_mem fun α m => h α ((C.mem_roots ν α).1 m) _

theorem U_inf_le {H : Subgroup (GL n R)} (h : ∀ α, 0 < α.wt ⬝ᵥ ν → ∀ c ∈ F α.wt, G.x α c ∈ H) : G.U R ν ⊓ G.group F ≤ H := fun g m => by
  obtain ⟨c, rfl⟩ := G.exists_prod ν (C.nodup_roots ν) (C.mem_roots ν) m.1
  have pos (α) := (C.mem_roots ν α).1
  exact G.prod_mem fun α a => h α (pos α a) _ ((G.prod_mem_group ν (C.nodup_roots ν) pos).1 m.2 α a)

theorem U_le_points : G.U R ν ≤ G.points R := G.U_le ν fun α _ => G.x_mem α
theorem peels : G.Peels R := fun ν _ m => G.exists_prod ν (C.nodup_roots ν) (C.mem_roots ν) m.2

theorem group_le (small : ∀ c ∈ F 0, ∃ d ∈ F.order 0, (1 + c) * d = 1) {H : Subgroup (GL n R)} (t : ∀ z, G.torus z ∈ G.group F → G.torus z ∈ H)
    (x : ∀ α, ∀ c ∈ F α.wt, G.x α c ∈ H) : G.group F ≤ H := fun g m => by
  obtain ⟨u, p, z, k, u', q, rfl⟩ := G.factor C.isRegular_reg small m
  exact mul_mem (mul_mem (G.U_inf_le _ (fun α _ => x α) p) (t z k)) (G.U_inf_le _ (fun α _ => x α) q)

theorem bruhat {k : Type} [Field k] {ν ν'} (r : C.IsRegular ν) (r' : C.IsRegular ν') {g} (m : g ∈ G.points k) :
    ∃ u ∈ G.U k ν, ∃ w z, ∃ u' ∈ G.U k ν', g = u * G.lift w * G.torus z * u' :=
  have ⟨u, p, w, z, u', q, e⟩ := G.peels.bruhat r r' m; ⟨u, p.2, w, z, u', q.2, e⟩

end ArthurParameters.Chevalley
