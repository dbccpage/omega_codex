import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped MatrixGroups Matrix

namespace LarsenPink
variable {m l : ℕ} {k : Type} [Field k]

def dg (y : Fin m → k) (h : ∀ i, y i ≠ 0) : GL (Fin m) k :=
  ⟨Matrix.diagonal y, Matrix.diagonal fun i => (y i)⁻¹, by simp [h], by simp [h]⟩

theorem diagGL_val (y : Fin m → k) (h : ∀ i, y i ≠ 0) : (dg y h).val = Matrix.diagonal y := rfl

theorem monomial_diagGL (y : Fin m → k) (h : ∀ i, y i ≠ 0) : Mono (dg y h) 1 :=
  fun _ _ hij => Matrix.diagonal_apply_ne _ hij

theorem Mono.eq_diag {d : GL (Fin m) k} (h : Mono d 1) :
    d.val = Matrix.diagonal fun i => d.val i i := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]

theorem Mono.ne_zero {d : GL (Fin m) k} (h : Mono d 1) (i : Fin m) : d.val i i ≠ 0 := by
  have := d.det_ne_zero
  rw [h.eq_diag, Matrix.det_diagonal] at this
  exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ i)

theorem ex_unitary [IsAlgClosed k] [CharP k l] (hl : l.Prime) (f : ℕ) (hf : 0 < f) :
    ∃ z : k, (z ^ l ^ f) ^ l ^ f = z ∧ z ^ l ^ f ≠ z := by
  have := Fact.mk hl
  have hq : 1 < l ^ f := Nat.one_lt_pow hf.ne' hl.one_lt
  have : NeZero ((l ^ f + 1 : ℕ) : k) := ⟨by simp [hf.ne']⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (l ^ f + 1)
  have h1 := hz.pow_eq_one
  rw [pow_succ] at h1
  have h2 : z ^ l ^ f = z⁻¹ := eq_inv_of_mul_eq_one_left h1
  refine ⟨z, by rw [h2, inv_pow, h2, inv_inv], fun h => ?_⟩
  rw [h, ← pow_two] at h1
  have := Nat.le_of_dvd two_pos (hz.dvd_of_pow_eq_one 2 h1)
  omega

theorem lang_uni [IsAlgClosed k] [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c)
    (f : ℕ) (hf : 0 < f) (F' : GL (Fin m) k →* GL (Fin m) k)
    (hF : ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) (X : GL (Fin m) k) :
    ∃ Y, X = Y * (F' Y)⁻¹ := by
  have := Fact.mk hl
  have h1 : ∀ g, (F' g)⁻¹.val = (g.val.map (· ^ l ^ f))ᵀ := fun g => by
    rw [← map_inv, hF, inv_inv]
  have h2 : ∀ g, (F' (F' g)).val = g.val.map (· ^ l ^ (f + f)) := fun g => by
    rw [hF, h1]
    ext i j
    simp [pow_add, pow_mul]
  obtain ⟨Z, hZ⟩ := lang_lin hl ho (f + f) (by omega) (X * F' X)
  have hZ' : X * F' X * F' (F' Z) = Z := Units.ext (by rw [Units.val_mul, h2, hZ])
  set X' := Z⁻¹ * X * F' Z with hX'
  have h3 : X' = (F' X')⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, hX', map_mul, map_mul, map_inv]
    calc _ = Z⁻¹ * (X * F' X * F' (F' Z)) := by group
      _ = 1 := by rw [hZ', inv_mul_cancel]
  have h4 : ∀ i j, X'.val j i = X'.val i j ^ l ^ f := fun i j => by
    conv_lhs => rw [h3, h1]
    rfl
  let φ := iterateFrobenius k l f
  let K : Subfield k := (φ.comp φ).eqLocusField (RingHom.id k)
  have hK : ∀ x, x ∈ K ↔ (x ^ l ^ f) ^ l ^ f = x := fun x => Iff.rfl
  let c : K →+* K := (φ.comp K.subtype).codRestrict K fun x => congrArg φ x.2
  obtain ⟨z, hz, hz'⟩ := ex_unitary (k := k) hl f hf
  obtain ⟨P, hP⟩ := herm_mat c (fun x => Subtype.ext x.2) ⟨z, hz⟩
    (fun h => hz' (congrArg Subtype.val h))
    (Matrix.of fun i j => (⟨X'.val i j, by rw [hK, ← h4, ← h4]⟩ : K))
    (fun i j => Subtype.ext (h4 i j))
  let P' : GL (Fin m) k := Matrix.GeneralLinearGroup.map K.subtype P
  have hP' : F' (F' P') = P' := Units.ext (by
    rw [h2]
    ext i j
    simp only [Matrix.map_apply, pow_add, pow_mul]
    exact (P.val i j).2)
  have hD : Mono ((F' P')⁻¹ * X' * P') 1 := fun i j hij => by
    have := congrArg K.subtype (hP i j hij)
    rw [Units.val_mul, Units.val_mul, h1]
    simp only [Matrix.mul_apply, map_sum, map_mul, map_zero] at this ⊢
    exact this
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (((F' P')⁻¹ * X' * P').val i i)
    (n := l ^ f + 1) (by omega)
  have hy0 : ∀ i, y i ≠ 0 := fun i h => hD.ne_zero i (by rw [← hy, h]; simp)
  have hE : dg y hy0 * (F' (dg y hy0))⁻¹ = (F' P')⁻¹ * X' * P' := Units.ext (by
    rw [hD.eq_diag, Units.val_mul, h1, diagGL_val,
      Matrix.diagonal_map (by simp [hl.ne_zero]), Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    simp only [← hy, pow_succ'])
  refine ⟨Z * F' P' * dg y hy0, ?_⟩
  rw [map_mul, map_mul, hP']
  calc X = Z * F' P' * ((F' P')⁻¹ * X' * P') * P'⁻¹ * (F' Z)⁻¹ := by rw [hX']; group
    _ = _ := by rw [← hE]; group

theorem lang : Lang := by
  intro m l f k _ _ _ F' hl hf ho hF X
  rcases hF with hF | hF
  · obtain ⟨Y, hY⟩ := lang_lin hl ho f hf X
    exact ⟨Y, eq_mul_inv_of_mul_eq (Units.ext (by rw [Units.val_mul, hF, hY]))⟩
  · exact lang_uni hl ho f hf F' hF X

end LarsenPink
end
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k]

def tv (i j : Fin m) (a : k) : GL (Fin m) k :=
  if h : i = j then 1 else ⟨Matrix.transvection i j a, Matrix.transvection i j (-a),
    by simp [Matrix.transvection_mul_transvection_same _ _ h],
    by simp [Matrix.transvection_mul_transvection_same _ _ h]⟩

variable {i j : Fin m}

theorem tv_val_eq_transvection (h : i ≠ j) (a : k) : (tv i j a).val = Matrix.transvection i j a := by
  simp [tv, h]

theorem transvection_val (h : i ≠ j) (a : k) : (tv i j a).val = 1 + Matrix.single i j a := tv_val_eq_transvection h a

theorem transvection_apply₂ (h : i ≠ j) (a : k) (x y : Fin m) :
    (tv i j a).val x y = (if x = y then 1 else 0) + if i = x ∧ j = y then a else 0 := by
  simp [transvection_val h, Matrix.one_apply, Matrix.single_apply]

theorem transvection_add₂ (h : i ≠ j) (a b : k) : tv i j (a + b) = tv i j a * tv i j b :=
  Units.ext (by simp [tv_val_eq_transvection h, Matrix.transvection_mul_transvection_same _ _ h])

theorem transvection_zero₂ (h : i ≠ j) : tv i j (0 : k) = 1 := Units.ext (by simp [tv_val_eq_transvection h])

theorem transvection_inv₂ (h : i ≠ j) (a : k) : (tv i j a)⁻¹ = tv i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← transvection_add₂ h, add_neg_cancel, transvection_zero₂ h])

theorem transvection_pow₂ (h : i ≠ j) (a : k) (n : ℕ) : tv i j a ^ n = tv i j (n * a) := by
  induction n with
  | zero => simp [transvection_zero₂ h]
  | succ n ih => rw [pow_succ, ih, ← transvection_add₂ h]; congr 1; push_cast; ring

theorem tv_pow_char_eq_one [CharP k l] (h : i ≠ j) (a : k) : tv i j a ^ l = 1 := by
  simp [transvection_pow₂ h, transvection_zero₂ h]

theorem transvection_mul_comm_formula {u : Fin m} (h : i ≠ j) (h' : j ≠ u) (h'' : i ≠ u) (a b : k) :
    tv i j a * tv j u b = tv i u (a * b) * (tv j u b * tv i j a) := Units.ext (by
  simp [transvection_val h, transvection_val h', transvection_val h'', mul_add, add_mul, h'.symm, h''.symm]
  abel)

theorem mk_eq_iff {g h : GL (Fin m) k} : mk g = mk h ↔ ∃ c : k, c ≠ 0 ∧ h.val = c • g.val := by
  rw [mk_eq_mk_iff]
  have e : ∀ c : k, g.val * Matrix.scalar (Fin m) c = c • g.val := fun c => by
    ext a b; simp [Matrix.scalar_apply, mul_comm]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.ne_zero, e u⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, Units.ext ((e c).trans h.symm)⟩

theorem smul_pow_one {g h : GL (Fin m) k} (i : Fin m) {c : k} (e : h.val = c • g.val) {n : ℕ}
    (hg : g ^ n = 1) (hh : h ^ n = 1) : c ^ n = 1 := by
  have := congrArg Units.val hh
  rw [Units.val_pow_eq_pow_val, e, smul_pow, ← Units.val_pow_eq_pow_val, hg] at this
  simpa using congrFun (congrFun this i) i

theorem char_root [CharP k l] (hl : l.Prime) {c : k} (h : c ^ l = 1) : c = 1 := by
  have := Fact.mk hl
  exact frobenius_inj k l (by simpa [frobenius_def] using h)

theorem uni_uniq [CharP k l] (hl : l.Prime) (i : Fin m) {g h : GL (Fin m) k} (hg : g ^ l = 1)
    (hh : h ^ l = 1) (e : mk g = mk h) : g = h := by
  obtain ⟨c, -, e⟩ := mk_eq_iff.1 e
  rw [char_root hl (smul_pow_one i e hg hh), one_smul] at e
  exact Units.ext e.symm

theorem uni_lift [IsAlgClosed k] (hl : l.Prime) (x : PGL(Fin m, k)) (hx : x ^ l = 1) :
    ∃ g : GL (Fin m) k, g ^ l = 1 ∧ mk g = x := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [← map_pow, ← map_one mk, mk_eq_mk_iff] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u.val hl.pos
  have h0 : y ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by rw [← hy, zero_pow hl.ne_zero])
  have hu' : Units.mk0 y h0 ^ l = u := Units.ext (by simpa using hy)
  refine ⟨g * .scalar _ (Units.mk0 y h0), ?_, by rw [map_mul, mk_scalar, mul_one]⟩
  rw [Commute.mul_pow, ← map_pow, hu', hu]
  exact Units.ext (Matrix.scalar_commute y (fun _ => mul_comm _ _) _).symm

theorem comm_lift [CharP k l] (hl : l.Prime) (i : Fin m) {u : GL (Fin m) k} (hu : u ^ l = 1)
    (d : GL (Fin m) k) : mk d * mk u = mk u * mk d ↔ d * u = u * d := by
  refine ⟨fun h => ?_, fun h => by rw [← map_mul, h, map_mul]⟩
  rw [← mul_inv_eq_iff_eq_mul]
  refine uni_uniq hl i (by rw [conj_pow, hu]; simp) hu ?_
  rw [map_mul, map_mul, h, map_inv, mul_inv_cancel_right]

theorem diag_comm {d : GL (Fin m) k} (hd : Mono d 1) (u : GL (Fin m) k) :
    d * u = u * d ↔ ∀ a b, u.val a b ≠ 0 → d.val a a = d.val b b := by
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, hd.eq_diag, ← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
  refine forall₂_congr fun a b => ?_
  rw [mul_comm (u.val a b), mul_eq_mul_right_iff]
  tauto

theorem eq_of_mk_transvection_eq {a b : Fin m} (h : i ≠ j) (h' : a ≠ b) {x y : k} (hx : x ≠ 0)
    (e : mk (tv i j x) = mk (tv a b y)) : i = a ∧ j = b ∧ x = y := by
  obtain ⟨c, -, e⟩ := mk_eq_iff.1 e
  have e1 := congrFun (congrFun e i) i
  have e2 := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, transvection_apply₂ h, transvection_apply₂ h', smul_eq_mul] at e1 e2
  rw [if_neg (c := a = i ∧ b = i) (by grind), if_neg (c := True ∧ j = i) (by grind)] at e1
  grind

theorem eq_zero_of_mk_tv_eq_one (h : i ≠ j) {x : k} (e : mk (tv i j x) = 1) : x = 0 := by
  by_contra hx
  exact hx (eq_of_mk_transvection_eq h h hx (y := 0) (by rw [e, transvection_zero₂ h, map_one])).2.2

theorem diag_conj_transvection {d : GL (Fin m) k} (hd : Mono d 1) (h : i ≠ j) (x : k) :
    d * tv i j x * d⁻¹ = tv i j (d.val i i * x / d.val j j) := by
  rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul, hd.eq_diag]
  ext a b
  have := hd.ne_zero j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, transvection_apply₂ h]
  split_ifs with h1 h2 h2
  · grind
  · simp [h1]
  · obtain ⟨rfl, rfl⟩ := h2; field_simp; ring
  · simp

theorem diag_comm_transvection_iff {d : GL (Fin m) k} (hd : Mono d 1) (h : i ≠ j) {x : k} (hx : x ≠ 0) :
    d * tv i j x = tv i j x * d ↔ d.val i i = d.val j j := by
  rw [diag_comm hd]
  refine ⟨fun H => H i j (by simp [transvection_apply₂ h, h, hx]), fun H a b hab => ?_⟩
  rw [transvection_apply₂ h] at hab
  grind

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Polynomial

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k] {i j : Fin m}

theorem reg_conj (A M B : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    ∃ b ∈ Reg m k, ∀ g : GL (Fin m) k, b (mk g) = (A * (g.val * M * g⁻¹.val) * B) i j := by
  let s := Function.surjInv (mk_surjective (n := Fin m) (R := k))
  have e : ∀ g : GL (Fin m) k, (s (mk g)).val * M * (s (mk g))⁻¹.val = g.val * M * g⁻¹.val := by
    intro g
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 (Function.surjInv_eq mk_surjective (mk g)).symm
    have h : (Matrix.GeneralLinearGroup.scalar (Fin m) u).val * M =
        M * (Matrix.GeneralLinearGroup.scalar (Fin m) u).val :=
      Matrix.scalar_commute u.val (fun _ => mul_comm _ _) _
    simp only [s]
    rw [← hu, mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc g.val, h, mul_assoc,
      mul_assoc, Units.mul_inv_cancel_left, mul_assoc]
  refine ⟨fun x => (A * ((s x).val * M * (s x)⁻¹.val) * B) i j, ⟨(A.map MvPolynomial.C *
    (Matrix.mvPolynomialX _ _ k * M.map MvPolynomial.C * (Matrix.mvPolynomialX _ _ k).adjugate) *
      B.map MvPolynomial.C : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) k)) i j, 1,
      fun g => ?_⟩, fun g => by simp only [e]⟩
  let φ : MvPolynomial (Fin m × Fin m) k →ₐ[k] k := MvPolynomial.aeval fun ij => g.val ij.1 ij.2
  have h1 : ∀ N : Matrix (Fin m) (Fin m) k, φ.mapMatrix (N.map MvPolynomial.C) = N := fun N => by
    ext; simp [φ]
  have h2 : φ.mapMatrix (Matrix.mvPolynomialX _ _ k) = g.val := by
    ext; simp [φ]
  have h3 : g.val.adjugate = g.val.det • g⁻¹.val := by
    rw [← Units.inv_mul_cancel_left g g.val.adjugate, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  show _ = φ.mapMatrix _ i j
  simp only [e, map_mul, h1, h2, AlgHom.map_adjugate, h3, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, pow_one, mul_comm]

theorem reg_sep {x y : PGL(Fin m, k)} (h : ∀ a ∈ Reg m k, a x = a y) : x = y := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  obtain ⟨g', rfl⟩ := mk_surjective y
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, mk_eq_one, Subgroup.mem_center_iff]
  intro z
  have : g * z * g⁻¹ = g' * z * g'⁻¹ := by
    ext a b
    obtain ⟨c, hc, e⟩ := reg_conj 1 z.val 1 a b
    have := h c hc
    rw [e, e] at this
    simpa only [one_mul, mul_one, Units.val_mul] using this
  calc z * (g⁻¹ * g') = g⁻¹ * (g * z * g⁻¹) * g' := by group
    _ = _ := by rw [this]; group

theorem exists_poly_regular_transvection (h : i ≠ j) {a : PGL(Fin m, k) → k} (ha : a ∈ Reg m k) :
    ∃ p : k[X], ∀ t, a (mk (tv i j t)) = p.eval t := by
  obtain ⟨P, e, hP⟩ := ha
  refine ⟨MvPolynomial.aeval (fun uv => (if uv.1 = uv.2 then 1 else 0) +
    if i = uv.1 ∧ j = uv.2 then X else 0) P, fun t => ?_⟩
  have := hP (tv i j t)
  rw [show (tv i j t).val.det = 1 by rw [tv_val_eq_transvection h, Matrix.det_transvection_of_ne _ _ h],
    one_pow, mul_one] at this
  rw [this, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, ev]
  congr 2
  ext uv
  rw [transvection_apply₂ h]
  split_ifs <;> simp

theorem reg_coord (h : i ≠ j) (X : GL (Fin m) k) :
    ∃ b ∈ Reg m k, ∀ s, b (mk (X * tv i j s * X⁻¹)) = s := by
  obtain ⟨b, hb, e⟩ := reg_conj X⁻¹.val (X.val * Matrix.single j j 1 * X⁻¹.val) X.val i j
  refine ⟨b, hb, fun s => ?_⟩
  rw [e]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left,
    Units.inv_mul, mul_one, transvection_inv₂ h, transvection_val h]
  simp [mul_add, add_mul, h, h.symm]

theorem poly_aut [IsAlgClosed k] [CharP k l] (hl : l.Prime) (σ : k ≃+* k) (p : k[X])
    (h : ∀ t, σ t = p.eval t) : ∃ f, ∀ t, σ t = t ^ l ^ f := by
  have hp : p ≠ 0 := fun e => by simpa [e] using h 1
  obtain ⟨q, hq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  generalize rootMultiplicity 0 p = n at hq
  have h1 : ∀ t, σ t = t ^ n * q.eval t := fun t => by rw [h, hq]; simp
  have hd : q.degree = 0 := by
    by_contra hd
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hd
    have : x = 0 := by simpa [hx.eq_zero] using h1 x
    exact hq' (dvd_iff_isRoot.2 (this ▸ hx))
  rw [eq_C_of_degree_eq_zero hd] at h1
  simp only [eval_C] at h1
  have h2 := h1 1
  rw [map_one, one_pow, one_mul] at h2
  simp only [← h2, mul_one] at h1
  have hn : n ≠ 0 := by
    rintro rfl
    simpa using h1 0
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (p := l) (fun {r} hr hrn => ?_) ▸ h1⟩
  by_contra hrl
  have : NeZero (r : k) := ⟨fun e =>
    hrl ((Nat.prime_dvd_prime_iff_eq hl hr).1 ((CharP.cast_eq_zero_iff k l r).1 e)).symm⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k r
  have := h1 z
  rw [(hz.pow_eq_one_iff_dvd n).2 hrn] at this
  exact hz.ne_one hr.one_lt (by simpa using this)

theorem span_eq {F : PGL(Fin m, k) → PGL(Fin m, k)} (hF : IsStdFrob F) {x y : PGL(Fin m, k)} :
    ∃ (q : ℕ) (A₀ : Set (PGL(Fin m, k) → k)), 1 < q ∧ A₀ ⊆ Reg m k ∧
      Function.Injective (fun c : k => c ^ q) ∧ (∀ a ∈ A₀, ∀ g, a (F g) = a g ^ q) ∧
      ((∀ a ∈ A₀, a x = a y) → x = y) := by
  obtain ⟨p, r, A₀, hp, hc, hr, hs, h⟩ := hF
  have := Fact.mk hp
  refine ⟨p ^ r, A₀, Nat.one_lt_pow hr.ne' hp.one_lt, hs ▸ Submodule.subset_span,
    (iterateFrobenius k p r).injective, h, fun e => reg_sep fun a ha => ?_⟩
  rw [← hs] at ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact e a ha
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

theorem std_inj {F : PGL(Fin m, k) → PGL(Fin m, k)} (hF : IsStdFrob F) : Function.Injective F := by
  intro x y e
  obtain ⟨q, A₀, -, -, hi, h, hs⟩ := span_eq hF (x := x) (y := y)
  exact hs fun a ha => hi (by simp only [← h a ha, e])

theorem std_ne_id [Infinite k] {F : PGL(Fin m, k) → PGL(Fin m, k)} (hF : IsStdFrob F) (h : i ≠ j)
    (N : ℕ) (hN : 0 < N) (e : ∀ x, F^[N] x = x) : False := by
  obtain ⟨q, A₀, hq, hA, -, h1, hs⟩ := span_eq hF (x := mk (tv i j 1)) (y := mk (tv i j 0))
  refine one_ne_zero (eq_of_mk_transvection_eq h h one_ne_zero (hs fun a ha => ?_)).2.2
  have h2 : ∀ s g, a (F^[s] g) = a g ^ q ^ s := fun s g => by
    induction s with
    | zero => simp
    | succ s ih => rw [Function.iterate_succ_apply', h1 a ha, ih, pow_succ, pow_mul]
  obtain ⟨p, hp⟩ := exists_poly_regular_transvection h (hA ha)
  have h3 : p ^ q ^ N = p := Polynomial.funext fun t => by rw [eval_pow, ← hp, ← h2, e]
  have h4 := congrArg natDegree h3
  have := Nat.one_lt_pow hN.ne' hq
  rw [natDegree_pow] at h4
  rw [hp, hp, eq_C_of_natDegree_eq_zero (p := p) (by nlinarith), eval_C, eval_C]

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Polynomial

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k] {i j : Fin m}

def inverseTranspose₅ : GL (Fin m) k →* GL (Fin m) k where
  toFun g := ⟨g⁻¹.valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem inverseTranspose_val₄ (g : GL (Fin m) k) : (inverseTranspose₅ g).val = g⁻¹.valᵀ := rfl

theorem inverseTranspose_inverseTranspose (g : GL (Fin m) k) : inverseTranspose₅ (inverseTranspose₅ g) = g := Units.ext rfl

theorem inverseTranspose_transvection (h : i ≠ j) (a : k) : inverseTranspose₅ (tv i j a) = tv j i (-a) := Units.ext (by
  rw [inverseTranspose_val₄, transvection_inv₂ h, transvection_val h, transvection_val h.symm]
  simp)

theorem transvection_val_map (h : i ≠ j) (σ : k →+* k) (a : k) :
    (tv i j (σ a)).val = (tv i j a).val.map σ := by
  ext x y
  simp only [Matrix.map_apply, transvection_apply₂ h]
  split_ifs <;> simp

theorem mk_commute_iff_mono_one {x : GL (Fin m) k} {t : ℕ} (i : Fin m) (ht : t.Prime) (hm : m < t) (h1 : x ^ t = 1)
    (h2 : Mono x 1) (h3 : Function.Injective fun i => x.val i i) (g : GL (Fin m) k) :
    mk x * mk g = mk g * mk x ↔ Mono g 1 := by
  constructor
  · intro h
    obtain ⟨c, -, e⟩ := mk_eq_iff.1 (show mk x = mk (g * x * g⁻¹) by
      rw [map_mul, map_mul, ← h, map_inv, mul_inv_cancel_right])
    have e1 := smul_pow_one i e h1 (by rw [conj_pow, h1]; simp)
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_smul, Units.val_mul, Units.val_mul, Matrix.det_units_conj, Fintype.card_fin,
      right_eq_mul₀ x.det_ne_zero] at e2
    have e3 : c = 1 := (pow_eq_one_iff_of_coprime ((Nat.coprime_of_lt_prime i.pos.ne' hm ht))).1
      ⟨e1, e2⟩
    rw [e3, one_smul, ← Units.ext_iff, mul_inv_eq_iff_eq_mul, eq_comm, diag_comm h2] at e
    intro a b hab
    by_contra hn
    exact hab (h3 (e a b hn))
  · intro h
    rw [← map_mul, ← map_mul, (diag_comm h2 g).2 fun a b hab => ?_]
    rw [show a = b from by_contra fun hn => hab (h a b hn)]

theorem iso_poly {F : PGL(Fin m, k) →* PGL(Fin m, k)} (hF : IsIsogeny F) {u v : Fin m} (h : i ≠ j)
    (h' : u ≠ v) (X : GL (Fin m) k) (s : k → k)
    (e : ∀ a, F (mk (tv i j a)) = mk (X * tv u v (s a) * X⁻¹)) :
    ∃ p : k[X], ∀ t, s t = p.eval t := by
  obtain ⟨b, hb, e'⟩ := reg_coord h' X
  obtain ⟨p, hp⟩ := exists_poly_regular_transvection h (hF.reg b hb)
  exact ⟨p, fun t => by rw [← hp, Function.comp_apply, e, e']⟩

theorem not_inner [IsAlgClosed k] [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c)
    {F : PGL(Fin m, k) →* PGL(Fin m, k)} (hF : IsFrobMap F) (h : i ≠ j) (Z : GL (Fin m) k)
    (e : ∀ g, F (F (mk g)) = mk (Z * g * Z⁻¹)) : False := by
  obtain ⟨-, n, -, hn⟩ := hF
  obtain ⟨s, hs, hZ⟩ := gl_fin_order hl ho Z
  have h1 : ∀ r g, F^[2 * r] (mk g) = mk (Z ^ r * g * (Z ^ r)⁻¹) := fun r g => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [mul_add, mul_one, add_comm, Function.iterate_add_apply, ih]
      refine (e _).trans (congrArg mk ?_)
      rw [pow_succ']; group
  refine std_ne_id hn h (2 * s) (by omega) fun x => ?_
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [← Function.iterate_mul, show n * (2 * s) = 2 * (s * n) by ring, h1, pow_mul, hZ]
  simp

theorem frobCl (h1 : TorusPreservingAutomorphisms) (h2 : Lang) : FrobCl := by
  intro m l k _ _ _ F x t hm hl ho hF ht hmt hx1 hx2 hx3 hx
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hinj : Function.Injective F := by
    obtain ⟨-, n, hn, hs⟩ := hF
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := std_inj hs
    rw [Function.iterate_succ] at this
    exact this.of_comp
  have hc := mk_commute_iff_mono_one i ht hmt hx1 hx2 hx3
  have hgh : ∀ g h, F (mk g) = mk h → (Mono g 1 ↔ Mono h 1) := fun g h e => by
    rw [← hc, ← hc, ← e, ← hinj.eq_iff, map_mul, map_mul, hx]
  obtain ⟨X, σ, hσ⟩ := h1 m l k (MulEquiv.ofBijective F ⟨hinj, hF.1.surj⟩) hm hl
    (fun g hg => by
      obtain ⟨h, e⟩ := mk_surjective (F (mk g))
      exact ⟨h, (hgh g h e.symm).1 hg, e.symm⟩)
    (fun h hh => by
      obtain ⟨y, e⟩ := hF.1.surj (mk h)
      obtain ⟨g, rfl⟩ := mk_surjective y
      exact ⟨g, (hgh g h e).2 hh, e⟩)
  change (∀ g h : GL (Fin m) k, _ → F (mk g) = _) ∨ (∀ g h : GL (Fin m) k, _ → F (mk g) = _) at hσ
  have fin : ∀ (f : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k), 0 < f → Kind (l ^ f) F' →
      (∀ g, F (mk g) = mk (X * F' g * X⁻¹)) → ∃ (f : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k)
      (Y : GL (Fin m) k), 0 < f ∧ Kind (l ^ f) F' ∧
      ∀ g, F (mk (Y * g * Y⁻¹)) = mk (Y * F' g * Y⁻¹) := fun f F' hf hK e => by
    obtain ⟨Y, hY⟩ := h2 m l f k F' hl hf ho hK X
    refine ⟨f, F', Y, hf, hK, fun g => (e _).trans (congrArg mk ?_)⟩
    rw [map_mul, map_mul, map_inv, hY]; group
  rcases hσ with hσ | hσ
  · obtain ⟨p, hp⟩ := iso_poly hF.1 hij hij X σ fun a => hσ _ _ (transvection_val_map hij σ.toRingHom a)
    obtain ⟨f, hf⟩ := poly_aut hl σ p hp
    have hf' : (σ : k → k) = (· ^ l ^ f) := funext hf
    refine fin f (Matrix.GeneralLinearGroup.map σ.toRingHom) (Nat.pos_of_ne_zero ?_)
      (Or.inl fun g => hf' ▸ rfl) fun g => hσ _ _ rfl
    rintro rfl
    have e : ∀ g, F (mk g) = mk (X * g * X⁻¹) := fun g => hσ _ _ (by ext; simp [hf'])
    exact not_inner hl ho hF hij (X * X) fun g => by rw [e, e]; congr 1; group
  · obtain ⟨p, hp⟩ := iso_poly hF.1 hij hij.symm X (fun a => σ (-a)) fun a => hσ _ _ (by
      rw [transvection_inv₂ hij, ← σ.coe_toRingHom, ← transvection_val_map hij, transvection_val hij, transvection_val hij.symm]; simp)
    obtain ⟨f, hf⟩ := poly_aut hl σ (-p) fun t => by rw [eval_neg, ← hp]; simp
    have hf' : (σ : k → k) = (· ^ l ^ f) := funext hf
    refine fin f (inverseTranspose₅.comp (Matrix.GeneralLinearGroup.map σ.toRingHom)) (Nat.pos_of_ne_zero ?_)
      (Or.inr fun g => hf' ▸ rfl) fun g => hσ _ _ rfl
    rintro rfl
    have e : ∀ g, F (mk g) = mk (X * inverseTranspose₅ g * X⁻¹) := fun g => hσ _ _ (by
      rw [inverseTranspose_val₄, hf']; ext; simp)
    refine not_inner hl ho hF hij (X * inverseTranspose₅ X) fun g => ?_
    rw [e, e, map_mul inverseTranspose₅, map_mul inverseTranspose₅, inverseTranspose_inverseTranspose, map_inv inverseTranspose₅]; congr 1; group

end LarsenPink
end
