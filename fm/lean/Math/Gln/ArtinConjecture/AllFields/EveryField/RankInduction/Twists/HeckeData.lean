import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.HeckeTwists
open Gal Polynomial IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')

def mv (c t : R) (P : R[X]) : R[X] := C t * P.comp (C c * (X + 1) - 1)

section
variable {c t c' t' : R} {P : R[X]} {k : ℕ}
theorem mv_mv : mv c t (mv c' t' P) = mv (c * c') (t * t') P := by simp [mv, comp_assoc, mul_assoc, mul_left_comm (C c)]
theorem mv_map : (mv c t P).map f = mv (f c) (f t) (P.map f) := by simp [mv, Polynomial.map_comp]

theorem mv_coeff (h : P.natDegree ≤ k) : (mv c t P).coeff k = t * (P.coeff k * c ^ k) := by
  have : P.comp (C c * (X + 1) - 1) = (taylor (c - 1) P).comp (C c * X) := by simp [taylor_apply, comp_assoc, mul_add, add_sub_assoc]
  rw [mv, this, coeff_C_mul, comp_C_mul_X_coeff]
  obtain rfl | l := h.eq_or_lt
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt l, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]

theorem mv_lin {ε : R'} {x y : R} (z : ε * ε = 0) (hc : f c = 1 - ε * f x) (ht : f t = 1 + ε * f y) :
    f ((mv c t P).coeff k) = f (P.coeff k) + ε * f ((y • P - x • ((1 + X) * derivative P)).coeff k) := by
  simp only [← coeff_map, ← coeff_C_mul, ← coeff_add, mv_map, hc, ht]
  congr 1
  have z : C ε * C ε = 0 := by rw [← C_mul, z, C_0]
  have := aeval_add_of_sq_eq_zero (P.map f) X (-(C ε * C (f x) * (1 + X))) (by simp [mul_pow, sq (C ε), z])
  simp only [← comp_eq_aeval, comp_X, derivative_map] at this
  rw [mv, show C (1 - ε * f x) * (X + 1) - 1 = X + -(C ε * C (f x) * (1 + X)) by simp; ring, this]
  simp [smul_eq_C_mul]
  linear_combination (-C (f y) * C (f x) * (1 + X) * (derivative P).map f) * z

theorem poly_lt (a : Fin (n + 1) → R) (i : Fin (n + 1)) : (poly a).coeff i = a i := by simp [poly, Fin.val_inj]
theorem poly_deg (a : Fin (n + 1) → R) : (poly a).natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.is_le
theorem poly_gt (a : Fin (n + 1) → R) (h : n < k) : (poly a).coeff k = 0 := coeff_eq_zero_of_natDegree_lt ((poly_deg a).trans_lt h)
theorem poly_map (a : Fin (n + 1) → R) : (poly a).map f = poly (f ∘ a) := by simp [poly, Polynomial.map_sum]
theorem poly_ext (n : ℕ) {Q : R[X]} (l : ∀ i : Fin (n + 1), P.coeff i = Q.coeff i) (g : ∀ k, n < k → P.coeff k = Q.coeff k) : P = Q :=
  Polynomial.ext fun k => (Nat.lt_or_ge k (n + 1)).elim (fun h => l ⟨k, h⟩) (g k)
end

variable (s : ℤ_[p] →+* R) (χ χ' : F.G → ℤ_[p]ˣ) (P : Dat F n R) (v : TamePrime F)

theorem Q_lt (i : Fin (n + 1)) : (P.Q v).coeff i = P.a v i := by simp [Dat.Q, poly_lt, i.2.ne]
theorem Q_deg : (P.Q v).natDegree ≤ n + 1 := natDegree_add_le_of_degree_le (natDegree_X_pow_le _) ((poly_deg _).trans n.le_succ)
theorem Q_gt {k} (h : n < k) : (P.Q v).coeff k = if k = n + 1 then 1 else 0 := by simp [Dat.Q, poly_gt _ h]
theorem Q_map : (P.map f).Q v = (P.Q v).map f := by simp [Dat.Q, poly_map, Dat.map]
theorem rev_map (i) : (P.map f).rev v i = f (P.rev v i) := by simp only [Dat.rev, coeff_reflect, Q_map, ← coeff_map]; simp [Polynomial.map_comp]

theorem comp_gt {k} (h : n < k) : ((P.Q v).comp (X - 1)).coeff k = if k = n + 1 then 1 else 0 := by
  rw [← Q_gt P v h, sub_eq_add_neg, ← C_1, ← C_neg, ← taylor_apply]
  obtain rfl | l := ((Q_deg P v).trans h).eq_or_lt
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt l, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]

def twist : Dat F n R := ⟨⟨P.w, fun v g i => s (χ g) * P.δ v g i⟩, fun v i => (mv (s (χ (frob v.1))⁻¹.val) (s (χ (tau v.1))) (1 + poly (P.η v)) - 1).coeff i,
  fun v i => (mv (s (χ (frob v.1))⁻¹.val) (s (χ (frob v.1)) ^ (n + 1)) (P.Q v)).coeff i⟩

theorem s_inv (u : ℤ_[p]ˣ) : s u * s u⁻¹.val = 1 := by rw [← map_mul, u.mul_inv, map_one]

theorem twist_η : 1 + poly ((twist s χ P).η v) = mv (s (χ (frob v.1))⁻¹.val) (s (χ (tau v.1))) (1 + poly (P.η v)) :=
  poly_ext n (fun i => by simp [poly_lt, twist]) fun k h => by
    rw [mv_coeff (natDegree_add_le_of_degree_le (by simp) ((poly_deg _).trans h.le))]
    simp [poly_gt _ h, coeff_one, show k ≠ 0 by omega]

theorem twist_Q : (twist s χ P).Q v = mv (s (χ (frob v.1))⁻¹.val) (s (χ (frob v.1)) ^ (n + 1)) (P.Q v) := poly_ext n (Q_lt _ v) fun k h => by
  rw [mv_coeff ((Q_deg P v).trans h), Q_gt _ v h, Q_gt _ v h]
  split_ifs with e <;> simp [e, ← mul_pow, s_inv]

theorem twist_rev (i) : (twist s χ P).rev v i = s (χ (frob v.1)) ^ i * P.rev v i := by
  simp only [Dat.rev, coeff_reflect]
  obtain h | h := Nat.lt_or_ge (n + 1) i
  · simp [revAt_eq_self_of_lt h, comp_gt _ v (show n < i by omega), h.ne']
  have (c t : R) : (mv c t (P.Q v)).comp (X - 1) = C t * ((P.Q v).comp (X - 1)).comp (C c * X) := by simp [mv, comp_assoc]
  rw [twist_Q, this, coeff_C_mul, comp_C_mul_X_coeff, revAt_le h, ← pow_mul_pow_sub _ h, mul_mul_mul_comm, ← mul_pow, s_inv, one_pow, mul_one]

theorem twist_twist : twist s χ (twist s χ' P) = twist s (χ * χ') P := by
  rw [twist]
  simp only [twist_η, twist_Q, mv_mv]
  simp only [twist, Pi.mul_apply, mul_inv, Units.val_mul, map_mul, mul_pow, mul_assoc]

theorem twist_one : twist s 1 P = P := by simp [twist, mv, poly_lt, Q_lt]

theorem twist_map : (twist s χ P).map f = twist (f.comp s) χ (P.map f) := by
  simp only [twist, Q_map]
  simp only [Dat.map, Par.map, Function.comp_def, ← coeff_map, mv_map, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, poly_map, map_mul, map_pow, RingHom.comp_apply]

def raw : TCo F n → R | .par .w => P.w | .par (.δ v g i) => P.δ v g i | .η v i => P.η v i | .a v i => P.a v i

theorem twist_lin {ε : R'} (ψ : F.G → R) (z : ε * ε = 0) (h : ∀ g, f (s (χ g)) = 1 + ε * f (ψ g)) (a) :
    f ((twist s χ P).co a) = f (P.co a) + ε * f (raw (P.tw ψ) a) := by
  have inv (g) : f (s (χ g)⁻¹.val) = 1 - ε * f (ψ g) := inv_unique (s_inv (f.comp s) _) (by rw [RingHom.comp_apply, h]; linear_combination -f (ψ g) ^ 2 * z)
  have pw (g) (k : ℕ) : f (s (χ g) ^ k) = 1 + ε * f (k * ψ g) := by
    induction k with
    | zero => simp
    | succ k e => rw [pow_succ, map_mul, e, h]; simp; linear_combination k * f (ψ g) ^ 2 * z
  rcases a with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩ <;> simp only [twist, Dat.co, Par.co, raw, Dat.tw, Par.tw, twChart]
  · simp
  · simp [h]; ring
  · rw [coeff_sub, map_sub, mv_lin f z (inv _) (h _)]; simp [poly_lt]; ring
  · rw [mv_lin f z (inv _) (pw _ _), Q_lt]; simp only [coeff_sub, coeff_smul]; simp; ring

def twLin (a : TCo F n) : (F.G → R) →ₗ[R] R where
  toFun ψ := raw (P.tw ψ) a
  map_add' _ _ := by rcases a with (_ | _) | _ | _ <;> simp [raw, Dat.tw, Par.tw, twChart] <;> ring
  map_smul' _ _ := by rcases a with (_ | _) | _ | _ <;> simp [raw, Dat.tw, Par.tw, twChart] <;> ring

variable {O : Type} [CommRing O] [IsScal p O] (s : ℤ_[p] →+* O)

variable (n) in
def aut : 𝕋 O F n →ₐ[O] 𝕋 O F n := (twist ((algebraMap O _).comp s) χ (uT O F n)).hom O

theorem p_mem : (p : 𝕋 O F n) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
theorem uT_co_eq_X (a) : (uT O F n).co a = Ser.X O a := Rep.dat_co_of _ a

theorem raw_uT_map_of_mem_tan {d} (hd : d ∈ Tan (.id O (𝕋 O F n)) ∅) (a) : raw ((uT O F n).map d) a = d (Ser.X O a) := by
  have : d 1 = 0 := by simpa using SerAux.tan_const hd 1
  rcases a with (_ | _) | _ | _ <;> simp [raw, uT, Dat.of, Par.of, this]

theorem aut_one : aut n (1 : F.G → _) s = .id O _ := by rw [aut, twist_one]; exact Dat.hom_map (.id O (𝕋 O F n))

variable {χ χ'} (h : ∀ g, (p : ℤ_[p]) ∣ χ g - 1)
include h

theorem map_aut : (uT O F n).map (aut n χ s).toRingHom = twist ((algebraMap O _).comp s) χ (uT O F n) := Dat.map_hom fun a => by
  rw [← residue_eq_zero_iff, twist_lin (ε := 0) _ _ χ _ 0 (zero_mul 0) fun g => ?_, zero_mul, add_zero, residue_eq_zero_iff, uT_co_eq_X]
  · exact Ser.X_mem a
  have := map_dvd ((algebraMap O (𝕋 O F n)).comp s) (h g)
  rw [map_natCast] at this
  simpa only [map_sub, map_one, sub_eq_zero, zero_mul, add_zero] using (residue_eq_zero_iff _).2 (Ideal.mem_of_dvd _ this p_mem)

theorem aut_X (a) : aut n χ s (Ser.X O a) = (twist ((algebraMap O _).comp s) χ (uT O F n)).co a := by rw [← map_aut s h, Rep.dat_co_map, uT_co_eq_X]; rfl

theorem aut_mul (h' : ∀ g, (p : ℤ_[p]) ∣ χ' g - 1) : aut n (χ * χ') s = (aut n χ' s).comp (aut n χ s) := by
  refine .trans (congrArg (Dat.hom O) ?_) (Dat.hom_map _)
  change _ = ((uT O F n).map (aut n χ s).toRingHom).map (aut n χ' s).toRingHom
  rw [map_aut s h, twist_map, map_aut s h', ← RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, twist_twist]

theorem aut_pow : ∀ m : ℕ, aut n (χ ^ m) s = (aut n χ s)^[m]
  | 0 => by rw [pow_zero, aut_one]; rfl
  | m + 1 => by rw [pow_succ', aut_mul (χ' := χ ^ m) s h fun g => (h g).trans (sub_one_dvd_pow_sub_one _ m), AlgHom.coe_comp, aut_pow m]; rfl

theorem aut_surj : Function.Surjective (aut n χ s) := fun r => ⟨aut n χ⁻¹ s r, by
  rw [← AlgHom.comp_apply, ← aut_mul s (fun g => (h g).trans ⟨-(χ g)⁻¹.val, by simp [sub_mul]⟩) h, inv_mul_cancel, aut_one]; rfl⟩

theorem aut_lin {ψ : F.G → ℤ_[p]} {t : ℕ} (k : ∀ g, (t * t : ℤ_[p]) ∣ χ g - (1 + t * ψ g)) {d} (hd : d ∈ Tan (.id O (𝕋 O F n)) ∅)
    (e : ∀ a, d (Ser.X O a) = raw ((uT O F n).tw (algebraMap O _ ∘ s ∘ ψ)) a) (I : Ideal (𝕋 O F n)) [IsNoetherianRing (_ ⧸ I)] (m : (t * t : 𝕋 O F n) ∈ I) (r) :
    aut n χ s r - (r + t * d r) ∈ I := by
  obtain rfl | ne := eq_or_ne I ⊤
  · trivial
  suffices ∀ (B : Type) [CommRing B] [Algebra O B] [ArtinSoluble.CA.IsCNL B] (f : 𝕋 O F n →ₐ[O] B), Function.Surjective f → f (t * t) = 0 → f (aut n χ s r) = f (r + t * d r) from
    have _ := Ser.isCompleteNoetherianLocal_series_quotient ne
    Ideal.Quotient.eq.1 (this _ _ (Ideal.Quotient.mkₐ_surjective O I) (Ideal.Quotient.eq_zero_iff_mem.2 m))
  intro B _ _ _ f sj z
  rw [map_mul, map_natCast] at z
  have := IsLocalHom.of_surjective f.toRingHom sj
  have o : d 1 = 0 := by simpa using SerAux.tan_const hd 1
  obtain ⟨g, hg⟩ : ∃ g : 𝕋 O F n →ₐ[O] B, ∀ r, g r = f r + t * f (d r) := ⟨.ofLinearMap (f.toLinearMap + (t : B) • f.toLinearMap ∘ₗ d) (by simp [o]) fun a b => by
    simp [hd.1]; linear_combination -f (d a) * f (d b) * z, fun _ => rfl⟩
  obtain ⟨u, x, rfl⟩ := SerAux.exists_inc r
  rw [map_add, map_mul, map_natCast, ← hg]
  refine congr($(SerAux.alg_ext (maximalIdeal B) (F := (f.comp (aut n χ s)).comp (SerAux.inc O u)) (G := g.comp (SerAux.inc O u)) (fun a => ?_) fun a => ?_) x) <;>
    simp only [AlgHom.comp_apply, SerAux.inc_X]
  · exact fun u => Ser.X_mem a.1 ((IsUnit.of_map f.toRingHom _ u).of_map (aut n χ s) _)
  rw [hg, aut_X s h, e, ← uT_co_eq_X]
  refine twist_lin f.toRingHom _ χ _ _ z (fun g => ?_) _
  simpa [z, sub_eq_zero] using map_dvd ((algebraMap O B).comp s) (k g)

end ArtinAllFields.EF.RankInduction₂.HeckeTwists
