import Gln.GaussianModel.AllRanks.MirrorAutomorphism.PolynomialMatrixAction
import Gln.GaussianModel.AllRanks.Twisted.Lang.DivisorEquation

namespace Grand.Twisted
open Polynomial Finset Mirror Matrix
open Fintype (card equivFin)
noncomputable section
set_option linter.unusedSectionVars false

variable {A R β ι κ I : Type} [CommRing A] [CommRing R] {p D N n m : ℕ}

section Place
variable [Fintype I] [Fintype ι] [Fintype κ] [DecidableEq I] [DecidableEq ι] [DecidableEq κ]

variable (R I ι) in
def place : Matrix I ι R := of fun u x => if (equivFin I u).1 = equivFin ι x then 1 else 0

theorem exists_place (l : card ι ≤ card I) : ∃ e : ι ↪ I, (∀ x, (equivFin I (e x)).1 = equivFin ι x) ∧ place R ι I = of fun u x => if u = e x then 1 else 0 :=
  ⟨(equivFin ι).toEmbedding.trans ((Fin.castLEEmb l).trans (equivFin I).symm.toEmbedding), by simp, by ext; simp [place, Equiv.eq_symm_apply, Fin.ext_iff]⟩

theorem place_cancel (l : card ι ≤ card I) : (place R ι I)ᵀ * place R ι I = 1 := by
  obtain ⟨e, -, h⟩ := exists_place (R := R) l
  ext; simp [h, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem place_diagonal (l : card ι ≤ card I) (S : Finset ι) : ∃ T : Finset I, #T = #S ∧
    place R ι I * (diagonal fun x => if x ∈ S then 1 else 0 : Matrix ι ι R) * (place R ι I)ᵀ = diagonal fun u => if u ∈ T then 1 else 0 := by
  obtain ⟨e, -, h⟩ := exists_place (R := R) l
  refine ⟨S.map e, card_map _, Matrix.ext fun u v => ?_⟩
  rw [Matrix.mul_apply]
  obtain ⟨x, rfl⟩ | n := em (∃ x, e x = u)
  · rw [Fintype.sum_eq_single x fun _ n => by simp [h, n.symm]]; simp [h, diagonal_apply, eq_comm]
  simp [h, diagonal_apply, not_exists.1 n, fun x => Ne.symm (not_exists.1 n x)]

theorem place_trans (l : card κ ≤ card ι) : place R ι I * place R κ ι = place R κ I := by
  obtain ⟨e, f, h⟩ := exists_place (R := R) l
  rw [h]; ext; simp [Matrix.mul_apply, place, f]

theorem place_mul_mem (S : AddSubmonoid R) {a : Matrix ι β R} (h : ∀ u v, a u v ∈ S) (u v) : (place R ι I * a) u v ∈ S :=
  sum_mem fun _ _ => by simp only [place, of_apply]; split <;> simp [h]

theorem mul_place_mem (S : AddSubmonoid R) {a : Matrix β ι R} (h : ∀ u v, a u v ∈ S) (u v) : (a * (place R ι I)ᵀ) u v ∈ S :=
  sum_mem fun _ _ => by simp only [place, transpose_apply, of_apply]; split <;> simp [h]

end Place

variable [Fintype β] [DecidableEq β] (N) (e : β → ℕ)

abbrev Jet := {r : β × Fin N // r.2 < e r.1}

theorem card_jet (P : β → Prop) [DecidablePred P] : #{r : Jet N e | P r.1.1} = ∑ b with P b, min (e b) N := by
  conv_rhs => enter [2, b]; rw [← card_range (min (e b) N)]
  rw [← card_sigma]
  exact card_bij (fun r _ => ⟨r.1.1, r.1.2⟩) (fun r h => by simpa [r.2] using h) (by simp +contextual [Fin.val_inj])
    fun ⟨b, j⟩ h => by simp at h; exact ⟨⟨(b, ⟨j, h.2.2⟩), h.2.1⟩, by simpa using h.1, rfl⟩

def ofSeries (g : ι → β → R[X]) : Matrix (Jet N e) ι R := of fun r u => (g u r.1.1).coeff r.1.2

theorem ofSeries_mul [Fintype ι] (g : ι → β → R[X]) (a : Matrix ι κ R) : ofSeries N e g * a = ofSeries N e fun u b => ∑ v, C (a v u) * g v b := by
  ext; simp only [ofSeries, Matrix.mul_apply, of_apply, finsetSum_coeff, coeff_C_mul, mul_comm (a _ _)]

theorem single_mul_ofSeries (h : β → R[X]) (g : ι → β → R[X]) :
    ofSeries N e (fun (u : Jet N e) b => if u.1.1 = b then h b * X ^ u.1.2.1 else 0) * ofSeries N e g = ofSeries N e fun u b => h b * g u b := by
  ext ⟨⟨b, j⟩, l⟩ u
  simp only [ofSeries, Matrix.mul_apply, of_apply]
  rw [mul_comm (h b) (g u b), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  refine (Fintype.sum_of_injective (fun i : Fin (j + 1) => ⟨(b, ⟨i, by omega⟩), show i < e b by dsimp at l; omega⟩) (fun _ _ => by simp [Fin.val_inj]) _ _
    (fun ⟨⟨c, i⟩, _⟩ n => ?_) fun i => by simp [coeff_mul_X_pow', Fin.is_le, mul_comm (coeff (h b) _)]).symm
  dsimp only; split_ifs with h
  exacts [by rw [coeff_mul_X_pow', ite_eq_right fun l => n ⟨⟨i, by omega⟩, by simp [h]⟩, zero_mul], by simp]

theorem ofSeries_C (d : β → R) : ofSeries N e (fun (u : Jet N e) b => if u.1.1 = b then C (d b) * X ^ u.1.2.1 else 0) = diagonal fun r => d r.1.1 := by
  ext ⟨⟨b, j⟩, _⟩ ⟨⟨c, i⟩, _⟩
  by_cases h : c = b <;> simp [ofSeries, diagonal_apply, Fin.val_inj, h, eq_comm (a := b)]

def mulSeries : (β → R[X]) →ₐ[R] Matrix (Jet N e) (Jet N e) R where
  toFun h := ofSeries N e fun u b => if u.1.1 = b then h b * X ^ u.1.2.1 else 0
  map_one' := ofSeries_C N e 1
  map_mul' _ _ := by simp [single_mul_ofSeries, mul_assoc]
  map_zero' := by ext; simp [ofSeries]
  map_add' _ _ := by ext; simp only [ofSeries, Matrix.add_apply, of_apply]; split <;> simp [add_mul]
  commutes' r := ofSeries_C N e fun _ => r

theorem mulSeries_mul (h : β → R[X]) (g : ι → β → R[X]) : mulSeries N e h * ofSeries N e g = ofSeries N e fun u b => h b * g u b := single_mul_ofSeries ..
theorem mulSeries_C (d : β → R) : mulSeries N e (C <| d ·) = diagonal fun r => d r.1.1 := ofSeries_C ..

theorem mulSeries_mem (P : R → Prop) (z : P 0) {h : β → R[X]} (k : ∀ b, ∀ j < e b, j < N → P ((h b).coeff j)) (u v) : P (mulSeries N e h u v) := by
  change P (coeff (ite ..) _)
  split
  · rw [coeff_mul_X_pow']; split
    exacts [k _ _ (tsub_le_self.trans_lt u.2) (by omega), z]
  exact z

theorem mulSeries_eq_zero {h : β → R[X]} (k : ∀ b, X ^ e b ∣ h b ∨ X ^ N ∣ h b) : mulSeries N e h = 0 :=
  Matrix.ext fun u v => mulSeries_mem N e (· = (0 : R)) rfl (h := h) (fun b j l l' => (k b).elim (X_pow_dvd_iff.1 · j l) (X_pow_dvd_iff.1 · j l')) u v

theorem exists_inv_mod {S : Set R} {a : R} (h : ∀ (B : Type) [CommRing B] (φ : R →+* B), (∀ {x}, x ∈ S → φ x = 0) → IsUnit (φ a)) : ∃ g, g * a - 1 ∈ Ideal.span S := by
  obtain ⟨⟨g⟩, k⟩ := (h _ (Ideal.Quotient.mk (.span S)) fun m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span m)).exists_left_inv
  exact ⟨g, Ideal.Quotient.eq.1 k⟩

theorem exists_mulSeries_inv {h : β → A[X][X]} (s : ∀ b, IsSlopes p ((h b).coeff 0)) (f : A[X]) :
    ∃ g k : β → A[X][X], mulSeries N e (g * h) = 1 + ((X ^ p - X) * f + 1) • mulSeries N e k := by
  have this b : ∃ g k l, k * C ((X ^ p - X) * f + 1) + l * X ^ N = g * h b - 1 := by
    suffices ∀ (B : Type) [CommRing B] (φ : A[X][X] →+* B), (∀ {x}, x ∈ ({C ((X ^ p - X) * f + 1), X ^ N} : Set A[X][X]) → φ x = 0) → IsUnit (φ (h b)) from
      (exists_inv_mod this).imp fun _ => Ideal.mem_span_pair.1
    intro B _ φ z
    have u := IsNilpotent.isUnit_add_right_of_commute (r := φ (X * (h b).divX)) ⟨N, by rw [← map_pow, mul_pow, map_mul, z (.inr rfl), zero_mul]⟩
      (s b _ (φ.comp C) (.of_mul_eq_one (-φ (C f)) (by
        have := z (.inl rfl); simp only [map_add, map_mul, map_one, RingHom.comp_apply] at this ⊢; linear_combination -this))) (.all ..)
    rwa [RingHom.comp_apply, ← map_add, X_mul_divX_add] at u
  choose g k l E using this
  refine ⟨g, k, ?_⟩
  rw [show g * h = 1 + ((X ^ p - X) * f + 1) • k + (l · * X ^ N) from funext fun b => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, Pi.smul_apply, smul_eq_C_mul]; linear_combination -E b,
    map_add, mulSeries_eq_zero N e (h := (l · * X ^ N)) (by simp), map_add, map_one, _root_.map_smul, add_zero]

variable [q : Fact p.Prime] (D) (e : ZMod p × ZMod p → ℕ)

def jetsOf (f : ι → ZMod p × Fin N) : Matrix (Jet N e) ι A[X] :=
  ofSeries N e fun u b => series A (D + N) b ^ (f u).1.val * (((b.1.val : ℤ) : A[X][X]) + X) ^ (f u).2.1

variable {N} (n) in
abbrev low : (Jet N fun _ : ZMod p => n) → ZMod p × Fin N := Subtype.val

variable (p n) in
def mulFlat (ω : ℤ[X]) : Matrix (ZMod p × Fin N) (Jet N fun _ : ZMod p => n) R := of fun v u => if v.1 = u.1.1 then ((ω * X ^ u.1.2.1).coeff v.2 : ℤ) else 0

theorem sum_mulFlat {M : Type} [AddCommGroup M] [Module R M] {ω : ℤ[X]} (l : ω.natDegree + n ≤ N) (T : ZMod p → ℤ[X] →+ M) (u) :
    ∑ v, (mulFlat p N n ω v u : R) • T v.1 (X ^ v.2.1) = T u.1.1 (ω * X ^ u.1.2.1) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single u.1.1 fun _ n => by simp [mulFlat, n], ← sum_coeff_smul (n := N) (f := ω * _)
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt (by have := u.2; simp at this ⊢; omega)))), map_sum]
  simp only [mulFlat, of_apply, ite_true, Int.cast_smul_eq_zsmul, map_zsmul]

theorem jetsOf_mulFlat {ω : ℤ[X]} (l : ω.natDegree + n ≤ N) :
    jetsOf (A := A) D N e id * mulFlat (R := A[X]) p N n ω = mulSeries N e (fun b => (ω.comp (C (b.1.val : ℤ) + X)).map (Int.castRingHom A[X])) * jetsOf (A := A) D N e (low n) := by
  rw [jetsOf, jetsOf, ofSeries_mul, mulSeries_mul]
  congr; funext u b
  convert sum_mulFlat (R := A[X]) N l (fun k => (AddMonoidHom.mulLeft (series A (D + N) b ^ k.val)).comp
    ((mapRingHom (Int.castRingHom A[X])).comp (compRingHom (C (b.1.val : ℤ) + X))).toAddMonoidHom) u using 1 <;>
    simp [smul_eq_C_mul, mul_left_comm, -ZMod.natCast_val]

theorem exists_mulFlat_inv {ω : ℤ[X]} (m : ω.Monic) : ∃ a : Matrix (Jet N fun _ : ZMod p => n) (ZMod p × Fin N) R,
    ω.natDegree + n ≤ N → a * mulFlat (R := R) p N n ω = 1 := by
  let T (r : Jet N fun _ : ZMod p => n) (k : ZMod p) : ℤ[X] →+ R :=
    if r.1.1 = k then .mk' (fun f => ((f /ₘ ω).coeff r.1.2 : ℤ)) (by simp [add_divByMonic]) else 0
  refine ⟨of fun r v => T r v.1 (X ^ v.2.1), fun l => Matrix.ext fun r u => ((sum_congr rfl fun _ _ => mul_comm ..).trans (sum_mulFlat (R := R) N l (T r) u)).trans ?_⟩
  by_cases h : r.1.1 = u.1.1 <;> simp [T, h, mul_divByMonic_cancel_left _ m, Matrix.one_apply, Subtype.ext_iff, Prod.ext_iff, Fin.val_inj]

theorem exists_matrix (h : (p : A) ^ D = 0) (pos : 0 < N) {S : ZMod p → ℕ} (le : ∀ c k, m ≤ S c + ∑ j, e (j, k + c * j)) (lt : ∑ a, e a + p * n ≤ p * N) :
    ∃ f : Matrix (ZMod p × Fin N) (Jet N fun _ : ZMod p => n) A[X], (∀ v u, (f v u).natDegree ≤ ∑ c, S c + (∑ a, e a + p + p * D) - p * m) ∧
      jetsOf (A := A) D N e id * f = 0 ∧ ∃ g : ZMod p × ZMod p → A[X][X], (∀ b, g b ∈ tame p (C X : A[X][X]) X 0 ∧ IsSlopes p ((g b).coeff 0)) ∧
        ∀ e' : ZMod p × ZMod p → ℕ, (∀ b, e' b ≠ 0 → ∀ k, e (b.1, k) = 0) → jetsOf (A := A) D N e' id * f =
          mulSeries N e' ((fun b => C (scalar A D fun c => S c + ∑ j, e (j, b.2 + c * (j - b.1)) - m)) * g) * jetsOf (A := A) D N e' (low n) := by
  choose f d E using fun u : Jet N fun _ : ZMod p => n => exists_equation (n := D + N) (N := N) h (by omega) e le (i := u.1.1.val) (j := u.1.2)
    (by have : u.1.2 < n := u.2; nlinarith [u.1.1.val_lt])
  have key (e' : ZMod p × ZMod p → ℕ) (g : ZMod p × ZMod p → A[X][X])
      (k : ∀ b, X ^ e' b ∣ C (scalar A D S) * ∏ a, (series A (D + N) b - C (ordinate A (D + N) a)) ^ e a - C ((X ^ p - X) ^ m) * g b) :
      jetsOf (A := A) D N e' id * (of f)ᵀ = mulSeries N e' g * jetsOf (A := A) D N e' (low n) := by
    rw [jetsOf, jetsOf, ofSeries_mul, mulSeries_mul]
    refine Matrix.ext fun ⟨⟨b, j⟩, l⟩ u => (monic_scalar (D := D) fun _ : ZMod p => m).isRegular.1 ?_
    let φ := AdjoinRoot.mk (X ^ N : A[X][X])
    have a := E u _ (φ.comp C) (φ (((b.1.val : ℤ) : A[X][X]) + X)) (φ (series A (D + N) b)) (by
      simpa only [map_sub, map_pow, map_mul, RingHom.comp_apply, series] using AdjoinRoot.mk_eq_mk.2 ((pow_dvd_pow_of_dvd (dvd_mul_left ..) N).trans
        (pow_dvd_branch (c := C X) (δ := X) (a := b.1.val) (k := b.2.val) q.1 (killed_map h (C.comp C)) le_rfl)))
    simp only [RingHom.comp_apply, ← map_pow φ, ← map_mul φ, ← map_sum φ, ← map_sub φ, ← map_prod φ] at a
    simp only [scalar_const h, ofSeries, of_apply, transpose_apply, id, ← coeff_C_mul]
    rw [← sub_eq_zero, ← coeff_sub, ← add_zero 0]
    convert congr($(X_pow_dvd_iff.1 (AdjoinRoot.mk_eq_mk.1 a) j j.2) +
      $(X_pow_dvd_iff.1 ((k b).mul_right (series A (D + N) b ^ u.1.1.val * (((b.1.val : ℤ) : A[X][X]) + X) ^ u.1.2.1)) j l)) using 1
    rw [← coeff_add]; exact congrArg (coeff · _) (by ring)
  have this b : ∃ g, (g ∈ tame p (C X : A[X][X]) X 0 ∧ IsSlopes p (g.coeff 0)) ∧ ((∀ k, e (b.1, k) = 0) →
      ∏ a, (series A (D + N) b - C (ordinate A (D + N) a)) ^ e a = C (scalar A D fun c => ∑ j, e (j, b.2 + c * (j - b.1))) * g) := by
    by_cases z : ∀ k, e (b.1, k) = 0
    exacts [(exists_series h (by omega) e b z).imp fun _ h => ⟨⟨h.1, h.2.1⟩, fun _ => h.2.2⟩,
      ⟨1, ⟨by simpa using intCast_mem_tame (A := A[X][X]) 1, fun _ => by simp⟩, (absurd · z)⟩]
  choose g t k using this
  refine ⟨(of f)ᵀ, fun v u => (d u v).trans (by gcongr; exact ZMod.val_le _), (key e 0 fun b => ?_).trans (by simp), g, t, fun e' z => key e' _ fun b => ?_⟩
  · rw [Pi.zero_apply, mul_zero, sub_zero]
    exact ((pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [coeff_series])) _).trans (dvd_prod_of_mem (fun a => (series A (D + N) b - C (ordinate A (D + N) a)) ^ e a)
      (mem_univ b))).mul_left _
  obtain n | n := eq_or_ne (e' b) 0
  · simp [n]
  rw [k b (z b n), Pi.mul_apply, ← scalar_const h, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← scalar_add, ← scalar_add]
  simp [Pi.add_def, le, show ∀ c j, b.2 + c * (j - b.1) = b.2 - c * b.1 + c * j from fun _ _ => by ring]

end
end Grand.Twisted
