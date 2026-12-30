import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.GramDeterminant

namespace ArtinSoluble.Det

open Polynomial

variable {G H : Type} [Group G] [Group H] {n : Type} [Fintype n] [DecidableEq n] {A B C : Type} [CommRing A]
  [CommRing B] [CommRing C] (ρ : Det G n A)

@[simp] theorem trace_of (r : G →* Matrix n n A) (g : G) : (of r).trace g = (r g).trace := by simp [trace]
@[simp] theorem trace_map (f : A →+* B) (g : G) : (ρ.map f).trace g = f (ρ.trace g) := by simp [trace]
@[simp] theorem trace_comp (f : H →* G) (g : H) : (ρ.comp f).trace g = ρ.trace (f g) := rfl
@[simp] theorem trace_dual (g : G) : ρ.dual.trace g = ρ.trace g⁻¹ := rfl
@[simp] theorem det_map (f : A →+* B) (g : G) : (ρ.map f).det g = f (ρ.det g) := by simp [det]

@[simp] theorem det_of (r : G →* Matrix n n A) (g : G) : (of r).det g = (r g).det := by
  nontriviality A
  simp [det, Matrix.det_eq_sign_charpoly_coeff, ← Matrix.reverse_charpoly, coeff_reverse]

theorem map_map (f : A →+* B) (f' : B →+* C) : (ρ.map f).map f' = ρ.map (f'.comp f) := by ext; simp

theorem map_of (r : G →* Matrix n n A) (f : A →+* B) : (of r).map f = of (f.mapMatrix.toMonoidHom.comp r) :=
  Det.ext (funext fun _ => (Amitsur.charpolyRev_map _ _).symm)

theorem gram_of (r : G →* Matrix n n A) (e) : (of r).gram e = Gram.gram fun i => r (e i) := by
  ext; simp [gram, Gram.gram]

theorem gram_map (f : A →+* B) (e) : (ρ.map f).gram e = f.mapMatrix (ρ.gram e) := by ext; simp [gram]

theorem det_gram_map (f : A →+* B) (e) : ((ρ.map f).gram e).det = f (ρ.gram e).det := by rw [gram_map, f.map_det]

theorem adj_gram_map (f : A →+* B) (e i k) : ((ρ.map f).gram e).adjugate i k = f ((ρ.gram e).adjugate i k) := by
  rw [gram_map, ← f.map_adjugate]; rfl

theorem identity (L R : ∀ {A : Type} [CommRing A], Det G n A → A)
    (hm : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Det G n A),
      L (ρ.map f) = f (L ρ) ∧ R (ρ.map f) = f (R ρ))
    (h : ∀ {B : Type} [CommRing B] (r : G →* Matrix n n B), L (of r) = R (of r)) : L ρ = R ρ := by
  obtain ⟨A₀, B, _, _, i, f, r, P, h1, h2, h3⟩ := ρ.exists_rep
  let ρ₀ : Det G n A₀ := ⟨P, A₀, B, _, _, i, .id _, r, P, h1, h2, by simp⟩
  have e1 : ρ₀.map i = of r := Det.ext (funext h2)
  have e2 : ρ₀.map f = ρ := Det.ext (funext h3)
  rw [← e2, (hm f ρ₀).1, (hm f ρ₀).2]
  exact congrArg f (h1 (by rw [← (hm i ρ₀).1, ← (hm i ρ₀).2, e1, h]))

theorem coeff_zero (g : G) : (ρ.poly g).coeff 0 = 1 :=
  ρ.identity (fun ρ => (ρ.poly g).coeff 0) (fun _ => 1) (by simp) fun _ => Newton.coeff_zero _

theorem poly_mul_comm (g h : G) : ρ.poly (g * h) = ρ.poly (h * g) := Polynomial.ext fun k =>
  ρ.identity (fun ρ => (ρ.poly (g * h)).coeff k) (fun ρ => (ρ.poly (h * g)).coeff k) (by simp) fun r => by
    simp [Amitsur.charpolyRev_mul_comm (r g)]

theorem poly_conj (g h : G) : ρ.poly (h * g * h⁻¹) = ρ.poly g := by rw [poly_mul_comm, inv_mul_cancel_left]

theorem trace_mul_comm (g h : G) : ρ.trace (g * h) = ρ.trace (h * g) := by rw [trace, poly_mul_comm, trace]

theorem det_one : ρ.det 1 = 1 := ρ.identity (fun ρ => ρ.det 1) (fun _ => 1) (by simp) (by simp)

theorem det_mul (g h : G) : ρ.det (g * h) = ρ.det g * ρ.det h :=
  ρ.identity (fun ρ => ρ.det (g * h)) (fun ρ => ρ.det g * ρ.det h) (by simp) (by simp)

theorem newton (g : G) (k : ℕ) : (ρ.poly g).coeff (k + 1) * (k + 1) =
    -∑ i ∈ Finset.range (k + 1), (ρ.poly g).coeff (k - i) * ρ.trace (g ^ (i + 1)) :=
  ρ.identity (fun ρ => (ρ.poly g).coeff (k + 1) * (k + 1))
    (fun ρ => -∑ i ∈ Finset.range (k + 1), (ρ.poly g).coeff (k - i) * ρ.trace (g ^ (i + 1))) (by simp)
    fun r => by simpa using Newton.newton (r g) k

theorem det_mul_trace_mul (e) (x y : G) : (ρ.gram e).det * ρ.trace (x * y) =
    ∑ i, ∑ k, (ρ.gram e).adjugate i k * (ρ.trace (x * e i) * ρ.trace (y * e k)) :=
  ρ.identity (fun ρ => (ρ.gram e).det * ρ.trace (x * y))
    (fun ρ => ∑ i, ∑ k, (ρ.gram e).adjugate i k * (ρ.trace (x * e i) * ρ.trace (y * e k)))
    (by simp [det_gram_map, adj_gram_map]) fun r => by
    simpa [gram_of] using Gram.det_mul_trace_mul (fun i => r (e i)) (r x) (r y)

theorem det_mul_trace_mul_trace (e) (x y : G) : (ρ.gram e).det * (ρ.trace x * ρ.trace y) =
    ∑ i, ∑ k, (ρ.gram e).adjugate i k * ρ.trace (e i * x * e k * y) :=
  ρ.identity (fun ρ => (ρ.gram e).det * (ρ.trace x * ρ.trace y))
    (fun ρ => ∑ i, ∑ k, (ρ.gram e).adjugate i k * ρ.trace (e i * x * e k * y))
    (by simp [det_gram_map, adj_gram_map]) fun r => by
    simpa [gram_of] using Gram.det_mul_trace_mul_trace (fun i => r (e i)) (r x) (r y)

theorem ext_trace [IsDomain A] [CharZero A] {ρ ρ' : Det G n A} (h : ∀ g, ρ.trace g = ρ'.trace g) : ρ = ρ' := by
  ext g k
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | k
  · rw [coeff_zero, coeff_zero]
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
  rw [newton, newton]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h, ih _ (by omega)]

end ArtinSoluble.Det
