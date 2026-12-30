import Gln.GaussianModel.ArthurParameters.BottSamelson.Defs

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound
variable {k R S P : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [AddCommGroup P]

variable (k) in
structure Twist where
  len : ℕ
  q : ℕ
  exists_pow : ∃ p f : ℕ, p.Prime ∧ (p : k) = 0 ∧ p ^ f = q

namespace Twist
variable (F : Twist k)

theorem q_ne_zero : F.q ≠ 0 := let ⟨_, _, p, _, e⟩ := F.exists_pow; e ▸ pow_ne_zero _ p.ne_zero

def frob : R →+* R := .mk' (powMonoidHom F.q) fun a b => by
  obtain ⟨p, f, prime, z, e⟩ := F.exists_pow
  simp [← e, add_pow_prime_pow_eq prime, show (p : R) = 0 by simpa using congr(algebraMap k R $z)]

@[simp] theorem frob_apply (a : R) : F.frob a = a ^ F.q := rfl

def gal (m : Gal R) : Gal R := fun j => if j < F.len then m.map F.frob j else m j

def deg : (ℕ → ℤ) × P →+ (ℕ → ℤ) × P :=
  .mk' (fun g => (fun j => (if j < F.len then F.q else 1 : ℤ) * g.1 j, F.q • g.2)) fun _ _ => Prod.ext (funext fun _ => mul_add ..) (smul_add ..)

theorem map_gal (f : R →+* S) (m : Gal R) : (F.gal m).map f = F.gal (m.map f) := by ext; simp only [Gal.map_apply, gal]; split_ifs <;> simp

def pull : StepCoordinateRing k →ₐ[k] StepCoordinateRing k := value (F.gal (univ k))

@[simp] theorem value_pull (m : Gal R) (f) : value m (F.pull f) = value (F.gal m) f := by rw [pull, map_value, map_gal, map_univ]

variable (T : Tower k P) {m m' : Gal R} {d : ℕ}

def slope (j : ℕ) := if j < F.len then T.slope j else F.deg (T.slope j)
def coef (j : ℕ) (m m' : Gal R) : R := if j < F.len then T.coef j m m' else T.coef j (F.gal m) (F.gal m')

theorem gal_scale (χ) (m : Gal R) : F.gal (scale (degrees (F.slope T)) χ m) = scale T.γ (χ.compAddMonoidHom F.deg) (F.gal m) := funext fun j => by
  by_cases l : j < F.len
  · have (a : _) : F.deg (T.γ j a) = F.q • degrees (F.slope T) j a := by
      rw [show degrees (F.slope T) j = T.γ j by simp [degrees, slope, l]]
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases p : i < F.len
      exacts [by simp [deg, p, nsmul_eq_mul], by fin_cases a <;> simp [deg, degrees, show i ≠ j by omega, T.slope_eq_zero (show j ≤ i by omega)]]
    apply SL2.ext <;> simp [gal, l, scale, this, ← χ.map_nsmul_eq_pow, mul_pow]
  · have : F.deg (Pi.single j 1, (0 : P)) = (Pi.single j 1, 0) := Prod.ext (funext fun i => by by_cases e : i = j <;> simp [deg, e, l]) (smul_zero _)
    simp [gal, l, scale, degrees, slope, this, -Prod.neg_mk]

structure Rational : Prop where
  coef_gal (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R) : ∀ j < F.len, T.coef j (F.gal m) (F.gal m') = T.coef j m m' ^ F.q
  congr (R : Type) [CommRing R] [Algebra k R] {j} {a b a' b' : Gal R} : (∀ i < j, a i = b i) → (∀ i < j, a' i = b' i) → T.coef j a a' = T.coef j b b'

variable {F T} (h : F.Rational T)
include h

theorem Rational.same (p : Agree (F.coef T) d m m') : T.Same d (F.gal m) (F.gal m') := fun j l => by
  by_cases q : j < F.len
  · simp only [h.1 R m m' j q, gal, q, ↓reduceIte, Gal.map_apply, p j l, coef, map_add, map_mul]; simp
  · simpa [gal, coef, q] using p j l

def Rational.tower : Tower k P where
  slope := F.slope T
  slope_eq_zero l := by unfold slope; split_ifs <;> simp [deg, T.slope_eq_zero l]
  coef := F.coef T
  map_coef φ j m m' := by simp [coef, apply_ite φ, T.map_coef, map_gal]
  coef_eq_zero e := by rw [coef, T.coef_eq_zero e, T.coef_eq_zero fun i l => by simp only [gal, Gal.map, e i l], ite_self]
  cocycle p q := by
    unfold coef; split_ifs with l
    · exact T.cocycle (fun i k => by simpa [coef, k.trans l] using p i k) fun i k => by simpa [coef, k.trans l] using q i k
    · exact T.cocycle (h.same p) (h.same q)
  coef_scale {R} _ _ χ j m m' := by
    simp only [coef, slope]; split_ifs with l
    · have e (m : Gal R) (i) (p : i < j) : scale (degrees (F.slope T)) χ m i = scale T.γ χ m i := by simp [scale, degrees, slope, p.trans l]
      exact (h.2 R (e m) (e m')).trans (T.coef_scale χ j m m')
    · simp [gal_scale, T.coef_scale]

theorem Rational.pull_mem {f} (p : f ∈ T.invariants d) : F.pull f ∈ h.tower.invariants d := fun R _ _ _ _ s => by simpa using p R _ _ (h.same s)

theorem Rational.pull_mem_forms {f g} (p : f ∈ forms k T.γ g) : F.pull f ∈ forms k h.tower.γ (F.deg g) := fun R _ _ χ m => by
  rw [value_pull, value_pull]; exact congr(value $(F.gal_scale T χ m) f).trans (p R _ _)

theorem Rational.exists_model (M : T.Model d) : ∃ N : h.tower.Model d, M.A ≤ N.A.comap F.pull := by
  obtain ⟨s, fin, hom, e⟩ := M.gens
  obtain ⟨N, -, p⟩ := (h.tower.nonempty_model d).some.exists_larger (fin.image F.pull)
    (Set.image_subset_iff.2 fun f m => have ⟨_, p⟩ := hom m; ⟨_, h.pull_mem_forms p⟩) (Set.image_subset_iff.2 fun f m => h.pull_mem (M.le (e.le (Algebra.subset_adjoin m))))
  exact ⟨N, e ▸ Algebra.adjoin_le fun f m => p ⟨f, m, rfl⟩⟩

end Twist
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word

theorem rational_tower (w) {k : Type} [Field k] (F : Twist k) : F.Rational (G.tower w k) := by
  have congr {R : Type} [CommRing R] {j} {a b a' b' : Gal R} (p : ∀ i < j, a i = b i) (q : ∀ i < j, a' i = b' i) : G.coef w j a a' = G.coef w j b b' := by
    rw [coef, G.chamber_congr fun i l => ⟨rfl, p i l⟩, G.chamber_congr fun i l => ⟨rfl, q i l⟩, coef]
  refine ⟨fun R _ _ m m' j l => ?_, fun _ _ _ => congr⟩
  have e (m : Gal R) (i) (p : i < j) : F.gal m i = m.map F.frob i := by simp [Twist.gal, p.trans l]
  exact (congr (e m) (e m')).trans (G.map_coef w m m' F.frob j).symm

end ArthurParameters.Chevalley
