import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.DoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CupProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CochainPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedCochains
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Permutations.SignOfDeletedPermutation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Tuples.SortingSuccAbove
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayDoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CechBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.BoundedCochainTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.RowsExact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.AugmentationCommutesWithDifferential
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialUnitPullback
section
namespace FermatProofs.S_DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation

set_option autoImplicit false

universe u

noncomputable section

namespace TotalHomologyEdgeMap

open DoubleComplex

section Generic

variable {R : Type u} [CommRing R] {D : DoubleComplex.Bounded R}

theorem dTot_single_apply_succ {n pp q : ℕ} (h : pp + 1 + q = n + 1)
    (j : DoubleComplex.Diag n) (x : D.C j.1.1 j.1.2) (hne : pp + 1 ≠ j.1.1) :
    DoubleComplex.dTot D n
        (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2) j x)
        ⟨(pp + 1, q), h⟩
      = D.dH pp q (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2)
          j x ⟨(pp, q), by omega⟩) := by
  match q, h with
  | 0, h => exact DoubleComplex.dTot_apply_succ_zero h _
  | q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ]
    refine add_eq_left.mpr ?_
    rw [Pi.single_eq_of_ne (fun heq => hne (congrArg (fun i => i.1.1) heq)), map_zero, smul_zero]

end Generic

section Main

variable {R : Type u} [CommRing R] {D : DoubleComplex.Bounded R}
variable {A : ℕ → Type u} [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
variable {dA : ∀ m, A m →ₗ[R] A (m + 1)} (ε : ∀ m, A m →ₗ[R] D.C 0 m)

theorem horizontalDiff_augmentation_eq_zero (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (b : ℕ) (y : A b) :
    D.dH 0 b (ε b y) = 0 := by
  have h : ε b y ∈ LinearMap.ker (D.dH 0 b) := by
    rw [hker b]; exact LinearMap.mem_range_self _ _
  exact LinearMap.mem_ker.mp h

theorem exists_aug_eq (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (b : ℕ) (x : D.C 0 b) (hx : D.dH 0 b x = 0) :
    ∃ y, ε b y = x := by
  have h : x ∈ LinearMap.range (ε b) := by
    rw [← hker b]; exact LinearMap.mem_ker.mpr hx
  exact h

theorem exists_horizontalDiff_eq_of_cocycle (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) (P Q : ℕ)
    (x : D.C (P + 1) Q) (hx : D.dH (P + 1) Q x = 0) : ∃ b : D.C P Q, D.dH P Q b = x :=
  hrows P Q (LinearMap.mem_ker.mpr hx)

def edge (m : ℕ) : A m →ₗ[R] DoubleComplex.Tot D m :=
  (LinearMap.single R (fun i : DoubleComplex.Diag m => D.C i.1.1 i.1.2) ⟨(0, m), Nat.zero_add m⟩).comp (ε m)

theorem edge_apply_zero {m : ℕ} (h : 0 + m = m) (y : A m) :
    edge ε m y ⟨(0, m), h⟩ = ε m y :=
  Pi.single_eq_same (M := fun i : DoubleComplex.Diag m => D.C i.1.1 i.1.2) _ _

theorem edge_apply_pos {m p' q : ℕ} (h : p' + 1 + q = m) (y : A m) :
    edge ε m y ⟨(p' + 1, q), h⟩ = 0 := by
  show Pi.single (M := fun i : DoubleComplex.Diag m => D.C i.1.1 i.1.2)
    ⟨(0, m), Nat.zero_add m⟩ (ε m y) ⟨(p' + 1, q), h⟩ = 0
  exact Pi.single_eq_of_ne
    (fun heq => by simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; omega) _

theorem edge_chain (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (n : ℕ) :
    DoubleComplex.dTot D n ∘ₗ edge ε n
      = edge ε (n + 1) ∘ₗ dA n := by
  refine LinearMap.ext fun y => funext fun ⟨⟨pp, q⟩, h⟩ => ?_
  show DoubleComplex.dTot D n (edge ε n y) ⟨(pp, q), h⟩
    = edge ε (n + 1) (dA n y) ⟨(pp, q), h⟩
  match pp, q, h with
  | 0, q' + 1, h =>
    obtain rfl : q' = n := by omega
    rw [DoubleComplex.dTot_apply_zero_succ, edge_apply_zero, edge_apply_zero]
    exact LinearMap.congr_fun (hεd q') y
  | p' + 1, 0, h =>
    obtain rfl : p' = n := by omega
    rw [DoubleComplex.dTot_apply_succ_zero, edge_apply_pos]
    rcases p' with _ | p''
    · rw [edge_apply_zero]
      exact horizontalDiff_augmentation_eq_zero ε hker 0 y
    · rw [edge_apply_pos, map_zero]
  | p' + 1, q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ, edge_apply_pos, edge_apply_pos, map_zero, smul_zero, add_zero]
    rcases p' with _ | p''
    · obtain rfl : q' + 1 = n := by omega
      rw [edge_apply_zero]
      exact horizontalDiff_augmentation_eq_zero ε hker (q' + 1) y
    · rw [edge_apply_pos, map_zero]

theorem stair_surj (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) (n : ℕ)
    (c : DoubleComplex.Tot D (n + 1)) (hc : DoubleComplex.dTot D (n + 1) c = 0) :
    ∃ (y : A (n + 1)) (bb : DoubleComplex.Tot D n),
      dA (n + 1) y = 0 ∧
      c = edge ε (n + 1) y + DoubleComplex.dTot D n bb := by
  suffices H : ∀ P, ∀ c : DoubleComplex.Tot D (n + 1),
      DoubleComplex.dTot D (n + 1) c = 0 →
      (∀ pp q h, P < pp → c ⟨(pp, q), h⟩ = 0) →
      ∃ y bb, dA (n + 1) y = 0 ∧
        c = edge ε (n + 1) y + DoubleComplex.dTot D n bb from
    H (n + 1) c hc fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro c hc htop
    have hdH : D.dH 0 (n + 1) (c ⟨(0, n + 1), by omega⟩) = 0 := by
      have h1 := congrFun hc ⟨(1, n + 1), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_succ,
        htop 1 n (by omega) one_pos, map_zero, smul_zero, add_zero] at h1
    obtain ⟨y, hy⟩ := exists_aug_eq ε hker (n + 1) _ hdH
    have hdy : dA (n + 1) y = 0 := by
      have hcomm : D.dV 0 (n + 1) (ε (n + 1) y)
          = ε (n + 2) (dA (n + 1) y) :=
        LinearMap.congr_fun (hεd (n + 1)) y
      refine hε (n + 2) ?_
      rw [map_zero, ← hcomm, hy]
      have h0 := congrFun hc ⟨(0, n + 2), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
    refine ⟨y, 0, hdy, funext fun ⟨⟨pp, q⟩, hpq⟩ => ?_⟩
    simp only [Pi.add_apply, map_zero, Pi.zero_apply, add_zero]
    match pp, hpq with
    | 0, hpq =>
      obtain rfl : q = n + 1 := by omega
      rw [edge_apply_zero, hy]
    | p' + 1, hpq =>
      rw [htop (p' + 1) q hpq (Nat.succ_pos _), edge_apply_pos]
  | succ P ih =>
    intro c hc htop
    by_cases hPn : P + 1 ≤ n + 1
    · have hdH : ∀ Q (hQ : P + 1 + Q = n + 1),
          D.dH (P + 1) Q (c ⟨(P + 1, Q), hQ⟩) = 0 :=
        fun Q hQ => by
          have h1 : DoubleComplex.dTot D (n + 1) c ⟨(P + 2, Q), by omega⟩ = 0 := congrFun hc _
          match Q, hQ, h1 with
          | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
          | m + 1, hQ, h1 =>
            rwa [DoubleComplex.dTot_apply_succ_succ,
              htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := exists_horizontalDiff_eq_of_cocycle hrows P (n - P) _ (hdH (n - P) (by omega))
      set b' : DoubleComplex.Tot D n :=
        Pi.single ⟨(P, n - P), by omega⟩ bτ
      have hb'ne : ∀ pp q h, (pp, q) ≠ (P, n - P) → b' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb' : ∀ Q (hQ : P + 1 + Q = n + 1),
          DoubleComplex.dTot D n b' ⟨(P + 1, Q), hQ⟩ = c ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n - P := by omega
        rw [show b' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (by simp), Pi.single_eq_same]
        exact hbτ
      set c' := c - DoubleComplex.dTot D n b'
      have hc' : DoubleComplex.dTot D (n + 1) c' = 0 := by
        simp only [c', map_sub, hc, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (DoubleComplex.dTot_comp_dTot D n) b'
      have htop' : ∀ pp q h, P < pp → c' ⟨(pp, q), h⟩ = 0 := by
        intro pp q hpq hp
        simp only [c', Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb'ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb'ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb'ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
      obtain ⟨y, b₀, hdy, hceq'⟩ := ih c' hc' htop'
      exact ⟨y, b₀ + b', hdy, by rw [map_add, ← add_assoc, ← hceq']; simp only [c', sub_add_cancel]⟩
    · exact ih c hc fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

theorem stair_inj (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) (n : ℕ) (y : A (n + 1))
    (bb : DoubleComplex.Tot D n)
    (hb : edge ε (n + 1) y = DoubleComplex.dTot D n bb) :
    ∃ y', y = dA n y' := by
  suffices H : ∀ P, ∀ bb : DoubleComplex.Tot D n,
      edge ε (n + 1) y = DoubleComplex.dTot D n bb →
      (∀ pp q h, P < pp → bb ⟨(pp, q), h⟩ = 0) →
      ∃ y', y = dA n y' from
    H n bb hb fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro bb hb htop
    have hdH : D.dH 0 n (bb ⟨(0, n), by omega⟩) = 0 := by
      have h1 := congrFun hb ⟨(1, n), by omega⟩
      rcases n with _ | n'
      · rwa [edge_apply_pos, DoubleComplex.dTot_apply_succ_zero, eq_comm] at h1
      · rwa [edge_apply_pos, DoubleComplex.dTot_apply_succ_succ,
          htop 1 n' (by omega) one_pos, map_zero, smul_zero, add_zero, eq_comm] at h1
    obtain ⟨w, hw⟩ := exists_aug_eq ε hker n _ hdH
    refine ⟨w, hε (n + 1) ?_⟩
    have h0 := congrFun hb ⟨(0, n + 1), by omega⟩
    rw [edge_apply_zero, DoubleComplex.dTot_apply_zero_succ] at h0
    have hcomm : D.dV 0 n (ε n w)
        = ε (n + 1) (dA n w) :=
      LinearMap.congr_fun (hεd n) w
    rw [← hcomm, hw]
    exact h0
  | succ P ih =>
    intro bb hb htop
    by_cases hPn : P + 1 ≤ n
    · rcases n with _ | n'
      · omega
      have hdH : ∀ Q (hQ : P + 1 + Q = n' + 1),
          D.dH (P + 1) Q (bb ⟨(P + 1, Q), hQ⟩) = 0 := fun Q hQ => by
        have h1 : DoubleComplex.dTot D (n' + 1) bb ⟨(P + 2, Q), by omega⟩ = 0 := by
          rw [← congrFun hb _, edge_apply_pos]
        match Q, hQ, h1 with
        | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
        | m + 1, hQ, h1 =>
          rwa [DoubleComplex.dTot_apply_succ_succ,
            htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := exists_horizontalDiff_eq_of_cocycle hrows P (n' - P) _ (hdH (n' - P) (by omega))
      set b'' : DoubleComplex.Tot D n' :=
        Pi.single ⟨(P, n' - P), by omega⟩ bτ
      have hb''ne : ∀ pp q h, (pp, q) ≠ (P, n' - P) → b'' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb'' : ∀ Q (hQ : P + 1 + Q = n' + 1),
          DoubleComplex.dTot D n' b'' ⟨(P + 1, Q), hQ⟩ = bb ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n' - P := by omega
        rw [show b'' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (by simp), Pi.single_eq_same]
        exact hbτ
      refine ih (bb - DoubleComplex.dTot D n' b'') ?_ ?_
      · rw [map_sub, ← LinearMap.comp_apply, DoubleComplex.dTot_comp_dTot,
          LinearMap.zero_apply, sub_zero, hb]
      · intro pp q hpq hp
        simp only [Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb'' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb''ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb''ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb''ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
    · exact ih bb hb fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

def Hedge (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (n : ℕ) :
    (LinearMap.ker (dA (n + 1)) ⧸ (LinearMap.range (dA n)).comap (LinearMap.ker (dA (n + 1))).subtype) →ₗ[R] DoubleComplex.TotalComplexCohomology D (n + 1) :=
  Submodule.mapQ _ _
    ((edge ε (n + 1)).restrict fun y hy => LinearMap.mem_ker.mpr <| by
      have hy' : dA (n + 1) y = 0 := LinearMap.mem_ker.mp hy
      have hch := LinearMap.congr_fun (edge_chain ε hεd hker (n + 1)) y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy', map_zero] at hch
      exact hch)
    (by
      rintro x ⟨y', hy'⟩
      refine ⟨edge ε n y', ?_⟩
      have hch := LinearMap.congr_fun (edge_chain ε hεd hker n) y'
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
      exact hch.trans (congrArg _ hy'))

end Main

end TotalHomologyEdgeMap

end

open DoubleComplex TotalHomologyEdgeMap

theorem solution
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R)
    (A : ℕ → Type u) [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
    (dA : ∀ m, A m →ₗ[R] A (m + 1)) (ε : ∀ m, A m →ₗ[R] D.C 0 m)
    (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) :
    (∃ e : LinearMap.ker (dA 0) ≃ₗ[R] DoubleComplex.TotalComplexCohomology D 0,
        ∀ (a : A 0) (ha : a ∈ LinearMap.ker (dA 0)),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag 0 => D.C i.1.1 i.1.2) ⟨(0, 0), rfl⟩ (ε 0 a)
              ∈ LinearMap.ker (DoubleComplex.dTot D 0),
            e ⟨a, ha⟩ = Submodule.Quotient.mk ⟨_, hE⟩) ∧
      ∀ n : ℕ, ∃ e : (LinearMap.ker (dA (n + 1)) ⧸
            (LinearMap.range (dA n)).comap (LinearMap.ker (dA (n + 1))).subtype) ≃ₗ[R] DoubleComplex.TotalComplexCohomology D (n + 1),
        ∀ (a : A (n + 1)) (ha : a ∈ LinearMap.ker (dA (n + 1))),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => D.C i.1.1 i.1.2) ⟨(0, n + 1), by omega⟩ (ε (n + 1) a)
              ∈ LinearMap.ker (DoubleComplex.dTot D (n + 1)),
            e (Submodule.Quotient.mk ⟨a, ha⟩) = Submodule.Quotient.mk ⟨_, hE⟩ := by
  classical
  refine ⟨?_, fun n => ?_⟩
  ·
    let f : LinearMap.ker (dA 0) →ₗ[R] LinearMap.ker (DoubleComplex.dTot D 0) :=
      ((edge ε 0).comp (LinearMap.ker (dA 0)).subtype).codRestrict
        (LinearMap.ker (DoubleComplex.dTot D 0))
        fun y => LinearMap.mem_ker.mpr <| by
          have hch := LinearMap.congr_fun (edge_chain ε hεd hker 0) y.1
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
          exact hch.trans ((congrArg _ (LinearMap.mem_ker.mp y.2)).trans (map_zero _))
    have hf : Function.Bijective f := by
      refine ⟨fun y₁ y₂ hy => Subtype.ext (hε 0
          ((edge_apply_zero ε (Nat.zero_add 0) y₁.1).symm.trans
            ((congrFun (Subtype.ext_iff.mp hy) ⟨(0,0), Nat.zero_add 0⟩).trans
              (edge_apply_zero ε (Nat.zero_add 0) y₂.1)))),
       fun ⟨c, hc⟩ => ?_⟩
      have hdH : D.dH 0 0 (c ⟨(0,0), Nat.zero_add 0⟩) = 0 := by
        have h1 := congrFun (LinearMap.mem_ker.mp hc) ⟨(1, 0), rfl⟩
        rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_zero] at h1
      obtain ⟨y, hy⟩ := exists_aug_eq ε hker 0 _ hdH
      have hdy : dA 0 y = 0 := by
        have hcomm : D.dV 0 0 (ε 0 y) = ε 1 (dA 0 y) := LinearMap.congr_fun (hεd 0) y
        refine hε 1 ?_
        rw [map_zero, ← hcomm, hy]
        have h0 := congrFun (LinearMap.mem_ker.mp hc) ⟨(0, 1), rfl⟩
        rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
      refine ⟨⟨y, LinearMap.mem_ker.mpr hdy⟩, Subtype.ext (funext fun ⟨⟨pp, q⟩, hpq⟩ => ?_)⟩
      obtain ⟨rfl, rfl⟩ : pp = 0 ∧ q = 0 := by omega
      exact (edge_apply_zero ε (Nat.zero_add 0) y).trans hy
    refine ⟨(LinearEquiv.ofBijective f hf).trans
        (Submodule.quotEquivOfEqBot (DoubleComplex.TotalComplexCoboundaries D 0) rfl).symm, fun a ha => ?_⟩
    exact ⟨(f ⟨a, ha⟩).2, rfl⟩
  ·
    refine ⟨LinearEquiv.ofBijective (Hedge ε hεd hker n)
      ⟨by
        rw [injective_iff_map_eq_zero]
        intro x hmap
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [Hedge, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
        obtain ⟨bb, hbb⟩ := hmap
        obtain ⟨y', hy'⟩ := stair_inj ε hε hεd hker hrows n y bb hbb.symm
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y', hy'.symm⟩,
       fun x => by
        obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, bb, hdy, hceq⟩ := stair_surj ε hε hεd hker hrows n c (LinearMap.mem_ker.mp hc)
        refine ⟨Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.mpr hdy⟩, ?_⟩
        simp only [Hedge, Submodule.mapQ_apply, Submodule.Quotient.eq]
        exact ⟨-bb, by
          show DoubleComplex.dTot D n (-bb) = edge ε (n + 1) y - c
          rw [map_neg, hceq, sub_add_eq_sub_sub, sub_self, zero_sub]⟩⟩, fun a ha => ?_⟩
    have hE : edge ε (n + 1) a ∈ LinearMap.ker (DoubleComplex.dTot D (n + 1)) := by
      rw [LinearMap.mem_ker]
      have hch := LinearMap.congr_fun (edge_chain ε hεd hker (n + 1)) a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp ha, map_zero] at hch
      exact hch
    exact ⟨hE, rfl⟩
end S_DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R)
    (A : ℕ → Type u) [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
    (dA : ∀ m, A m →ₗ[R] A (m + 1)) (ε : ∀ m, A m →ₗ[R] D.C 0 m)
    (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) :
    (∃ e : LinearMap.ker (dA 0) ≃ₗ[R] DoubleComplex.TotalComplexCohomology D 0,
        ∀ (a : A 0) (ha : a ∈ LinearMap.ker (dA 0)),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag 0 => D.C i.1.1 i.1.2) ⟨(0, 0), rfl⟩ (ε 0 a)
              ∈ LinearMap.ker (DoubleComplex.dTot D 0),
            e ⟨a, ha⟩ = Submodule.Quotient.mk ⟨_, hE⟩) ∧
      ∀ n : ℕ, ∃ e : (LinearMap.ker (dA (n + 1)) ⧸
            (LinearMap.range (dA n)).comap (LinearMap.ker (dA (n + 1))).subtype) ≃ₗ[R] DoubleComplex.TotalComplexCohomology D (n + 1),
        ∀ (a : A (n + 1)) (ha : a ∈ LinearMap.ker (dA (n + 1))),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => D.C i.1.1 i.1.2) ⟨(0, n + 1), by omega⟩ (ε (n + 1) a)
              ∈ LinearMap.ker (DoubleComplex.dTot D (n + 1)),
            e (Submodule.Quotient.mk ⟨a, ha⟩) = Submodule.Quotient.mk ⟨_, hE⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation.solution
end
section
namespace FermatProofs.S_DoubleComplex_exists_HTot_transpose_equiv_mk_eq_mk_swap

set_option autoImplicit false

universe u

namespace TotalHomologyTranspose

open DoubleComplex

variable {R : Type u} [CommRing R]

theorem neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) : ((-1 : ℤ) ^ a) = (-1) ^ b := by
  obtain ⟨k, hk⟩ := h
  have : ((-1 : ℤ) ^ a) * (-1) ^ b = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((-1 : ℤ) ^ a) = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((-1) ^ a * (-1) ^ b) * (-1) ^ b := by rw [mul_assoc]
    _ = (-1) ^ b := by rw [this, one_mul]

theorem key_succ_succ (D : DoubleComplex.Bounded R) (p' q' : ℕ) (x₁ : D.C p' (q' + 1)) (x₂ : D.C (p' + 1) q') :
    D.dH p' (q' + 1) (((-1 : ℤ) ^ (p' * (q' + 1))) • x₁) +
        ((-1 : ℤ) ^ (p' + 1)) • D.dV (p' + 1) q' (((-1 : ℤ) ^ ((p' + 1) * q')) • x₂) =
      ((-1 : ℤ) ^ ((p' + 1) * (q' + 1))) •
        (D.dV (p' + 1) q' x₂ + ((-1 : ℤ) ^ (q' + 1)) • D.dH p' (q' + 1) x₁) := by
  have h1 : ((-1 : ℤ) ^ (p' * (q' + 1))) = (-1) ^ ((p' + 1) * (q' + 1)) * (-1) ^ (q' + 1) := by
    rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨p' * (q' + 1) + (q' + 1), by ring⟩
  have h2 : ((-1 : ℤ) ^ (p' + 1)) * (-1) ^ ((p' + 1) * q') = (-1) ^ ((p' + 1) * (q' + 1)) := by
    rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨(p' + 1) * (q' + 1), by ring⟩
  rw [map_zsmul, map_zsmul, smul_smul, smul_add, smul_smul, h1, h2]
  exact add_comm _ _

end TotalHomologyTranspose

open DoubleComplex TotalHomologyTranspose

theorem solution
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R) (n : ℕ) :
    ∃ e : DoubleComplex.TotalComplexCohomology (DoubleComplex.transpose D) n ≃ₗ[R] DoubleComplex.TotalComplexCohomology D n,
      ∀ (z : DoubleComplex.Tot (DoubleComplex.transpose D) n)
        (hz : z ∈ LinearMap.ker (DoubleComplex.dTot (DoubleComplex.transpose D) n)),
        ∃ hSz : (fun pq : DoubleComplex.Diag n =>
            ((-1 : ℤ) ^ (pq.1.1 * pq.1.2)) • (show D.C pq.1.1 pq.1.2 from z ⟨(pq.1.2, pq.1.1), by have := pq.2; omega⟩))
              ∈ LinearMap.ker (DoubleComplex.dTot D n),
          e (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨_, hSz⟩ := by
  classical

  have hswap : ∀ (p q : ℕ) (M : Type u) [AddCommGroup M] (x : M),
      ((-1 : ℤ) ^ (p * q)) • (((-1 : ℤ) ^ (q * p)) • x) = x := by
    intro p q M _ x
    rw [smul_smul, ← pow_add, mul_comm q p, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  let T : ∀ m : ℕ, Tot (transpose D) m ≃ₗ[R] Tot D m := fun m =>
    { toFun := fun c i => ((-1 : ℤ) ^ (i.1.1 * i.1.2)) •
        (c ⟨(i.1.2, i.1.1), by have := i.2; dsimp only at this ⊢; omega⟩ : D.C i.1.1 i.1.2)
      invFun := fun c i => ((-1 : ℤ) ^ (i.1.1 * i.1.2)) •
        (c ⟨(i.1.2, i.1.1), by have := i.2; dsimp only at this ⊢; omega⟩ : (transpose D).C i.1.1 i.1.2)
      map_add' := fun c c' => by
        funext i
        simp only [Pi.add_apply]
        exact smul_add _ _ _
      map_smul' := fun r c => by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _
      left_inv := fun c => by
        funext i
        obtain ⟨⟨p, q⟩, h⟩ := i
        exact hswap p q _ _
      right_inv := fun c => by
        funext i
        obtain ⟨⟨p, q⟩, h⟩ := i
        exact hswap p q _ _ }
  have hTapp : ∀ (m : ℕ) (c : Tot (transpose D) m) (p q : ℕ) (h : p + q = m),
      T m c ⟨(p, q), h⟩ = ((-1 : ℤ) ^ (p * q)) • (c ⟨(q, p), by omega⟩ : D.C p q) :=
    fun m c p q h => rfl

  have hT : ∀ (m : ℕ) (c : Tot (transpose D) m), dTot D m (T m c) = T (m + 1) (dTot (transpose D) m c) := by
    intro m c
    funext i
    obtain ⟨⟨pp, qq⟩, h⟩ := i
    rw [hTapp]
    match pp, qq, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, q' + 1, h =>
      rw [dTot_apply_zero_succ, dTot_apply_succ_zero, hTapp, zero_mul, zero_mul, pow_zero, one_smul,
        one_smul]
      rfl
    | p' + 1, 0, h =>
      rw [dTot_apply_succ_zero, dTot_apply_zero_succ, hTapp, mul_zero, mul_zero, pow_zero, one_smul,
        one_smul]
      rfl
    | p' + 1, q' + 1, h =>
      rw [dTot_apply_succ_succ, dTot_apply_succ_succ, hTapp, hTapp]
      exact key_succ_succ D p' q' _ _

  have hmapker : ∀ m : ℕ, (LinearMap.ker (dTot (transpose D) m)).map (T m : Tot (transpose D) m →ₗ[R] Tot D m) =
      LinearMap.ker (dTot D m) := by
    intro m
    ext y
    rw [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [LinearMap.mem_ker] at hc
      rw [LinearEquiv.coe_coe, hT, hc, map_zero]
    · intro hy
      refine ⟨(T m).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [LinearMap.mem_ker]
      apply (T (m + 1)).injective
      rw [← hT, LinearEquiv.apply_symm_apply, hy, map_zero]
  let K : ∀ m : ℕ, LinearMap.ker (dTot (transpose D) m) ≃ₗ[R] LinearMap.ker (dTot D m) := fun m =>
    LinearEquiv.ofSubmodules (T m) _ _ (hmapker m)
  have hKval : ∀ (m : ℕ) (x : LinearMap.ker (dTot (transpose D) m)),
      ((K m x : LinearMap.ker (dTot D m)) : Tot D m) = T m (x : Tot (transpose D) m) := fun m x => rfl
  have hmapB : (TotalComplexCoboundaries (transpose D) n).map
      (K n : LinearMap.ker (dTot (transpose D) n) →ₗ[R] LinearMap.ker (dTot D n)) = TotalComplexCoboundaries D n := by
    match n with
    | 0 => exact Submodule.map_bot _
    | n' + 1 =>
      ext y
      simp only [TotalComplexCoboundaries, Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.mem_range]
      constructor
      · rintro ⟨x, ⟨c, hc⟩, rfl⟩
        refine ⟨T n' c, ?_⟩
        rw [LinearEquiv.coe_coe, hKval, ← hc, hT]
      · rintro ⟨c', hc'⟩
        have hx : T (n' + 1) (dTot (transpose D) n' ((T n').symm c')) = (y : Tot D (n' + 1)) := by
          rw [← hT, LinearEquiv.apply_symm_apply, hc']
        refine ⟨⟨dTot (transpose D) n' ((T n').symm c'), ?_⟩, ⟨(T n').symm c', rfl⟩, ?_⟩
        · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, dTot_comp_dTot, LinearMap.zero_apply]
        · apply Subtype.ext
          rw [LinearEquiv.coe_coe, hKval]
          exact hx
  refine ⟨Submodule.Quotient.equiv (TotalComplexCoboundaries (transpose D) n) (TotalComplexCoboundaries D n) (K n) hmapB, fun z hz => ?_⟩
  have hSz : T n z ∈ LinearMap.ker (dTot D n) := by
    rw [LinearMap.mem_ker, hT, LinearMap.mem_ker.mp hz, map_zero]
  exact ⟨hSz, rfl⟩
end S_DoubleComplex_exists_HTot_transpose_equiv_mk_eq_mk_swap
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.exists_HTot_transpose_equiv_mk_eq_mk_swap
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R) (n : ℕ) :
    ∃ e : DoubleComplex.TotalComplexCohomology (DoubleComplex.transpose D) n ≃ₗ[R] DoubleComplex.TotalComplexCohomology D n,
      ∀ (z : DoubleComplex.Tot (DoubleComplex.transpose D) n)
        (hz : z ∈ LinearMap.ker (DoubleComplex.dTot (DoubleComplex.transpose D) n)),
        ∃ hSz : (fun pq : DoubleComplex.Diag n =>
            ((-1 : ℤ) ^ (pq.1.1 * pq.1.2)) • (show D.C pq.1.1 pq.1.2 from z ⟨(pq.1.2, pq.1.1), by have := pq.2; omega⟩))
              ∈ LinearMap.ker (DoubleComplex.dTot D n),
          e (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨_, hSz⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_exists_HTot_transpose_equiv_mk_eq_mk_swap.solution
end
section
namespace FermatProofs.S_DoubleComplex_exists_HTot_equiv_of_levelwise_equiv_pinned

set_option autoImplicit false

universe u

namespace TotalHomologyLevelwiseEquiv

open DoubleComplex

theorem main
    {R : Type u} [CommRing R] (D D' : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, D.C p q ≃ₗ[R] D'.C p q)
    (hH : ∀ (p q : ℕ) (x : D.C p q), e (p + 1) q (D.dH p q x) = D'.dH p q (e p q x))
    (hV : ∀ (p q : ℕ) (x : D.C p q), e p (q + 1) (D.dV p q x) = D'.dV p q (e p q x))
    (n : ℕ) :
    ∃ E : DoubleComplex.TotalComplexCohomology D n ≃ₗ[R] DoubleComplex.TotalComplexCohomology D' n,
      ∀ c : ↥(LinearMap.ker (DoubleComplex.dTot D n)),
        ∃ hc : (fun i : DoubleComplex.Diag n => e i.1.1 i.1.2 (c.1 i)) ∈ LinearMap.ker (DoubleComplex.dTot D' n),
          E (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨_, hc⟩ := by
  classical

  let T : ∀ m : ℕ, Tot D m ≃ₗ[R] Tot D' m := fun m =>
    LinearEquiv.piCongrRight (fun i : Diag m => e i.1.1 i.1.2)
  have hTapp : ∀ (m : ℕ) (c : Tot D m) (i : Diag m), T m c i = e i.1.1 i.1.2 (c i) := fun m c i => rfl

  have hT : ∀ (m : ℕ) (c : Tot D m), dTot D' m (T m c) = T (m + 1) (dTot D m c) := by
    intro m c
    funext i
    obtain ⟨⟨pp, qq⟩, h⟩ := i
    rw [hTapp]
    match pp, qq, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, q' + 1, h =>
      rw [dTot_apply_zero_succ, dTot_apply_zero_succ, hTapp, hV]
    | p' + 1, 0, h =>
      rw [dTot_apply_succ_zero, dTot_apply_succ_zero, hTapp, hH]
    | p' + 1, q' + 1, h =>
      rw [dTot_apply_succ_succ, dTot_apply_succ_succ, hTapp, hTapp, map_add, map_zsmul, hH, hV]

  have hmapker : ∀ m : ℕ, (LinearMap.ker (dTot D m)).map (T m : Tot D m →ₗ[R] Tot D' m) =
      LinearMap.ker (dTot D' m) := by
    intro m
    ext y
    rw [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [LinearMap.mem_ker] at hc
      rw [LinearEquiv.coe_coe, hT, hc, map_zero]
    · intro hy
      refine ⟨(T m).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [LinearMap.mem_ker]
      apply (T (m + 1)).injective
      rw [← hT, LinearEquiv.apply_symm_apply, hy, map_zero]
  let K : ∀ m : ℕ, LinearMap.ker (dTot D m) ≃ₗ[R] LinearMap.ker (dTot D' m) := fun m =>
    LinearEquiv.ofSubmodules (T m) _ _ (hmapker m)
  have hKval : ∀ (m : ℕ) (x : LinearMap.ker (dTot D m)), ((K m x : LinearMap.ker (dTot D' m)) : Tot D' m) =
      T m (x : Tot D m) := fun m x => rfl

  have hmapB : (TotalComplexCoboundaries D n).map (K n : LinearMap.ker (dTot D n) →ₗ[R] LinearMap.ker (dTot D' n)) =
      TotalComplexCoboundaries D' n := by
    match n with
    | 0 => exact Submodule.map_bot _
    | n' + 1 =>
      ext y
      simp only [TotalComplexCoboundaries, Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.mem_range]
      constructor
      · rintro ⟨x, ⟨c, hc⟩, rfl⟩
        refine ⟨T n' c, ?_⟩
        rw [LinearEquiv.coe_coe, hKval, ← hc, hT]
      · rintro ⟨c', hc'⟩
        have hx : T (n' + 1) (dTot D n' ((T n').symm c')) = (y : Tot D' (n' + 1)) := by
          rw [← hT, LinearEquiv.apply_symm_apply, hc']
        refine ⟨⟨dTot D n' ((T n').symm c'), ?_⟩, ⟨(T n').symm c', rfl⟩, ?_⟩
        · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, dTot_comp_dTot, LinearMap.zero_apply]
        · apply Subtype.ext
          rw [LinearEquiv.coe_coe, hKval]
          exact hx

  refine ⟨Submodule.Quotient.equiv (TotalComplexCoboundaries D n) (TotalComplexCoboundaries D' n) (K n) hmapB, fun c => ?_⟩
  have hc : (fun i : Diag n => e i.1.1 i.1.2 (c.1 i)) ∈ LinearMap.ker (dTot D' n) := (K n c).2
  refine ⟨hc, ?_⟩
  rfl

end TotalHomologyLevelwiseEquiv

theorem solution
    {R : Type u} [CommRing R] (D D' : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, D.C p q ≃ₗ[R] D'.C p q)
    (hH : ∀ (p q : ℕ) (x : D.C p q), e (p + 1) q (D.dH p q x) = D'.dH p q (e p q x))
    (hV : ∀ (p q : ℕ) (x : D.C p q), e p (q + 1) (D.dV p q x) = D'.dV p q (e p q x))
    (n : ℕ) :
    ∃ E : DoubleComplex.TotalComplexCohomology D n ≃ₗ[R] DoubleComplex.TotalComplexCohomology D' n,
      ∀ c : ↥(LinearMap.ker (DoubleComplex.dTot D n)),
        ∃ hc : (fun i : DoubleComplex.Diag n => e i.1.1 i.1.2 (c.1 i)) ∈ LinearMap.ker (DoubleComplex.dTot D' n),
          E (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨_, hc⟩ :=
  TotalHomologyLevelwiseEquiv.main D D' e hH hV n
end S_DoubleComplex_exists_HTot_equiv_of_levelwise_equiv_pinned
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.exists_HTot_equiv_mk_eq_mk_of_levelwise_equiv
    {R : Type u} [CommRing R] (D D' : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, D.C p q ≃ₗ[R] D'.C p q)
    (hH : ∀ (p q : ℕ) (x : D.C p q), e (p + 1) q (D.dH p q x) = D'.dH p q (e p q x))
    (hV : ∀ (p q : ℕ) (x : D.C p q), e p (q + 1) (D.dV p q x) = D'.dV p q (e p q x))
    (n : ℕ) :
    ∃ E : DoubleComplex.TotalComplexCohomology D n ≃ₗ[R] DoubleComplex.TotalComplexCohomology D' n,
      ∀ c : ↥(LinearMap.ker (DoubleComplex.dTot D n)),
        ∃ hc : (fun i : DoubleComplex.Diag n => e i.1.1 i.1.2 (c.1 i)) ∈ LinearMap.ker (DoubleComplex.dTot D' n),
          E (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨_, hc⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_exists_HTot_equiv_of_levelwise_equiv_pinned.solution
end
section
namespace FermatProofs.OrderedDifferentialOfExtension

set_option autoImplicit false

universe u

namespace AlternatingExtensionSigns

open Equiv

section Comb

variable {ι : Type*} [LinearOrder ι] {n : ℕ}

theorem units_pow_mul_self (m : ℕ) : ((-1 : ℤˣ) ^ m) * ((-1 : ℤˣ) ^ m) = 1 := Int.units_mul_self _

theorem sorted_face_apply (u : Fin (n + 1) → ι) (hu : Function.Injective u) (j : Fin (n + 1)) (k : Fin n) :
    (u ∘ j.succAbove) (Tuple.sort (u ∘ j.succAbove) k) = (u ∘ Tuple.sort u) (((Tuple.sort u).symm j).succAbove k) := by
  show u (j.succAbove (Tuple.sort (u ∘ j.succAbove) k)) = u (Tuple.sort u (((Tuple.sort u).symm j).succAbove k))
  rw [Tuple.succAbove_sort_comp_succAbove_eq u hu j k]

theorem sign_sort_face (u : Fin (n + 1) → ι) (hu : Function.Injective u) (j : Fin (n + 1)) :
    Equiv.Perm.sign (Tuple.sort (u ∘ j.succAbove)) =
      (-1) ^ ((((Tuple.sort u).symm j) : ℕ) + (j : ℕ)) * Equiv.Perm.sign (Tuple.sort u) := by
  set σ := Tuple.sort u with hσ
  set i := σ.symm j with hi
  have hσi : σ i = j := by rw [hi, Equiv.apply_symm_apply]
  obtain ⟨τ, hτ, hsign⟩ := Equiv.Perm.exists_comp_succAbove_eq_succAbove_comp_and_sign_eq σ i
  rw [hσi] at hτ hsign
  have hτeq : τ = Tuple.sort (u ∘ j.succAbove) := by
    refine Equiv.ext fun k => ?_
    apply Fin.succAbove_right_injective (p := j)
    show j.succAbove (τ k) = j.succAbove (Tuple.sort (u ∘ j.succAbove) k)
    rw [← hτ k, Tuple.succAbove_sort_comp_succAbove_eq u hu j k]
  rw [← hτeq, hsign, ← mul_assoc, units_pow_mul_self, one_mul]

theorem collision (u : Fin (n + 1) → ι) {a b : Fin (n + 1)} (hab : a ≠ b) (huab : u a = u b)
    (ha : Function.Injective (u ∘ a.succAbove)) :
    Function.Injective (u ∘ b.succAbove) ∧
    (u ∘ b.succAbove) ∘ Tuple.sort (u ∘ b.succAbove) = (u ∘ a.succAbove) ∘ Tuple.sort (u ∘ a.succAbove) ∧
    Equiv.Perm.sign (Tuple.sort (u ∘ b.succAbove)) = -((-1) ^ ((a : ℕ) + (b : ℕ)) * Equiv.Perm.sign (Tuple.sort (u ∘ a.succAbove))) := by
  obtain ⟨π, hπ, hsign⟩ := Equiv.Perm.exists_comp_succAbove_eq_succAbove_comp_and_sign_eq (Equiv.swap a b) b
  rw [Equiv.swap_apply_right] at hπ hsign

  have hcomp : u ∘ b.succAbove = (u ∘ a.succAbove) ∘ π := by
    funext k
    show u (b.succAbove k) = u (a.succAbove (π k))
    rw [← hπ k]
    by_cases hk : b.succAbove k = a
    · rw [hk, Equiv.swap_apply_left, huab]
    · rw [Equiv.swap_apply_of_ne_of_ne hk (Fin.succAbove_ne b k)]
  have hinjb : Function.Injective (u ∘ b.succAbove) := by rw [hcomp]; exact ha.comp π.injective
  refine ⟨hinjb, ?_, ?_⟩
  · rw [hcomp]; exact Tuple.comp_perm_comp_sort_eq_comp_sort
  ·
    have hsort : π⁻¹ * Tuple.sort (u ∘ a.succAbove) = Tuple.sort (u ∘ b.succAbove) := by
      rw [Tuple.eq_sort_iff]
      refine ⟨?_, ?_⟩
      · rw [hcomp]
        intro x y hxy
        show ((u ∘ a.succAbove) ∘ π) ((π⁻¹ * Tuple.sort (u ∘ a.succAbove)) x) ≤ ((u ∘ a.succAbove) ∘ π) ((π⁻¹ * Tuple.sort (u ∘ a.succAbove)) y)
        have hππ : ∀ z, π (π⁻¹ z) = z := fun z => Equiv.apply_symm_apply π z
        simp only [Function.comp_apply, Equiv.Perm.coe_mul, hππ]
        exact Tuple.monotone_sort (u ∘ a.succAbove) hxy
      · intro x y hxy heq
        exact absurd ((π⁻¹ * Tuple.sort (u ∘ a.succAbove)).injective (hinjb heq) ▸ hxy) (lt_irrefl _)
    rw [← hsort, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Equiv.Perm.sign_swap hab] at *

    have hπs : Equiv.Perm.sign π = -((-1) ^ ((a : ℕ) + (b : ℕ))) := by
      have := hsign
      rw [add_comm] at this
      calc Equiv.Perm.sign π = ((-1) ^ ((a : ℕ) + (b : ℕ)) * (-1) ^ ((a : ℕ) + (b : ℕ))) * Equiv.Perm.sign π := by
            rw [units_pow_mul_self, one_mul]
        _ = (-1) ^ ((a : ℕ) + (b : ℕ)) * -1 := by rw [mul_assoc, ← this]
        _ = -((-1) ^ ((a : ℕ) + (b : ℕ))) := mul_neg_one _
    rw [hπs, neg_mul]

theorem exists_partner (u : Fin (n + 1) → ι) (hu : ¬ Function.Injective u) {a : Fin (n + 1)}
    (ha : Function.Injective (u ∘ a.succAbove)) :
    ∃ b, b ≠ a ∧ u a = u b ∧ ∀ c, c ≠ a → c ≠ b → ¬ Function.Injective (u ∘ c.succAbove) := by

  have : ∃ x y, x ≠ y ∧ u x = u y := by
    by_contra h; push Not at h; exact hu fun x y hxy => by_contra fun hne => h x y hne hxy
  obtain ⟨x, y, hxy, huxy⟩ := this

  have key : ∀ x y, x ≠ y → u x = u y → x = a ∨ y = a := by
    intro x y hxy huxy
    by_contra h; push Not at h
    obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq h.1
    obtain ⟨y', hy'⟩ := Fin.exists_succAbove_eq h.2
    have : x' = y' := ha (by show u (a.succAbove x') = u (a.succAbove y'); rw [hx', hy', huxy])
    exact hxy (by rw [← hx', ← hy', this])

  have hb : ∃ b, b ≠ a ∧ u a = u b := by
    rcases key x y hxy huxy with rfl | rfl
    · exact ⟨y, hxy.symm, huxy⟩
    · exact ⟨x, hxy, huxy.symm⟩
  obtain ⟨b, hba, huab⟩ := hb
  refine ⟨b, hba, huab, fun c hca hcb hinj => ?_⟩
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hca.symm
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hcb.symm
  have : a' = b' := hinj (by show u (c.succAbove a') = u (c.succAbove b'); rw [ha', hb', huab])
  exact hba (by rw [← hb', ← ha', this])

end Comb

theorem val_negOne_pow (m : ℕ) : (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) = (-1 : ℤ) ^ m := by
  have h1 : (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) = ((-1 : ℤˣ) : ℤ) ^ m := Units.val_pow_eq_pow_val _ _
  rw [h1, Units.val_neg, Units.val_one]

end AlternatingExtensionSigns

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.Scheme.OrderedAffineCover

namespace AlternatingExtensionChainMap

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
  (F : OModulePresheaf π) (K : V.OrderedAffineCover) {m : ℕ} (z : F.cochain K m)

noncomputable def qb (T : K.Idx m) (W : V.Opens) (hW : W ≤ K.inter T) : F.obj W := F.res hW (z T)

theorem res_cochainComponent (T : K.Idx m) {W W' : V.Opens} (hW : W ≤ K.inter T) (hW' : W' ≤ W) (hW'' : W' ≤ K.inter T) :
    F.res hW' (qb F K z T W hW) = qb F K z T W' hW'' := by
  unfold qb; rw [F.res_res]

theorem qb_eq_of_idx_eq {T T' : K.Idx m} (e : T = T') (W : V.Opens) (hW : W ≤ K.inter T) (hW' : W ≤ K.inter T') :
    qb F K z T W hW = qb F K z T' W hW' := by
  subst e; rfl

end AlternatingExtensionChainMap

open AlternatingExtensionSigns AlternatingExtensionChainMap in
theorem od_oext_eq_oext_d_aux
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.od K n (F.orderedCochainExtension K n z) = F.orderedCochainExtension K (n + 1) (F.d K n z) := by
  classical
  funext t
  rw [orderedCochainDiff_apply]
  have hterm : ∀ (j : Fin (n + 2)) (hj : Function.Injective (K.orderedFace t j)),
      F.res (K.orderedInter_le_orderedInter_orderedFace t j) (F.orderedCochainExtension K n z (K.orderedFace t j)) =
      ((Equiv.Perm.sign (Tuple.sort (K.orderedFace t j)) : ℤˣ) : ℤ) •
        qb F K z (K.orderedSort (K.orderedFace t j) hj) (K.orderedInter t)
          ((K.orderedInter_le_orderedInter_orderedFace t j).trans (K.orderedInter_le_inter_orderedSort (K.orderedFace t j) hj)) := by
    intro j hj
    rw [orderedCochainExtend_apply_of_injective _ _ _ _ _ hj, map_zsmul]
    congr 1
    exact res_cochainComponent F K z _ _ _ _
  have hterm0 : ∀ (j : Fin (n + 2)) (hj : ¬ Function.Injective (K.orderedFace t j)),
      F.res (K.orderedInter_le_orderedInter_orderedFace t j) (F.orderedCochainExtension K n z (K.orderedFace t j)) = 0 := by
    intro j hj
    rw [orderedCochainExtend_apply_of_not_injective _ _ _ _ _ hj, map_zero]
  by_cases hinj : Function.Injective t
  · set σ := Tuple.sort t with hσ
    set S := K.orderedSort t hinj with hS
    have hle : K.orderedInter t ≤ K.inter S := K.orderedInter_le_inter_orderedSort t hinj
    have hfinj : ∀ j : Fin (n + 2), Function.Injective (K.orderedFace t j) := fun j =>
      hinj.comp Fin.succAbove_right_injective
    have hface : ∀ j : Fin (n + 2), K.orderedSort (K.orderedFace t j) (hfinj j) = K.face S (σ.symm j) := by
      intro j
      apply Subtype.ext
      funext k
      show ((t ∘ Fin.succAbove j) ∘ Tuple.sort (t ∘ Fin.succAbove j)) k = ((t ∘ Tuple.sort t) ∘ Fin.succAbove (σ.symm j)) k
      exact sorted_face_apply t hinj j k
    have hleS : ∀ i, K.orderedInter t ≤ K.inter (K.face S i) := fun i => hle.trans (K.inter_le_inter_face S i)
    have hL : ∀ j : Fin (n + 2),
        (-1 : ℤ) ^ (j : ℕ) • F.res (K.orderedInter_le_orderedInter_orderedFace t j) (F.orderedCochainExtension K n z (K.orderedFace t j)) =
        ((-1 : ℤ) ^ (j : ℕ) * ((((-1) ^ (((σ.symm j) : ℕ) + (j : ℕ)) * Equiv.Perm.sign σ : ℤˣ)) : ℤ)) •
          qb F K z (K.face S (σ.symm j)) (K.orderedInter t) (hleS (σ.symm j)) := by
      intro j
      rw [hterm j (hfinj j), qb_eq_of_idx_eq F K z (hface j) _ _ (hleS (σ.symm j)),
        show Tuple.sort (K.orderedFace t j) = Tuple.sort (t ∘ j.succAbove) from rfl, sign_sort_face t hinj j, smul_smul]
    rw [Finset.sum_congr rfl (fun j _ => hL j)]
    rw [orderedCochainExtend_apply_of_injective _ _ _ _ _ hinj, d_apply]
    symm
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [map_zsmul, smul_smul, Equiv.symm_apply_apply]
    rw [show F.res hle (F.res (K.inter_le_inter_face S i) (z (K.face S i))) = qb F K z (K.face S i) (K.orderedInter t) (hleS i) from
      by unfold qb; rw [F.res_res]]
    congr 1
    rw [Units.val_mul, val_negOne_pow, pow_add]
    have h2 : ((-1 : ℤ) ^ ((σ i : Fin (n + 2)) : ℕ)) * ((-1 : ℤ) ^ ((σ i : Fin (n + 2)) : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-((-1 : ℤ) ^ (i : ℕ)) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) * h2
  · rw [orderedCochainExtend_apply_of_not_injective _ _ _ _ _ hinj]
    by_cases hnone : ∀ j : Fin (n + 2), ¬ Function.Injective (K.orderedFace t j)
    · exact Finset.sum_eq_zero fun j _ => by rw [hterm0 j (hnone j), smul_zero]
    push Not at hnone
    obtain ⟨a, ha⟩ := hnone
    obtain ⟨b, hba, huab, hothers⟩ := exists_partner t hinj (a := a) ha
    obtain ⟨hb, hsorted, hsignb⟩ := collision t hba.symm huab ha
    rw [Fintype.sum_eq_add a b hba.symm (fun c hc => by rw [hterm0 c (hothers c hc.1 hc.2), smul_zero]),
      hterm a ha, hterm b hb]
    have hidx : K.orderedSort (K.orderedFace t b) hb = K.orderedSort (K.orderedFace t a) ha := by
      apply Subtype.ext
      exact hsorted
    have hlea : K.orderedInter t ≤ K.inter (K.orderedSort (K.orderedFace t a) ha) :=
      (K.orderedInter_le_orderedInter_orderedFace t a).trans (K.orderedInter_le_inter_orderedSort (K.orderedFace t a) ha)
    rw [qb_eq_of_idx_eq F K z hidx _ _ hlea]
    show (-1 : ℤ) ^ (a : ℕ) • (((Equiv.Perm.sign (Tuple.sort (t ∘ a.succAbove)) : ℤˣ) : ℤ) •
          qb F K z (K.orderedSort (K.orderedFace t a) ha) (K.orderedInter t) hlea) +
        (-1 : ℤ) ^ (b : ℕ) • (((Equiv.Perm.sign (Tuple.sort (t ∘ b.succAbove)) : ℤˣ) : ℤ) •
          qb F K z (K.orderedSort (K.orderedFace t a) ha) (K.orderedInter t) hlea) = 0
    rw [smul_smul, smul_smul, ← add_smul, hsignb, Units.val_neg, Units.val_mul, val_negOne_pow, pow_add]
    have h2 : ((-1 : ℤ) ^ (b : ℕ)) * ((-1 : ℤ) ^ (b : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have : (-1 : ℤ) ^ (a : ℕ) * ((Equiv.Perm.sign (Tuple.sort (t ∘ a.succAbove)) : ℤˣ) : ℤ) +
        (-1 : ℤ) ^ (b : ℕ) * -((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) * ((Equiv.Perm.sign (Tuple.sort (t ∘ a.succAbove)) : ℤˣ) : ℤ)) = 0 := by
      linear_combination (-((-1 : ℤ) ^ (a : ℕ)) * ((Equiv.Perm.sign (Tuple.sort (t ∘ a.succAbove)) : ℤˣ) : ℤ)) * h2
    rw [this, zero_smul]

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.od K n (F.orderedCochainExtension K n z) = F.orderedCochainExtension K (n + 1) (F.d K n z) :=
  od_oext_eq_oext_d_aux F K n z
end OrderedDifferentialOfExtension
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.od_oext_eq_oext_d
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.od K n (F.orderedCochainExtension K n z) = F.orderedCochainExtension K (n + 1) (F.d K n z) := by p2m_exact_reverting @_root_.FermatProofs.OrderedDifferentialOfExtension.solution
end
section
namespace FermatProofs.OrderedRestrictionOfExtension

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OrderedCochainIdentities
open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.Scheme.OrderedAffineCover

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}

theorem orderedRestrict_orderedDifferential (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (c : F.orderedCochain K n) :
    F.orderedCochainRestriction K (n + 1) (F.od K n c) = F.d K n (F.orderedCochainRestriction K n c) := by
  funext s
  rw [orderedCochainRestrict_apply, orderedCochainDiff_apply, d_apply]
  rfl

theorem orderedRestrict_orderedExtend (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.orderedCochainRestriction K n (F.orderedCochainExtension K n z) = z := by
  funext s
  have hinj : Function.Injective s.1 := s.2.injective
  have hsort : Tuple.sort s.1 = Equiv.refl _ := (Tuple.sort_eq_refl_iff_monotone).2 s.2.monotone
  have hs : K.orderedSort s.1 hinj = s := Subtype.ext (by rw [orderedSort_val, hsort]; rfl)
  have key : ∀ (s' : K.Idx n) (e : s' = s) (h₁ : K.orderedInter s.1 ≤ K.inter s'),
      F.res h₁ (z s') = (show F.obj (K.orderedInter s.1) from z s) := by
    intro s' e h₁; subst e; exact F.res_refl_apply _ _
  rw [orderedCochainRestrict_apply, orderedCochainExtend_apply_of_injective _ _ _ _ _ hinj, key _ hs, hsort, Equiv.Perm.sign_refl, Units.val_one,
    one_smul]

theorem ores_orderedCup (F : OModulePresheaf π) (K : V.OrderedAffineCover) (a b n : ℕ) (hn : a + b = n)
    (α : (OModulePresheaf.unit π).orderedCochain K a) (β : F.orderedCochain K b) :
    F.orderedCochainRestriction K n (F.orderedCup K a b n hn α β) = F.cup K a b n hn ((OModulePresheaf.unit π).orderedCochainRestriction K a α) (F.orderedCochainRestriction K b β) := by
  funext s
  rfl

variable {R' : Type u} [CommRing R'] {X Y : Scheme.{u}}

theorem ores_orderedUnitPullback_oext
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).orderedCochainRestriction 𝒲 n
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCochainExtension 𝒦 n z)) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by
  classical
  funext s
  rw [orderedCochainRestrict_apply, orderedUnitPullback_apply]
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · rw [orderedCochainExtend_apply_of_injective _ _ _ _ _ hinj, unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj]
    change (X.presheaf.map (homOfLE (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam s.1)).op).hom
        ((h.app (𝒦.orderedInter (lam ∘ s.1))).hom
          (((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) •
            (show Γ(Y, 𝒦.orderedInter (lam ∘ s.1)) from
              (Y.presheaf.map (homOfLE (𝒦.orderedInter_le_inter_orderedSort (lam ∘ s.1) hinj)).op).hom (z (𝒦.orderedSort (lam ∘ s.1) hinj))))) = _
    rw [map_zsmul, map_zsmul]
    congr 1
    change ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_inter_orderedSort (lam ∘ s.1) hinj)).op ≫
        h.appLE (𝒦.orderedInter (lam ∘ s.1)) (𝒲.orderedInter s.1) (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam s.1))).hom
        (z (𝒦.orderedSort (lam ∘ s.1) hinj)) =
      (h.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).hom
        (z (𝒲.sortIdx 𝒦 lam s hinj))
    rw [Scheme.Hom.map_appLE]
    rfl
  · rw [orderedCochainExtend_apply_of_not_injective _ _ _ _ _ hinj, unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj]
    change (X.presheaf.map _).hom ((h.app _).hom (0 : Γ(Y, 𝒦.orderedInter (lam ∘ s.1)))) = (0 : Γ(X, 𝒲.inter s))
    rw [map_zero, map_zero]

theorem od_orderedUnitPullback
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (c : (OModulePresheaf.unit πY).orderedCochain 𝒦 n) :
    (OModulePresheaf.unit πX).od 𝒲 n (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n c) =
      OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam (n + 1) ((OModulePresheaf.unit πY).od 𝒦 n c) := by
  funext t
  rw [orderedCochainDiff_apply, orderedUnitPullback_apply, orderedCochainDiff_apply]
  change _ = (X.presheaf.map _).hom ((h.app _).hom (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (show Γ(Y, 𝒦.orderedInter (lam ∘ t)) from (OModulePresheaf.unit πY).res (𝒦.orderedInter_le_orderedInter_orderedFace (lam ∘ t) j) (c (𝒦.orderedFace (lam ∘ t) j)))))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, orderedUnitPullback_apply]
  change ((-1 : ℤ) ^ (j : ℕ)) • ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedFace t j)) ≫
      X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedFace t j)).op).hom (c (lam ∘ 𝒲.orderedFace t j))) =
    ((-1 : ℤ) ^ (j : ℕ)) • ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedFace (lam ∘ t) j)).op ≫
      h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t))).hom (c (𝒦.orderedFace (lam ∘ t) j))
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rfl

theorem orderedUnitPullback_orderedCup
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (a b n : ℕ) (hn : a + b = n)
    (α : (OModulePresheaf.unit πY).orderedCochain 𝒦 a) (β : (OModulePresheaf.unit πY).orderedCochain 𝒦 b) :
    OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCup 𝒦 a b n hn α β) =
      (OModulePresheaf.unit πX).orderedCup 𝒲 a b n hn
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam a α)
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam b β) := by
  funext t
  rw [orderedUnitPullback_apply, orderedCup_apply, orderedCup_apply, orderedUnitPullback_apply, orderedUnitPullback_apply]
  change (h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t)).hom
      ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedFrontFace a b n hn (lam ∘ t))).op).hom (α (𝒦.orderedFrontFace a b n hn (lam ∘ t))) *
        (Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedBackFace a b n hn (lam ∘ t))).op).hom (β (𝒦.orderedBackFace a b n hn (lam ∘ t)))) =
    (X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedFrontFace a b n hn t)).op).hom
        ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedFrontFace a b n hn t))).hom (α (lam ∘ 𝒲.orderedFrontFace a b n hn t))) *
      (X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedBackFace a b n hn t)).op).hom
        ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedBackFace a b n hn t))).hom (β (lam ∘ 𝒲.orderedBackFace a b n hn t)))
  rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
  rfl

end OrderedCochainIdentities

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.orderedCochainRestriction K n (F.orderedCochainExtension K n z) = z :=
  OrderedCochainIdentities.orderedRestrict_orderedExtend F K n z
end OrderedRestrictionOfExtension
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.orderedRestrict_orderedExtend
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.orderedCochainRestriction K n (F.orderedCochainExtension K n z) = z := by p2m_exact_reverting @_root_.FermatProofs.OrderedRestrictionOfExtension.solution
end
section
namespace FermatProofs.OrderedUnitPullbackExtension

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OrderedCochainIdentities
open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.Scheme.OrderedAffineCover

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}

theorem orderedRestrict_orderedDifferential (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (c : F.orderedCochain K n) :
    F.orderedCochainRestriction K (n + 1) (F.od K n c) = F.d K n (F.orderedCochainRestriction K n c) := by
  funext s
  rw [orderedCochainRestrict_apply, orderedCochainDiff_apply, d_apply]
  rfl

theorem orderedRestrict_orderedExtend (F : OModulePresheaf π) (K : V.OrderedAffineCover) (n : ℕ) (z : F.cochain K n) :
    F.orderedCochainRestriction K n (F.orderedCochainExtension K n z) = z := by
  funext s
  have hinj : Function.Injective s.1 := s.2.injective
  have hsort : Tuple.sort s.1 = Equiv.refl _ := (Tuple.sort_eq_refl_iff_monotone).2 s.2.monotone
  have hs : K.orderedSort s.1 hinj = s := Subtype.ext (by rw [orderedSort_val, hsort]; rfl)
  have key : ∀ (s' : K.Idx n) (e : s' = s) (h₁ : K.orderedInter s.1 ≤ K.inter s'),
      F.res h₁ (z s') = (show F.obj (K.orderedInter s.1) from z s) := by
    intro s' e h₁; subst e; exact F.res_refl_apply _ _
  rw [orderedCochainRestrict_apply, orderedCochainExtend_apply_of_injective _ _ _ _ _ hinj, key _ hs, hsort, Equiv.Perm.sign_refl, Units.val_one,
    one_smul]

theorem ores_orderedCup (F : OModulePresheaf π) (K : V.OrderedAffineCover) (a b n : ℕ) (hn : a + b = n)
    (α : (OModulePresheaf.unit π).orderedCochain K a) (β : F.orderedCochain K b) :
    F.orderedCochainRestriction K n (F.orderedCup K a b n hn α β) = F.cup K a b n hn ((OModulePresheaf.unit π).orderedCochainRestriction K a α) (F.orderedCochainRestriction K b β) := by
  funext s
  rfl

variable {R' : Type u} [CommRing R'] {X Y : Scheme.{u}}

theorem ores_orderedUnitPullback_oext
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).orderedCochainRestriction 𝒲 n
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCochainExtension 𝒦 n z)) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by
  classical
  funext s
  rw [orderedCochainRestrict_apply, orderedUnitPullback_apply]
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · rw [orderedCochainExtend_apply_of_injective _ _ _ _ _ hinj, unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj]
    change (X.presheaf.map (homOfLE (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam s.1)).op).hom
        ((h.app (𝒦.orderedInter (lam ∘ s.1))).hom
          (((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) •
            (show Γ(Y, 𝒦.orderedInter (lam ∘ s.1)) from
              (Y.presheaf.map (homOfLE (𝒦.orderedInter_le_inter_orderedSort (lam ∘ s.1) hinj)).op).hom (z (𝒦.orderedSort (lam ∘ s.1) hinj))))) = _
    rw [map_zsmul, map_zsmul]
    congr 1
    change ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_inter_orderedSort (lam ∘ s.1) hinj)).op ≫
        h.appLE (𝒦.orderedInter (lam ∘ s.1)) (𝒲.orderedInter s.1) (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam s.1))).hom
        (z (𝒦.orderedSort (lam ∘ s.1) hinj)) =
      (h.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).hom
        (z (𝒲.sortIdx 𝒦 lam s hinj))
    rw [Scheme.Hom.map_appLE]
    rfl
  · rw [orderedCochainExtend_apply_of_not_injective _ _ _ _ _ hinj, unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj]
    change (X.presheaf.map _).hom ((h.app _).hom (0 : Γ(Y, 𝒦.orderedInter (lam ∘ s.1)))) = (0 : Γ(X, 𝒲.inter s))
    rw [map_zero, map_zero]

theorem od_orderedUnitPullback
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (c : (OModulePresheaf.unit πY).orderedCochain 𝒦 n) :
    (OModulePresheaf.unit πX).od 𝒲 n (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n c) =
      OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam (n + 1) ((OModulePresheaf.unit πY).od 𝒦 n c) := by
  funext t
  rw [orderedCochainDiff_apply, orderedUnitPullback_apply, orderedCochainDiff_apply]
  change _ = (X.presheaf.map _).hom ((h.app _).hom (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (show Γ(Y, 𝒦.orderedInter (lam ∘ t)) from (OModulePresheaf.unit πY).res (𝒦.orderedInter_le_orderedInter_orderedFace (lam ∘ t) j) (c (𝒦.orderedFace (lam ∘ t) j)))))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, orderedUnitPullback_apply]
  change ((-1 : ℤ) ^ (j : ℕ)) • ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedFace t j)) ≫
      X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedFace t j)).op).hom (c (lam ∘ 𝒲.orderedFace t j))) =
    ((-1 : ℤ) ^ (j : ℕ)) • ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedFace (lam ∘ t) j)).op ≫
      h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t))).hom (c (𝒦.orderedFace (lam ∘ t) j))
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rfl

theorem orderedUnitPullback_orderedCup
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (a b n : ℕ) (hn : a + b = n)
    (α : (OModulePresheaf.unit πY).orderedCochain 𝒦 a) (β : (OModulePresheaf.unit πY).orderedCochain 𝒦 b) :
    OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCup 𝒦 a b n hn α β) =
      (OModulePresheaf.unit πX).orderedCup 𝒲 a b n hn
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam a α)
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam b β) := by
  funext t
  rw [orderedUnitPullback_apply, orderedCup_apply, orderedCup_apply, orderedUnitPullback_apply, orderedUnitPullback_apply]
  change (h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t)).hom
      ((Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedFrontFace a b n hn (lam ∘ t))).op).hom (α (𝒦.orderedFrontFace a b n hn (lam ∘ t))) *
        (Y.presheaf.map (homOfLE (𝒦.orderedInter_le_orderedInter_orderedBackFace a b n hn (lam ∘ t))).op).hom (β (𝒦.orderedBackFace a b n hn (lam ∘ t)))) =
    (X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedFrontFace a b n hn t)).op).hom
        ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedFrontFace a b n hn t))).hom (α (lam ∘ 𝒲.orderedFrontFace a b n hn t))) *
      (X.presheaf.map (homOfLE (𝒲.orderedInter_le_orderedInter_orderedBackFace a b n hn t)).op).hom
        ((h.appLE _ _ (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam (𝒲.orderedBackFace a b n hn t))).hom (β (lam ∘ 𝒲.orderedBackFace a b n hn t)))
  rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
  rfl

end OrderedCochainIdentities

theorem solution
    {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).orderedCochainRestriction 𝒲 n
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCochainExtension 𝒦 n z)) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z :=
  OrderedCochainIdentities.ores_orderedUnitPullback_oext πX πY h 𝒲 𝒦 lam hlam n z
end OrderedUnitPullbackExtension
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.ores_orderedUnitPullback_oext
    {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).orderedCochainRestriction 𝒲 n
        (OModulePresheaf.orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((OModulePresheaf.unit πY).orderedCochainExtension 𝒦 n z)) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by p2m_exact_reverting @_root_.FermatProofs.OrderedUnitPullbackExtension.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_dTot_eq_single_biAug_unitPullback_sub_single_id

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace IndexConcatenation
p2m_open "AlgebraicGeometry.Scheme.OrderedAffineCover"

variable {X : Scheme.{u}} (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι)

def cat {a b : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx b) (m : ℕ) (hm : a + b + 2 = m) : Fin m → 𝔓.ι :=
  fun k => if h : (k : ℕ) < a + 1 then σ.1 ⟨k, h⟩ else lam (τ.1 ⟨k - (a + 1), by omega⟩)

theorem cat_apply_lt {a b : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx b) (m : ℕ) (hm : a + b + 2 = m) (k : Fin m)
    (h : (k : ℕ) < a + 1) : cat 𝔓 𝒲 lam σ τ m hm k = σ.1 ⟨k, h⟩ := by
  simp only [cat, dif_pos h]

theorem cat_apply_ge {a b : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx b) (m : ℕ) (hm : a + b + 2 = m) (k : Fin m)
    (h : ¬ (k : ℕ) < a + 1) : cat 𝔓 𝒲 lam σ τ m hm k = lam (τ.1 ⟨k - (a + 1), by omega⟩) := by
  simp only [cat, dif_neg h]

omit 𝔓 𝒲 lam in
theorem val_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  by_cases hi : Fin.castSucc i < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi, if_pos (by simpa [Fin.lt_def] using hi)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 hi), if_neg (by simpa [Fin.lt_def] using hi)]; rfl

theorem orderedFace_cat_left {a b n : ℕ} (σ : 𝔓.Idx (a + 1)) (τ : 𝒲.Idx b) (hm : a + 1 + b + 2 = n + 3)
    (j : Fin (a + 2)) (hj : (j : ℕ) < n + 3) :
    𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ (n + 3) hm) ⟨j, hj⟩ = cat 𝔓 𝒲 lam (𝔓.face σ j) τ (n + 2) (by omega) := by
  funext k
  rw [orderedFace_apply]
  have hv : (((⟨j, hj⟩ : Fin (n + 3)).succAbove k) : ℕ) = if (k : ℕ) < j then (k : ℕ) else (k : ℕ) + 1 :=
    val_succAbove _ _
  by_cases hk : (k : ℕ) < a + 1
  · rw [cat_apply_lt _ _ _ _ _ _ _ _ hk, face_val, Function.comp_apply]
    have h1 : ((⟨j, hj⟩ : Fin (n + 3)).succAbove k : ℕ) < a + 1 + 1 := by rw [hv]; split_ifs <;> omega
    rw [cat_apply_lt _ _ _ _ _ _ _ _ h1]
    refine congrArg σ.1 (Fin.ext ?_)
    have hv2 := val_succAbove j ⟨(k : ℕ), hk⟩
    simp only [Fin.val_mk] at hv2 ⊢
    split_ifs at hv hv2 <;> omega
  · have h1 : ¬ ((⟨j, hj⟩ : Fin (n + 3)).succAbove k : ℕ) < a + 1 + 1 := by rw [hv]; split_ifs <;> omega
    rw [cat_apply_ge _ _ _ _ _ _ _ _ hk, cat_apply_ge _ _ _ _ _ _ _ _ h1]
    refine congrArg lam (congrArg τ.1 (Fin.ext ?_))
    simp only [Fin.val_mk]
    split_ifs at hv <;> omega

theorem orderedFace_cat_right {a b n : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx (b + 1)) (hm : a + (b + 1) + 2 = n + 3)
    (j : Fin (b + 2)) (hj : a + 1 + (j : ℕ) < n + 3) :
    𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ (n + 3) hm) ⟨a + 1 + j, hj⟩ = cat 𝔓 𝒲 lam σ (𝒲.face τ j) (n + 2) (by omega) := by
  funext k
  rw [orderedFace_apply]
  have hv : (((⟨a + 1 + j, hj⟩ : Fin (n + 3)).succAbove k) : ℕ) = if (k : ℕ) < a + 1 + j then (k : ℕ) else (k : ℕ) + 1 :=
    val_succAbove _ _
  by_cases hk : (k : ℕ) < a + 1
  · have h1 : ((⟨a + 1 + j, hj⟩ : Fin (n + 3)).succAbove k : ℕ) < a + 1 := by rw [hv]; split_ifs <;> omega
    rw [cat_apply_lt _ _ _ _ _ _ _ _ hk, cat_apply_lt _ _ _ _ _ _ _ _ h1]
    refine congrArg σ.1 (Fin.ext ?_)
    simp only [Fin.val_mk]
    split_ifs at hv <;> omega
  · have h1 : ¬ ((⟨a + 1 + j, hj⟩ : Fin (n + 3)).succAbove k : ℕ) < a + 1 := by rw [hv]; split_ifs <;> omega
    rw [cat_apply_ge _ _ _ _ _ _ _ _ hk, cat_apply_ge _ _ _ _ _ _ _ _ h1, face_val, Function.comp_apply]
    refine congrArg lam (congrArg τ.1 (Fin.ext ?_))
    have hv2 := val_succAbove j ⟨(k : ℕ) - (a + 1), by omega⟩
    simp only [Fin.val_mk] at hv2 ⊢
    split_ifs at hv hv2 <;> omega

theorem orderedFace_cat_zero {b : ℕ} (σ : 𝔓.Idx 0) (τ : 𝒲.Idx b) (hm : 0 + b + 2 = b + 2) :
    𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ (b + 2) hm) 0 = lam ∘ τ.1 := by
  funext k
  rw [orderedFace_apply, Fin.succAbove_zero, cat_apply_ge _ _ _ _ _ _ _ _ (by simp), Function.comp_apply]
  exact congrArg lam (congrArg τ.1 (Fin.ext (by simp)))

theorem orderedFace_cat_last {a : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx 0) (hm : a + 0 + 2 = a + 2) :
    𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ (a + 2) hm) (Fin.last (a + 1)) = σ.1 := by
  funext k
  rw [orderedFace_apply, Fin.succAbove_last, cat_apply_lt _ _ _ _ _ _ _ _ (by simp only [Fin.val_castSucc]; omega)]
  rfl

theorem cat_castSucc {a : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx 0) (hm : a + 0 + 2 = a + 2) (k : Fin (a + 1)) :
    cat 𝔓 𝒲 lam σ τ (a + 2) hm (Fin.castSucc k) = σ.1 k := by
  rw [cat_apply_lt _ _ _ _ _ _ _ _ (by simp only [Fin.val_castSucc]; omega)]
  rfl

end IndexConcatenation

open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.Scheme.OrderedAffineCover IndexConcatenation

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι) (hlam : ∀ w, 𝒲.U w ≤ (𝟙 X) ⁻¹ᵁ 𝔓.U (lam w)) :
    (∀ z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 0)),
        OModulePresheaf.Leray.biAug (𝟙 X) π 𝔓 𝒲 0 (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.1) =
          (fun στ : OModulePresheaf.Leray.BiIdx 𝔓 𝒲 0 0 => (X.presheaf.map (homOfLE ((inf_le_right :
            OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 0 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter στ.1).trans
              (Scheme.Hom.id_preimage (𝔓.inter στ.1)).le)).op).hom (z.1 στ.1) :
            OModulePresheaf.Leray.bicomplexTerm (𝟙 X) π 𝔓 𝒲 0 0)) ∧
    ∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 (n + 1)))),
      ∃ h : DoubleComplex.Tot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n,
        DoubleComplex.dTot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n h =
          Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲).C i.1.1 i.1.2)
              ⟨(0, n + 1), by omega⟩
              (OModulePresheaf.Leray.biAug (𝟙 X) π 𝔓 𝒲 (n + 1)
                (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.1)) -
            Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲).C i.1.1 i.1.2)
              ⟨(n + 1, 0), by omega⟩
              (fun στ : OModulePresheaf.Leray.BiIdx 𝔓 𝒲 (n + 1) 0 => (X.presheaf.map (homOfLE ((inf_le_right :
                OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 (n + 1) 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter στ.1).trans
                  (Scheme.Hom.id_preimage (𝔓.inter στ.1)).le)).op).hom (z.1 στ.1)) := by
  classical

  have hle_cat : ∀ {a b : ℕ} (σ : 𝔓.Idx a) (τ : 𝒲.Idx b) (m : ℕ) (hm : a + b + 2 = m + 1),
      biOpen (𝟙 X) 𝔓 𝒲 a b σ τ ≤ 𝔓.orderedInter (cat 𝔓 𝒲 lam σ τ (m + 1) hm) := by
    intro a b σ τ m hm
    refine le_iInf fun k => ?_
    by_cases hk : (k : ℕ) < a + 1
    · rw [cat_apply_lt _ _ _ _ _ _ _ _ hk]
      exact inf_le_right.trans ((Scheme.Hom.id_preimage _).le.trans (𝔓.inter_le σ ⟨k, hk⟩))
    · rw [cat_apply_ge _ _ _ _ _ _ _ _ hk]
      exact inf_le_left.trans ((𝒲.inter_le τ _).trans ((hlam _).trans (Scheme.Hom.id_preimage _).le))

  have hpb : ∀ (m : ℕ) (z : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m) (τ : 𝒲.Idx m),
      OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam m z τ =
        (OModulePresheaf.unit (𝟙 X ≫ π)).res ((𝒲.orderedInter_le_preimage_orderedInter_comp (𝟙 X) 𝔓 lam hlam τ.1).trans (Scheme.Hom.id_preimage _).le)
          ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 m z (lam ∘ τ.1)) := by
    intro m z τ
    rw [← ores_orderedUnitPullback_oext (𝟙 X ≫ π) (𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam m z, orderedCochainRestrict_apply, orderedUnitPullback_apply,
      Scheme.Hom.id_app]
    rfl

  have resc : ∀ {m : ℕ} (ζ : (OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochain 𝔓 m) (t t' : 𝔓.OrderedCochainIndex m) (e : t = t') {U : X.Opens}
      (h : U ≤ 𝔓.orderedInter t) (h' : U ≤ 𝔓.orderedInter t'), (OModulePresheaf.unit (𝟙 X ≫ π)).res h (ζ t) = (OModulePresheaf.unit (𝟙 X ≫ π)).res h' (ζ t') := by
    intro m ζ t t' e U h h'; subst e; rfl

  have hcoc : ∀ {m : ℕ} (ζ : (OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochain 𝔓 m) (hζ : (OModulePresheaf.unit (𝟙 X ≫ π)).od 𝔓 m ζ = 0) (t : 𝔓.OrderedCochainIndex (m + 1)) {U : X.Opens}
      (hU : U ≤ 𝔓.orderedInter t),
      ∑ k : Fin (m + 2), ((-1 : ℤ) ^ (k : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hU.trans (𝔓.orderedInter_le_orderedInter_orderedFace t k)) (ζ (𝔓.orderedFace t k)) = 0 := by
    intro m ζ hζ t U hU
    have h0 := congrArg ((OModulePresheaf.unit (𝟙 X ≫ π)).res hU) (congrFun hζ t)
    rw [orderedCochainDiff_apply, map_sum, Pi.zero_apply, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, OModulePresheaf.res_res]

  have hzσ : ∀ {m : ℕ} (z : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m) (σ : 𝔓.Idx m), z σ = (OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 m z σ.1 := by
    intro m z σ
    conv_lhs => rw [← orderedRestrict_orderedExtend (OModulePresheaf.unit (𝟙 X ≫ π)) 𝔓 m z]
    rfl
  refine ⟨?_, ?_⟩
  ·
    intro z
    funext στ
    obtain ⟨σ, τ⟩ := στ
    have hζ : (OModulePresheaf.unit (𝟙 X ≫ π)).od 𝔓 0 ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 0 z.1) = 0 := by
      rw [od_oext_eq_oext_d, LinearMap.mem_ker.1 z.2, map_zero]
    have hc := hcoc _ hζ (cat 𝔓 𝒲 lam σ τ 2 (by omega)) (hle_cat σ τ 1 (by omega))
    rw [Fin.sum_univ_two] at hc
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg,
      sub_eq_zero] at hc
    have e0 : 𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ 2 (by omega)) 0 = lam ∘ τ.1 := orderedFace_cat_zero 𝔓 𝒲 lam σ τ (by omega)
    have e1 : 𝔓.orderedFace (cat 𝔓 𝒲 lam σ τ 2 (by omega)) 1 = σ.1 := orderedFace_cat_last 𝔓 𝒲 lam σ τ (by omega)
    have h0' : biOpen (𝟙 X) 𝔓 𝒲 0 0 σ τ ≤ 𝔓.orderedInter (lam ∘ τ.1) :=
      (inf_le_left.trans (𝒲.orderedInter_le_preimage_orderedInter_comp (𝟙 X) 𝔓 lam hlam τ.1)).trans (Scheme.Hom.id_preimage _).le
    have h1' : biOpen (𝟙 X) 𝔓 𝒲 0 0 σ τ ≤ 𝔓.orderedInter σ.1 := inf_le_right.trans (Scheme.Hom.id_preimage _).le
    rw [resc _ _ _ e0 _ h0', resc _ _ _ e1 _ h1'] at hc
    rw [biAug_apply, hpb, hzσ z.1 σ]
    change (OModulePresheaf.unit (𝟙 X ≫ π)).res _ ((OModulePresheaf.unit (𝟙 X ≫ π)).res _ _) = (OModulePresheaf.unit (𝟙 X ≫ π)).res _ _
    rw [OModulePresheaf.res_res]
    exact hc
  ·
    intro n z
    have hζ : (OModulePresheaf.unit (𝟙 X ≫ π)).od 𝔓 (n + 1) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1) = 0 := by
      rw [od_oext_eq_oext_d, LinearMap.mem_ker.1 z.2, map_zero]

    obtain ⟨hh, hhdef⟩ : ∃ hh : DoubleComplex.Tot (LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n, ∀ (a b : ℕ) (hab : a + b = n) (σ : 𝔓.Idx a) (τ : 𝒲.Idx b),
        hh ⟨(a, b), hab⟩ (σ, τ) = ((-1 : ℤ) ^ a) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hle_cat σ τ (n + 1) (by omega))
          ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ τ (n + 2) (by omega))) :=
      ⟨fun i στ => ((-1 : ℤ) ^ i.1.1) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hle_cat στ.1 στ.2 (n + 1) (by have := i.2; omega))
          ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam στ.1 στ.2 (n + 2) (by have := i.2; omega))),
        fun _ _ _ _ _ => rfl⟩
    refine ⟨hh, ?_⟩
    have map_hh : ∀ (a b : ℕ) (hab : a + b = n) (σ : 𝔓.Idx a) (τ : 𝒲.Idx b) {U : X.Opens}
        (hU : U ≤ biOpen (𝟙 X) 𝔓 𝒲 a b σ τ),
        (X.presheaf.map (homOfLE hU).op).hom (hh ⟨(a, b), hab⟩ (σ, τ)) =
          ((-1 : ℤ) ^ a) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hU.trans (hle_cat σ τ (n + 1) (by omega)))
            ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ τ (n + 2) (by omega))) := by
      intro a b hab σ τ U hU
      rw [hhdef]
      show (OModulePresheaf.unit (𝟙 X ≫ π)).res hU (((-1 : ℤ) ^ a) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hle_cat σ τ (n + 1) (by omega))
        ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ τ (n + 2) (by omega)))) = _
      rw [map_zsmul, OModulePresheaf.res_res]

    have hsq : ∀ m : ℕ, ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := fun m => by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    funext i
    obtain ⟨⟨p, q⟩, hpq⟩ := i
    have hpq' : p + q = n + 1 := by simpa using hpq
    funext στ
    change BiIdx 𝔓 𝒲 p q at στ
    obtain ⟨σ', τ'⟩ := στ
    rw [Pi.sub_apply]
    erw [Pi.sub_apply]

    have hc := hcoc _ hζ (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) (hle_cat σ' τ' (n + 2) (by omega))
    rcases p with _ | p' <;> rcases q with _ | q'
    · exact absurd hpq (by simp)
    ·
      obtain rfl : n = q' := by omega
      have hne : (⟨(0, n + 1), hpq⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(n + 1, 0), by omega⟩ := fun h => by
        have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.1) h; simp at this
      rw [DoubleComplex.dTot_apply_zero_succ, Pi.single_eq_same, Pi.single_eq_of_ne hne]
      erw [Pi.zero_apply, sub_zero]
      rw [biAug_apply, hpb]

      have e0 : 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) 0 = lam ∘ τ'.1 := orderedFace_cat_zero 𝔓 𝒲 lam σ' τ' (by omega)
      have es : ∀ j : Fin (n + 2), 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) j.succ =
          cat 𝔓 𝒲 lam σ' (𝒲.face τ' j) (n + 2) (by omega) := by
        intro j
        rw [← orderedFace_cat_right 𝔓 𝒲 lam σ' τ' (by omega) j (by omega)]
        congr 1
        exact Fin.ext (by simp [Fin.val_succ]; omega)
      have h0' : biOpen (𝟙 X) 𝔓 𝒲 0 (n + 1) σ' τ' ≤ 𝔓.orderedInter (lam ∘ τ'.1) :=
        (inf_le_left.trans (𝒲.orderedInter_le_preimage_orderedInter_comp (𝟙 X) 𝔓 lam hlam τ'.1)).trans (Scheme.Hom.id_preimage _).le
      have hs' : ∀ j : Fin (n + 2), biOpen (𝟙 X) 𝔓 𝒲 0 (n + 1) σ' τ' ≤
          𝔓.orderedInter (cat 𝔓 𝒲 lam σ' (𝒲.face τ' j) (n + 2) (by omega)) := fun j =>
        (inf_le_inf_right _ (𝒲.inter_le_inter_face τ' j)).trans (hle_cat σ' (𝒲.face τ' j) (n + 1) (by omega))
      have hc' : (OModulePresheaf.unit (𝟙 X ≫ π)).res h0' ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (lam ∘ τ'.1)) +
          ∑ j : Fin (n + 2), -(((-1 : ℤ) ^ (j : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hs' j)
            ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ' (𝒲.face τ' j) (n + 2) (by omega)))) = 0 := by
        rw [Fin.sum_univ_succ] at hc
        rw [← hc]
        congr 1
        · rw [Fin.val_zero, pow_zero, one_smul]; exact resc _ _ _ e0.symm _ _
        · exact Finset.sum_congr rfl fun j _ => by
            rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]; congr 2; exact resc _ _ _ (es j).symm _ _
      rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hc'
      show dV (𝟙 X) π 𝔓 𝒲 0 n (hh ⟨(0, n), by omega⟩) (σ', τ') = _
      rw [verticalDiff_apply_face]
      simp only [map_hh, pow_zero, one_smul]
      show _ = (OModulePresheaf.unit (𝟙 X ≫ π)).res _ ((OModulePresheaf.unit (𝟙 X ≫ π)).res _ _)
      rw [OModulePresheaf.res_res]
      exact hc'.symm
    ·
      obtain rfl : n = p' := by omega
      have hne : (⟨(n + 1, 0), hpq⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(0, n + 1), by omega⟩ := fun h => by
        have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.2) h; simp at this
      rw [DoubleComplex.dTot_apply_succ_zero, Pi.single_eq_of_ne hne, Pi.single_eq_same]
      erw [Pi.zero_apply, zero_sub]
      rw [hzσ z.1 σ']
      have eL : 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) (Fin.last (n + 2)) = σ'.1 :=
        orderedFace_cat_last 𝔓 𝒲 lam σ' τ' (by omega)
      have ec : ∀ j : Fin (n + 2), 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) (Fin.castSucc j) =
          cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega) := fun j =>
        orderedFace_cat_left 𝔓 𝒲 lam σ' τ' (by omega) j (by omega)
      have hL' : biOpen (𝟙 X) 𝔓 𝒲 (n + 1) 0 σ' τ' ≤ 𝔓.orderedInter σ'.1 := inf_le_right.trans (Scheme.Hom.id_preimage _).le
      have hs' : ∀ j : Fin (n + 2), biOpen (𝟙 X) 𝔓 𝒲 (n + 1) 0 σ' τ' ≤
          𝔓.orderedInter (cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega)) := fun j =>
        (inf_le_inf_left _ (Scheme.Hom.preimage_mono (𝟙 X) (𝔓.inter_le_inter_face σ' j))).trans
          (hle_cat (𝔓.face σ' j) τ' (n + 1) (by omega))
      have hc' : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hs' j)
            ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega))) +
          ((-1 : ℤ) ^ n) • (OModulePresheaf.unit (𝟙 X ≫ π)).res hL' ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 σ'.1) = 0 := by
        rw [Fin.sum_univ_castSucc] at hc
        rw [← hc]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by
            rw [Fin.val_castSucc]; congr 1; exact resc _ _ _ (ec j).symm _ _
        · rw [Fin.val_last, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]; congr 1
          exact resc _ _ _ eL.symm _ _
      rw [← eq_neg_iff_add_eq_zero] at hc'
      show dH (𝟙 X) π 𝔓 𝒲 n 0 (hh ⟨(n, 0), by omega⟩) (σ', τ') = _
      rw [horizontalDiff_apply_face]
      simp only [map_hh]
      have key : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (((-1 : ℤ) ^ n) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hs' j) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega)))) =
          -((OModulePresheaf.unit (𝟙 X ≫ π)).res hL' ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 σ'.1)) := by
        rw [show (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (((-1 : ℤ) ^ n) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hs' j) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega))))) =
            ((-1 : ℤ) ^ n) • ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hs' j) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' j) τ' (n + 2) (by omega))) from by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _,
          hc', smul_neg, smul_smul, hsq, one_smul]
      exact key
    ·
      have hne0 : (⟨(p' + 1, q' + 1), hpq⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(0, n + 1), by omega⟩ := fun h => by
        have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.1) h; simp at this
      have hne1 : (⟨(p' + 1, q' + 1), hpq⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(n + 1, 0), by omega⟩ := fun h => by
        have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.2) h; simp at this
      rw [DoubleComplex.dTot_apply_succ_succ, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
      erw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply]

      let e : Fin (p' + 2) ⊕ Fin (q' + 2) ≃ Fin (n + 3) := finSumFinEquiv.trans (finCongr (by omega))
      have he_inl : ∀ x : Fin (p' + 2), ((e (Sum.inl x) : Fin (n + 3)) : ℕ) = x := fun x => by simp [e]
      have he_inr : ∀ y : Fin (q' + 2), ((e (Sum.inr y) : Fin (n + 3)) : ℕ) = p' + 2 + y := fun y => by simp [e]
      have ecL : ∀ x : Fin (p' + 2), 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) (e (Sum.inl x)) =
          cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega) := fun x =>
        (congrArg (𝔓.orderedFace _) (Fin.ext (he_inl x))).trans (orderedFace_cat_left 𝔓 𝒲 lam σ' τ' (by omega) x (by omega))
      have ecR : ∀ y : Fin (q' + 2), 𝔓.orderedFace (cat 𝔓 𝒲 lam σ' τ' (n + 3) (by omega)) (e (Sum.inr y)) =
          cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega) := fun y =>
        (congrArg (𝔓.orderedFace _) (Fin.ext (show ((e (Sum.inr y) : Fin (n + 3)) : ℕ) = p' + 1 + 1 + y by
          have := he_inr y; omega))).trans (orderedFace_cat_right 𝔓 𝒲 lam σ' τ' (by omega) y (by omega))
      have hsL : ∀ x : Fin (p' + 2), biOpen (𝟙 X) 𝔓 𝒲 (p' + 1) (q' + 1) σ' τ' ≤
          𝔓.orderedInter (cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega)) := fun x =>
        (inf_le_inf_left _ (Scheme.Hom.preimage_mono (𝟙 X) (𝔓.inter_le_inter_face σ' x))).trans
          (hle_cat (𝔓.face σ' x) τ' (n + 1) (by omega))
      have hsR : ∀ y : Fin (q' + 2), biOpen (𝟙 X) 𝔓 𝒲 (p' + 1) (q' + 1) σ' τ' ≤
          𝔓.orderedInter (cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega)) := fun y =>
        (inf_le_inf_right _ (𝒲.inter_le_inter_face τ' y)).trans (hle_cat σ' (𝒲.face τ' y) (n + 1) (by omega))

      have hc' : ∑ x : Fin (p' + 2), ((-1 : ℤ) ^ (x : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsL x)
            ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega))) +
          ((-1 : ℤ) ^ p') • ∑ y : Fin (q' + 2), ((-1 : ℤ) ^ (y : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsR y)
            ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega))) = 0 := by
        rw [← e.sum_comp, Fintype.sum_sum_type] at hc
        rw [← hc]
        congr 1
        · exact Finset.sum_congr rfl fun x _ => by rw [he_inl]; congr 1; exact resc _ _ _ (ecL x).symm _ _
        · rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun y _ => by
            rw [smul_smul, he_inr]
            congr 1
            · rw [show p' + 2 + (y : ℕ) = (p' + (y : ℕ)) + 2 by omega, pow_add, pow_add, neg_one_sq, mul_one]
            · exact resc _ _ _ (ecR y).symm _ _
      rw [← eq_neg_iff_add_eq_zero] at hc'
      show dH (𝟙 X) π 𝔓 𝒲 p' (q' + 1) (hh ⟨(p', q' + 1), by omega⟩) (σ', τ') +
          ((-1 : ℤ) ^ (p' + 1)) • dV (𝟙 X) π 𝔓 𝒲 (p' + 1) q' (hh ⟨(p' + 1, q'), by omega⟩) (σ', τ') = 0
      rw [horizontalDiff_apply_face, verticalDiff_apply_face]
      simp only [map_hh]
      have key : ∑ x : Fin (p' + 2), ((-1 : ℤ) ^ (x : ℕ)) • (((-1 : ℤ) ^ p') • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsL x) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega)))) +
          ((-1 : ℤ) ^ (p' + 1)) • ∑ y : Fin (q' + 2), ((-1 : ℤ) ^ (y : ℕ)) • (((-1 : ℤ) ^ (p' + 1)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsR y) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega)))) = 0 := by
        rw [show (∑ x : Fin (p' + 2), ((-1 : ℤ) ^ (x : ℕ)) • (((-1 : ℤ) ^ p') • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsL x) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega))))) =
            ((-1 : ℤ) ^ p') • ∑ x : Fin (p' + 2), ((-1 : ℤ) ^ (x : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsL x) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam (𝔓.face σ' x) τ' (n + 2) (by omega))) from by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _,
          show (∑ y : Fin (q' + 2), ((-1 : ℤ) ^ (y : ℕ)) • (((-1 : ℤ) ^ (p' + 1)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsR y) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega))))) =
            ((-1 : ℤ) ^ (p' + 1)) • ∑ y : Fin (q' + 2), ((-1 : ℤ) ^ (y : ℕ)) • (OModulePresheaf.unit (𝟙 X ≫ π)).res (hsR y) ((OModulePresheaf.unit (𝟙 X ≫ π)).orderedCochainExtension 𝔓 (n + 1) z.1 (cat 𝔓 𝒲 lam σ' (𝒲.face τ' y) (n + 2) (by omega))) from by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _,
          hc', smul_neg, smul_smul, smul_smul, hsq, hsq, one_smul, neg_add_cancel]
      exact key
end S_AlgebraicGeometry_OModulePresheaf_Leray_exists_dTot_eq_single_biAug_unitPullback_sub_single_id
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.Leray.exists_dTot_eq_single_biAug_unitPullback_sub_single_id
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι) (hlam : ∀ w, 𝒲.U w ≤ (𝟙 X) ⁻¹ᵁ 𝔓.U (lam w)) :
    (∀ z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 0)),
        OModulePresheaf.Leray.biAug (𝟙 X) π 𝔓 𝒲 0 (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.1) =
          (fun στ : OModulePresheaf.Leray.BiIdx 𝔓 𝒲 0 0 => (X.presheaf.map (homOfLE ((inf_le_right :
            OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 0 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter στ.1).trans
              (Scheme.Hom.id_preimage (𝔓.inter στ.1)).le)).op).hom (z.1 στ.1) :
            OModulePresheaf.Leray.bicomplexTerm (𝟙 X) π 𝔓 𝒲 0 0)) ∧
    ∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 (n + 1)))),
      ∃ h : DoubleComplex.Tot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n,
        DoubleComplex.dTot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n h =
          Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲).C i.1.1 i.1.2)
              ⟨(0, n + 1), by omega⟩
              (OModulePresheaf.Leray.biAug (𝟙 X) π 𝔓 𝒲 (n + 1)
                (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.1)) -
            Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲).C i.1.1 i.1.2)
              ⟨(n + 1, 0), by omega⟩
              (fun στ : OModulePresheaf.Leray.BiIdx 𝔓 𝒲 (n + 1) 0 => (X.presheaf.map (homOfLE ((inf_le_right :
                OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 (n + 1) 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter στ.1).trans
                  (Scheme.Hom.id_preimage (𝔓.inter στ.1)).le)).op).hom (z.1 στ.1)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_dTot_eq_single_biAug_unitPullback_sub_single_id.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_levelwise_equiv_transpose_id

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.OModulePresheaf.Leray

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (𝔓 𝒲 : X.OrderedAffineCover) :
    ∃ e : ∀ p q : ℕ, (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q ≃ₗ[R]
        (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).C p q,
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q),
        e (p + 1) q ((OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).dH p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).dH p q (e p q x)) ∧
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q),
        e p (q + 1) ((OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).dV p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).dV p q (e p q x)) ∧
      ∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q) (σ : 𝔓.Idx q) (τ : 𝒲.Idx p),
        (e p q x : OModulePresheaf.Leray.bicomplexTerm (𝟙 X) π 𝔓 𝒲 q p) (σ, τ) =
          (X.presheaf.map (homOfLE (le_inf
              (inf_le_right.trans (Scheme.Hom.id_preimage (𝔓.inter σ)).le)
              ((Scheme.Hom.id_preimage (𝒲.inter τ)).ge.trans' inf_le_left) :
            OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 q p σ τ ≤ OModulePresheaf.Leray.biOpen (𝟙 X) 𝒲 𝔓 p q τ σ)).op).hom
            (x (τ, σ)) := by
  have h₁ : ∀ {p q : ℕ} (σ : 𝔓.Idx q) (τ : 𝒲.Idx p),
      biOpen (𝟙 X) 𝔓 𝒲 q p σ τ ≤ biOpen (𝟙 X) 𝒲 𝔓 p q τ σ := fun σ τ =>
    le_inf (inf_le_right.trans (Scheme.Hom.id_preimage _).le) (inf_le_left.trans (Scheme.Hom.id_preimage _).ge)
  have h₂ : ∀ {p q : ℕ} (τ : 𝒲.Idx p) (σ : 𝔓.Idx q),
      biOpen (𝟙 X) 𝒲 𝔓 p q τ σ ≤ biOpen (𝟙 X) 𝔓 𝒲 q p σ τ := fun τ σ =>
    le_inf (inf_le_right.trans (Scheme.Hom.id_preimage _).le) (inf_le_left.trans (Scheme.Hom.id_preimage _).ge)
  refine ⟨fun p q =>
    { toFun := fun x στ => (OModulePresheaf.unit (𝟙 X ≫ π)).res (h₁ στ.1 στ.2) (x (στ.2, στ.1))
      map_add' := fun x y => funext fun στ => map_add _ _ _
      map_smul' := fun r x => funext fun στ => by
        show (OModulePresheaf.unit (𝟙 X ≫ π)).res (h₁ στ.1 στ.2) (r • x (στ.2, στ.1)) = r • (OModulePresheaf.unit (𝟙 X ≫ π)).res (h₁ στ.1 στ.2) (x (στ.2, στ.1))
        exact map_smul _ _ _
      invFun := fun y τσ => (OModulePresheaf.unit (𝟙 X ≫ π)).res (h₂ τσ.1 τσ.2) (y (τσ.2, τσ.1))
      left_inv := fun x => funext fun τσ => by
        show (OModulePresheaf.unit (𝟙 X ≫ π)).res _ ((OModulePresheaf.unit (𝟙 X ≫ π)).res _ (x (τσ.1, τσ.2))) = x τσ
        rw [OModulePresheaf.res_res]
        exact (OModulePresheaf.unit (𝟙 X ≫ π)).res_refl_apply _ _
      right_inv := fun y => funext fun στ => by
        show (OModulePresheaf.unit (𝟙 X ≫ π)).res _ ((OModulePresheaf.unit (𝟙 X ≫ π)).res _ (y (στ.1, στ.2))) = y στ
        rw [OModulePresheaf.res_res]
        exact (OModulePresheaf.unit (𝟙 X ≫ π)).res_refl_apply _ _ }, ?_, ?_, ?_⟩
  · intro p q x
    funext στ
    obtain ⟨σ, τ'⟩ := στ
    show (X.presheaf.map (homOfLE (h₁ σ τ')).op).hom (dH (𝟙 X) π 𝒲 𝔓 p q x (τ', σ)) =
      dV (𝟙 X) π 𝔓 𝒲 q p
        (fun στ : BiIdx 𝔓 𝒲 q p => (X.presheaf.map (homOfLE (h₁ στ.1 στ.2)).op).hom (x (στ.2, στ.1))) (σ, τ')
    rw [horizontalDiff_apply_face, verticalDiff_apply_face, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    congr 1
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · intro p q x
    funext στ
    obtain ⟨σ', τ⟩ := στ
    show (X.presheaf.map (homOfLE (h₁ σ' τ)).op).hom (dV (𝟙 X) π 𝒲 𝔓 p q x (τ, σ')) =
      dH (𝟙 X) π 𝔓 𝒲 q p
        (fun στ : BiIdx 𝔓 𝒲 q p => (X.presheaf.map (homOfLE (h₁ στ.1 στ.2)).op).hom (x (στ.2, στ.1))) (σ', τ)
    rw [horizontalDiff_apply_face, verticalDiff_apply_face, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    congr 1
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · intro p q x σ τ
    rfl
end S_AlgebraicGeometry_OModulePresheaf_Leray_exists_levelwise_equiv_transpose_id
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.Leray.exists_levelwise_equiv_transpose_id
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (𝔓 𝒲 : X.OrderedAffineCover) :
    ∃ e : ∀ p q : ℕ, (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q ≃ₗ[R]
        (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).C p q,
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q),
        e (p + 1) q ((OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).dH p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).dH p q (e p q x)) ∧
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q),
        e p (q + 1) ((OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).dV p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)).dV p q (e p q x)) ∧
      ∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓).C p q) (σ : 𝔓.Idx q) (τ : 𝒲.Idx p),
        (e p q x : OModulePresheaf.Leray.bicomplexTerm (𝟙 X) π 𝔓 𝒲 q p) (σ, τ) =
          (X.presheaf.map (homOfLE (le_inf
              (inf_le_right.trans (Scheme.Hom.id_preimage (𝔓.inter σ)).le)
              ((Scheme.Hom.id_preimage (𝒲.inter τ)).ge.trans' inf_le_left) :
            OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 q p σ τ ≤ OModulePresheaf.Leray.biOpen (𝟙 X) 𝒲 𝔓 p q τ σ)).op).hom
            (x (τ, σ)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_levelwise_equiv_transpose_id.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_HSucc_equiv_unitPullback_id_of_isSeparated

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

universe u

open AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.OModulePresheaf.Leray

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι) (hlam : ∀ w, 𝒲.U w ≤ (𝟙 X) ⁻¹ᵁ 𝔓.U (lam w)) :
    ∃ (e₀ : ↥((OModulePresheaf.unit π).H0 𝔓) ≃ₗ[R] ↥((OModulePresheaf.unit π).H0 𝒲))
      (e : ∀ n : ℕ, (OModulePresheaf.unit π).HSucc 𝔓 n ≃ₗ[R] (OModulePresheaf.unit π).HSucc 𝒲 n),
      (∀ z : ↥((OModulePresheaf.unit π).H0 𝔓),
        ((e₀ z : ↥((OModulePresheaf.unit π).H0 𝒲)) : (OModulePresheaf.unit π).cochain 𝒲 0) =
          OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.1) ∧
      (∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit π).d 𝔓 (n + 1)))),
        ∃ hz : OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.1 ∈
            LinearMap.ker ((OModulePresheaf.unit π).d 𝒲 (n + 1)),
          e n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩) := by
  classical
  suffices H : ∃ (e₀ : ↥((OModulePresheaf.unit (𝟙 X ≫ π)).H0 𝔓) ≃ₗ[R] ↥((OModulePresheaf.unit (𝟙 X ≫ π)).H0 𝒲))
      (e : ∀ n : ℕ, (OModulePresheaf.unit (𝟙 X ≫ π)).HSucc 𝔓 n ≃ₗ[R] (OModulePresheaf.unit (𝟙 X ≫ π)).HSucc 𝒲 n),
      (∀ z : ↥((OModulePresheaf.unit (𝟙 X ≫ π)).H0 𝔓),
        ((e₀ z : ↥((OModulePresheaf.unit (𝟙 X ≫ π)).H0 𝒲)) : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝒲 0) = OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.1) ∧
      (∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 (n + 1)))),
        ∃ hz : OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.1 ∈ LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝒲 (n + 1)),
          e n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩) by
    rw [Category.id_comp] at H
    exact H

  have upb_zero : ∀ m : ℕ, OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam m (0 : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m) = 0 := by
    intro m; funext s
    by_cases hinj : Function.Injective (lam ∘ s.1)
    · rw [unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj, Pi.zero_apply]
      change _ • (X.presheaf.map _).hom ((Scheme.Hom.app (𝟙 X) _).hom (0 : Γ(X, _))) = (0 : Γ(X, _))
      rw [map_zero, map_zero, smul_zero]
    · rw [unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj, Pi.zero_apply]
  have hcoc : ∀ (m : ℕ) (z : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m), (OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 m z = 0 → OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam m z ∈ LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d 𝒲 m) := by
    intro m z hz
    rw [LinearMap.mem_ker, d_unitPullback, hz, upb_zero]

  obtain ⟨hrowsW, hkerW, hinjW⟩ := rows_exact (𝟙 X) π 𝔓 𝒲
  obtain ⟨hrowsP, hkerP, hinjP⟩ := rows_exact (𝟙 X) π 𝒲 𝔓
  obtain ⟨⟨e0W, he0W⟩, hPW⟩ := DoubleComplex.exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)
    (fun m => (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝒲 m) (fun m => (OModulePresheaf.unit (𝟙 X ≫ π)).d 𝒲 m) (fun m => biAug (𝟙 X) π 𝔓 𝒲 m)
    hinjW (fun m => leray_dV_comp_biAug (𝟙 X) π 𝔓 𝒲 m) hkerW hrowsW
  obtain ⟨⟨e0P, he0P⟩, hPP⟩ := DoubleComplex.exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓)
    (fun m => (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m) (fun m => (OModulePresheaf.unit (𝟙 X ≫ π)).d 𝔓 m) (fun m => biAug (𝟙 X) π 𝒲 𝔓 m)
    hinjP (fun m => leray_dV_comp_biAug (𝟙 X) π 𝒲 𝔓 m) hkerP hrowsP
  choose eW heW using hPW
  choose eP heP using hPP

  obtain ⟨el, helH, helV, hel⟩ := exists_levelwise_equiv_transpose_id π 𝔓 𝒲
  have hE1 := fun n => DoubleComplex.exists_HTot_equiv_mk_eq_mk_of_levelwise_equiv (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝒲 𝔓) (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲)) el helH helV n
  choose E1 hE1' using hE1
  have hE2 := fun n => DoubleComplex.exists_HTot_transpose_equiv_mk_eq_mk_swap (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n
  choose E2 hE2' using hE2
  obtain ⟨hG30, hG3⟩ := exists_dTot_eq_single_biAug_unitPullback_sub_single_id π 𝔓 𝒲 lam hlam

  have hcol : ∀ (m : ℕ) (z : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝔓 m),
      (show bicomplexTerm (𝟙 X) π 𝔓 𝒲 m 0 from el 0 m (biAug (𝟙 X) π 𝒲 𝔓 m z)) =
        fun στ : BiIdx 𝔓 𝒲 m 0 => (X.presheaf.map (homOfLE ((inf_le_right :
          biOpen (𝟙 X) 𝔓 𝒲 m 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter στ.1).trans (Scheme.Hom.id_preimage (𝔓.inter στ.1)).le)).op).hom (z στ.1) := by
    intro m z
    funext στ
    obtain ⟨σ, τ⟩ := στ
    rw [hel 0 m _ σ τ, biAug_apply]
    change ((X.presheaf.map _ ≫ X.presheaf.map _)).hom (z σ) = _
    rw [← Functor.map_comp]
    rfl
  refine ⟨((e0P.trans (E1 0)).trans (E2 0)).trans e0W.symm,
    fun n => (((eP n).trans (E1 (n + 1))).trans (E2 (n + 1))).trans (eW n).symm, ?_, ?_⟩
  ·
    intro z
    have hlz := hcoc 0 z.1 (LinearMap.mem_ker.1 z.2)
    obtain ⟨hEP, h1⟩ := he0P z.1 z.2
    obtain ⟨hc1, h2⟩ := hE1' 0 ⟨_, hEP⟩
    obtain ⟨hS, h3⟩ := hE2' 0 _ hc1
    obtain ⟨hEW, h4⟩ := he0W _ hlz
    have key : e0W.symm (E2 0 (E1 0 (e0P z))) = ⟨_, hlz⟩ := by
      rw [LinearEquiv.symm_apply_eq, show e0P z = e0P ⟨z.1, z.2⟩ from rfl, h1, h2, h3, h4]
      congr 1
      apply Subtype.ext
      funext i
      obtain ⟨⟨p, q⟩, hpq⟩ := i
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
      dsimp only
      rw [Pi.single_eq_same, Pi.single_eq_same, Nat.mul_zero, pow_zero, one_smul]
      exact (hcol 0 z.1).trans (hG30 z).symm
    change (((e0W.symm (E2 0 (E1 0 (e0P z)))) : ↥((OModulePresheaf.unit (𝟙 X ≫ π)).H0 𝒲)) : (OModulePresheaf.unit (𝟙 X ≫ π)).cochain 𝒲 0) = _
    rw [key]
  · intro n z
    have hlz := hcoc (n + 1) z.1 (LinearMap.mem_ker.1 z.2)
    refine ⟨hlz, ?_⟩
    obtain ⟨hEP, h1⟩ := heP n z.1 z.2
    obtain ⟨hc1, h2⟩ := hE1' (n + 1) ⟨_, hEP⟩
    obtain ⟨hS, h3⟩ := hE2' (n + 1) _ hc1
    obtain ⟨hEW, h4⟩ := heW n _ hlz
    obtain ⟨hh, hG3n⟩ := hG3 n z
    change (eW n).symm (E2 (n + 1) (E1 (n + 1) (eP n (Submodule.Quotient.mk z)))) = _
    rw [LinearEquiv.symm_apply_eq, show Submodule.Quotient.mk z = Submodule.Quotient.mk ⟨z.1, z.2⟩ from rfl, h1, h2, h3, h4]

    have hne : ∀ (p q : ℕ) (hpq : p + q = n + 1), q ≠ 0 →
        (⟨(q, p), by omega⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(0, n + 1), by omega⟩ ∧
        (⟨(p, q), hpq⟩ : DoubleComplex.Diag (n + 1)) ≠ ⟨(n + 1, 0), by omega⟩ := by
      intro p q hpq hq
      refine ⟨fun h => hq ?_, fun h => hq ?_⟩
      · have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.1) h; simpa using this
      · have := congrArg (fun i : DoubleComplex.Diag (n + 1) => i.1.2) h; simpa using this
    apply (Submodule.Quotient.eq _).2
    change ((_ : DoubleComplex.Tot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) (n + 1)) - _) ∈ LinearMap.range (DoubleComplex.dTot (OModulePresheaf.Leray.LerayDoubleComplex (𝟙 X) π 𝔓 𝒲) n)
    refine ⟨-hh, ?_⟩
    rw [map_neg, hG3n, neg_sub]
    congr 1
    funext i
    obtain ⟨⟨p, q⟩, hpq⟩ := i
    dsimp only
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n + 1 := by omega
      rw [Pi.single_eq_same, Pi.single_eq_same, Nat.mul_zero, pow_zero, one_smul]
      exact (hcol (n + 1) z.1).symm
    · obtain ⟨hne1, hne2⟩ := hne p q hpq hq
      rw [Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne1, map_zero]
      exact (smul_zero _).symm
end S_AlgebraicGeometry_OModulePresheaf_exists_HSucc_equiv_unitPullback_id_of_isSeparated
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_HSucc_equiv_unitPullback_id_of_isSeparated
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι) (hlam : ∀ w, 𝒲.U w ≤ (𝟙 X) ⁻¹ᵁ 𝔓.U (lam w)) :
    ∃ (e₀ : ↥((OModulePresheaf.unit π).H0 𝔓) ≃ₗ[R] ↥((OModulePresheaf.unit π).H0 𝒲))
      (e : ∀ n : ℕ, (OModulePresheaf.unit π).HSucc 𝔓 n ≃ₗ[R] (OModulePresheaf.unit π).HSucc 𝒲 n),
      (∀ z : ↥((OModulePresheaf.unit π).H0 𝔓),
        ((e₀ z : ↥((OModulePresheaf.unit π).H0 𝒲)) : (OModulePresheaf.unit π).cochain 𝒲 0) =
          OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.1) ∧
      (∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit π).d 𝔓 (n + 1)))),
        ∃ hz : OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.1 ∈
            LinearMap.ker ((OModulePresheaf.unit π).d 𝒲 (n + 1)),
          e n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_HSucc_equiv_unitPullback_id_of_isSeparated.solution
end
