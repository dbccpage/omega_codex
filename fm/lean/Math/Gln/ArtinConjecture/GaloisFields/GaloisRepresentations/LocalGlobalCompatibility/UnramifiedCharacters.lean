import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityOffP
open LocalCorrespondence

theorem perm_of_prod {n : ℕ} (a b : Fin n → ℂ)
    (h : ∏ j, (X - C (a j)) = ∏ j, (X - C (b j))) : ∃ π : Equiv.Perm (Fin n), ∀ j, a (π j) = b j := by
  have e : ∀ f : Fin n → ℂ, ∏ j, (X - C (f j)) = ((Finset.univ.val.map f).map fun r => X - C r).prod := by
    intro f
    rw [Multiset.map_map]
    rfl
  have hm : Finset.univ.val.map a = Finset.univ.val.map b := by
    have := congrArg Polynomial.roots h
    rwa [e a, e b, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  have hc : ∀ c : ℂ, Fintype.card {j // b j = c} = Fintype.card {j // a j = c} := by
    intro c
    have := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : ∀ f : Fin n → ℂ, (Finset.univ.filter fun j => f j = c).card =
        Multiset.card (Multiset.filter (fun j => c = f j) Finset.univ.val) := by
      intro f
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun j _ => eq_comm
    rw [e1 a, e1 b]
    exact this.symm
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), fun j => ?_⟩
  exact Equiv.ofFiberEquiv_map _ j

theorem nil_one {x : LF} (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have e : ∀ m : ℕ, (V.N ^ m) 0 0 = V.N 0 0 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have := e k
  rw [hk] at this
  simp only [Matrix.zero_apply] at this ⊢
  exact pow_eq_zero_iff'.1 this.symm |>.1

theorem nrm_zero {x : LF} (w : x.W) : LF.nrm 0 w = 1 := by
  unfold LF.nrm
  rw [mul_zero, Complex.cpow_zero]

theorem deg_mul {x : LF} (a b : x.W) : LF.deg (a * b) = LF.deg a + LF.deg b := rfl

theorem deg_zpow {x : LF} (a : x.W) (m : ℤ) : LF.deg (a ^ m) = m * LF.deg a := by
  unfold LF.deg
  rw [Subgroup.coe_zpow, Prod.pow_snd, toAdd_zpow, smul_eq_mul]

theorem rho_deg0 {x : LF} {n : ℕ} {V : WD x n} (hV : V.Unr) {w : x.W} (hw : LF.deg w = 0) : V.ρ w = 1 := by
  have h0 : ∀ u : Fin n → ℂ, (V.ρ w - 1) *ᵥ u = 0 := by
    intro u
    have hu : u ∈ V.inv := hV.2 ▸ Submodule.mem_top
    simp only [WD.inv, Submodule.mem_iInf] at hu
    exact LinearMap.mem_ker.1 (hu w hw)
  have : V.ρ w - 1 = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact h0 u
  exact sub_eq_zero.1 this

def chi {x : LF} (U : WD x 1) : x.W →* ℂ where
  toFun w := U.ρ w 0 0
  map_one' := by rw [map_one, Matrix.one_apply_eq]
  map_mul' a b := by rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem chi_eq {x : LF} {U1 U2 : WD x 1} (h1 : U1.Unr) (h2 : U2.Unr) {Φ : x.W} (hΦ : LF.deg Φ = -1)
    (h : U1.ρ Φ 0 0 = U2.ρ Φ 0 0) (w : x.W) : U1.ρ w 0 0 = U2.ρ w 0 0 := by
  have hk : ∀ k : ℤ, chi U1 (Φ ^ k) = chi U2 (Φ ^ k) := by
    intro k
    have e1 : (chi U1).toHomUnits Φ = (chi U2).toHomUnits Φ := Units.ext h
    have := congrArg (fun u : ℂˣ => u ^ k) e1
    rw [← map_zpow, ← map_zpow] at this
    exact congrArg Units.val this
  set m := LF.deg w
  have hw : w = Φ ^ (-m) * (Φ ^ m * w) := by group
  have hd : LF.deg (Φ ^ m * w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
  have r1 := rho_deg0 h1 hd
  have r2 := rho_deg0 h2 hd
  show chi U1 w = chi U2 w
  calc chi U1 w = chi U1 (Φ ^ (-m) * (Φ ^ m * w)) := by rw [← hw]
    _ = chi U1 (Φ ^ (-m)) * chi U1 (Φ ^ m * w) := map_mul _ _ _
    _ = chi U2 (Φ ^ (-m)) * chi U2 (Φ ^ m * w) := by
        rw [hk]
        show _ * U1.ρ _ 0 0 = _ * U2.ρ _ 0 0
        rw [r1, r2]
    _ = chi U2 w := by rw [← map_mul, ← hw]

end ArtinGaloisProofs.CompatibilityOffP
