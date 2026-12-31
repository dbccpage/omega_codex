import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.TensorReducedPrincipalKernel
open MvPowerSeries

def av (S : Type) [CommRing S] (n M : ℕ) : Fin (n+1) → MvPowerSeries (Fin (n+1)) S :=
  fun j => Fin.lastCases (X 0) (fun i : Fin n => X i.succ + X 0 ^ ((M+1) ^ (n - (i : ℕ)))) j

def bv (S : Type) [CommRing S] (n M : ℕ) : Fin (n+1) → MvPowerSeries (Fin (n+1)) S :=
  fun k => Fin.cases (X (Fin.last n)) (fun i : Fin n => X i.castSucc - X (Fin.last n) ^ ((M+1) ^ (n - (i : ℕ)))) k

variable (S : Type) [CommRing S] (n M : ℕ)

theorem cc_pow (i : Fin (n+1)) (k : ℕ) :
    constantCoeff (X i ^ ((M+1) ^ k) : MvPowerSeries (Fin (n+1)) S) = 0 := by
  rw [map_pow, constantCoeff_X]; exact zero_pow (pow_ne_zero _ (Nat.succ_ne_zero _))

theorem ha : HasSubst (av S n M) := by
  refine hasSubst_of_constantCoeff_zero fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [av]
  · simp only [av, Fin.lastCases_castSucc, map_add, constantCoeff_X, cc_pow, add_zero]

theorem hb : HasSubst (bv S n M) := by
  refine hasSubst_of_constantCoeff_zero fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [bv]
  · simp only [bv, Fin.cases_succ, map_sub, constantCoeff_X, cc_pow, sub_zero]

theorem ba (f : MvPowerSeries (Fin (n+1)) S) : subst (bv S n M) (subst (av S n M) f) = f := by
  rw [subst_comp_subst_apply (ha S n M) (hb S n M)]
  have : (fun s => subst (bv S n M) (av S n M s)) = X := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [av, Fin.lastCases_last, subst_X (hb S n M), bv, Fin.cases_zero]
    · simp only [av, Fin.lastCases_castSucc, subst_add (hb S n M), subst_pow (hb S n M),
        subst_X (hb S n M), bv, Fin.cases_zero, Fin.cases_succ]
      ring
  rw [this, subst_self]; rfl

theorem ab (f : MvPowerSeries (Fin (n+1)) S) : subst (av S n M) (subst (bv S n M) f) = f := by
  rw [subst_comp_subst_apply (hb S n M) (ha S n M)]
  have : (fun s => subst (av S n M) (bv S n M s)) = X := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [bv, Fin.cases_zero, subst_X (ha S n M), av, Fin.lastCases_last]
    · simp only [bv, Fin.cases_succ, subst_sub (ha S n M), subst_pow (ha S n M),
        subst_X (ha S n M), av, Fin.lastCases_last, Fin.lastCases_castSucc]
      ring
  rw [this, subst_self]; rfl

def sig : MvPowerSeries (Fin (n+1)) S ≃+* MvPowerSeries (Fin (n+1)) S :=
  RingEquiv.ofRingHom (substAlgHom (ha S n M)).toRingHom (substAlgHom (hb S n M)).toRingHom
    (by ext1 f; simp [substAlgHom_apply, ab])
    (by ext1 f; simp [substAlgHom_apply, ba])

theorem sig_apply (f : MvPowerSeries (Fin (n+1)) S) : sig S n M f = subst (av S n M) f := by
  simp [sig, substAlgHom_apply]

theorem map_sig {S' : Type} [CommRing S'] (φ : S →+* S') (f : MvPowerSeries (Fin (n+1)) S) :
    map φ (sig S n M f) = sig S' n M (map φ f) := by
  rw [sig_apply, sig_apply, map_subst (ha S n M)]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [av]
  · simp [av]

end ArtinGaloisProofs.TensorReducedPrincipalKernel
