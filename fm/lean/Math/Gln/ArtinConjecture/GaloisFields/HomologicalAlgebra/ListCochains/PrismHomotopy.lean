import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
open ArtinSoluble.Z.K
namespace ArtinGaloisProofs.ListUniversalCoefficients

variable {I A B : Type*} [AddCommGroup A]

theorem cob_nil' (c : List I → A) : cob c [] = 0 := by simp [cob]

theorem cob_cons' (c : List I → A) (x : I) (s : List I) : cob c (x :: s) = c s - cob (fun t => c (x :: t)) s := by
  simp [cob]

theorem cob_add' (s : List I) : ∀ c d : List I → A, cob (c + d) s = cob c s + cob d s := by
  induction s with
  | nil => intro c d; simp [cob_nil']
  | cons x s ih =>
    intro c d
    rw [cob_cons', cob_cons', cob_cons']
    have := ih (fun t => c (x :: t)) (fun t => d (x :: t))
    simp only [Pi.add_apply] at this ⊢
    rw [show (fun t => c (x :: t) + d (x :: t)) = (fun t => c (x :: t)) + (fun t => d (x :: t)) from rfl, this]
    abel

theorem cob_zero' (s : List I) : cob (0 : List I → A) s = 0 := by
  have h := cob_add' s (0 : List I → A) 0
  simp only [add_zero] at h
  simpa using h

theorem cob_neg' (s : List I) (c : List I → A) : cob (-c) s = - cob c s := by
  have h := cob_add' s c (-c)
  rw [add_neg_cancel, cob_zero'] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem cob_sub' (s : List I) (c d : List I → A) : cob (c - d) s = cob c s - cob d s := by
  rw [sub_eq_add_neg, cob_add', cob_neg', sub_eq_add_neg]

theorem cob_map' (f : I → I) (t : List I) : ∀ d : List I → A, cob d (t.map f) = cob (fun u => d (u.map f)) t := by
  induction t with
  | nil => intro d; simp [cob_nil']
  | cons y t ih =>
    intro d
    rw [List.map_cons, cob_cons', cob_cons', ih]
    rfl

theorem cob_eval' (s : List I) : ∀ (c : List I → B → A) (b : B), cob c s b = cob (fun u => c u b) s := by
  induction s with
  | nil => intro c b; simp [cob_nil']
  | cons x s ih =>
    intro c b
    rw [cob_cons', cob_cons', Pi.sub_apply, ih]

theorem cob_eq_sum' (s : List I) : ∀ c : List I → A,
    cob c s = ∑ i ∈ Finset.range s.length, ((-1 : ℤ) ^ i) • c (s.eraseIdx i) := by
  induction s with
  | nil => intro c; simp [cob_nil']
  | cons x s ih =>
    intro c
    rw [cob_cons', ih, List.length_cons, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, one_smul, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib]
    abel

def prism (f : I → I) : (List I → A) → List I → A
  | _, [] => 0
  | c, x :: s => c (x :: (x :: s).map f) - prism f (fun t => c (x :: t)) s

theorem prism_cons (f : I → I) (c : List I → A) (x : I) (s : List I) :
    prism f c (x :: s) = c (x :: (x :: s).map f) - prism f (fun t => c (x :: t)) s := by
  simp [prism]

theorem prism_add (f : I → I) (s : List I) : ∀ c d : List I → A, prism f (c + d) s = prism f c s + prism f d s := by
  induction s with
  | nil => intro c d; simp [prism]
  | cons x s ih =>
    intro c d
    rw [prism_cons, prism_cons, prism_cons]
    rw [show (fun t => (c + d) (x :: t)) = (fun t => c (x :: t)) + (fun t => d (x :: t)) from rfl, ih]
    simp only [Pi.add_apply]
    abel

theorem prism_zero (f : I → I) (s : List I) : prism f (0 : List I → A) s = 0 := by
  have h := prism_add f s (0 : List I → A) 0
  simp only [add_zero] at h
  simpa using h

theorem prism_sub (f : I → I) (s : List I) (c d : List I → A) : prism f (c - d) s = prism f c s - prism f d s := by
  have h := prism_add f s (c - d) d
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem prism_htpy (f : I → I) (s : List I) : ∀ c : List I → A,
    cob (prism f c) s + prism f (cob c) s = c (s.map f) - c s := by
  induction s with
  | nil => intro c; simp [cob_nil', prism]
  | cons x t ih =>
    intro c
    set c' : List I → A := fun u => c (x :: u) with hc'
    have e1 : cob (prism f c) (x :: t) = prism f c t - cob (fun u => prism f c (x :: u)) t := cob_cons' _ _ _
    have e2 : (fun u => prism f c (x :: u)) = (fun u => c' (f x :: u.map f)) - prism f c' := by
      funext u; rw [prism_cons]; rfl
    have e3 : prism f (cob c) (x :: t) = cob c (x :: f x :: t.map f) - prism f (fun u => cob c (x :: u)) t := by
      rw [prism_cons]; rfl
    have e4 : cob c (x :: f x :: t.map f) = c (f x :: t.map f) - cob c' (f x :: t.map f) := cob_cons' _ _ _
    have e5 : (fun u => cob c (x :: u)) = c - cob c' := by
      funext u; rw [cob_cons']; rfl
    have e6 : cob c' (f x :: t.map f) = c' (t.map f) - cob (fun u => c' (f x :: u)) (t.map f) := cob_cons' _ _ _
    have e7 := cob_map' f t (fun u => c' (f x :: u))
    have e8 := ih c'
    rw [e1, e2, cob_sub', e3, e4, e5, prism_sub, e6, e7]
    simp only [List.map_cons]
    have : c' t = c (x :: t) := rfl
    rw [← this]
    have e9 : cob (prism f c') t = c' (t.map f) - c' t - prism f (cob c') t := by rw [← e8]; abel
    rw [e9]
    abel

theorem prism_natural (f f' g : I → I) (hfg : ∀ x, f (g x) = g (f' x)) (s : List I) :
    ∀ c : List I → A, prism f c (s.map g) = prism f' (fun u => c (u.map g)) s := by
  induction s with
  | nil => intro c; simp [prism]
  | cons x t ih =>
    intro c
    rw [List.map_cons, prism_cons, prism_cons, ih]
    have hm : (g x :: t.map g).map f = ((x :: t).map f').map g := by
      simp only [List.map_cons, List.map_map]
      refine congrArg₂ _ (hfg x) (List.map_congr_left fun y _ => ?_)
      exact hfg y
    rw [hm]
    rfl

theorem prism_hom {A' : Type*} [AddCommGroup A'] (T : A →+ A') (f : I → I) (s : List I) :
    ∀ c : List I → A, prism f (fun u => T (c u)) s = T (prism f c s) := by
  induction s with
  | nil => intro c; simp [prism]
  | cons x t ih =>
    intro c
    rw [prism_cons, prism_cons, map_sub, ← ih]

end ArtinGaloisProofs.ListUniversalCoefficients
