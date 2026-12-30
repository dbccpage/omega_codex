import Gln.AnabelianGeometry.Foundations.Curves.Nets.ReducedPair

namespace PadicSections

def G.HomogeneousEvalSmul (k : Type) [Field k] : Prop := ∀ (F : MvPolynomial (Fin 3) k) (d : ℕ),
  F.IsHomogeneous d → ∀ (c : k) (v : Fin 3 → k), MvPolynomial.eval (c • v) F = c ^ d * MvPolynomial.eval v F

structure VectorNetData (k : Type) [Field k] where
  X : Type
  Red : (Fin 3 → k) → Prop
  Red_ne : ∀ s, Red s → s ≠ 0
  Red_cone : ∀ s (c : k), c ≠ 0 → Red s → Red (c • s)
  l : X → Module.Dual k (Fin 3 → k)
  l_ne : ∀ x, l x ≠ 0
  sx : X → Fin 3 → k
  point_ne_zero₂ : ∀ x, sx x ≠ 0
  point_on_line : ∀ x, l x (sx x) = 0
  RedX : X → (Fin 3 → k) → Prop
  RedX_on : ∀ x s, RedX x s → l x s = 0 ∧ s ≠ 0
  RedX_cone : ∀ x s (c : k), c ≠ 0 → RedX x s → RedX x (c • s)
  nonred : ∀ s, s ≠ 0 → ¬ Red s → ∃ x, ∃ c : k, s = c • sx x
  redX_of_red : ∀ x s, l x s = 0 → Red s → RedX x s
  finite_exceptional_points : {x | ¬ RedX x (sx x)}.Finite
  De : MvPolynomial (Fin 3) k
  Form_irreducible : Irreducible De
  Form_homogeneous_degree : ∃ d, 2 ≤ d ∧ De.IsHomogeneous d
  Form_vanishes_at_point : ∀ x, MvPolynomial.eval (sx x) De = 0
  Form_divisibility : ∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) →
    {x | MvPolynomial.eval (sx x) F = 0}.Infinite → De ∣ F

namespace G

variable {k : Type} [Field k]

def IsBihomogClosedIn (P Si : (Fin 3 → k) → (Fin 3 → k) → Prop) : Prop :=
  ∃ T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k), (∀ h ∈ T, IsBihomogeneousForm h) ∧
    ∀ s s', P s s' → (Si s s' ↔ ∀ h ∈ T, MvPolynomial.eval (Sum.elim s s') h = 0)

theorem eval_smul_eq_zero_iff_of_isHomogeneous (hS : HomogeneousEvalSmul k) (F : MvPolynomial (Fin 3) k) (d : ℕ)
    (hF : F.IsHomogeneous d) (c : k) (hc : c ≠ 0) (v : Fin 3 → k) :
    MvPolynomial.eval (c • v) F = 0 ↔ MvPolynomial.eval v F = 0 := by
  rw [hS F d hF c v, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ hc), fun h => Or.inr h⟩

theorem exists_smul_eq_projectivization_rep (v : Fin 3 → k) (hv : v ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ c • v = (Projectivization.mk k v hv).rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

noncomputable def projectiveNet (hS : HomogeneousEvalSmul k) (N : VectorNetData k) : DivisorNet k where
  X := N.X
  Red := fun s => N.Red s.rep
  RedX := fun x s => N.RedX x s.rep
  l := N.l
  l_ne := N.l_ne
  sx := fun x => Projectivization.mk k (N.sx x) (N.point_ne_zero₂ x)
  point_on_line := by
    intro x
    obtain ⟨c, -, hc⟩ := exists_smul_eq_projectivization_rep (N.sx x) (N.point_ne_zero₂ x)
    show N.l x _ = 0
    rw [← hc, map_smul, N.point_on_line x, smul_zero]
  nonred := by
    intro s hs
    obtain ⟨x, c, hc⟩ := N.nonred s.rep s.rep_nonzero hs
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact s.rep_nonzero (by rw [hc, zero_smul])
    refine ⟨x, ?_⟩
    calc s = Projectivization.mk k s.rep s.rep_nonzero := (Projectivization.mk_rep s).symm
      _ = _ := (Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨Units.mk0 c hc0, by
          rw [Units.smul_def, Units.val_mk0, hc]⟩
  redX_of_red := fun x s hs hr => N.redX_of_red x s.rep hs hr
  De := N.De
  Form_irreducible := N.Form_irreducible
  Form_homogeneous_degree := N.Form_homogeneous_degree
  Form_vanishes_at_point := by
    intro x
    obtain ⟨d, -, hd⟩ := N.Form_homogeneous_degree
    obtain ⟨c, hc0, hc⟩ := exists_smul_eq_projectivization_rep (N.sx x) (N.point_ne_zero₂ x)
    show MvPolynomial.eval _ N.De = 0
    rw [← hc, eval_smul_eq_zero_iff_of_isHomogeneous hS N.De d hd c hc0]
    exact N.Form_vanishes_at_point x
  finite_exceptional_points := by
    apply N.finite_exceptional_points.subset
    intro x hx h
    apply hx
    obtain ⟨c, hc0, hc⟩ := exists_smul_eq_projectivization_rep (N.sx x) (N.point_ne_zero₂ x)
    show N.RedX x _
    rw [← hc]
    exact N.RedX_cone x _ c hc0 h
  Form_divisibility := by
    intro F hF hinf
    apply N.Form_divisibility F hF
    obtain ⟨d, hd⟩ := hF
    refine Set.Infinite.mono ?_ hinf
    intro x hx
    obtain ⟨c, hc0, hc⟩ := exists_smul_eq_projectivization_rep (N.sx x) (N.point_ne_zero₂ x)
    have hx' : MvPolynomial.eval (Projectivization.mk k (N.sx x) (N.point_ne_zero₂ x)).rep F = 0 := hx
    rw [← hc, eval_smul_eq_zero_iff_of_isHomogeneous hS F d hd c hc0] at hx'
    exact hx'

end G

theorem no_prime_bihomog_on_reduced_pairs {k : Type} [Field k] (hL : G.BihomogFormFacts k) (hS : G.HomogeneousEvalSmul k) (N : VectorNetData k)
    (Si : (Fin 3 → k) → (Fin 3 → k) → Prop) (hdiag : ∀ s, s ≠ 0 → ¬ Si s s)
    (ha : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.RedX x s') Si)
    (hb : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.Red s') Si)
    (hb' : ∀ x, G.IsBihomogClosedIn (fun s s' => N.Red s ∧ N.RedX x s') Si)
    (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : G.IsBihomogeneousForm H) (hirr : Irreducible H)
    (hnd : ¬ H ∣ MvPolynomial.rename Sum.inl N.De * MvPolynomial.rename Sum.inr N.De) :
    ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 → Si s s' := by
  intro hall
  obtain ⟨s, s', r, r', z, nsi⟩ := G.exists_reduced_pair_vanishing_not_rel hL (G.projectiveNet hS N)
    (fun s s' => Si s.rep s'.rep) (fun s => hdiag s.rep s.rep_nonzero)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := ha x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.2.2.1, hP.2.2.2⟩⟩)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := hb x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.2.1, hP.2.2⟩⟩)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := hb' x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.1, hP.2.2⟩⟩)
    H hH hirr
    (fun hA => hnd (hA.dvd.trans (dvd_mul_right _ _)))
    (fun hA => hnd (hA.dvd.trans (dvd_mul_left _ _)))
  exact nsi (hall s.rep s'.rep r r' z)

end PadicSections
