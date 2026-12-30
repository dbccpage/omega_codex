import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.LinesInfinite

namespace PadicSections
namespace G

theorem eval_eq_zero_point_prod_line {k : Type} [Field k] [IsAlgClosed k] (l : Module.Dual k (Fin 3 → k))
    (h : MvPolynomial (Fin 3 ⊕ Fin 3) k) (p : NetPlanePoint k) (hh : IsBihomogeneousForm h) (u v : Fin 3 → k)
    (hu : l u = 0) (hv : l v = 0) (hind : ∀ s t : k, s • u + t • v = 0 → s = 0 ∧ t = 0)
    (hfin : {s' | PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt h p s'}.Finite) :
    ∀ t : k, MvPolynomial.eval (Sum.elim p.rep (u + t • v)) h = 0 := by
  have hxy : ∀ t : k, Sum.elim p.rep (u + t • v) =
      Sum.elim p.rep u + t • Sum.elim (0 : Fin 3 → k) v := by
    intro t; funext i; cases i <;> simp
  have hfi : Function.Injective
      (fun t : k => Projectivization.mk k (u + t • v) (add_smul_ne_zero_of_independent u v hind t)) :=
    fun t t' htt => eq_of_projectivization_mk_add_smul_eq u v hind t t' _ _ htt
  have hpre := hfin.preimage hfi.injOn
  intro t
  rw [hxy]
  refine eval_line_eq_zero_of_infinite_zeros h _ _ ?_ t
  refine hpre.infinite_compl.mono ?_
  intro t' ht'
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_setOf_eq, not_and, not_not] at ht'
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')
  have hon : PlanePointOnLine l (Projectivization.mk k (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')) := by
    show l (Projectivization.mk k _ _).rep = 0
    rw [← ha, Units.smul_def, map_smul, map_add, map_smul, hu, hv]
    simp
  have hz : MvPolynomial.eval (Sum.elim p.rep
      (Projectivization.mk k (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')).rep) h = 0 := ht' hon
  rw [← ha, Units.smul_def, bihom_zero_r hh _ a.ne_zero] at hz
  show MvPolynomial.eval _ h = 0
  rw [← hxy]
  exact hz

theorem vanishOnPointProdLine_holds (k : Type) [Field k] [IsAlgClosed k] : VanishOnPointProdLine k := by
  intro l h p hl hh hfin s' hs'
  obtain ⟨u, v, hu, hv, hind, hspan⟩ := exists_basis_pair_ker_linearForm l hl
  have hind' : ∀ s t : k, s • v + t • u = 0 → s = 0 ∧ t = 0 := fun s t hst =>
    (hind t s (by rw [add_comm]; exact hst)).symm
  obtain ⟨a, b, hab⟩ := hspan s'.rep hs'
  show MvPolynomial.eval _ h = 0
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      apply s'.rep_nonzero
      rw [hab, ha]
      simp
    rw [hab, ha, zero_smul, zero_add, bihom_zero_r hh b hb]
    have := eval_eq_zero_point_prod_line l h p hh v u hv hu hind' hfin 0
    simpa using this
  · have e : s'.rep = a • (u + (b / a) • v) := by
      rw [hab, smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [e, bihom_zero_r hh a ha]
    exact eval_eq_zero_point_prod_line l h p hh u v hu hv hind hfin (b / a)

theorem eval_eq_zero_line_prod_point {k : Type} [Field k] [IsAlgClosed k] (l : Module.Dual k (Fin 3 → k))
    (h : MvPolynomial (Fin 3 ⊕ Fin 3) k) (p : NetPlanePoint k) (hh : IsBihomogeneousForm h) (u v : Fin 3 → k)
    (hu : l u = 0) (hv : l v = 0) (hind : ∀ s t : k, s • u + t • v = 0 → s = 0 ∧ t = 0)
    (hfin : {s' | PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt h s' p}.Finite) :
    ∀ t : k, MvPolynomial.eval (Sum.elim (u + t • v) p.rep) h = 0 := by
  have hxy : ∀ t : k, Sum.elim (u + t • v) p.rep =
      Sum.elim u p.rep + t • Sum.elim v (0 : Fin 3 → k) := by
    intro t; funext i; cases i <;> simp
  have hfi : Function.Injective
      (fun t : k => Projectivization.mk k (u + t • v) (add_smul_ne_zero_of_independent u v hind t)) :=
    fun t t' htt => eq_of_projectivization_mk_add_smul_eq u v hind t t' _ _ htt
  have hpre := hfin.preimage hfi.injOn
  intro t
  rw [hxy]
  refine eval_line_eq_zero_of_infinite_zeros h _ _ ?_ t
  refine hpre.infinite_compl.mono ?_
  intro t' ht'
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_setOf_eq, not_and, not_not] at ht'
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')
  have hon : PlanePointOnLine l (Projectivization.mk k (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')) := by
    show l (Projectivization.mk k _ _).rep = 0
    rw [← ha, Units.smul_def, map_smul, map_add, map_smul, hu, hv]
    simp
  have hz : MvPolynomial.eval (Sum.elim
      (Projectivization.mk k (u + t' • v) (add_smul_ne_zero_of_independent u v hind t')).rep p.rep) h = 0 := ht' hon
  rw [← ha, Units.smul_def, bihom_zero_l hh _ a.ne_zero] at hz
  show MvPolynomial.eval _ h = 0
  rw [← hxy]
  exact hz

theorem vanishOnLineProdPoint_holds (k : Type) [Field k] [IsAlgClosed k] : VanishOnLineProdPoint k := by
  intro l h p hl hh hfin s' hs'
  obtain ⟨u, v, hu, hv, hind, hspan⟩ := exists_basis_pair_ker_linearForm l hl
  have hind' : ∀ s t : k, s • v + t • u = 0 → s = 0 ∧ t = 0 := fun s t hst =>
    (hind t s (by rw [add_comm]; exact hst)).symm
  obtain ⟨a, b, hab⟩ := hspan s'.rep hs'
  show MvPolynomial.eval _ h = 0
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      apply s'.rep_nonzero
      rw [hab, ha]
      simp
    rw [hab, ha, zero_smul, zero_add, bihom_zero_l hh b hb]
    have := eval_eq_zero_line_prod_point l h p hh v u hv hu hind' hfin 0
    simpa using this
  · have e : s'.rep = a • (u + (b / a) • v) := by
      rw [hab, smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [e, bihom_zero_l hh a ha]
    exact eval_eq_zero_line_prod_point l h p hh u v hu hv hind hfin (b / a)

end G
end PadicSections
