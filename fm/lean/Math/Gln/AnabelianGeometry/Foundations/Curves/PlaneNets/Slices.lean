import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.DivisibilityOfSlices
import Gln.AnabelianGeometry.Foundations.Curves.Nets.VanishingSlices

namespace PadicSections
namespace G

variable {k : Type} [Field k]

theorem isHomogeneous_aeval_of_weighted_degree (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (g : Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) k)
    (w : Fin 3 ⊕ Fin 3 → ℕ) (hg : ∀ ι, (g ι).IsHomogeneous (w ι)) (n : ℕ)
    (hn : ∀ m ∈ H.support, ∑ ι, w ι * m ι = n) : (MvPolynomial.aeval g H).IsHomogeneous n := by
  have hH : MvPolynomial.aeval g H = ∑ m ∈ H.support, MvPolynomial.aeval g (MvPolynomial.monomial m (H.coeff m)) := by
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
  rw [hH]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← hn m hm,
    MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.IsHomogeneous.prod _ _ _ (fun ι _ => (hg ι).pow (m ι))).C_mul _

theorem eval_aeval_eq_eval_comp (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (g : Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) k)
    (u : Fin 3 → k) :
    MvPolynomial.eval u (MvPolynomial.aeval g H) = MvPolynomial.eval (fun ι => MvPolynomial.eval u (g ι)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

theorem eval_sumElim_eq_eval_aeval_left (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s u : Fin 3 → k) :
    MvPolynomial.eval (Sum.elim s u) H =
      MvPolynomial.eval u (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (s i)) MvPolynomial.X) H) := by
  rw [eval_aeval_eq_eval_comp]
  congr 2
  funext ι
  cases ι <;> simp

theorem eval_sumElim_eq_eval_aeval_right (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s u : Fin 3 → k) :
    MvPolynomial.eval (Sum.elim s u) H =
      MvPolynomial.eval s (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (u i))) H) := by
  rw [eval_aeval_eq_eval_comp]
  congr 2
  funext ι
  cases ι <;> simp

theorem isHomogeneous_aeval_sumElim_left (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (a b : ℕ)
    (hab : ∀ d ∈ H.support, (∑ i : Fin 3, d (Sum.inl i)) = a ∧ (∑ i : Fin 3, d (Sum.inr i)) = b)
    (s : Fin 3 → k) :
    (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (s i)) MvPolynomial.X) H).IsHomogeneous b := by
  apply isHomogeneous_aeval_of_weighted_degree H _ (Sum.elim (fun _ => 0) (fun _ => 1))
  · intro ι
    cases ι with
    | inl i => exact MvPolynomial.isHomogeneous_C _ _
    | inr i => exact MvPolynomial.isHomogeneous_X _ _
  · intro m hm
    rw [Fintype.sum_sum_type]
    simpa using (hab m hm).2

theorem isHomogeneous_aeval_sumElim_right (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (a b : ℕ)
    (hab : ∀ d ∈ H.support, (∑ i : Fin 3, d (Sum.inl i)) = a ∧ (∑ i : Fin 3, d (Sum.inr i)) = b)
    (u : Fin 3 → k) :
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (u i))) H).IsHomogeneous a := by
  apply isHomogeneous_aeval_of_weighted_degree H _ (Sum.elim (fun _ => 1) (fun _ => 0))
  · intro ι
    cases ι with
    | inl i => exact MvPolynomial.isHomogeneous_X _ _
    | inr i => exact MvPolynomial.isHomogeneous_C _ _
  · intro m hm
    rw [Fintype.sum_sum_type]
    simpa using (hab m hm).1

theorem associated_of_irreducible_of_not_isUnit_dvd (H D : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : Irreducible H) (hD : ¬ IsUnit D)
    (h : D ∣ H) : Associated H D := by
  obtain ⟨u, rfl⟩ := h
  rcases hH.isUnit_or_isUnit rfl with h1 | h1
  · exact absurd h1 hD
  · exact (associated_mul_unit_right D u h1).symm

theorem not_isUnit_rename_of_irreducible (De : MvPolynomial (Fin 3) k) (hDe : Irreducible De) (f : Fin 3 → Fin 3 ⊕ Fin 3)
    (hf : Function.Injective f) : ¬ IsUnit (MvPolynomial.rename f De) := by
  intro h
  apply hDe.not_isUnit
  have := h.map (MvPolynomial.killCompl hf)
  rwa [MvPolynomial.killCompl_rename_app] at this

theorem sliceAssociatedDualFormSwap_holds (k : Type) [Field k] [IsAlgClosed k] : SliceAssociatedDualFormSwap k := by
  intro X sx De H hH hHirr hDe hdiv hinf
  obtain ⟨a, b, hab⟩ := hH
  apply associated_of_irreducible_of_not_isUnit_dvd H _ hHirr (not_isUnit_rename_of_irreducible De hDe _ Sum.inr_injective)
  apply rename_inr_dvd_of_dvd_slices De hDe H
  intro v hv
  have hv0 : v ≠ 0 := fun h => hv 0 (by rw [h]; rfl)
  apply hdiv _ ⟨b, isHomogeneous_aeval_sumElim_left H a b hab v⟩
  refine hinf.mono (fun x hx => ?_)
  have h1 := hx (Projectivization.mk k v hv0)
  show MvPolynomial.eval (sx x).rep _ = 0
  rw [← eval_sumElim_eq_eval_aeval_left]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv0
  unfold ProductFormVanishesAt at h1
  rw [← hc, eval_sumElim_eq_eval_aeval_right, Units.smul_def, eval_smul_ternary_form _ a (isHomogeneous_aeval_sumElim_right H a b hab _)] at h1
  rw [eval_sumElim_eq_eval_aeval_right]
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ c.ne_zero)

theorem sliceAssociatedDualForm_holds (k : Type) [Field k] [IsAlgClosed k] : SliceAssociatedDualForm k := by
  intro X sx De H hH hHirr hDe hdiv hinf
  obtain ⟨a, b, hab⟩ := hH
  have hsw : MvPolynomial.rename Sum.inr De ∣ MvPolynomial.rename Sum.swap H := by
    apply rename_inr_dvd_of_dvd_slices De hDe
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv 0 (by rw [h]; rfl)
    rw [MvPolynomial.aeval_rename, show (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X ∘ Sum.swap :
        Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) k) = Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (v i))
        from by funext ι; cases ι <;> rfl]
    apply hdiv _ ⟨a, isHomogeneous_aeval_sumElim_right H a b hab v⟩
    refine hinf.mono (fun x hx => ?_)
    have h1 := hx (Projectivization.mk k v hv0)
    show MvPolynomial.eval (sx x).rep _ = 0
    rw [← eval_sumElim_eq_eval_aeval_right]
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv0
    unfold ProductFormVanishesAt at h1
    rw [← hc, eval_sumElim_eq_eval_aeval_left, Units.smul_def, eval_smul_ternary_form _ b (isHomogeneous_aeval_sumElim_left H a b hab _)] at h1
    rw [eval_sumElim_eq_eval_aeval_left]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ c.ne_zero)
  have h2 := map_dvd (MvPolynomial.rename Sum.swap) hsw
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    show (Sum.swap ∘ Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) = Sum.inl from rfl,
    show (Sum.swap ∘ Sum.swap : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) = id from by funext ι; cases ι <;> rfl,
    MvPolynomial.rename_id_apply] at h2
  exact associated_of_irreducible_of_not_isUnit_dvd H _ hHirr (not_isUnit_rename_of_irreducible De hDe _ Sum.inl_injective) h2

end G
end PadicSections
