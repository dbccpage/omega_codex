import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.KernelBasis
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.VanishingOnKernel
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Part02
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.PrimeFactor
import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros

open MvPolynomial

namespace PadicSections
namespace G

theorem injective_projectivization_mk_add_smul {k : Type} [Field k] (p0 q : Fin 3 → k)
    (hind : ∀ s t : k, s • p0 + t • q = 0 → s = 0 ∧ t = 0) (hne : ∀ α : k, p0 + α • q ≠ 0) :
    Function.Injective (fun α : k => Projectivization.mk k (p0 + α • q) (hne α)) := by
  intro α β hab
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k _ _ (hne α) (hne β)).1 hab
  rw [Units.smul_def, smul_add, smul_smul] at hu
  have h := hind ((u : k) - 1) ((u : k) * β - α) (by
    rw [sub_smul, sub_smul, one_smul]
    calc (u : k) • p0 - p0 + (((u : k) * β) • q - α • q)
        = ((u : k) • p0 + ((u : k) * β) • q) - (p0 + α • q) := by abel
      _ = 0 := by rw [hu, sub_self])
  have hu1 : (u : k) = 1 := sub_eq_zero.mp h.1
  have h2 := h.2
  rw [hu1, one_mul, sub_eq_zero] at h2
  exact h2.symm

theorem componentOnLineProdPlane_holds (k : Type) [Field k] [IsAlgClosed k] : ComponentOnLineProdPlane k := by
  intro l H T Bad D p hl hH hT hBad hD hDfin hp _hLL hpPlane hpLine hcond h hh s' hs'
  have hp0 : p.rep ≠ 0 := p.rep_nonzero
  obtain ⟨q, hq, hind, hspan⟩ := exists_ker_basis_extending l hl p.rep hp0 hp
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hind 0 1 (by simp)).2
  have hne : ∀ α : k, p.rep + α • q ≠ 0 := fun α h0 =>
    one_ne_zero (hind 1 α (by rw [one_smul]; exact h0)).1
  have hfinj := injective_projectivization_mk_add_smul p.rep q hind hne
  set f : k → NetPlanePoint k := fun α => Projectivization.mk k (p.rep + α • q) (hne α) with hf
  have hAfin : (f ⁻¹' Bad).Finite := hBad.preimage hfinj.injOn
  obtain ⟨i0, hi0⟩ : ∃ i, p.rep i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp0 (funext hc)
  have hfon : ∀ α, PlanePointOnLine l (f α) := by
    intro α
    obtain ⟨c, -, hc⟩ := exists_ne_zero_rep_mk_eq_smul (p.rep + α • q) (hne α)
    show l (Projectivization.mk k _ _).rep = 0
    rw [hc, map_smul, map_add, map_smul, hp, hq]
    simp
  have hGP := eval_sumElim_eq_zero_of_mem_ker l H hH p.rep q hq0 hq (fun s' hs' => hpLine s' hs')
  have hrhoG : restrictToSpanPlane p.rep q (aeval (lineSubstitution p.rep q) H) = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_zero, restrictToSpanPlane_eval, lineSubstitution_eval]
    have := hGP (w 0 • p.rep + w 1 • q) (by rw [map_add, map_smul, map_smul, hp, hq]; simp)
    convert this using 3
    funext j
    cases j <;> simp
  obtain ⟨t, ht⟩ := hpPlane
  set v0 : Option (Fin 3) → k := fun o => Option.elim o 0 (fun i => t.rep i) with hv0
  have hGv0 : eval v0 (aeval (lineSubstitution p.rep q) H) ≠ 0 := by
    intro h0
    apply ht
    rw [lineSubstitution_eval] at h0
    show eval _ H = 0
    convert h0 using 3
    funext j
    cases j <;> simp [v0]
  have hG0 : aeval (lineSubstitution p.rep q) H ≠ 0 := fun h0 => hGv0 (by rw [h0, map_zero])
  have hmem : (UniqueFactorizationMonoid.factors (aeval (lineSubstitution p.rep q) H)).prod ∈
      RingHom.ker (restrictToSpanPlane p.rep q) := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG0
    have he : (UniqueFactorizationMonoid.factors (aeval (lineSubstitution p.rep q) H)).prod =
        aeval (lineSubstitution p.rep q) H * ↑u⁻¹ := by
      calc _ = (UniqueFactorizationMonoid.factors (aeval (lineSubstitution p.rep q) H)).prod * ↑u * ↑u⁻¹ := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [hu]
    rw [he]
    exact Ideal.mul_mem_right _ _ (RingHom.mem_ker.mpr hrhoG)
  obtain ⟨La, hLaf, hLak⟩ :=
    ((RingHom.ker_isPrime (restrictToSpanPlane p.rep q)).multiset_prod_mem_iff_exists_mem _).mp hmem
  have hLa := UniqueFactorizationMonoid.irreducible_of_factor La hLaf
  have hLaG := UniqueFactorizationMonoid.dvd_of_mem_factors hLaf
  have hrhoLa : restrictToSpanPlane p.rep q La = 0 := RingHom.mem_ker.mp hLak
  have hDw : ∃ w : Fin 2 → k, eval (fun i => w 0 * p.rep i + w 1 * q i) D ≠ 0 := by
    by_contra hc
    push Not at hc
    apply (Set.infinite_range_of_injective hfinj) (hDfin.subset ?_)
    rintro _ ⟨α, rfl⟩
    refine ⟨hfon α, ?_⟩
    obtain ⟨c, hc0, hc'⟩ := exists_ne_zero_rep_mk_eq_smul (p.rep + α • q) (hne α)
    show eval (Projectivization.mk k _ _).rep D = 0
    rw [hc', eval_smul_eq_zero_iff_of_exists_isHomogeneous D hD c hc0]
    have := hc ![1, α]
    convert this using 3
    funext i
    simp
  have hnd := not_dvd_rename_mul_X_mul_prod p.rep q La _ D hLa hrhoLa hLaG v0 rfl hGv0 i0 hi0 hDw hAfin.toFinset
  have hdiv : La ∣ aeval (lineSubstitution p.rep q) h := by
    refine primeDvdOfVanishingOff_holds k (Option (Fin 3)) La _ _ hLa hnd ?_
    intro v hv hdv
    rw [map_mul, map_mul, map_prod, rename_eval, eval_X] at hdv
    have hDv := left_ne_zero_of_mul (left_ne_zero_of_mul hdv)
    have hxi := right_ne_zero_of_mul (left_ne_zero_of_mul hdv)
    have hAv := right_ne_zero_of_mul hdv
    rw [Finset.prod_ne_zero_iff] at hAv
    have hvA : v none ∉ hAfin.toFinset := by
      intro hm
      have := hAv _ hm
      rw [map_sub, eval_X, eval_C, sub_self] at this
      exact this rfl
    rw [Set.Finite.mem_toFinset] at hvA
    have hw0 : (fun i => v (some i)) ≠ 0 := fun h0 => hxi (congrFun h0 i0)
    obtain ⟨c1, hc1, hr1⟩ := exists_ne_zero_rep_mk_eq_smul (p.rep + v none • q) (hne (v none))
    obtain ⟨c2, hc2, hr2⟩ := exists_ne_zero_rep_mk_eq_smul (fun i => v (some i)) hw0
    have hG : eval v (aeval (lineSubstitution p.rep q) H) = 0 := by
      obtain ⟨z, hz⟩ := hLaG
      rw [hz, map_mul, hv, zero_mul]
    rw [lineSubstitution_eval] at hG
    have key := hcond (f (v none)) (Projectivization.mk k _ hw0) (hfon _) hvA (by
      show ¬ eval (Projectivization.mk k _ _).rep D = 0
      rw [hr2, eval_smul_eq_zero_iff_of_exists_isHomogeneous D hD c2 hc2]
      exact hDv) (by
      show eval (Sum.elim (Projectivization.mk k _ _).rep (Projectivization.mk k _ _).rep) H = 0
      rw [hr1, hr2, eval_sumElim_smul_eq_zero_iff_of_bihomogeneous H hH c1 c2 hc1 hc2]
      exact hG) h hh
    have key' : eval (Sum.elim (Projectivization.mk k _ (hne (v none))).rep
        (Projectivization.mk k _ hw0).rep) h = 0 := key
    rw [hr1, hr2, eval_sumElim_smul_eq_zero_iff_of_bihomogeneous h (hT h hh) c1 c2 hc1 hc2] at key'
    rw [lineSubstitution_eval]
    exact key'
  obtain ⟨x, y, hxy⟩ := hspan s'.rep hs'
  have hrh : restrictToSpanPlane p.rep q (aeval (lineSubstitution p.rep q) h) = 0 := by
    obtain ⟨z, hz⟩ := hdiv
    rw [hz, map_mul, hrhoLa, zero_mul]
  have := congrArg (eval ![x, y]) hrh
  rw [restrictToSpanPlane_eval, lineSubstitution_eval, map_zero] at this
  show eval (Sum.elim p.rep s'.rep) h = 0
  rw [hxy]
  convert this using 3
  funext j
  cases j <;> simp

end G
end PadicSections
