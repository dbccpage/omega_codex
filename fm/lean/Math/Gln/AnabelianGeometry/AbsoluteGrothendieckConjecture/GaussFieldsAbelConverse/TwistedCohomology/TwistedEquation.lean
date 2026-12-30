import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.PadicGaloisTowers.Gal Filter Topology

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

def algebraicFixedSubfield (Z : Subgroup (padicInertiaSubgroup p)) : Subfield ℂ_[p] where
  carrier := {x | x ∈ algebraicOverUnramifiedClosure p ∧ ∀ h ∈ Z, h • x = x}
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun h hh => by
    rw [padicInertiaSubgroup_smul_mul, ha.2 h hh, hb.2 h hh]⟩
  one_mem' := ⟨one_mem _, fun h _ => padicInertiaSubgroup_smul_one h⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun h hh => by
    rw [bd_smul_add, ha.2 h hh, hb.2 h hh]⟩
  zero_mem' := ⟨zero_mem _, fun h _ => padicInertiaSubgroup_smul_zero h⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, fun h hh => by rw [b_smul_neg, ha.2 h hh]⟩
  inv_mem' := fun _ ha => ⟨inv_mem ha.1, fun h hh => by rw [bd_smul_inv, ha.2 h hh]⟩

theorem mem_closure_algebraicFixedSubfield_of_fixed (Z : Subgroup (padicInertiaSubgroup p)) (hZ : IsClosed (Z : Set (padicInertiaSubgroup p))) (e : ℂ_[p])
    (he : ∀ h ∈ Z, h • e = e) : e ∈ closure (algebraicFixedSubfield Z : Set ℂ_[p]) := by
  have hK0 : completedMaxUnramified p ≤ algebraicFixedSubfield Z := fun x hx =>
    ⟨(algebraicOverUnramifiedClosure p).algebraMap_mem ⟨x, hx⟩, fun h _ => completedMaxUnramified_fix h x hx⟩
  have hK : completedMaxUnramified p ≤ (algebraicFixedSubfield Z).topologicalClosure :=
    hK0.trans (Subfield.le_topologicalClosure _)
  have hd : Dense {s : ℂ_[p] | IsAlgebraic (algebraicFixedSubfield Z).topologicalClosure s} := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨y, hy, hxy⟩ := completedMaxUnramified_dense x r hr
    exact ⟨y, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm],
      AbsoluteGrothendieck.GaussPointSenTheory.G.isAlgebraic_subfield_mono hK hy⟩
  obtain ⟨y, hy, hn⟩ := AbsoluteGrothendieck.GaussFields.HyodoTheorem.ax_lemma_of_dense_algebraic (p := p) _ (Subfield.isClosed_topologicalClosure _)
    padicComplex_norm_prime₄ hd e 0 (fun σ h1 h2 => by
      let ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p] :=
        { σ.toRingHom.comp (algebraicOverUnramifiedClosure p).val.toRingHom with
          commutes' := fun r => h2 _ (hK r.2) }
      obtain ⟨u, hu⟩ := exists_inertia_smul_eq_algHom ψ
      have hu' : ∀ a : PadicAlgCl p, u • (a : ℂ_[p]) = σ a := fun a =>
        hu ⟨a, coe_mem_algebraicOverUnramifiedClosure a⟩
      have hc : IsClosed ((Z.map (padicInertiaSubgroup p).subtype : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
        (hZ.isCompact.image continuous_subtype_val).isClosed
      have hg := InfiniteGalois.fixingSubgroup_fixedField
        (⟨Z.map (padicInertiaSubgroup p).subtype, hc⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
      have hmem : (u : padicAbsGaloisGroup p) ∈ Z.map (padicInertiaSubgroup p).subtype := by
        refine hg.le ?_
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro a ha
        have haF : (a : ℂ_[p]) ∈ algebraicFixedSubfield Z := ⟨coe_mem_algebraicOverUnramifiedClosure a, fun h hh => by
          have e1 : (h : padicAbsGaloisGroup p) a = a := ha ⟨h, h, hh, rfl⟩
          exact (padicAbsGalois_smul_coe (h : padicAbsGaloisGroup p) a).trans (by rw [e1])⟩
        apply padicAlgCl_coe_injective
        exact (padicAbsGalois_smul_coe (u : padicAbsGaloisGroup p) a).symm.trans
          ((hu' a).trans (h2 _ (Subfield.le_topologicalClosure _ haF)))
      obtain ⟨z, hz, hzu⟩ := hmem
      have huZ : u ∈ Z := by rw [← (Subtype.ext hzu : z = u)]; exact hz
      have hall : (fun x : ℂ_[p] => u • x) = σ :=
        UniformSpace.Completion.denseRange_coe.equalizer (continuous_inertia_smul u)
          (AddMonoidHomClass.isometry_of_norm σ h1).continuous (funext hu')
      rw [← congrFun hall e, he u huZ, sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  rw [hn]; exact hy

def inertiaAlgHom₂ (g : padicInertiaSubgroup p) : ℂ_[p] →ₐ[completedMaxUnramified p] ℂ_[p] :=
  { galoisExtendCompletion (g : padicAbsGaloisGroup p) with commutes' := fun r => completedMaxUnramified_fix g _ r.2 }

theorem exists_twisted_solution_of_mem_algebraicFixedSubfield (V : Subgroup (padicInertiaSubgroup p)) (m : ℤ) {γ : padicInertiaSubgroup p} (hγ : γ ∈ V)
    (hinj : ∀ o : ℂ_[p], (∀ h ∈ V ⊓ cyclotomicCharKer p, h • o = o) → cyclotomicCharZPow₂ m γ * γ • o - o = 0 → o = 0)
    (z : ℂ_[p]) (hz : z ∈ algebraicFixedSubfield (V ⊓ cyclotomicCharKer p)) :
    ∃ y : ℂ_[p], (∀ h ∈ V ⊓ cyclotomicCharKer p, h • y = y) ∧ cyclotomicCharZPow₂ m γ * γ • y - y = z := by
  have hint := mem_algebraicOverUnramifiedClosure_iff.1 hz.1
  set E := Submodule.span (completedMaxUnramified p) (Set.range fun n : ℕ => (γ ^ n) • z) with hE
  have hfin : (Set.range fun n : ℕ => (γ ^ n) • z).Finite := by
    refine ((minpoly (completedMaxUnramified p) z).rootSet_finite ℂ_[p]).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have := Polynomial.aeval_algHom_apply (inertiaAlgHom₂ (γ ^ n)) z (minpoly (completedMaxUnramified p) z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  have : FiniteDimensional (completedMaxUnramified p) E := FiniteDimensional.span_of_finite _ hfin
  have hfix : ∀ x ∈ E, ∀ h ∈ V ⊓ cyclotomicCharKer p, h • x = x := by
    intro x hx h hh
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have e : h * γ ^ n = γ ^ n * ((γ ^ n)⁻¹ * h * γ ^ n) := by group
      have hm : (γ ^ n)⁻¹ * h * γ ^ n ∈ V ⊓ cyclotomicCharKer p := ⟨V.mul_mem (V.mul_mem
        (V.inv_mem (V.pow_mem hγ n)) hh.1) (V.pow_mem hγ n), b_HH0_conj _ h hh.2⟩
      change h • (γ ^ n) • z = (γ ^ n) • z
      rw [← b_mul_smul, e, b_mul_smul, hz.2 _ hm]
    | zero => exact padicInertiaSubgroup_smul_zero h
    | add x y _ _ h1 h2 => rw [bd_smul_add, h1, h2]
    | smul a x _ h1 => 
      change h • ((a : ℂ_[p]) * x) = (a : ℂ_[p]) * x
      rw [padicInertiaSubgroup_smul_mul, completedMaxUnramified_fix h _ a.2, h1]
  have hst : ∀ x ∈ E, cyclotomicCharZPow₂ m γ * γ • x - x ∈ E := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine E.sub_mem (E.smul_mem (⟨cyclotomicCharZPow₂ m γ, cyclotomicCharZPow_mem_completedMaxUnramified m γ⟩ : completedMaxUnramified p)
        (Submodule.subset_span ⟨n + 1, ?_⟩)) (Submodule.subset_span ⟨n, rfl⟩)
      change (γ ^ (n + 1)) • z = γ • (γ ^ n) • z
      rw [pow_succ', b_mul_smul]
    | zero => rw [padicInertiaSubgroup_smul_zero, mul_zero, sub_zero]; exact E.zero_mem
    | add x y _ _ h1 h2 =>
      rw [bd_smul_add, mul_add, add_sub_add_comm]; exact E.add_mem h1 h2
    | smul a x _ h1 =>
      have e : cyclotomicCharZPow₂ m γ * γ • ((a : ℂ_[p]) * x) - (a : ℂ_[p]) * x =
          (a : ℂ_[p]) * (cyclotomicCharZPow₂ m γ * γ • x - x) := by
        rw [padicInertiaSubgroup_smul_mul, completedMaxUnramified_fix γ _ a.2]; ring
      exact (congrArg (· ∈ E) e).mpr (E.smul_mem a h1)
  let T : E →ₗ[completedMaxUnramified p] E :=
    { toFun := fun x => ⟨cyclotomicCharZPow₂ m γ * γ • (x : ℂ_[p]) - x, hst x x.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        show cyclotomicCharZPow₂ m γ * γ • ((x : ℂ_[p]) + y) - (x + y) =
          (cyclotomicCharZPow₂ m γ * γ • (x : ℂ_[p]) - x) + (cyclotomicCharZPow₂ m γ * γ • (y : ℂ_[p]) - y)
        rw [bd_smul_add]
        ring
      map_smul' := by
        intro r x
        apply Subtype.ext
        show cyclotomicCharZPow₂ m γ * γ • ((r : ℂ_[p]) * x) - (r : ℂ_[p]) * x =
          (r : ℂ_[p]) * (cyclotomicCharZPow₂ m γ * γ • (x : ℂ_[p]) - x)
        rw [padicInertiaSubgroup_smul_mul, completedMaxUnramified_fix γ _ r.2]
        ring }
  have hT : ∀ x : E, (T x : ℂ_[p]) = cyclotomicCharZPow₂ m γ * γ • (x : ℂ_[p]) - x := fun x => rfl
  have hinjT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hinj x (hfix x x.2) (by rw [← hT, hx]; rfl))
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinjT)
    ⟨z, Submodule.subset_span ⟨0, by simp only [pow_zero]; exact padicInertia_one_smul₂ z⟩⟩
  exact ⟨y, hfix y y.2, by rw [← hT, hy]⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
