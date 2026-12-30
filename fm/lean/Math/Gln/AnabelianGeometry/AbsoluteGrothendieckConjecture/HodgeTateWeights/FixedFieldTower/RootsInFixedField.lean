import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.InertiaFixesRoots

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {π : (Ω ≃ₐ[M] Ω) →* F} {D : Finset (Qb p)} {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p}

theorem root_linearParameter_mem_kernelFixedField (hL : CurveSurfaceGroup.IsBranchLocusOverLine D S) (hG : CurveSurfaceGroup.Grp p S π) (hε : CurveSurfaceGroup.Eps p ε) {a : Qb p} (ha : a ∈ D) {k : ℕ}
    {r : Ω} (hr : r ^ p ^ k = algebraMap M Ω (linearParameter M a)) : r ∈ kernelFixedField π := by
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hN.ne'⟩
  have ht : algebraMap M Ω (linearParameter M a) ≠ 0 := (_root_.map_ne_zero _).2 (linearParameter_ne a)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hr
    exact ht hr.symm
  have hz : ∀ g : Ω ≃ₐ[M] Ω, (g r / r) ^ p ^ k = 1 := fun g => by
    rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self ht]
  have hne : ∀ g : Ω ≃ₐ[M] Ω, g r / r ≠ 0 := fun g => div_ne_zero ((map_ne_zero_iff _ g.injective).2 hr0) hr0
  have hfix : ∀ g g' : Ω ≃ₐ[M] Ω, g (g' r / r) = g' r / r := fun g g' => by
    obtain ⟨i, -, h⟩ := (((hε k).1.map_of_injective (algebraMap (Qb p) M).injective).map_of_injective
      (algebraMap M Ω).injective).eq_pow_of_pow_eq_one (hz g')
    rw [← h, map_pow, AlgEquiv.commutes]
  let χ : (Ω ≃ₐ[M] Ω) →* Ωˣ :=
    { toFun := fun g => Units.mk0 _ (hne g)
      map_one' := by ext; simp [hr0]
      map_mul' := fun g g' => by
        ext
        show g (g' r) / r = g r / r * (g' r / r)
        rw [← hfix g g', map_div₀]
        have : g r ≠ 0 := (map_ne_zero_iff _ g.injective).2 hr0
        field_simp }
  have hk : ∀ g : Ω ≃ₐ[M] Ω, g ∈ χ.ker ↔ g r = r := fun g => by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    exact div_eq_one_iff_eq hr0
  rw [IntermediateField.mem_fixedField_iff]
  intro γ hγ
  rw [← hk]
  refine (hG.2.2 γ).1 hγ χ.ker inferInstance ?_ ?_ ?_
  · have : FiniteDimensional M (IntermediateField.adjoin M {r}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine Subgroup.isOpen_mono (fun g hg => ?_) (IntermediateField.adjoin M {r}).fixingSubgroup_isOpen
    exact (hk g).2 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _
      (IntermediateField.mem_adjoin_simple_self M r))
  · have hle : χ.range ≤ rootsOfUnity (p ^ k) Ω := by
      rintro _ ⟨g, rfl⟩
      rw [mem_rootsOfUnity, Units.ext_iff]
      exact hz g
    have : Finite χ.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    have hP : IsPGroup p χ.range := fun u => ⟨k, Subtype.ext (hle u.2)⟩
    rw [Subgroup.index_ker]
    exact IsPGroup.iff_card.1 hP
  · intro V O δ hV hδ
    exact (hk δ).2 (inertia_fixes_root_linearParameter hL V hV a ha _ hN _ (hε k).1 r hr O hδ.1 δ hδ.2)

theorem exists_root_chain_linearParameter_kernelFixedField (hL : CurveSurfaceGroup.IsBranchLocusOverLine D S) (hG : CurveSurfaceGroup.Grp p S π) (hε : CurveSurfaceGroup.Eps p ε) {a : Qb p} (ha : a ∈ D) :
    ∃ r : ℕ → kernelFixedField π, r 0 = algebraMap M (kernelFixedField π) (linearParameter M a) ∧ ∀ k : ℕ, r (k + 1) ^ p = r k := by
  have hp : p.Prime := Fact.out
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  choose f hf using fun z : Ω => IsAlgClosed.exists_pow_nat_eq z hp.pos
  have h1 : ∀ k : ℕ, (f^[k] (algebraMap M Ω (linearParameter M a))) ^ p ^ k = algebraMap M Ω (linearParameter M a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ', pow_mul, hf, ih]
  refine ⟨fun k => ⟨_, root_linearParameter_mem_kernelFixedField hL hG hε ha (h1 k)⟩, rfl, fun k => Subtype.ext ?_⟩
  show (f^[k + 1] (algebraMap M Ω (linearParameter M a))) ^ p = f^[k] (algebraMap M Ω (linearParameter M a))
  rw [Function.iterate_succ_apply', hf]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
