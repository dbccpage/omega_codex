import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.PrescribedValues

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.SecondMomentDistributions Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {π : (Ω ≃ₐ[M] Ω) →* F}
  {S : Finset (Place k M)} {ε : ℕ → k} {n : ℕ} {b : Fin n → Place k M} {x : Fin n → F}

omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
  [IsScalarTower k (RatFunc k) M] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]
  [IsTopologicalGroup F] [T2Space F] in
theorem cusp_eq_image_canonical_generator (hπ : Grp p S π) (hx : IsCuspGeneratorFamily p ε S π b x) (c : Fin n) :
    ∃ (O : ValuationSubring Ω) (γ : Ω ≃ₐ[M] Ω), NuO p ε (b c) O γ ∧ π γ = x c := by
  obtain ⟨γ, ⟨O, h1⟩, h2⟩ := hx.2.2 c
  obtain ⟨s, hs⟩ := isConj_iff.1 h2
  obtain ⟨g, rfl⟩ := hπ.2.1 s
  exact ⟨_, _, canonicalGenerator_conj_valuationSubringImage p h1 g, by rw [map_mul, map_mul, map_inv, hs]⟩

theorem cusp_values_of_isCuspGeneratorFamily (h : DivisibilityStatement p) (hπ : Grp p S π) (hε : Eps p ε) (hx : IsCuspGeneratorFamily p ε S π b x) : Vals p x := by
  classical
  intro e a
  have hN : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have : NeZero (p ^ e) := ⟨hN.ne'⟩
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  choose O γ h1 h2 using cusp_eq_image_canonical_generator p hπ hx
  constructor
  · rintro ⟨l, hl, ha⟩
    obtain ⟨t, ht, htl⟩ := exists_monoidHom_of_isLocallyConstantCharacter hl
    obtain ⟨f, hf, hf2⟩ := (kummer_characters p k M Ω ε e hε).2 (t.comp π) (ht.comp_continuous hπ.1)
    have h3 : ∀ c, a c = (ord (b c) f : ZMod (p ^ e)) := fun c => by
      have h4 := hf2 _ _ _ (h1 c)
      rw [MonoidHom.comp_apply, h2, htl, ha] at h4
      exact Multiplicative.ofAdd.injective h4
    have h5 : ∀ V ∉ S, (ord V f : ZMod (p ^ e)) = 0 := fun V hV => by
      obtain ⟨O', hO'⟩ := exists_valuationSubring_comap_eq₂ (Ω := Ω) V.1
      obtain ⟨δ, hδ⟩ := exists_canonicalGenerator p hε hO'
      have h4 := hf2 _ _ _ hδ
      rw [MonoidHom.comp_apply, (hπ.2.2 δ).2 (inG_of_inertia_of_not_mem p hV hδ.1), map_one] at h4
      exact (Multiplicative.ofAdd.injective h4).symm
    have h6 := (Int.castAddHom (ZMod (p ^ e))).map_finsum (ord_finite (k := k) f)
    have h7 := deg_principal_divisor_eq_zero₂ (k := k) f
    rw [deg_eq_finsum] at h7
    simp only [principal_divisor_apply_eq_ord] at h7
    simp only [Int.coe_castAddHom] at h6
    have hS : S = Finset.univ.image b := by
      ext V
      simp [hx.2.1 V]
    rw [h7, Int.cast_zero, finsum_eq_sum_of_support_subset (s := S) _ fun V hV => by_contra fun h8 => hV (h5 V h8),
      hS, Finset.sum_image fun i _ j _ hij => hx.1 hij] at h6
    rw [h6]
    exact Finset.sum_congr rfl fun c _ => h3 c
  · intro ha
    obtain ⟨χ, -, c1, -, c2, c3⟩ := exists_character_prescribed_values (Ω := Ω) p h hε rfl b hx.1 a ha
    obtain ⟨t, ht, htχ⟩ := exists_factor_curveGroup_of_inertia_trivial p hπ (e := e) (by simp) χ c1 fun V O δ hV hδ =>
      c3 V O δ (fun c hc => hV ((hx.2.1 V).2 ⟨c, hc⟩)) hδ
    refine ⟨_, character_of_isLocallyConstant t ht, fun c => ?_⟩
    show Multiplicative.toAdd (t (x c)) = a c
    rw [← h2, htχ, c2 c _ _ (h1 c), toAdd_ofAdd]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
