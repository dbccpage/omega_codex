import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PlacesAboveFinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fixesMaxProPUnramifiedExtension_anti {k M Ω : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    {S S' : Finset (Place k M)} (h : S ⊆ S') {γ : Ω ≃ₐ[M] Ω} (hγ : FixesMaxProPUnramifiedExtension p S' γ) : FixesMaxProPUnramifiedExtension p S γ :=
  fun N hN hO he hI => hγ N hN hO he fun V O δ hV hδ => hI V O δ (fun h' => hV (h h')) hδ

theorem exists_apply_root_eq_pow_mul {k M Ω : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] (ε : k) (N : ℕ)
    (hN : 0 < N) (hε : IsPrimitiveRoot ε N) (δ : Ω ≃ₐ[M] Ω) (r : Ω) (w : M)
    (hr : r ^ N = algebraMap M Ω w) (hw : w ≠ 0) :
    ∃ m : ℕ, δ r = algebraMap M Ω (algebraMap k M ε) ^ m * r := by
  have hw' : algebraMap M Ω w ≠ 0 := (map_ne_zero _).2 hw
  have hr0 : r ≠ 0 := fun h => hw' (by rw [← hr, h, zero_pow hN.ne'])
  have h1 : (δ r / r) ^ N = 1 := by rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self hw']
  have hε' : IsPrimitiveRoot (algebraMap M Ω (algebraMap k M ε)) N :=
    (hε.map_of_injective (algebraMap k M).injective).map_of_injective (algebraMap M Ω).injective
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨m, -, hm⟩ := hε'.eq_pow_of_pow_eq_one h1
  exact ⟨m, by rw [hm, div_mul_cancel₀ _ hr0]⟩

theorem fr_cap (hP : Pow_Cut p) (_hG : CurveGroupExists p) : Cap_Cut p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ F' _ _ _ _ _ _ π π' S S' ε n b x hπ hπ' hSS hε hx
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := M)
  obtain ⟨c1, s1, k1⟩ := hπ
  obtain ⟨c2, s2, k2⟩ := hπ'
  have hker : π'.ker ≤ π.ker := fun γ hγ => (k1 γ).2 (fixesMaxProPUnramifiedExtension_anti p hSS ((k2 γ).1 hγ))
  let q : F' →* F := π'.liftOfSurjective s2 ⟨π, hker⟩
  have hq : ∀ γ, q (π' γ) = π γ := fun γ => π'.liftOfRightInverse_comp_apply _ _ _ γ
  have hqc : Continuous q := by
    rw [(c2.isClosedMap.isQuotientMap c2 s2).continuous_iff]
    exact (funext hq : q ∘ π' = π) ▸ c1
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨γ, rfl⟩ := s1 y
    exact ⟨π' γ, hq γ⟩
  have hcus : ∀ c, b c ∉ S → q (x c) = 1 := fun c hc => by
    obtain ⟨γ, ⟨O, hO⟩, hc'⟩ := hx.2.2 c
    obtain ⟨u, hu⟩ := isConj_iff.1 hc'
    have h1 : π γ = 1 := (k1 γ).2 (fun N _ _ _ hI => hI (b c) O γ hc hO.1)
    rw [← hu, map_mul, map_mul, hq, h1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨q, hqc, hq, hcus, fun P _ _ t hPp ht htx => ?_⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hPp
  let φ := t.comp π'
  have hφ : IsLocallyConstant φ := ht.comp_continuous c2
  have hkill : ∀ γ, FixesMaxProPUnramifiedExtension p S γ → t (π' γ) = 1 := fun γ hγ => by
    refine hγ φ.ker inferInstance (hφ.isOpen_fiber 1) ?_ ?_
    · have h1 : Nat.card φ.range ∣ p ^ e := by
        rw [← he]; exact Subgroup.card_subgroup_dvd_card _
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
      exact ⟨j, by rw [Subgroup.index_ker, hj]⟩
    · intro V O δ hV hδ
      show t (π' δ) = 1
      by_cases hV' : V ∈ S'
      · obtain ⟨c, rfl⟩ := (hx.2.1 V).1 hV'
        obtain ⟨γc, ⟨Oc, hOc⟩, hcc⟩ := hx.2.2 c
        obtain ⟨u, hu⟩ := isConj_iff.1 hcc
        have h1 : φ γc = 1 := by
          have h2 : t (x c) = 1 := htx c hV
          rw [← hu, map_mul, map_mul, map_inv] at h2
          calc φ γc = (t u)⁻¹ * (t u * t (π' γc) * (t u)⁻¹) * t u := by
                show t (π' γc) = _
                group
            _ = 1 := by rw [h2]; group
        obtain ⟨g, hg⟩ := (hP k M Ω ε (b c) hε).2.1 O Oc hδ.1 hOc.1.1
        have hI : Ine (b c) Oc (g * δ * g⁻¹) := ⟨hOc.1.1, fun z => by
          obtain ⟨z, rfl⟩ := g.surjective z
          show _ ↔ g (δ (g.symm (g z))) ∈ Oc
          rw [g.symm_apply_apply, ← hg, ← hg]
          exact hδ.2 z⟩
        obtain ⟨w, hw⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif (b c)
        have hpe : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω w) hpe
        obtain ⟨m, hm⟩ := exists_apply_root_eq_pow_mul (ε e) (p ^ e) hpe (hε e).1 (g * δ * g⁻¹) r w hr hw.1
        have h3 := (hP k M Ω ε (b c) hε).2.2 Oc γc (g * δ * g⁻¹) w e m r P φ hOc hI hw (dvd_of_eq he) hφ hr hm
        have h4 : φ (g * δ * g⁻¹) = 1 := by rw [h3, h1, one_pow]
        rw [map_mul, map_mul, map_inv] at h4
        calc t (π' δ) = φ δ := rfl
          _ = (φ g)⁻¹ * (φ g * φ δ * (φ g)⁻¹) * φ g := by group
          _ = 1 := by rw [h4]; group
      · rw [(k2 δ).2 (fun N _ _ _ hI => hI V O δ hV' hδ)]
        exact map_one t
  have hker2 : q.ker ≤ t.ker := fun y hy => by
    obtain ⟨γ, rfl⟩ := s2 y
    rw [MonoidHom.mem_ker, hq] at hy
    exact hkill γ ((k1 γ).1 hy)
  let t' : F →* P := q.liftOfSurjective hqs ⟨t, hker2⟩
  have ht' : ∀ y, t' (q y) = t y := fun y => q.liftOfRightInverse_comp_apply _ _ _ y
  have hQq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  refine ⟨t', ?_, ht'⟩
  intro s
  rw [← hQq.isOpen_preimage, ← Set.preimage_comp]
  have : (t' ∘ q : F' → P) = t := funext ht'
  rw [this]
  exact ht s

end
end AbsoluteGrothendieck.CurveSurfaceGroup
