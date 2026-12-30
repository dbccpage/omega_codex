import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.EmbeddingProblems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CentralExtensionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.RamificationFinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]

theorem curveGroup_projective_of_nonempty (hI : In p) (hP : Pow_Cut p) (hK : Kch_Cut p) (hG : CurveGroupExists p) (hD : DivisibilityStatement p)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {π : (Ω ≃ₐ[M] Ω) →* F} {S : Finset (Place k M)} (hπ : Grp p S π)
    (hS : S.Nonempty) : PuncturedLineInertia.Proj p F := by
  classical
  intro P Q _ _ q hq t ht
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  haveI : Finite P := hq.1
  have hPp : IsPGroup p P := hq.2.1
  obtain ⟨c1, hsur, k1⟩ := hπ
  obtain ⟨⟨ε, hε⟩, -, hGν⟩ := hG k M Ω S
  have hνex : ∀ (V : Place k M) (O : ValuationSubring Ω), O.comap (algebraMap M Ω) = V.1 →
      ∃ ν : Ω ≃ₐ[M] Ω, NuO p ε V O ν := fun V O hO => (hGν F π ⟨c1, hsur, k1⟩).2 ε hε V O hO
  obtain ⟨s0, hs0, hqs0⟩ := fr_proj_gal p hI.lift k M Ω P Q q hq (t.comp π) (ht.comp_continuous c1)
  obtain ⟨z0, hz0q, hz0p, hz0g⟩ := fr_ker_gen p hq
  have descentField1 : ∀ y : P, q y = 1 → y ∈ Subgroup.center P := fun y hy => hq.2.2.2.1 (MonoidHom.mem_ker.2 hy)
  let ι : Multiplicative (ZMod (p ^ 1)) →* P := MonoidHom.mk' (fun a => z0 ^ (Multiplicative.toAdd a).val)
    fun a b => by rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (by rwa [pow_one])]
  have hιn : ∀ m : ℕ, ι (Multiplicative.ofAdd (m : ZMod (p ^ 1))) = z0 ^ m := fun m => by
    show z0 ^ (Multiplicative.toAdd (Multiplicative.ofAdd (m : ZMod (p ^ 1)))).val = z0 ^ m
    rw [toAdd_ofAdd, ZMod.val_natCast, ← pow_eq_pow_mod _ (by rwa [pow_one])]
  have hιq : ∀ a, q (ι a) = 1 := fun a => by
    show q (z0 ^ _) = 1
    rw [map_pow, hz0q, one_pow]
  have hιc : ∀ a, ι a ∈ Subgroup.center P := fun a => descentField1 _ (hιq a)
  have hpl : ∀ V : Place k M, ∃ (O : ValuationSubring Ω) (ν : Ω ≃ₐ[M] Ω), NuO p ε V O ν := fun V => by
    obtain ⟨⟨O, hO⟩, -, -⟩ := hP k M Ω ε V hε
    obtain ⟨ν, hν⟩ := hνex V O hO
    exact ⟨O, ν, hν⟩
  choose Oc νc hνc using hpl
  have hunr : ∀ V : Place k M, V ∉ S → ∀ (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), Ine V O δ → π δ = 1 :=
    fun V hV O δ hδ => (k1 δ).2 fun N _ _ _ hN => hN V O δ hV hδ
  have hn : ∀ V : Place k M, V ∉ S → ∃ m : ℕ, s0 (νc V) = z0 ^ m := fun V hV =>
    hz0g _ (by rw [hqs0, MonoidHom.comp_apply, hunr V hV _ _ (hνc V).1, map_one])
  choose! n hn using hn
  have hR := fr_fin (k := k) (Ω := Ω) s0.ker (hs0.isOpen_fiber 1)
  obtain ⟨V0, hV0⟩ := hS
  obtain ⟨D, hdeg, hDV⟩ := fr_div (hR.toFinset.filter fun V => V ∉ S) V0 n
  obtain ⟨f, hf0, hf⟩ := hD k M 1 D (by rw [hdeg]; exact dvd_zero _)
  obtain ⟨χ, hχ, hχν⟩ := (hK k M Ω ε 1 hε).1 f hf0
  let s : (Ω ≃ₐ[M] Ω) →* P := MonoidHom.mk' (fun γ => s0 γ * ι (χ γ)) fun a b => by
    simp only [map_mul, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, Subgroup.mem_center_iff.1 (hιc (χ a)) (s0 b)]
  have hs : IsLocallyConstant s := hs0.mul (hχ.comp ι)
  have hqs : ∀ γ, q (s γ) = t (π γ) := fun γ => by
    show q (s0 γ * ι (χ γ)) = _
    rw [map_mul, hιq, mul_one, hqs0]
    rfl
  have hsν : ∀ V : Place k M, V ∉ S → ∀ (O : ValuationSubring Ω) (ν : Ω ≃ₐ[M] Ω), NuO p ε V O ν → s ν = 1 := by
    intro V hV O ν hν
    have hDV' := hDV V (fun h => hV (h ▸ hV0))
    have hcong : ((D V : ℤ) : ZMod (p ^ 1)) = ((ord V f : ℤ) : ZMod (p ^ 1)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by push_cast; exact hf V)
    show s0 ν * ι (χ ν) = 1
    rw [(hχν V O ν).1 hν]
    by_cases hVR : V ∈ hR.toFinset.filter fun V => V ∉ S
    · rw [if_pos hVR] at hDV'
      rw [hDV'] at hcong
      push_cast at hcong
      obtain ⟨g, hg⟩ := fr_nu_eq p hP hε (hνc V) hν hPp s0 hs0
      have hc : z0 ^ n V ∈ Subgroup.center P := descentField1 _ (by rw [map_pow, hz0q, one_pow])
      have h1 : s0 ν = z0 ^ n V := by
        rw [hg, hn V hV, Subgroup.mem_center_iff.1 hc (s0 g), mul_assoc, mul_inv_cancel, mul_one]
      rw [h1, ← hcong, ← hιn (n V), ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
    · rw [if_neg hVR] at hDV'
      rw [hDV'] at hcong
      push_cast at hcong
      have h1 : s0 ν = 1 := by
        by_contra hne
        exact hVR (Finset.mem_filter.2 ⟨hR.mem_toFinset.2 ⟨O, ν, hν.1.1, hν.1.2,
          fun h => hne (MonoidHom.mem_ker.1 h)⟩, hV⟩)
      rw [h1, ← hcong, ofAdd_zero, map_one, one_mul]
  have hsI : ∀ V : Place k M, V ∉ S → ∀ (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), Ine V O δ → s δ = 1 :=
    fun V hV O δ hδ => fr_inr p hP hε (hνex V) hPp s hs (fun O ν hν => hsν V hV O ν hν) hδ
  have hkill : ∀ γ, FixesMaxProPUnramifiedExtension p S γ → s γ = 1 := fun γ hγ => by
    refine MonoidHom.mem_ker.1 (hγ s.ker inferInstance (hs.isOpen_fiber 1) ?_
      fun V O δ hV hδ => MonoidHom.mem_ker.2 (hsI V hV O δ hδ))
    obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hPp
    have h1 : Nat.card s.range ∣ p ^ e := by rw [← he]; exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
    exact ⟨j, by rw [Subgroup.index_ker, hj]⟩
  have hker : π.ker ≤ s.ker := fun γ hγ =>
    MonoidHom.mem_ker.2 (hkill γ ((k1 γ).1 (MonoidHom.mem_ker.1 hγ)))
  let s1 : F →* P := π.liftOfSurjective hsur ⟨s, hker⟩
  have hs1 : ∀ γ, s1 (π γ) = s γ := fun γ => π.liftOfRightInverse_comp_apply _ _ _ γ
  have hQ : IsQuotientMap π := c1.isClosedMap.isQuotientMap c1 hsur
  refine ⟨s1, ?_, fun y => ?_⟩
  · intro U
    rw [← hQ.isOpen_preimage, ← Set.preimage_comp]
    have h1 : (s1 ∘ π : (Ω ≃ₐ[M] Ω) → P) = s := funext hs1
    rw [h1]
    exact hs U
  · obtain ⟨γ, rfl⟩ := hsur y
    rw [hs1, hqs]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
