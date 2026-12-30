import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Abelianization
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Abelianization

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem frattini_exists_character_trivial_on_proper_subgroup {Q : Type} [Group Q] [Finite Q] (l : ℕ) [Fact l.Prime]
    (hQ : IsPGroup l Q) (H : Subgroup Q) (hH : H ≠ ⊤) :
    ∃ φ : Q →* Multiplicative (ZMod (l ^ 1)), φ ≠ 1 ∧ ∀ h ∈ H, φ h = 1 := by
  have : Finite (Subgroup Q) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M (Group.normalizerCondition_of_isNilpotent (G := Q)) hM
  let R := Q ⧸ M
  have hR : IsPGroup l R := hQ.to_quotient M
  obtain ⟨k, hk⟩ := hR.exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hM.1
    rw [pow_zero] at hk
    have : Subsingleton R := (Nat.card_eq_one_iff_unique.mp hk).1
    rw [eq_top_iff]
    intro q _
    rw [← QuotientGroup.eq_one_iff]
    exact Subsingleton.elim _ _
  obtain ⟨K', hK'⟩ := Sylow.exists_subgroup_card_pow_prime (G := R) l (n := 1)
    (by rw [hk]; exact pow_dvd_pow l (Nat.one_le_iff_ne_zero.mpr hk0))
  have hle : M ≤ K'.comap (QuotientGroup.mk' M) := by
    intro q hq
    show (QuotientGroup.mk' M q) ∈ K'
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff q).mpr hq]
    exact K'.one_mem
  have hsurj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  have hcard : Nat.card R = l := by
    rcases hM.le_iff.mp hle with h | h
    · have : K' = ⊤ := by
        rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K', h, Subgroup.map_top_of_surjective _ hsurj]
      rw [← Subgroup.card_top (G := R), ← this, hK', pow_one]
    · exfalso
      have : K' = ⊥ := by
        rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K', h]
        rw [eq_bot_iff]
        rintro _ ⟨q, hq, rfl⟩
        exact (QuotientGroup.eq_one_iff q).mpr hq
      rw [this, Subgroup.card_bot, pow_one] at hK'
      exact (Fact.out : l.Prime).one_lt.ne hK'
  have hZ : Nat.card (Multiplicative (ZMod (l ^ 1))) = l := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]
  let e : R ≃* Multiplicative (ZMod (l ^ 1)) := mulEquivOfPrimeCardEq hcard hZ
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), ?_, ?_⟩
  · intro h1
    apply hM.1
    rw [eq_top_iff]
    intro q _
    have h2 := congrArg (fun f : Q →* Multiplicative (ZMod (l ^ 1)) => f q) h1
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.one_apply] at h2
    rw [map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply] at h2
    exact (QuotientGroup.eq_one_iff q).mp h2
  · intro h hh
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).mpr (hHM hh), map_one]

end GenusZeroPrimeToP
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem nrLCoreGenP_top {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (l : ℕ) [Fact l.Prime]
    (hidx : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ e : ℕ, N.index = l ^ e)
    (H : Subgroup G) (hHc : IsClosed (H : Set G)) (hH : H ≠ ⊤) :
    ∃ χ : G →* Multiplicative (ZMod (l ^ 1)), IsOpen (χ.ker : Set G) ∧ χ ≠ 1 ∧
      ∀ h ∈ H, χ h = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.mpr fun x _ => h x)
  let T : Set G := (fun h => h⁻¹ * g) '' (H : Set G)
  have hT : IsClosed T :=
    (hHc.isCompact.image (continuous_inv.mul continuous_const)).isClosed
  have h1T : (1 : G) ∈ Tᶜ := by
    rintro ⟨h, hh, he⟩
    apply hg
    rw [← inv_mul_eq_one.mp he]; exact hh
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hT.isOpen_compl h1T
  obtain ⟨e, he⟩ := hidx (V : Subgroup G) V.isNormal' V.isOpen'
  have hfi : (V : Subgroup G).FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have : Finite (G ⧸ (V : Subgroup G)) := Subgroup.finite_quotient_of_finiteIndex
  have hQ : IsPGroup l (G ⧸ (V : Subgroup G)) := IsPGroup.of_card (n := e) (by
    rw [← he]; rfl)
  have hH' : H.map (QuotientGroup.mk' (V : Subgroup G)) ≠ ⊤ := by
    intro htop
    have : (QuotientGroup.mk' (V : Subgroup G) g) ∈ H.map (QuotientGroup.mk' (V : Subgroup G)) := by
      rw [htop]; exact Subgroup.mem_top _
    obtain ⟨h, hh, hhe⟩ := this
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hhe
    exact hV hhe ⟨h, hh, rfl⟩
  obtain ⟨φ, hφ1, hφH⟩ := frattini_exists_character_trivial_on_proper_subgroup l hQ _ hH'
  refine ⟨φ.comp (QuotientGroup.mk' (V : Subgroup G)), ?_, ?_, ?_⟩
  · apply Subgroup.isOpen_mono _ V.isOpen'
    intro v hv
    rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff v).mpr hv, map_one]
  · intro h1
    apply hφ1
    ext q
    have := congrArg (fun f : G →* Multiplicative (ZMod (l ^ 1)) => f q) h1
    simpa using this
  · intro h hh
    exact hφH _ ⟨h, hh, rfl⟩

end GenusZeroPrimeToP
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

theorem nrLCoreGenP_holds : FiniteInertiaGeneratorsGenerate := by
  intro p n hp hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπc hπs c S hS hInn hDat u0 hu0 d0 b0 hD kk
    hKS hKG a hPts hExp l hl hlp be hBe hNrm
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a)
  by_contra hH
  obtain ⟨χ, hχo, hχ1, hχH⟩ := nrLCoreGenP_top l
    (fun N hN hNo => towerGroup_open_normal_index_eq_pow (HE.Cl K) (RatFunc (HE.Cl K))
      (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a) hl N hN hNo)
    _ (Subgroup.isClosed_topologicalClosure _) hH
  apply hχ1
  refine (dualCharactersModPrimePower_holds K l n a hl hl0 hn hPts.1 (fun i => be (c i))
    (exists_place_closure_zpowers_eq_inertia hπc c l a be hBe) 1 le_rfl).2 χ 1 (ContinuousDualCharacters.cont_of_ker χ hχo)
    continuous_const (fun m hm => ?_)
  rw [MonoidHom.one_apply]
  apply hχH
  apply Subgroup.le_topologicalClosure
  exact Subgroup.subset_closure ⟨⟨m, hm⟩, rfl⟩

end GenusZeroPrimeToP
end G
end PadicSections
