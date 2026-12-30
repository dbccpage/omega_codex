import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.HomomorphismCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

theorem eq_top_of_isConj_basis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    (H : Subgroup F) (hH : IsClosed (H : Set F)) (hc : ∀ i : Fin r, ∃ h ∈ H, IsConj h (b i)) : H = ⊤ := by
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h0
    push_neg at h0
    exact hne (eq_top_iff.2 fun x _ => h0 x)
  have hU : IsOpen ((fun n => g * n⁻¹) ⁻¹' (H : Set F)ᶜ) :=
    hH.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  obtain ⟨N, hNn, hNo, hNU⟩ := exists_open_normal_subset hU (by simpa using hg)
  haveI := hNn
  obtain ⟨hfin, hpg, hlc⟩ := open_normal_quotient_isPGroup l hF.1 N hNo
  have hK : H.map (QuotientGroup.mk' N) ≠ ⊤ := by
    intro htop
    have : (QuotientGroup.mk' N g) ∈ H.map (QuotientGroup.mk' N) := htop ▸ Subgroup.mem_top _
    obtain ⟨h, hh, he⟩ := this
    have hn : h⁻¹ * g ∈ N := (QuotientGroup.eq (s := N)).1 he
    have h2 := hNU hn
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, mul_inv_rev, inv_inv,
      mul_inv_cancel_left] at h2
    exact h2 hh
  obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char l (F ⧸ N) hpg _ hK
  apply hχ1
  have hlc' : IsLocallyConstant (χ.comp (QuotientGroup.mk' N)) :=
    AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker _ N hNo fun k hk => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).2 hk, map_one]
  have h0 : χ.comp (QuotientGroup.mk' N) = 1 :=
    locallyConstant_hom_ext_of_basis l hF _ (AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ l) _ _ hlc' (IsLocallyConstant.const 1) fun i => by
      obtain ⟨h, hh, hcj⟩ := hc i
      have e1 : χ (QuotientGroup.mk' N h) = 1 := hχ _ ⟨h, hh, rfl⟩
      have e2 : IsConj (χ.comp (QuotientGroup.mk' N) h) (χ.comp (QuotientGroup.mk' N) (b i)) :=
        MonoidHom.map_isConj _ hcj
      rw [isConj_iff_eq] at e2
      rw [← e2]
      exact e1
  ext y
  exact congrArg Multiplicative.toAdd ((DFunLike.congr_fun h0 y).trans rfl)

theorem injective_of_surjective_of_rank_le {F : Type} [Group F] [TopologicalSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    {F₀ : Type} [Group F₀] [TopologicalSpace F₀] [IsTopologicalGroup F₀] [CompactSpace F₀]
    [T2Space F₀] [TotallyDisconnectedSpace F₀] {r₀ : ℕ} {b₀ : Fin r₀ → F₀} (q : F₀ →* F)
    (hF₀ : Fre l b₀) (hr : r₀ ≤ r) (hqc : Continuous q) (hqs : Function.Surjective q) :
    Function.Injective q := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨N, hNn, hNo, hNU⟩ := exists_open_normal_subset (isOpen_compl_singleton (x := g))
    (Set.mem_compl_singleton_iff.mpr fun h => hne h.symm)
  have := hNn
  obtain ⟨hfin, hpg, hlc⟩ := open_normal_quotient_isPGroup l hF₀.1 N hNo
  obtain ⟨fA, cA⟩ := card_locallyConstant_hom l hF (F₀ ⧸ N) hpg
  obtain ⟨fB, cB⟩ := card_locallyConstant_hom l hF₀ (F₀ ⧸ N) hpg
  let φ : {t : F →* F₀ ⧸ N // IsLocallyConstant t} → {t : F₀ →* F₀ ⧸ N // IsLocallyConstant t} :=
    fun t => ⟨t.1.comp q, t.2.comp_continuous hqc⟩
  have hφ : Function.Injective φ := fun t1 t2 h => by
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := hqs y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  have hle : Nat.card {t : F₀ →* F₀ ⧸ N // IsLocallyConstant t} ≤
      Nat.card {t : F →* F₀ ⧸ N // IsLocallyConstant t} := by
    rw [cA, cB]
    exact Nat.pow_le_pow_right Nat.card_pos hr
  obtain ⟨t, ht⟩ := (hφ.bijective_of_nat_card_le hle).2 ⟨QuotientGroup.mk' N, hlc⟩
  have h1 : QuotientGroup.mk' N g = t.1 (q g) := (DFunLike.congr_fun (congrArg Subtype.val ht) g).symm
  rw [hg, map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact hNU h1 rfl

theorem free_pro_l_hopfian : Hopf_Cut l := by
  intro F _ _ _ _ _ _ r b hF
  refine ⟨fun H hH hc => eq_top_of_isConj_basis l hF H hH hc, ?_⟩
  intro F₀ _ _ _ _ _ _ r₀ b₀ q hF₀ hr hqc hqs
  exact injective_of_surjective_of_rank_le l hF q hF₀ hr hqc hqs

end AbsoluteGrothendieck.GenusZeroProLGluing
