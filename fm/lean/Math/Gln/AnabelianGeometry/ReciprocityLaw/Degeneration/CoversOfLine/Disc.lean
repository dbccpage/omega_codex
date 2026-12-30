import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscRiemannHurwitz
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaloisSubcovers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise MulAction

namespace Disc
variable {q : ℕ} [Fact q.Prime] {Γ M : Type} [Field M] [Algebra (PadicAlgCl q) M] [Group Γ]
  [MulSemiringAction Γ M] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {t : M} {V V₀ W : ValuationSubring M}

theorem IsCover.exists_sameCentre_end [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    (h : IsCover (PadicAlgCl q) Γ t) (hV : IsEnd q t V) (hW : HasValue q t 0 W) (le : V₀ ≤ W)
    (h₀ : Extends q V₀) : ∃ g : Γ, SameCentre q t V₀ (g • V) := by
  have := h.smulCommClass
  have lt := lt_one_of_hasValue hW (by simp) le h₀
  refine exists_sameCentre h.smooth h.smul_self ⟨h₀, lt⟩ ⟨hV.1, hV.2⟩ fun f hf fixed =>
    (h.lt_one_iff hV h₀ lt (fun c => ?_) fixed (hf V hV.1 hV.2) (hf V₀ h₀ lt)
      fun a _ ha _ => mem_of_hasValue hf ha).symm
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using (V₀.valuation.ne_zero_iff.2 h.ne_zero).symm
  · simpa using (sub_lt_of_hasValue hW le hc).ne'

theorem IsCover.centreGroup_le [Fintype Γ] [FaithfulSMul Γ M] (h : IsCover (PadicAlgCl q) Γ t)
    (max : MaximumPrinciple) (tame : ¬ q ∣ Nat.card Γ)
    (unramified : ∀ a ≠ 0, ‖a‖ < 1 → ∀ W, HasValue q t a W → ∀ g : Γ, g • W = W → g = 1)
    (hV : IsEnd q t V) (hW : HasValue q t 0 W) (le : V₀ ≤ W) (same : SameCentre q t V₀ V) :
    h.centreGroup V ≤ stabilizer Γ V ⊓ stabilizer Γ W := by
  have := h.smulCommClass
  have hle : stabilizer Γ W ≤ h.centreGroup V := fun g hg f hf => by
    rw [smul_eq_comap q, comap_lt_one, ← same f hf]
    refine Iff.trans ?_ (same _ (isBounded_smul (h.smul_self g⁻¹) hf))
    exact (lt_one_congr (valuation_lt_one_of_le le ((h.sub 0).smul_sub_lt_one (h.isParameter hW)
      ⟨g⁻¹, inv_mem hg⟩ (mem_of_hasValue hf (by simp) hW)))).symm
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_dvd Nat.card_pos (stabilizer Γ W).index_dvd_card)
  have key := h.riemann_hurwitz max (fun _ _ g _ k => tame (k.trans (orderOf_dvd_natCard g))) hV
    (r := t ^ m) (fun R hR => pow_mem hR.mem m) fun a W' ha hW' => by
    rcases eq_or_ne a 0 with rfl | ne
    · obtain ⟨g, rfl⟩ := h.exists_smul_place hW hW'
      rw [index_stabilizer, orbit_smul, ← index_stabilizer, hm, map_zero, sub_zero, map_pow, pow_add]
    · rw [(Subgroup.eq_bot_iff_forall (stabilizer Γ W')).2 (unramified a ne ha W' hW'), Subgroup.index_bot]
      exact mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (by simpa using aeval_mem hW' (.X ^ m)))
  rw [map_pow, ← pow_add, pow_le_pow_iff_right_of_lt_one₀ (isParameter_end hV).pos hV.2] at key
  have h₁ := Subgroup.index_antitone hle
  have h₂ := Subgroup.index_antitone (h.stabilizer_le_centreGroup (V := V))
  exact le_inf
    (h.stabilizer_le_centreGroup.eq_of_not_lt fun k => (Subgroup.index_strictAnti k).not_ge (by omega)).ge
    (hle.eq_of_not_lt fun k => (Subgroup.index_strictAnti k).not_ge (by omega)).ge

end Disc
open Disc

theorem discCovers_of (max : MaximumPrinciple) : DiscCovers := by
  intro q _ G E _ _ _ _ _ _ _ _ _ P t hP unramified
  have h := isCover_of_isTameCover hP
  have := h.smulCommClass
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have key {V V₀ W} (hV : IsEnd q t V) (hW : HasValue q t 0 W) (le : V₀ ≤ W) (same : SameCentre q t V₀ V)
      (g : P) (hg : SameCentre q t V (g • V)) : g • V = V ∧ g • W = W := by
    simp only [SetLike.ext_iff, ← forall_and]
    intro y
    obtain ⟨L, hL, -⟩ := h.exists_level {t, y} (by simp)
    obtain ⟨t, rfl⟩ := hL t (by simp)
    obtain ⟨y, rfl⟩ := hL y (by simp)
    have h' := L.isCover h
    obtain ⟨e, e'⟩ := h'.centreGroup_le max (L.not_dvd_card hP.primeTo) (fun a ne ha W hW γ hγ => by
        obtain ⟨W, rfl⟩ := exists_comap_eq (L.ι : L.M →+* E) W
        obtain ⟨g, rfl, hg⟩ := L.exists_lift h.smooth hγ
        rw [show g = 1 from Subtype.ext
          (unramified a ne ha W ((hasValue_comap _ (h'.sub_ne_zero a)).1 hW) g g.2 hg), map_one])
      ((isEnd_comap L.ι).2 hV) ((hasValue_comap L.ι (h'.sub_ne_zero 0)).2 hW)
      (V₀ := V₀.comap (L.ι : L.M →+* E)) (fun _ hx => le hx) (sameCentre_comap L.ι same)
      (show SameCentre q t _ (L.π g • _) from L.comap_smul g V ▸ sameCentre_comap L.ι hg)
    exact ⟨SetLike.ext_iff.1 ((L.comap_smul g V).trans e) y, SetLike.ext_iff.1 ((L.comap_smul g W).trans e') y⟩
  refine ⟨fun V V' hV hV' same => ?_, fun W V₀ hW le h₀ => ?_⟩
  · obtain ⟨W, hW⟩ := h.exists_hasValue 0
    obtain ⟨V₀, le, h₀⟩ := exists_extends_le hW.1
    obtain ⟨k, hk⟩ := h.exists_sameCentre_end hV hW le h₀
    obtain ⟨g, rfl⟩ := h.exists_smul_end hV hV'
    exact (key hV (hasValue_smul (h.smul_self k⁻¹) (h.sub_ne_zero 0) hW)
      (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 le)
      (inv_smul_smul k V ▸ sameCentre_smul (h.smul_self k⁻¹) hk) g same).1.symm
  · obtain ⟨V, hV⟩ := exists_end h.transcendental
    obtain ⟨k, hk⟩ := h.exists_sameCentre_end hV hW le h₀
    replace hV := isEnd_smul (h.smul_self k) hV
    have fix (g : P) (same : SameCentre q t V₀ (g • V₀)) : g • W = W :=
      (key hV hW le hk g (sameCentre_trans (sameCentre_symm hk)
        (sameCentre_trans same (sameCentre_smul (h.smul_self g) hk)))).2
    exact ⟨⟨_, hV, hk⟩, fun g hg => fix ⟨g, hg⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
