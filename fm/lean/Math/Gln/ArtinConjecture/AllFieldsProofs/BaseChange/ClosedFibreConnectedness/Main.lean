import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.SmoothPoints
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.SmallHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld ArtinAllFields.EisensteinLadder.LinkLocus ArtinAllFields.BaseChange₃

noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {S : F.Lev}

theorem zp_comap_red (Q : Ideal (Fib O S)) : zp (Q.comap (red O S)) = Q.comap (closedFibreReduction O S) := by
  rw [zp, Ideal.comap_comap, red_comp]

theorem on_comap_iff (Q : Ideal (Fib O S)) [Q.IsPrime] : IsLinkLocusPrime (Q.comap (red O S)) ↔ ∀ i, eqs O S i ∈ Q := by
  rw [forall_eqs_mem_iff_zeta_mem_comap, ← zp_comap_red Q]
  refine ⟨fun h => ⟨h.2.zeta_mem, h.2.zeta'_mem⟩, fun h => ⟨inferInstance, ?_, ?_, h.1, h.2⟩⟩
  · unfold zp; infer_instance
  · show (p : S.Λ) ∈ (Q.comap (red O S)).comap _
    rw [Ideal.mem_comap, map_natCast]
    exact p_mem_comap Q

theorem exists_fib {𝔮 : Ideal (Iwasawa O S.LevelClassGroup)} (h : IsLinkLocusPrime 𝔮) :
    (𝔮.map (red O S)).IsPrime ∧ (𝔮.map (red O S)).comap (red O S) = 𝔮 := by
  have := h.1
  have hp : (p : Iwasawa O S.LevelClassGroup) ∈ 𝔮 := by
    have := h.2.p_mem
    rwa [zp, Ideal.mem_comap, map_natCast] at this
  have hk : RingHom.ker (red O S) ≤ 𝔮 := (ker_redHom_le (residue O) residue_surjective ker_residue).trans
    (this.radical_le_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 hp))
  exact ⟨Ideal.map_isPrime_of_surjective red_surjective hk,
    (Ideal.comap_map_of_surjective _ red_surjective 𝔮).trans (sup_eq_left.2 hk)⟩

theorem height_le_two {c : Ideal (Fib O S)} (h : c ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes) : c.height ≤ 2 := by
  refine (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ h).trans
    ((Cardinal.toENat.monotone' (Submodule.spanRank_span_le_card (Set.range (eqs O S)) (R := Fib O S))).trans ?_)
  exact (Cardinal.toENat.monotone' Cardinal.mk_range_le).trans (by simp)

theorem on_of_minimal {c : Ideal (Fib O S)} (h : c ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes) : IsLinkLocusPrime (c.comap (red O S)) := by
  have := h.1.1
  exact (on_comap_iff c).2 fun i => h.1.2 (Ideal.subset_span ⟨i, rfl⟩)

theorem exists_minimal {𝔮 : Ideal (Iwasawa O S.LevelClassGroup)} (h : IsLinkLocusPrime 𝔮) :
    ∃ c ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes, c ≤ 𝔮.map (red O S) := by
  obtain ⟨hP, hc⟩ := exists_fib h
  exact Ideal.exists_minimalPrimes_le (Ideal.span_le.2 (Set.range_subset_iff.2 ((on_comap_iff _).1 (hc.symm ▸ h))))

theorem least {𝔭 : Ideal (Iwasawa O S.LevelClassGroup)} (h : IsLinkLocusPrime 𝔭) (hn : Normal (zp 𝔭)) : ∃ 𝔤, IsLinkLocusPrime 𝔤 ∧ S.IsLink (zp 𝔤) ∧
    (∀ g : S.LevelClassGroup, of ℤ_[p] g - 1 ∈ zp 𝔤 → IsOfFinOrder g) ∧ ∀ 𝔮 ≤ 𝔭, IsLinkLocusPrime 𝔮 → 𝔤 ≤ 𝔮 ∧ (𝔮.height ≤ 3 → 𝔮 = 𝔤) := by
  obtain ⟨hP, hPc⟩ := exists_fib h
  set P := 𝔭.map (red O S) with hPdef
  have link : ∀ Q : Ideal (Fib O S), Q.IsPrime → Q ≤ P → (∀ i, eqs O S i ∈ Q) → Q.height ≤ 3 → S.IsLink (Q.comap (closedFibreReduction O S)) :=
    fun Q hQ le hx h3 => by
      refine hn _ ?_ (zp_comap_red Q ▸ ((on_comap_iff Q).2 hx).2) ((height_comap_closedFibreReduction_le Q).trans ((add_le_add_left h3 1).trans (by norm_num)))
      rw [← zp_comap_red Q]
      exact Ideal.comap_mono ((Ideal.comap_mono le).trans hPc.le)
  have hs : ∀ Q : Ideal (Fib O S), Q.IsPrime → Q ≤ P → (∀ i, eqs O S i ∈ Q) → Q.height ≤ 3 → Smooth (eqs O S) Q :=
    fun Q hQ le hx h3 => smooth_of_isLink (link Q hQ le hx h3)
  obtain ⟨G, hG, hGP⟩ : ∃ c ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes, c ≤ P := exists_minimal h
  have := hG.1.1
  have hGx : ∀ i, eqs O S i ∈ G := fun i => hG.1.2 (Ideal.subset_span ⟨i, rfl⟩)
  have hG3 : G.height ≤ 3 := (height_le_two hG).trans (by norm_num)
  have hGl := link G this hGP hGx hG3
  refine ⟨G.comap (red O S), on_of_minimal hG, (zp_comap_red G).symm ▸ hGl, fun g hg => ?_, fun 𝔮 le h𝔮 => ?_⟩
  · rw [zp_comap_red, Ideal.mem_comap, map_sub, map_one, closedFibreReduction, redHom_of] at hg
    exact not_mem_of_infinite hGl ((hs G this hGP hGx hG3).memAt G hG le_rfl) hg
  · obtain ⟨hQ, hQc⟩ := exists_fib h𝔮
    obtain ⟨c, hc, hcQ⟩ := exists_minimal h𝔮
    have hQP : 𝔮.map (red O S) ≤ P := Ideal.map_mono le
    have hcG : c = G := minimalPrimes_eq_of_smooth _ hs hc hG (hcQ.trans hQP) hGP
    subst hcG
    refine ⟨(Ideal.comap_mono hcQ).trans hQc.le, fun h3 => ?_⟩
    rw [← hQc, height_comap_red] at h3
    have h2 : (𝔮.map (red O S)).height ≤ 2 := ENat.add_le_add_iff_right ENat.one_ne_top |>.1 (h3.trans (by norm_num : (3 : ℕ∞) ≤ 2 + 1))
    rcases hcQ.eq_or_lt with e | hlt
    · exact hQc.symm.trans (congrArg _ e.symm)
    · have h4 : c.height < (𝔮.map (red O S)).height := by
        have : c.FiniteHeight := ⟨Or.inr (ne_top_of_le_ne_top (by simp) (height_le_two hc))⟩
        exact Ideal.height_strict_mono_of_isPrime hlt
      exact absurd (h2.trans (hs c inferInstance hGP hGx hG3).two_le) (not_le.2 h4)

theorem connected {N : ℕ} {A : Set (Place p)} (hF : F.IsBase (N + 1) A) {𝔭 𝔭' : Ideal (Iwasawa O S.LevelClassGroup)}
    (h : IsLinkLocusPrime 𝔭) (h' : IsLinkLocusPrime 𝔭') (pl : IsPlain S (zp 𝔭')) :
    Relation.ReflTransGen (fun a c => EisensteinLadder.LinkLocus.Joined a c ∧ IsLinkLocusPrime c ∧ IsPlain S (zp c)) 𝔭 𝔭' := by
  obtain ⟨hP, hPc⟩ := exists_fib h
  obtain ⟨hP', hPc'⟩ := exists_fib h'
  obtain ⟨a, ha, haP⟩ := exists_minimal h
  obtain ⟨b, hb, hbP⟩ := exists_minimal h'
  set r := fun a c : Ideal (Iwasawa O S.LevelClassGroup) => EisensteinLadder.LinkLocus.Joined a c ∧ IsLinkLocusPrime c ∧ IsPlain S (zp c)
  have main : ∀ J, Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes) a J →
      J ∈ (Ideal.span (Set.range (eqs O S))).minimalPrimes ∧ ∃ Z, J.comap (red O S) ≤ Z ∧ Relation.ReflTransGen r 𝔭 Z := by
    intro J hJ
    induction hJ with
    | refl => exact ⟨ha, 𝔭, (Ideal.comap_mono haP).trans hPc.le, .refl⟩
    | tail huv hm ih =>
      obtain ⟨hu, Z, le, hZ⟩ := ih
      obtain ⟨⟨Q, hQ, h3, uQ, vQ⟩, hv⟩ := hm
      have hx : ∀ i, eqs O S i ∈ Q := fun i => uQ (hu.1.2 (Ideal.subset_span ⟨i, rfl⟩))
      have hon := (on_comap_iff Q).2 hx
      have : (Q.comap (closedFibreReduction O S)).IsPrime := inferInstance
      refine ⟨hv, Q.comap (red O S), Ideal.comap_mono vQ, hZ.tail ⟨⟨_, on_of_minimal hu, le, Ideal.comap_mono uQ⟩, hon, ?_⟩⟩
      rw [zp_comap_red]
      refine isPlain_of_height_le hF (zp_comap_red Q ▸ hon.2.p_mem) ?_
      exact (height_comap_closedFibreReduction_le Q).trans ((add_le_add_left h3 1).trans (by norm_num))
  obtain ⟨-, Z, le, hZ⟩ := main b (meets_connected (eqs O S) ha hb)
  exact hZ.tail ⟨⟨_, on_of_minimal hb, le, (Ideal.comap_mono hbP).trans hPc'.le⟩, h', pl⟩

end

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
