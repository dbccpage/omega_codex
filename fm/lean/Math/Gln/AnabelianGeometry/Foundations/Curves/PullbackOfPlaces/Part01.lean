import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.ReductionOfValues
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.DominatingModel
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem pullbackImagesOverFinitePlaces_holds (h0 : M0) (h2 : M2) (h3 : M3) (h7 : M7) : PullbackImagesOverFinitePlaces := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  have hCb := badAndPoleValuesFinite_holds h2 h3 l Ω κ F b k τ a ε M k₁ r E p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  set Cb : Set κ := {cv : κ | ∃ w : M'.SpecialFibrePlace, (¬ M'.Gd w ∨ ∃ Q, M'.PlaceReducesTo₂ Q w ∧ (x ∉ Q.1 ∨ y ∉ Q.1 ∨ ∃ ι i₀, M'.V w.1 = M.V i₀ ∧ (x' ι i₀ ∉ Q.1 ∨ y' ι i₀ ∉ Q.1))) ∧ Val w.2 (M'.red w.1 M'.t) cv} with hCb_def
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  have hF : IsFunField Ω F := M.ff.1
  have hN : ∀ ι, ∃ N : GaussModel b (E ι), N.t = p ι M.t := fun ι =>
    let ⟨N, hN, _⟩ := ((h0 l Ω (E ι)).2 κ b).2.2 (p ι M.t) (hff ι) (transcendental_algHom_apply (p ι) M.ff.2.1); ⟨N, hN⟩
  choose N hNt using hN
  have hpart : ∀ ι (j : Fin (N ι).n), ∃ j' : Fin M'.n, M'.V j' = ((N ι).V j).comap (q ι).toRingHom := by
    intro ι j
    have hG : LiesOverGaussPoint₂ b (p ι M.t) ((N ι).V j) := by rw [← hNt ι]; exact ((N ι).ff.2.2.2 _).2 ⟨j, rfl⟩
    exact hMod.2.1 ι _ hG
  choose j' hj' using hpart
  have hq : ∀ ι j, ∃ (q'' : M'.Fb (j' ι j) →ₐ[κ] (N ι).Fb j) (A : Set (HPlace κ ((N ι).Fb j))), A.Finite ∧
      ∀ W ∉ A, ∃ W' : HPlace κ (M'.Fb (j' ι j)), W.1.comap q''.toRingHom = W'.1 ∧ (N ι).Gd ⟨j, W⟩ ∧ M'.Gd ⟨j' ι j, W'⟩ ∧
        ∀ Q Q', (N ι).PlaceReducesTo₂ Q ⟨j, W⟩ → Q.1.comap (q ι).toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨j' ι j, W'⟩ := by
    intro ι j
    obtain ⟨q'', -, hq''⟩ := (h7 l Ω κ (E ι) b (N ι) F M' (q ι) j).2 (j' ι j) (hj' ι j).symm
    exact ⟨q'', _, Filter.eventually_cofinite.1 hq'', fun W hW => not_not.1 hW⟩
  choose qq A hAfin hAprop using hq
  let zq : ∀ ι j, HPlace κ ((N ι).Fb j) → HPlace κ (M'.Fb (j' ι j)) := fun ι j =>
    VBelowMap.placeBelowAlongEmbedding (M'.rd (j' ι j)).1 ((N ι).rd j).1 (qq ι j)
  let Ex : ∀ ι j, Set (HPlace κ ((N ι).Fb j)) := fun ι j => A ι j ∪ zq ι j ⁻¹'
    {W' | M'.red (j' ι j) M'.t ∉ W'.1 ∨ ∃ cv ∈ Cb, Val W' (M'.red (j' ι j) M'.t) cv}
  have hEx : ∀ ι j, (Ex ι j).Finite := fun ι j => (hAfin ι j).union
    (Set.Finite.preimage' (finite_places_pole_or_value_mem M' (j' ι j) Cb hCb) fun W' _ => VBelowMap.finite_preimage_zP_singleton _ _ _ W')
  let Tv : Set κ := ⋃ ι, ⋃ j, {cv | ∃ W ∈ Ex ι j, Val W ((N ι).red j (N ι).t) cv}
  have hTv : Tv.Finite := Set.finite_iUnion fun ι => Set.finite_iUnion fun j =>
    ((hEx ι j).biUnion fun W _ => (show {cv : κ | Val W ((N ι).red j (N ι).t) cv}.Subsingleton from
      fun c₁ h₁ c₂ h₂ => APEv.val_unique h₁ h₂).finite).subset (by rintro cv ⟨W, hW, hv⟩; exact Set.mem_biUnion hW hv)
  have hT : {w : M.SpecialFibrePlace | M.red w.1 M.t ∉ w.2.1 ∨ ∃ cv ∈ Tv, Val w.2 (M.red w.1 M.t) cv}.Finite := by
    refine (Set.finite_iUnion fun j => (finite_places_pole_or_value_mem M j Tv hTv).image (Sigma.mk j)).subset ?_
    rintro ⟨j, W⟩ hw
    exact Set.mem_iUnion.2 ⟨j, W, hw, rfl⟩
  refine hT.subset ?_
  intro w hw
  by_contra hwT
  apply hw
  have hwt : M.red w.1 M.t ∈ w.2.1 := by by_contra h; exact hwT (Or.inl h)
  have hwv : ∀ cv ∈ Tv, ¬ Val w.2 (M.red w.1 M.t) cv := fun cv hcv hv => hwT (Or.inr ⟨cv, hcv, hv⟩)
  obtain ⟨Q₀, hQ₀⟩ := ((h2 l Ω κ F b M).2.2 w).1
  obtain ⟨d₀, -, hv₀⟩ := exists_val_param_of_ov M w hwt Q₀ hQ₀
  have hd₀ : b.r d₀ ∉ Tv := fun h => hwv _ h hv₀
  have hFs : ∀ ι j, {W : HPlace κ ((N ι).Fb j) | Val W ((N ι).red j (N ι).t) (b.r d₀)}.Finite := fun ι j =>
    (finite_places_pole_or_value_mem (N ι) j {b.r d₀} (Set.finite_singleton _)).subset (fun W hW => Or.inr ⟨b.r d₀, rfl, hW⟩)
  let S : Set M'.SpecialFibrePlace := ⋃ ι, ⋃ j, (fun W => (⟨j' ι j, zq ι j W⟩ : M'.SpecialFibrePlace)) ''
    {W | Val W ((N ι).red j (N ι).t) (b.r d₀)}
  have hSf : S.Finite := Set.finite_iUnion fun ι => Set.finite_iUnion fun j => (hFs ι j).image _
  refine ⟨hSf.toFinset, ?_, ?_⟩
  · intro w'' hw''
    rw [Set.Finite.mem_toFinset] at hw''
    obtain ⟨ι, hι⟩ := Set.mem_iUnion.1 hw''
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hι
    obtain ⟨W, hWv, rfl⟩ := hj
    have hWE : W ∉ Ex ι j := fun h => hd₀ (Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨j, W, h, hWv⟩⟩)
    have hz : zq ι j W ∉ {W' | M'.red (j' ι j) M'.t ∉ W'.1 ∨ ∃ cv ∈ Cb, Val W' (M'.red (j' ι j) M'.t) cv} :=
      fun h => hWE (Or.inr h)
    refine ⟨?_, ?_⟩
    · by_contra h; exact hz (Or.inl h)
    · intro cv hv hcv; exact hz (Or.inr ⟨cv, hcv, hv⟩)
  · intro Q hQ ι D' hD Q' hQ'
    have hc1 := comap_eq_of_mem_support_pointPushforward hΩ hF (hff ι) (p ι) Q D' hD Q' hQ'
    refine ⟨VBelowMap.placeBelowAlongEmbedding hF (hff ι) (q ι) Q', rfl, ?_⟩
    obtain ⟨c1, hcQ, hcW⟩ := exists_val_param_of_ov M w hwt Q hQ
    have hcv : b.r c1 = b.r d₀ := APEv.val_unique hcW hv₀
    have hcQ' : Val Q' (N ι).t c1.1 := by rw [hNt ι]; exact place_value_of_comap (p ι) Q Q' hc1 hcQ
    obtain ⟨⟨j, W⟩, hwN⟩ := (h2 l Ω κ (E ι) b (N ι)).2.1 Q'
    obtain ⟨-, hvN⟩ := red_param_mem_and_val_of_ov (N ι) ⟨j, W⟩ Q' hwN c1 hcQ'
    rw [hcv] at hvN
    have hWE : W ∉ Ex ι j := fun h => hd₀ (Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨j, W, h, hvN⟩⟩)
    obtain ⟨W', hW', -, -, hov⟩ := hAprop ι j W (fun h => hWE (Or.inl h))
    have hWz : W' = zq ι j W := Subtype.ext hW'.symm
    refine ⟨⟨j' ι j, W'⟩, ?_, hov Q' _ hwN rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨j, W, hvN, by rw [hWz]⟩⟩
end PadicSections.G.LocalCurveModels
