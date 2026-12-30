import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IsomorphicCompletions
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DegreeOneInductionRestriction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

section congr
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_congr {φ θ : Fam F} {ψ : Fam K} (hi : IsLocallyIsomorphicFamily φ θ) (hr : Res φ ψ) : Res θ ψ := by
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := θ
  obtain ⟨n'', fin'', re'', co'', d1'', d2'', u''⟩ := ψ
  obtain ⟨⟨hre, hco⟩, hn, hf⟩ := hi
  obtain ⟨hn', hr1, hr2, hr3, hr4⟩ := hr
  dsimp only at hre hco hn hn'
  subst hn hn'
  subst hre hco
  exact ⟨rfl, fun w e he => isRes_congr e (hf _) (hr1 w e he), hr2, hr3, hr4⟩

theorem resRealComplex_sum {ι : Type} (s : Finset ι) (Q : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (∑ i ∈ s, Q i) = ∑ i ∈ s, AutomorphicRepresentationsGL.restrictRealParameterToComplex (Q i) := by
  induction s using Finset.induction with
  | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; exact Multiset.add_bind _ _ _

theorem orient_sum {ι : Type} (v : InfinitePlace F) (w : InfinitePlace K) (s : Finset ι)
    (Q : ι → Multiset (ℤ × ℂ)) : orient v w (∑ i ∈ s, Q i) = ∑ i ∈ s, orient v w (Q i) := by
  induction s using Finset.induction with
  | empty => simp [orient]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold orient
    split_ifs <;> simp

omit [NumberField K] [Algebra F K] in
theorem shift_zero {α β : Type} [AddZeroClass β] (P : Multiset (α × β)) :
    (P.map fun c => (c.1, c.2 + 0)) = P := by simp

theorem ofSum_res (hsan : LocalCorrespondence.LocalDataNonempty) {r : LocalCorrespondence.Rec} {S : RamanujanSelberg.RealIsobaricSum F} (hS : S.Unitary) {φ : Fam F} {φ' : Fam K}
    (h : OfSum r S φ) (hr : Res φ φ') (g : Fin S.r → RamanujanSelberg.Form K)
    (hg : ∀ i θ, OfForm r (S.f i) θ → ∃ θ' : Fam K, Res θ θ' ∧ OfForm r (g i) θ') :
    OfSum r ⟨S.r, g, fun _ => 0⟩ φ' := by
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n'', fin'', re'', co'', d1'', d2'', u''⟩ := φ'
  obtain ⟨θ, hθ, hs, hre, hco⟩ := h
  obtain ⟨hn, hr1, hr2, hr3, hr4⟩ := hr
  dsimp only at hn
  subst hn
  dsimp only at hs hre hco hr1 hr2 hr3 hr4
  choose θ' hθ' hof using fun i => hg i (θ i) (hθ i)
  choose hd hA hB hC hD using hθ'
  have hx : ∀ i, S.x i = 0 := hS
  have hre0 : ∀ w hw, re w hw = ∑ i, (θ i).re w hw := fun w hw => by
    rw [hre]; simp [hx]
  have hco0 : ∀ w hw, co w hw = ∑ i, (θ i).co w hw := fun w hw => by
    rw [hco]; simp [hx]
  refine ⟨θ', hof, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hsan.2.2 F K w
    have key : ∀ (d' : Fin S.r → ℕ) (V' : ∀ i, WD (lf w) (d' i)) (hd : ∀ i, (θ i).n = d' i),
        (∀ i, WD.IsRes e (hd i ▸ (θ i).fin (w.under (𝓞 F)) : WD _ (d' i)) (V' i)) →
        WD.IsSum V' (fun _ => ((0 : ℝ) : ℂ)) (fin'' w) := by
      intro d' V' hd hV
      obtain rfl : (fun i => (θ i).n) = d' := funext hd
      refine isSum_res e (fun w' => (hsan.2.1 _ _ e w').exists) (fun _ => Complex.ofReal_zero) ?_ hV (hr1 w e he)
      have := hs (w.under (𝓞 F))
      simpa only [hx] using this
    exact key (fun i => (θ' i).n) (fun i => (θ' i).fin w) hd fun i => hA i w e he
  · have hv : (w.comap (algebraMap F K)).IsReal := InfinitePlace.IsReal.comap _ hw
    show re'' w hw = ∑ i, ((θ' i).re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    rw [hr2 w hw hv, hre0]
    simp only [shift_zero]
    exact Finset.sum_congr rfl fun i _ => (hB i w hw hv).symm
  · show co'' w hw = ∑ i, ((θ' i).co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp only [Complex.ofReal_zero, shift_zero]
    by_cases hv : (w.comap (algebraMap F K)).IsReal
    · rw [hr3 w hw hv, hre0, resRealComplex_sum]
      exact Finset.sum_congr rfl fun i _ => (hC i w hw hv).symm
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.1 hv
      rw [hr4 w hw hv', hco0, orient_sum]
      exact Finset.sum_congr rfl fun i _ => (hD i w hw hv').symm

end congr

theorem res_id {F : Type} [Field F] [NumberField F] {φ φ' : Fam F} (h : Res φ φ') : IsLocallyIsomorphicFamily φ φ' := by
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := φ'
  obtain ⟨hn, h1, h2, h3, h4⟩ := h
  dsimp only at hn
  subst hn
  dsimp only at h1 h2 h3 h4
  refine ⟨⟨funext fun w => funext fun hw => (h2 w hw hw).symm, funext fun w => funext fun hw => ?_⟩, rfl, fun v => ?_⟩
  · have hc : w.comap (algebraMap F F) = w := rfl
    refine Eq.symm ((h4 w hw hw).trans ?_)
    simp only [orient, hc]
    exact if_pos rfl
  · have key : ∀ v₀ : RamanujanSelberg.Pl F, v₀ = v →
        (∀ e : LocalCorrespondence.Ext (lf v₀) (lf v), e.Over → WD.IsRes e (fin v₀) (fin' v)) → (fin v).Iso (fin' v) := by
      rintro v₀ rfl H
      exact iso_of_isRes_refl (H ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩ fun _ => rfl)
    exact key _ (HeightOneSpectrum.ext (Ideal.ext fun x => Iff.rfl)) (h1 v)

section flip
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] [Algebra B A]
  (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a) (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b)
include h h'

theorem res_ind (hsan : LocalCorrespondence.LocalDataNonempty) {φ : Fam A} {φ' : Fam B} (hr : Res φ φ') : Ind φ' φ := by
  obtain ⟨n, fin, re, co, d1, d2, u⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := φ'
  obtain ⟨hn, h1, h2, h3, h4⟩ := hr
  dsimp only at hn
  subst hn
  dsimp only at h1 h2 h3 h4
  have huniq : ∀ v : InfinitePlace A, ∀ w : {w : InfinitePlace B // w.comap (algebraMap A B) = v},
      w = ⟨v.comap (algebraMap B A), comap_comap h v⟩ := fun v w =>
    Subtype.ext ((comap_comap h' w.1).symm.trans (congrArg (fun u : InfinitePlace A => u.comap (algebraMap B A)) w.2))
  refine ⟨fun v ι _ w e he => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have huw : ∀ p q : {w : RamanujanSelberg.Pl B // w.under (𝓞 A) = v}, p = q := fun p q =>
      Subtype.ext (by rw [← under_under h' p.1, ← under_under h' q.1, p.2, q.2])
    letI : Unique ι := ⟨⟨w.symm ⟨v.under (𝓞 B), under_under h v⟩⟩, fun i => w.injective (huw _ _)⟩
    refine isInd_of_isRes e (deg_one hsan h h' (w default).2 _ (he _)) _ ?_
    have key : ∀ v₀ : RamanujanSelberg.Pl A, ∀ q : RamanujanSelberg.Pl B, q.under (𝓞 A) = v₀ →
        ∀ e₀ : LocalCorrespondence.Ext (lf v₀) (lf q), e₀.Over → WD.IsRes e₀ (fin v₀) (fin' q) := by
      rintro _ q rfl e₀ he₀
      exact h1 q e₀ he₀
    exact key v _ (w default).2 _ (he _)
  · show re v hv = _
    rw [Fintype.sum_eq_single (⟨v.comap (algebraMap B A), comap_comap h v⟩ :
      {w : InfinitePlace B // w.comap (algebraMap A B) = v}) fun w hw => absurd (huniq v w) hw]
    have hw : (v.comap (algebraMap B A)).IsReal := (isReal_comap h' h v).2 hv
    rw [dif_pos hw]
    have key : ∀ v₀, v₀ = v → ∀ hv₀, re v₀ hv₀ = re v hv := by
      rintro _ rfl _; rfl
    show _ = re' _ hw
    rw [h2 _ hw (InfinitePlace.IsReal.comap _ hw)]
    exact (key _ (comap_comap h v) _).symm
  · show co v hv = _
    rw [Fintype.sum_eq_single (⟨v.comap (algebraMap B A), comap_comap h v⟩ :
      {w : InfinitePlace B // w.comap (algebraMap A B) = v}) fun w hw => absurd (huniq v w) hw]
    have hw : (v.comap (algebraMap B A)).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1
      fun hh => InfinitePlace.not_isReal_iff_isComplex.2 hv ((isReal_comap h' h v).1 hh)
    rw [dif_pos hw]
    have key : ∀ v₀, v₀ = v → ∀ hv₀, orient v (v.comap (algebraMap B A))
        (orient v₀ (v.comap (algebraMap B A)) (co v₀ hv₀)) = co v hv := by
      rintro _ rfl _; exact orient_orient _ _ _
    show _ = orient v _ (co' _ hw)
    have hv₀ : ((v.comap (algebraMap B A)).comap (algebraMap A B)).IsComplex := by
      rw [comap_comap h v]; exact hv
    rw [h4 _ hw hv₀]
    exact (key _ (comap_comap h v) _).symm

theorem res_symm (hsan : LocalCorrespondence.LocalDataNonempty) (hops : OpsEx) (hproj : OpsProj) {r : LocalCorrespondence.Rec} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : Fam A} {φ' : Fam B} (hr : Res φ φ') : Res φ' φ := by
  obtain ⟨ψ, hψ⟩ := ((hops a ε r hL B A).1 φ' φ').2.2.2.2
  haveI : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq fun x => (h x).symm
  have h1 : Res φ ψ := ((hproj A B).2.2.2.2 A φ φ' ψ).1 hr hψ
  have h2 : IsLocallyIsomorphicFamily ψ φ := (((hops a ε r hL A A).2.2.1 φ ψ φ φ).2.2 (res_id h1)).1
  exact ((hops a ε r hL B A).2.2.2.2.1 φ' ψ φ hψ).2 h2

end flip

end ArtinGaloisProofs.DegreeOneInductionRestriction
