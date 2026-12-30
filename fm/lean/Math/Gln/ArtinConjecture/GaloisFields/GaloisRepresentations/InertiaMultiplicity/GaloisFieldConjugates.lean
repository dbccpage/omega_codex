import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.UnramifiedInduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem indTr {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (hs : LocalCorrespondence.LocalDataNonempty)
    (hb : Function.Bijective (algebraMap K L)) {η : Fam K} {ρ : Fam L} {θ : Fam K} (hr : Res η ρ) (hi : ArtinGalois.Par.Ind ρ θ)
    (u : RamanujanSelberg.Pl K) (w₀) : (θ.fin u).tr w₀ = (η.fin u).tr w₀ := by
  obtain ⟨-, w, e, hu, he, h⟩ := bijInd hs hb hi u
  obtain ⟨w', him, -, ht⟩ := h w₀
  rw [ht, (famRes hr).2 u w e hu he w' w₀ him]

theorem dCongr {x : LocalCorrespondence.LF} {n m : ℕ} {Φ : x.W} (hΦ : deg Φ = -1) (V : WD x n) (U : WD x m) (c : x.W →* ℂˣ)
    (hc : IsOpen {w | c w = 1}) (h : ∀ w, deg w = 0 → V.tr w = U.tr w) : d V c = d U c := by
  rw [dSum hΦ V (fun _ : Unit => U) c hc fun w hw => by simpa using h w hw]
  simp

theorem fullRho {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (c : x.W →* ℂˣ) (h : d V c = n) (w : x.W) (hw : deg w = 0) :
    V.ρ w = (c w : ℂ) • (1 : Mat n) := by
  rw [d] at h
  have ht := Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℂ).symm)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have : Pi.single k (1 : ℂ) ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := Submodule.mem_top
  rw [← ht] at this
  simp only [Submodule.mem_iInf] at this
  have := this w hw
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at this
  exact this

variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hmf : ArtinGalois.BaseChangeIntermediate.MackeyF) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hmf hL

theorem idTr {M : Type} [Field M] [NumberField M] [Algebra K M] {η : Fam K} {ρ θ : Fam M} (hr : Res η ρ)
    (hi : ArtinGalois.Par.Ind ρ θ) (u : RamanujanSelberg.Pl M) (w₀) : (θ.fin u).tr w₀ = (ρ.fin u).tr w₀ := by
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨ρ', hρ'⟩ := ((ho.1 a ε r hl M M).1 ρ ρ).2.2.2.2
  have h1 : Res η ρ' := ((ho.2.2.1 K M).2.2.2.2 M η ρ ρ').1 hr hρ'
  have h2 := ((ho.1 a ε r hl K M).2.2.2.2.1 η ρ ρ' hr).1 h1
  exact indTr hm.llc.2.1 (show Function.Bijective (algebraMap M M) from Function.bijective_id) hρ' (indIso h2 hi) u w₀

theorem mult_twist_eq_of_unramified_galois_field {M : DworkFamily.St.Fld} [NumberField M] [IsGalois ℚ M] [Algebra K M] {χ : RamanujanSelberg.Form K} (hχ : Sph χ.φ) (hn : χ.n = 1)
    {c : Fam K} (hc : OfForm r χ c) {Sg : Finset ℕ}
    (had : ∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
      ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ)
    {φ η : Fam K} (hη : IsTensorFamily₃ φ c η) {φ₀ : Fam ℚ} (hi : ArtinGalois.Par.Ind η φ₀) {φ₁ φM cM : Fam M} (hr : Res φ₀ φ₁)
    (hφM : Res φ φM) (hcM : Res c cM) {l : ℕ} (hl : l ∈ Sg) {u : RamanujanSelberg.Pl M} (hu : (l : 𝓞 M) ∈ u.asIdeal)
    (hunr : ∀ v : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ v.asIdeal → (φ.fin v).Unr) :
    d (φ₁.fin u) (chr (cM.fin u)) = φ.n ∧ ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → (∀ w, deg w = 0 → μ w = 1) →
      mult (φ₁.fin u) (μ * chr (cM.fin u)) = mult (φM.fin u) μ := by
  obtain ⟨a, ε, hl'⟩ := id hL
  let D := galoisMackeyDecomposition (K := K) M
  have hc1 : c.n = 1 := (formDat hm ho hL hχ hc).1.symm.trans hn
  have hs := hm.llc.2.1
  obtain ⟨Φ, hΦ⟩ := phi hs (lf u)
  have hex : ∀ i, ∃ θ φs cs : Fam M, (letI := (embeddingEnumeration₂ (K := K) M i).toAlgebra; Res φ φs ∧ Res c cs ∧
      ∃ ρ : Fam M, Res η ρ ∧ ArtinGalois.Par.Ind ρ θ ∧ ∀ w₀, (θ.fin u).tr w₀ = (chr (cs.fin u) w₀ : ℂ) * (φs.fin u).tr w₀) := fun i => by
    letI := (embeddingEnumeration₂ (K := K) M i).toAlgebra
    obtain ⟨ρ, hρ⟩ := ((ho.1 a ε r hl' K M).1 η η).2.2.2.2
    obtain ⟨φs, hφs⟩ := ((ho.1 a ε r hl' K M).1 φ φ).2.2.2.2
    obtain ⟨cs, hcs⟩ := ((ho.1 a ε r hl' K M).1 c c).2.2.2.2
    obtain ⟨θ, hθ⟩ := (ho.1 a ε r hl' M M).2.1 ρ
    have hten := (((ho.2.2.1 K M).2.1 φ c η φs cs ρ hφs hcs hρ).1) hη
    refine ⟨θ, φs, cs, hφs, hcs, ρ, hρ, hθ, fun w₀ => ?_⟩
    rw [idTr hm hB ho hmf hL hρ hθ u w₀, family_tr_eq_chr_mul_of_ten ((famRes hcs).1.symm.trans hc1) hten u w₀]
  choose θ φs cs hφs hcs ρ hρ hθ htr using hex
  have hsum := (hmf ℚ K M D η φ₀ φ₁ θ (by convert hi) (by convert hr) fun i => ⟨ρ i, hρ i, hθ i⟩).1 u
  have hs' : ∀ w, (φ₁.fin u).tr w = ∑ i, ((θ i).fin u).tr w := fun w => by
    have := congrFun hsum w
    simp at this
    exact this
  have hun : ∀ i, ((φs i).fin u).Unr := fun i => by
    letI := (embeddingEnumeration₂ (K := K) M i).toAlgebra
    refine famResUnr hs (hφs i) rfl (hunr _ ?_)
    show algebraMap (𝓞 K) (𝓞 M) (l : 𝓞 K) ∈ u.asIdeal
    rwa [map_natCast]
  have hds : ∀ i, (θ i).n = φ.n ∧ d ((θ i).fin u) (chr ((cs i).fin u)) = (θ i).n := fun i => by
    have hn' : (φs i).n = φ.n := by
      letI := (embeddingEnumeration₂ (K := K) M i).toAlgebra
      exact (famRes (hφs i)).1.symm
    have hdeg : ((θ i).n : ℂ) = (φ.n : ℂ) := by
      have h1 := htr i 1
      simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin, Units.val_one, one_mul] at h1
      rw [h1, hn']
    refine ⟨by exact_mod_cast hdeg, dFull _ _ hΦ (chrOpen _) fun w hw => ?_⟩
    rw [htr i w, unrTr (hun i).2 hw, hn', hdeg, mul_comm]
  let i₀ := (embeddingEnumeration₂ (K := K) M).symm (algebraMap K M)
  have hi₀ : (embeddingEnumeration₂ (K := K) M i₀).toAlgebra = ‹Algebra K M› := by
    simp only [i₀, Equiv.apply_symm_apply]
    exact Algebra.algebra_ext _ _ fun _ => rfl
  have key : ∀ (A B : Algebra K M) (a : Fam K) (b : Fam M), A = B → (letI := A; Res a b) → (letI := B; Res a b) := by
    intro A B a b e h
    subst e
    exact h
  have e1 : Res c (cs i₀) := key _ _ _ _ hi₀ (hcs i₀)
  have e2 : Res φ (φs i₀) := key _ _ _ _ hi₀ (hφs i₀)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ho.1 a ε r hl' K M
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ho.1 a ε r hl' M M
  have ec := tr_eq_of_ssEq ((g3 (cs i₀) cM cM cM).2.2 ((f5 c (cs i₀) cM e1).1 hcM)).2.1 u
  have ef := tr_eq_of_ssEq ((g3 (φs i₀) φM φM φM).2.2 ((f5 φ (φs i₀) φM e2).1 hφM)).2.1 u
  have hcM1 : cM.n = 1 := (famRes hcM).1.symm.trans hc1
  have hcs1 : (cs i₀).n = 1 := (famRes e1).1.symm.trans hc1
  have echr : ∀ w, chr ((cs i₀).fin u) w = chr (cM.fin u) w := fun w =>
    Units.ext (by rw [chrTr hcs1, chrTr hcM1, ec w])
  have hzero : ∀ i, i ≠ i₀ → d ((θ i).fin u) (chr (cM.fin u)) = 0 := fun i hne => by
    obtain ⟨g, hg⟩ := galLift (embeddingEnumeration₂ (K := K) M i)
    exact inertiaMultiplicity_eq_zero_of_scalar_ne _ _ _ (fullRho _ _ (hds i).2) (neDeg0 hm hB ho hL hχ hn hc had g _ hg
      (fun e => hne (((embeddingEnumeration₂ (K := K) M).eq_symm_apply).2 e)) (hcs i) hcM hl hu)
  refine ⟨?_, fun μ hμ hμ0 => ?_⟩
  · rw [dSum hΦ _ _ _ (chrOpen _) fun w _ => hs' w, Finset.sum_eq_single i₀ (fun i _ h => hzero i h) (by simp),
      ← (hds i₀).1, ← MonoidHom.ext echr]
    exact (hds i₀).2
  · exact locMult hΦ _ _ _ _ μ (chrOpen _) hμ hμ0 hs' i₀ (fun w => by rw [htr i₀ w, echr w, ef w]) hzero

end ArtinGaloisProofs.e_e53
