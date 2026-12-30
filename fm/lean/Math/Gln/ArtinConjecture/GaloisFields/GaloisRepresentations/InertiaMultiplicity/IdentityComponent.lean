import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.GaloisFieldConjugates
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hmf : ArtinGalois.BaseChangeIntermediate.MackeyF) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hmf hL

theorem placeAbove (M : Type) [Field M] [NumberField M] [Algebra K M] (u : RamanujanSelberg.Pl K) : ∃ w : RamanujanSelberg.Pl M, w.under (𝓞 K) = u := by
  have := u.isMaximal
  obtain ⟨Q, hQ, hQu⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) u.asIdeal
  refine ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q⟩, HeightOneSpectrum.ext ?_⟩
  exact hQu.over.symm

theorem mult_twist_eq_of_unramified_identity_component {M : DworkFamily.St.Fld} [NumberField M] [IsGalois ℚ M] [Algebra K M] {χ : RamanujanSelberg.Form K} (hχ : Sph χ.φ) (hn : χ.n = 1)
    {c : Fam K} (hc : OfForm r χ c) {Sg : Finset ℕ}
    (had : ∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
      ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ)
    {φ η : Fam K} (hη : IsTensorFamily₃ φ c η) {φ₀ : Fam ℚ} (hi : ArtinGalois.Par.Ind η φ₀) {φK : Fam K} (hr : Res φ₀ φK)
    {l : ℕ} (hl : l ∈ Sg) {u : RamanujanSelberg.Pl K} (hu : (l : 𝓞 K) ∈ u.asIdeal)
    (hunr : ∀ v : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ v.asIdeal → (φ.fin v).Unr) :
    ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → (∀ w, deg w = 0 → μ w = 1) →
      mult (φK.fin u) (μ * chr (c.fin u)) = mult (φ.fin u) μ := by
  intro μ hμ hμ0
  obtain ⟨a, ε, hl'⟩ := id hL
  have hs := hm.llc.2.1
  have hc1 : c.n = 1 := (formDat hm ho hL hχ hc).1.symm.trans hn
  obtain ⟨Φ, hΦ⟩ := phi hs (lf u)
  obtain ⟨D⟩ := (hB.mackey ℚ K K).1
  have hex : ∀ i, ∃ θ : Fam K, letI := D.nf i;
      ∃ ρ : Fam (D.M i), (letI := D.a₁ i; Res η ρ) ∧ (letI := D.a₂ i; ArtinGalois.Par.Ind ρ θ) := fun i => by
    letI := D.nf i
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fam (D.M i), letI := D.a₁ i; Res η ρ := by
      letI := D.a₁ i
      exact ((ho.1 a ε r hl' K (D.M i)).1 η η).2.2.2.2
    letI := D.a₂ i
    obtain ⟨θ, hθ⟩ := (ho.1 a ε r hl' K (D.M i)).2.1 ρ
    exact ⟨θ, ρ, hρ, hθ⟩
  choose θ ρ hρ hθ using hex
  have hsum := (hmf ℚ K K D η φ₀ φK θ (by convert hi) (by convert hr) fun i => ⟨ρ i, hρ i, hθ i⟩).1 u
  have hs' : ∀ w, (φK.fin u).tr w = ∑ i, ((θ i).fin u).tr w := fun w => by
    have := congrFun hsum w
    simp at this
    exact this
  obtain ⟨⟨i₀, p⟩, ⟨hp1, hp2⟩, -⟩ := D.univ K (RingHom.id K) (RingHom.id K) rfl
  letI := D.nf i₀
  have hinj : Function.Injective p := p.injective
  have heq : D.a₁ i₀ = D.a₂ i₀ := Algebra.algebra_ext _ _ fun x =>
    hinj ((RingHom.congr_fun hp1 x).trans (RingHom.congr_fun hp2 x).symm)
  have h0 : ∀ w, ((θ i₀).fin u).tr w = (chr (c.fin u) w : ℂ) * (φ.fin u).tr w := fun w => by
    have h1 := hρ i₀
    rw [heq] at h1
    letI := D.a₂ i₀
    have hb : Function.Bijective (algebraMap K (D.M i₀)) :=
      ⟨(algebraMap K (D.M i₀)).injective, fun y => ⟨p y, hinj (RingHom.congr_fun hp2 (p y))⟩⟩
    rw [indTr hs hb h1 (hθ i₀) u w, family_tr_eq_chr_mul_of_ten hc1 hη u w]
  have hφu := hunr u hu
  have hn0 : (θ i₀).n = φ.n := by
    have h1 := h0 1
    simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin, Units.val_one, one_mul] at h1
    exact_mod_cast h1
  have hd0 : d ((θ i₀).fin u) (chr (c.fin u)) = φ.n := hn0 ▸ dFull _ _ hΦ (chrOpen _) fun w hw => by
    rw [h0 w, unrTr hφu.2 hw, hn0, mul_comm]
  obtain ⟨w, hw⟩ := placeAbove hm hB ho hmf hL (M := M) u
  obtain ⟨φM, hφM⟩ := ((ho.1 a ε r hl' K M).1 φ φ).2.2.2.2
  obtain ⟨cM, hcM⟩ := ((ho.1 a ε r hl' K M).1 c c).2.2.2.2
  obtain ⟨φ₁, hφ₁⟩ := ((ho.1 a ε r hl' K M).1 φK φK).2.2.2.2
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h01 : Res φ₀ φ₁ := ((ho.2.2.1 ℚ K).2.2.2.2 M φ₀ φK φ₁).1 hr hφ₁
  have hwl : (l : 𝓞 M) ∈ w.asIdeal := by
    rw [← hw] at hu
    have h2 : algebraMap (𝓞 K) (𝓞 M) (l : 𝓞 K) ∈ w.asIdeal := hu
    rwa [map_natCast] at h2
  have hdM := (mult_twist_eq_of_unramified_galois_field hm hB ho hmf hL hχ hn hc had hη hi h01 hφM hcM hl hwl hunr).1
  have hle : d (φK.fin u) (chr (c.fin u)) ≤ φ.n := (famResD hs hφ₁ hcM hc1 hw).trans hdM.le
  have hzero : ∀ i, i ≠ i₀ → d ((θ i).fin u) (chr (c.fin u)) = 0 := fun i hne => by
    rw [dSum hΦ _ _ _ (chrOpen _) fun w _ => hs' w, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hd0] at hle
    have := Finset.single_le_sum (f := fun j => d ((θ j).fin u) (chr (c.fin u))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)
    omega
  exact locMult hΦ _ _ _ _ μ (chrOpen _) hμ hμ0 hs' i₀ h0 hzero

end ArtinGaloisProofs.e_e53
