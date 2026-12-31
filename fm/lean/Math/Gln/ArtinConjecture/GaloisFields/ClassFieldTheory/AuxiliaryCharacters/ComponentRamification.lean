import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.InductionIdentities
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation
open ArtinGaloisProofs.AutomorphicInductionCharacters (ae_refl ae_symm ae_trans ae_mul)
open ArtinGaloisProofs.e_r1 (sph_one)

section gen
variable {B : Type} [Field B] [NumberField B]

theorem near_unr (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (h h' : RamanujanSelberg.Form B) (hn : h.n = 1) (hn' : h'.n = 1)
    (hnear : ArtinGalois.Pair.Near h h') (v : RamanujanSelberg.Pl B) : Unr v h.φ ↔ Unr v h'.φ := by
  rw [ArtinGaloisProofs.e_r1.unr_iff hM hNP hk h hn v, ArtinGaloisProofs.e_r1.unr_iff hM hNP hk h' hn' v,
    ArtinGaloisProofs.e_r1.loc_near hM hNP hk h h' hn hn' hnear v]

theorem unr_prod (hM : Main) (hB : Base) (f g χ : RamanujanSelberg.Form B) (hf : f.n = 1) (hg : g.n = 1) (hχ : χ.n = 1)
    (hae : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) (v : RamanujanSelberg.Pl B) (hv : Unr v f.φ) : Unr v g.φ ↔ Unr v χ.φ :=
  (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw B B).2.2.2 f g χ v (sph_one hB.hk f hf) (sph_one hB.hk g hg) hχ hae hv

theorem twist_form (hB : Base) (f χ : RamanujanSelberg.Form B) (hf : f.n = 1) (hχ : χ.n = 1) :
    ∃ g : RamanujanSelberg.Form B, g.n = 1 ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ) := by
  obtain ⟨g, -, hgn, hg⟩ := (hB.tw B).1 f χ (sph_one hB.hk f hf) (sph_one hB.hk χ hχ) hχ
  exact ⟨g, hgn.trans hf, hg⟩

theorem dual_form (hB : Base) (f : RamanujanSelberg.Form B) (hf : f.n = 1) :
    ∃ g : RamanujanSelberg.Form B, g.n = 1 ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum f)) := by
  obtain ⟨g, -, hgn, hg⟩ := (hB.tw B).2.1 f (sph_one hB.hk f hf)
  exact ⟨g, hgn.trans hf, hg⟩
end gen

section pi
variable {F M M' : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field M'] [NumberField M']
  [Algebra F M] [Algebra F M']

def RestrictionsAgreeOnComponent (D : Dec F M M') (g : RamanujanSelberg.Form M) (g' : RamanujanSelberg.Form M') (i : Fin D.r) : Prop :=
  letI := D.a₁ i; letI := D.a₂ i; ∃ h h' : RamanujanSelberg.Form (D.M i), h.n = 1 ∧ h'.n = 1 ∧
    EqAtAlmostAllPlaces (cuspFormDatum h) (res (D.M i) (cuspFormDatum g)) ∧ EqAtAlmostAllPlaces (cuspFormDatum h') (res (D.M i) (cuspFormDatum g')) ∧ ArtinGalois.Pair.Near h h'

theorem pair_ind' (hM : Main) (hB : Base) (D : Dec F M M') (g : RamanujanSelberg.Form M) (g' : RamanujanSelberg.Form M')
    (hg : g.n = 1) (hg' : g'.n = 1) :
    Pair (ind F (cuspFormDatum g')) (ind F (cuspFormDatum g)) (∑ i, if RestrictionsAgreeOnComponent D g g' i then (1 : ℂ) else 0) := by
  refine pair_ind hM hB D g g' hg hg' _ fun i => ?_
  intro h h' hn hn' hh hh'
  constructor
  · intro hnear
    exact ⟨h, h', hn, hn', hh, hh', hnear⟩
  · rintro ⟨k, k', -, -, hk, hk', hkk⟩
    exact ae_trans (ae_trans hh (ae_symm hk)) (ae_trans hkk (ae_trans hk' (ae_symm hh')))

theorem not_near_l (hM : Main) (hB : Base) (D : Dec F M M') (G : RamanujanSelberg.Form M) (G' : RamanujanSelberg.Form M') (hG : G.n = 1)
    (hG' : G'.n = 1) (n : Fin D.r) {ℓ : ℕ} (hS : Spl ℓ (D.M n)) (Q : RamanujanSelberg.Pl M) (hQ : (ℓ : 𝓞 M) ∈ Q.asIdeal)
    (hram : ¬ Unr Q G.φ) (hunr : ∀ Q' : RamanujanSelberg.Pl M', (ℓ : 𝓞 M') ∈ Q'.asIdeal → Unr Q' G'.φ) :
    ¬ RestrictionsAgreeOnComponent D G G' n := by
  rintro ⟨h, h', hn, hn', hh, hh', hnear⟩
  obtain ⟨P, hP⟩ := (letI := D.a₁ n; exists_over (K := D.M n) Q)
  have hPℓ : (ℓ : 𝓞 (D.M n)) ∈ P.asIdeal := by
    letI := D.a₁ n
    exact (mem_under ℓ P).1 (hP ▸ hQ)
  have h1 : Unr P h.φ ↔ Unr Q G.φ := by
    letI := D.a₁ n
    obtain ⟨he, hf⟩ := spl_rel (A := M) hS P hPℓ
    have := unr_res hM hB.nearPar hB.hk G h hG hn hh P he hf
    rwa [hP] at this
  have h2 : Unr P h'.φ := by
    letI := D.a₂ n
    obtain ⟨he, hf⟩ := spl_rel (A := M') hS P hPℓ
    exact (unr_res hM hB.nearPar hB.hk G' h' hG' hn' hh' P he hf).2 (hunr _ ((mem_under ℓ P).2 hPℓ))
  exact hram (h1.1 ((near_unr hM hB.nearPar hB.hk h h' hn hn' hnear P).2 h2))

theorem not_near_r (hM : Main) (hB : Base) (D : Dec F M M') (G : RamanujanSelberg.Form M) (G' : RamanujanSelberg.Form M') (hG : G.n = 1)
    (hG' : G'.n = 1) (n : Fin D.r) {ℓ : ℕ} (hS : Spl ℓ (D.M n)) (Q : RamanujanSelberg.Pl M') (hQ : (ℓ : 𝓞 M') ∈ Q.asIdeal)
    (hram : ¬ Unr Q G'.φ) (hunr : ∀ Q' : RamanujanSelberg.Pl M, (ℓ : 𝓞 M) ∈ Q'.asIdeal → Unr Q' G.φ) :
    ¬ RestrictionsAgreeOnComponent D G G' n := by
  rintro ⟨h, h', hn, hn', hh, hh', hnear⟩
  obtain ⟨P, hP⟩ := (letI := D.a₂ n; exists_over (K := D.M n) Q)
  have hPℓ : (ℓ : 𝓞 (D.M n)) ∈ P.asIdeal := by
    letI := D.a₂ n
    exact (mem_under ℓ P).1 (hP ▸ hQ)
  have h1 : Unr P h'.φ ↔ Unr Q G'.φ := by
    letI := D.a₂ n
    obtain ⟨he, hf⟩ := spl_rel (A := M') hS P hPℓ
    have := unr_res hM hB.nearPar hB.hk G' h' hG' hn' hh' P he hf
    rwa [hP] at this
  have h2 : Unr P h.φ := by
    letI := D.a₁ n
    obtain ⟨he, hf⟩ := spl_rel (A := M) hS P hPℓ
    exact (unr_res hM hB.nearPar hB.hk G h hG hn hh P he hf).2 (hunr _ ((mem_under ℓ P).2 hPℓ))
  exact hram (h1.1 ((near_unr hM hB.nearPar hB.hk h h' hn hn' hnear P).1 h2))
end pi

section comp
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem under_ne (hM : Main) (D : Dec F K K) {c : Fin D.r} (hc : A1 D c ≠ A2 D c) {ℓ : ℕ} (hS : Spl ℓ (D.M c))
    (Q : RamanujanSelberg.Pl (D.M c)) (hQ : (ℓ : 𝓞 (D.M c)) ∈ Q.asIdeal) :
    (letI := D.a₁ c; Q.under (𝓞 K)) ≠ (letI := D.a₂ c; Q.under (𝓞 K)) := by
  intro heq
  have hSK : Spl ℓ K := by
    letI := D.a₁ c
    exact spl_down hS
  have hwℓ : (ℓ : 𝓞 K) ∈ (letI := D.a₁ c; Q.under (𝓞 K)).asIdeal := by
    letI := D.a₁ c
    exact (mem_under ℓ Q).2 hQ
  obtain ⟨he, hf⟩ := spl_rel (A := F) hSK _ hwℓ
  apply hc
  have e1 : (A1 D c).toAlgebra = D.a₁ c := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (A2 D c).toAlgebra = D.a₂ c := Algebra.algebra_ext _ _ fun _ => rfl
  refine diag_of_place hM (A1 D c) (A2 D c) (fun x => D.comm c x) _ Q he hf ?_ ?_
  · rw [e1]
  · rw [e2]
    exact heq.symm

theorem restrictionsAgreeOnComponent_self_iff (hM : Main) (hB : Base) (D : Dec F K K) (c₀ : Fin D.r) (hA : A1 D c₀ = A2 D c₀)
    (hu : ∀ c, A1 D c = A2 D c → c = c₀) {ℓ : ℕ} (hS : ∀ c, Spl ℓ (D.M c))
    (g : RamanujanSelberg.Form K) (hg : g.n = 1) (w : RamanujanSelberg.Pl K) (hwℓ : (ℓ : 𝓞 K) ∈ w.asIdeal) (hram : ¬ Unr w g.φ)
    (hunr : ∀ u : RamanujanSelberg.Pl K, (ℓ : 𝓞 K) ∈ u.asIdeal → u ≠ w → Unr u g.φ) (c : Fin D.r) :
    RestrictionsAgreeOnComponent D g g c ↔ c = c₀ := by
  constructor
  · rintro ⟨h, h', hn, hn', hh, hh', hnear⟩
    by_contra hne
    have hc : A1 D c ≠ A2 D c := fun e => hne (hu c e)
    obtain ⟨Q, hQ⟩ := (letI := D.a₁ c; exists_over (K := D.M c) w)
    have hQℓ : (ℓ : 𝓞 (D.M c)) ∈ Q.asIdeal := by
      letI := D.a₁ c
      exact (mem_under ℓ Q).1 (hQ ▸ hwℓ)
    have hne2 := under_ne hM D hc (hS c) Q hQℓ
    have h1 : Unr Q h.φ ↔ Unr w g.φ := by
      letI := D.a₁ c
      obtain ⟨he, hf⟩ := spl_rel (A := K) (hS c) Q hQℓ
      have := unr_res hM hB.nearPar hB.hk g h hg hn hh Q he hf
      rwa [hQ] at this
    have h2 : Unr Q h'.φ ↔ Unr (letI := D.a₂ c; Q.under (𝓞 K)) g.φ := by
      letI := D.a₂ c
      obtain ⟨he, hf⟩ := spl_rel (A := K) (hS c) Q hQℓ
      exact unr_res hM hB.nearPar hB.hk g h' hg hn' hh' Q he hf
    have hu2 : Unr (letI := D.a₂ c; Q.under (𝓞 K)) g.φ := by
      refine hunr _ ?_ fun e => hne2 (hQ.trans e.symm)
      letI := D.a₂ c
      exact (mem_under ℓ Q).2 hQℓ
    exact hram (h1.1 ((near_unr hM hB.nearPar hB.hk h h' hn hn' hnear Q).2 (h2.2 hu2)))
  · intro hc
    subst hc
    have hinst : D.a₁ c = D.a₂ c := Algebra.algebra_ext _ _ fun x => RingHom.congr_fun hA x
    obtain ⟨h, hn, hh⟩ := (letI := D.a₁ c; res_form (K := D.M c) hM hB.hk g hg)
    refine ⟨h, h, hn, hn, hh, ?_, ae_refl _⟩
    rw [← hinst]
    exact hh

theorem comp_form (hM : Main) (hB : Base) (D : Dec F K K) (c : Fin D.r) (x y : RamanujanSelberg.Form K) (hx : x.n = 1)
    (hy : y.n = 1) :
    ∃ G : RamanujanSelberg.Form (D.M c), G.n = 1 ∧ EqAtAlmostAllPlaces (cuspFormDatum G) (R1 D c (cuspFormDatum x) * R2 D c (cuspFormDatum y)) ∧
      ∀ Q : RamanujanSelberg.Pl (D.M c),
        (letI := D.a₁ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (letI := D.a₂ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (Unr (letI := D.a₁ c; Q.under (𝓞 K)) x.φ → (Unr Q G.φ ↔ Unr (letI := D.a₂ c; Q.under (𝓞 K)) y.φ)) ∧
        (Unr (letI := D.a₂ c; Q.under (𝓞 K)) y.φ → (Unr Q G.φ ↔ Unr (letI := D.a₁ c; Q.under (𝓞 K)) x.φ)) := by
  obtain ⟨f₁, hf₁, h₁⟩ := (letI := D.a₁ c; res_form (K := D.M c) hM hB.hk x hx)
  obtain ⟨f₂, hf₂, h₂⟩ := (letI := D.a₂ c; res_form (K := D.M c) hM hB.hk y hy)
  obtain ⟨G, hG, hGe⟩ := twist_form hB f₁ f₂ hf₁ hf₂
  refine ⟨G, hG, ae_trans hGe (ae_mul h₁ h₂), fun Q q1 q2 => ?_⟩
  have u1 : Unr Q f₁.φ ↔ Unr (letI := D.a₁ c; Q.under (𝓞 K)) x.φ := by
    letI := D.a₁ c
    exact unr_res hM hB.nearPar hB.hk x f₁ hx hf₁ h₁ Q q1.1 q1.2
  have u2 : Unr Q f₂.φ ↔ Unr (letI := D.a₂ c; Q.under (𝓞 K)) y.φ := by
    letI := D.a₂ c
    exact unr_res hM hB.nearPar hB.hk y f₂ hy hf₂ h₂ Q q2.1 q2.2
  have hGe' : EqAtAlmostAllPlaces (cuspFormDatum G) (cuspFormDatum f₂ * cuspFormDatum f₁) := by
    filter_upwards [hGe] with v hv m hm
    rw [hv m hm]
    simp only [Pi.mul_apply]
    ring
  exact ⟨fun hx' => (unr_prod hM hB f₁ G f₂ hf₁ hG hf₂ hGe Q (u1.2 hx')).trans u2,
    fun hy' => (unr_prod hM hB f₂ G f₁ hf₂ hG hf₁ hGe' Q (u2.2 hy')).trans u1⟩
end comp

end ArtinGaloisProofs.e_chars
