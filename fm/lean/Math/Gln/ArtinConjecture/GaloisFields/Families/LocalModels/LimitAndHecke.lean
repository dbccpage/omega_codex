import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.IsomorphismTransport
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalModelInverseLimit

section h
variable {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem chainHomotopic_trans {t t' t'' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d t' t'') :
    ChainHomotopic d t t'' := by
  obtain ⟨H, h0, hs⟩ := h1
  obtain ⟨K, k0, ks⟩ := h2
  refine ⟨fun i => H i + K i, ?_, fun i => ?_⟩
  · rw [Matrix.add_mul, ← h0, ← k0]; abel
  · rw [Matrix.mul_add, Matrix.add_mul,
      show t (i + 1) - t'' (i + 1) = (t (i + 1) - t' (i + 1)) + (t' (i + 1) - t'' (i + 1)) by abel, hs i, ks i]
    abel

theorem chainHomotopic_map {R' : Type} [CommRing R'] (f : R →+* R') {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : ChainHomotopic d t t') : ChainHomotopic (fun i => (d i).map f) (fun i => (t i).map f) (fun i => (t' i).map f) := by
  obtain ⟨H, h0, hs⟩ := h
  refine ⟨fun i => (H i).map f, ?_, fun i => ?_⟩
  · show (t 0).map f - (t' 0).map f = (H 0).map f * (d 0).map f
    rw [← Matrix.map_mul, ← h0]; ext a b; simp
  · show (t (i + 1)).map f - (t' (i + 1)).map f = (d i).map f * (H i).map f + (H (i + 1)).map f * (d (i + 1)).map f
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (⇑f) (map_add f), ← hs i]; ext a b; simp

end h

theorem chain_zero {R : Type} [CommRing R] {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) :
    IsChain d (0 : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) := fun i => by simp

theorem top (hL : LimitModelAtLevel) (hH : HeckeX) : MinimalModelInverseLimit := by
  unfold MinimalModelInverseLimit
  intro hc hof B D c W0 _ _ πU _ P t ht hS hR hm hLR
  obtain ⟨m, hm⟩ := hm
  have key := fun n => hL hc hof B D c W0 n (P n) (t n) (ht n) (hR n) m (hm n) (hLR n)
  choose rk d τ hdd hbnd hmin hch hrel hiso using key
  have key2 := fun n => hH B D c W0 n (rk n) (d n) (τ n) (hdd n) (hch n) (hrel n)
  choose opT hTc hTm hTa hT1 hTs hHT hTg hTi using key2
  let C : Cx D c (RamifiedHeckeFunction D c W0) :=
    { rk := rk, d := d, dd := hdd, bnd := ⟨m, fun n i hi => hbnd n i hi⟩, minimal := hmin,
      opT := opT, opT_isChain := hTc, opT_mul := hTm, opT_add := hTa, opT1 := hT1, opT_algebraMap := hTs,
      opH := fun n h => τ n (Sum.inr (Sum.inr (Sum.inl h))), opHc := fun n h => hch n _, operatorsCommuteHomotopic := hHT,
      opG := fun n g => if hg : GalK D g ∧ GalK D g⁻¹ then
        τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, hg⟩)))))) else 0,
      opGc := fun n g => by
        by_cases hg : GalK D g ∧ GalK D g⁻¹
        · rw [dif_pos hg]; exact hch n _
        · rw [dif_neg hg]; exact chain_zero _,
      opU := fun n w => if hw : D.LiesAbovePlaceSet₂ D.P w then τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨w, hw⟩)))) else 0,
      opU_isChain := fun n w => by
        by_cases hw : D.LiesAbovePlaceSet₂ D.P w
        · rw [dif_pos hw]; exact hch n _
        · rw [dif_neg hw]; exact chain_zero _,
      opL := fun n w pl j => if hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w then
        cond pl (if hj : j < B.b + 2 then τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨w, hw⟩, ⟨j, hj⟩)))))) else 0)
          (if hj : j < B.b + 1 then τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨w, hw⟩, ⟨j, hj⟩)))))))
            else 0) else 0,
      opLc := fun n w pl j => by
        by_cases hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w
        · rw [dif_pos hw]
          cases pl
          · show ArtinGalois.Fam.IsChain _ (if hj : j < B.b + 1 then _ else _)
            by_cases hj : j < B.b + 1
            · rw [dif_pos hj]; exact hch n _
            · rw [dif_neg hj]; exact chain_zero _
          · show ArtinGalois.Fam.IsChain _ (if hj : j < B.b + 2 then _ else _)
            by_cases hj : j < B.b + 2
            · rw [dif_pos hj]; exact hch n _
            · rw [dif_neg hj]; exact chain_zero _
        · rw [dif_neg hw]; exact chain_zero _ }
  refine ⟨C, fun n 𝔞 h𝔞 => ?_⟩
  obtain ⟨g, g', h1, h2, hcm, hop⟩ := hiso n ⟨𝔞, h𝔞⟩
  obtain ⟨c0, hc0⟩ := hS n ⟨𝔞, h𝔞⟩
  refine ⟨c0, fun cc hcc ψT ψI ψH ψU ψP ψM ψG e1 e2 e3 e4 e5 e6 e7 => ?_⟩
  refine matches_tr g g' h1 h2 hcm (t n ⟨𝔞, h𝔞⟩) (ht n ⟨𝔞, h𝔞⟩) _ _ ?_
    (hc0 cc hcc ψT ψI ψH ψU ψP ψM ψG e1 e2 e3 e4 e5 e6 e7)
  intro ω
  rcases ω with ⟨w, i⟩ | w | h | w | ⟨w, j⟩ | ⟨w, j⟩ | γ
  · exact ⟨_, _, rfl, chainHomotopic_trans (hop _) (chainHomotopic_symm (chainHomotopic_map (Ideal.Quotient.mk 𝔞) (hTg n w i)))⟩
  · exact ⟨_, _, rfl, chainHomotopic_trans (hop _) (chainHomotopic_symm (chainHomotopic_map (Ideal.Quotient.mk 𝔞) (hTi n w)))⟩
  · exact ⟨_, _, rfl, hop _⟩
  · refine ⟨_, _, rfl, ?_⟩
    have e : C.opU n w.1 = τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inl w)))) := dif_pos w.2
    rw [e]; exact hop _
  · refine ⟨_, _, rfl, ?_⟩
    have e : C.opL n w.1 true j.val = τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) := by
      show dite _ _ _ = _
      rw [dif_pos w.2]
      exact dif_pos j.2
    rw [e]; exact hop _
  · refine ⟨_, _, rfl, ?_⟩
    have e : C.opL n w.1 false j.val = τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))))) := by
      show dite _ _ _ = _
      rw [dif_pos w.2]
      exact dif_pos j.2
    rw [e]; exact hop _
  · refine ⟨_, _, rfl, ?_⟩
    have e : C.opG n γ.1 = τ n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))))) := dif_pos γ.2
    rw [e]; exact hop _

end ArtinGaloisProofs.LocalModelInverseLimit
