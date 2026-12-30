import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Statement
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KeptTermsContourShift
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem int_reindex {J : Type} [Fintype J] {m : ℕ} (e : J ≃ Fin m) (s : Fin m → Set ℝ) (F : (J → ℝ) → ℂ) :
    ∫ t in Set.univ.pi (fun a : J => s (e a)), F t = ∫ u in Set.univ.pi s, F (fun a => u (e a)) := by
  have hφ := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  rw [← hφ.setIntegral_preimage_emb (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)).measurableEmbedding]
  have h1 : ∀ u : Fin m → ℝ, (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)) u = fun a => u (e a) := by
    intro u
    rfl
  have hset : (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)) ⁻¹' (Set.univ.pi fun a : J => s (e a)) =
      Set.univ.pi s := by
    ext u
    rw [Set.mem_preimage, h1]
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j => by simpa using h (e.symm j), fun h a => h (e a)⟩
  rw [hset]
  rfl

theorem int_reindex_const {J : Type} [Fintype J] {m : ℕ} (e : J ≃ Fin m) (A : Set ℝ) (F : (J → ℝ) → ℂ) :
    ∫ t in Set.univ.pi (fun _ : J => A), F t = ∫ u in Set.univ.pi (fun _ : Fin m => A), F (fun a => u (e a)) :=
  int_reindex e (fun _ => A) F

theorem nu_term (Φ : List (Ptc B) → ℂ) (hΦ : ∀ l l', l.Perm l' → Φ l = Φ l') {m : ℕ} (π : Fin m → B.Form) :
    ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹ *
      ∫ t in Set.univ.pi fun _ : Fin m => Set.Icc (-3 * W.H c i) (3 * W.H c i),
        (∏ a, ∏ b, if a < b then W.pf 0 (π a, (W.ι i : ℂ) + t a * I) (π b, (W.ι i : ℂ) + t b * I) else 1) *
        (∏ a, W.ω i (π a) ((W.ι i : ℂ) + t a * I) * W.χ c i ((W.ι i : ℂ) + t a * I)) *
          Φ (List.ofFn fun a => (π a, (W.ι i : ℂ) + t a * I)) =
      ((m.factorial : ℂ))⁻¹ * Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π ∅ (fun _ => none) := by
  have hk : ∀ a : {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none},
      kindOf W c i π (fun _ => none) a = Sum.inl (π a.1) := by
    intro a
    unfold kindOf
    rw [dif_neg]
    simp
  unfold Ist
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl) :
    {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m), Fintype.card_fin]
  simp only [hk]
  simp only [rng, Finset.notMem_empty, if_false, add_zero]
  rw [int_reindex_const (Equiv.subtypeUnivEquiv (fun _ => rfl) :
    {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m)]
  rw [mul_inv, mul_assoc]
  congr 2
  congr 1
  funext u
  simp only [Equiv.subtypeUnivEquiv_apply]
  have hpf : ∀ (x y : B.Form) (s s' : ℂ), pfG W 0 (Sum.inl x, s) (Sum.inl y, s') = W.pf 0 (x, s) (y, s') := by
    intro x y s s'
    simp [pfG, kindPointMembers]
  have hwt : ∀ (x : B.Form) (s : ℂ), wt W c i (Sum.inl x, s) = W.ω i x s * W.χ c i s := fun _ _ => rfl
  simp only [hpf, hwt]
  congr 1
  · congr 1
    · refine (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => rfl) :
        {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m) _ _ (fun a => ?_)).symm
      refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => rfl) :
        {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m) _ _ (fun b => ?_)
      exact if_congr Iff.rfl rfl rfl
    · exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => rfl) :
        {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m) _ _ (fun a => rfl)).symm
  · apply hΦ
    have hfm : ∀ (g : {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} → ℂ)
        (l : List {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none}),
        List.flatMap kindPointMembers (List.map (fun a => ((Sum.inl (π a.1) : Kind B), g a)) l) = List.map (fun a => (π a.1, g a)) l := by
      intro g l
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
    rw [hfm, ← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.sort_eq, ← Fin.univ_val_map]
    rw [← Multiset.map_univ_val_equiv (Equiv.subtypeUnivEquiv (fun _ => rfl) :
        {a : Fin m // (fun _ : Fin m => (none : Option (Fin m))) a = none} ≃ Fin m), Multiset.map_map]
    rfl

theorem cfg_fin {M : Set B.Form} (hCh : Choice W c i M) (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (mt : Fin m → Option (Fin m)) (hmt : Matching W c i M π mt) :
    cfg W c i M (kindOf W c i π mt) Φ = Ist W c i Φ π (Finset.univ.filter (π · ∈ M)) mt := by
  have hpt : ∀ (a : {a // mt a = none}) (t : ℝ), pt W i M (kindOf W c i π mt a) t =
      (kindOf W c i π mt a, ((W.ι i + (if a.1 ∈ Finset.univ.filter (π · ∈ M) then dl W i else 0) : ℝ) : ℂ) + t * I) := by
    intro a t
    unfold pt kindOf
    by_cases h : ∃ x : Fin m × ℂ, mt x.1 = some a.1 ∧ Couple W c i (π a.1) (π x.1) x.2
    · have hna : π a.1 ∉ M := by
        obtain ⟨x, hx1, hx2⟩ := h
        exact fun hin => (hCh.1 _ _ _ hx2).1 hin (hmt.1 a.1 x.1 hx1).1
      rw [dif_pos h]
      simp [hna]
    · rw [dif_neg h]
      simp [dl]
  unfold cfg Ist
  simp only [hpt]

end ArtinGaloisProofs.KeptTermsContourShift
