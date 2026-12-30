import Gln.ArtinConjecture.GaloisFields.Topology.InvariantNets.SeparatedSetsFinite

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InvariantSeparatedNet
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]

theorem main (Z : Set E) (d : E → E → ℝ) (act : G →* (E ≃L[ℝ] E)) (hne : Z.Nonempty) (hcl : IsClosed Z)
    (hZ : ∀ γ, (act γ : E → E) '' Z = Z)
    (hsym : ∀ x ∈ Z, ∀ y ∈ Z, d x y = d y x ∧ 0 ≤ d x y) (hdiag : ∀ x ∈ Z, d x x = 0)
    (htri : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, d x z ≤ d x y + d y z)
    (hcont : ContinuousOn (fun p : E × E => d p.1 p.2) (Z ×ˢ Z))
    (hinv : ∀ γ, ∀ x ∈ Z, ∀ y ∈ Z, d (act γ x) (act γ y) = d x y)
    (hprop : ∀ K ⊆ Z, IsCompact K → {γ | ((act γ : E → E) '' K ∩ K).Nonempty}.Finite) :
    ∃ S ⊆ Z, S.Nonempty ∧ (∀ γ, (act γ : E → E) '' S = S) ∧ (∀ K : Set E, IsCompact K → (S ∩ K).Finite) ∧
      ∀ x ∈ Z, ∃ s ∈ S, d x s ≤ 2 := by
  let P : Set (Set E) := {T | T ⊆ Z ∧ ∀ t ∈ T, ∀ t' ∈ T, ∀ γ : G, d t (act γ t') < 1 → t = t'}
  have hP0 : (∅ : Set E) ∈ P := ⟨Set.empty_subset _, by simp⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hc _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs => (hcP hs).1
    · intro t ht t' ht' γ h
      obtain ⟨s1, hs1, ht1⟩ := ht
      obtain ⟨s2, hs2, ht2⟩ := ht'
      rcases hc.total hs1 hs2 with h12 | h21
      · exact (hcP hs2).2 t (h12 ht1) t' ht2 γ h
      · exact (hcP hs1).2 t ht1 t' (h21 ht2) γ h
  obtain ⟨T, -, hTmax⟩ := zorn_subset_nonempty P hchain ∅ hP0
  have hTP : T ∈ P := hTmax.1
  have hTm := hTmax.2
  obtain ⟨hTZ, hTsep⟩ := hTP
  let S : Set E := {y | ∃ γ : G, ∃ t ∈ T, act γ t = y}
  have hSZ : S ⊆ Z := by
    rintro y ⟨g, t, ht, rfl⟩; exact act_mem act hZ g (hTZ ht)
  have hdense : ∀ x ∈ Z, ∃ s ∈ S, d x s < 1 := by
    intro x hx
    by_contra hno
    push Not at hno
    have hins : insert x T ∈ P := by
      refine ⟨Set.insert_subset hx hTZ, ?_⟩
      intro t ht t' ht' γ h
      rcases Set.mem_insert_iff.1 ht with e1 | ht1 <;> rcases Set.mem_insert_iff.1 ht' with e2 | ht2
      · rw [e1, e2]
      · exfalso
        rw [e1] at h
        have := hno _ ⟨γ, t', ht2, rfl⟩
        linarith
      · exfalso
        rw [e2] at h
        have e : d (act γ⁻¹ t) x = d t (act γ x) := by
          have := hinv γ⁻¹ t (hTZ ht1) (act γ x) (act_mem act hZ γ hx)
          rwa [← act_mul, inv_mul_cancel, act_one] at this
        have hs := (hsym x hx (act γ⁻¹ t) (act_mem act hZ _ (hTZ ht1))).1
        have := hno _ ⟨γ⁻¹, t, ht1, rfl⟩
        linarith
      · exact hTsep t ht1 t' ht2 γ h
    have hxT : x ∈ T := hTm hins (Set.subset_insert x T) (Set.mem_insert x T)
    have := hno x ⟨1, x, hxT, act_one act x⟩
    rw [hdiag x hx] at this; linarith
  have hinvS : ∀ γ, (act γ : E → E) '' S = S := by
    intro γ; ext y; constructor
    · rintro ⟨z, ⟨g, t, ht, rfl⟩, rfl⟩
      exact ⟨γ * g, t, ht, act_mul act γ g t⟩
    · rintro ⟨g, t, ht, rfl⟩
      refine ⟨act (γ⁻¹ * g) t, ⟨γ⁻¹ * g, t, ht, rfl⟩, ?_⟩
      show act γ (act (γ⁻¹ * g) t) = act g t
      rw [← act_mul, mul_inv_cancel_left]
  have hlf : ∀ K : Set E, IsCompact K → (S ∩ K).Finite := by
    intro K hK
    have hK' : IsCompact (K ∩ Z) := hK.inter_right hcl
    let T0 : Set E := {t | t ∈ T ∧ ∃ γ : G, act γ t ∈ K ∩ Z}
    let g : E → G := fun t => if h : ∃ γ : G, act γ t ∈ K ∩ Z then h.choose else 1
    have hg : ∀ t ∈ T0, act (g t) t ∈ K ∩ Z := by
      intro t ht
      have h := ht.2
      simp only [g, dif_pos h]; exact h.choose_spec
    have key : ∀ t ∈ T0, ∀ t' ∈ T0, d (act (g t) t) (act (g t') t') < 1 → t = t' := by
      intro t ht t' ht' h
      apply hTsep t ht.1 t' ht'.1 ((g t)⁻¹ * g t')
      have e := hinv (g t) t (hTZ ht.1) (act ((g t)⁻¹ * g t') t') (act_mem act hZ _ (hTZ ht'.1))
      rw [← act_mul, mul_inv_cancel_left] at e
      rwa [← e]
    have hT0 : T0.Finite := by
      have hA : ((fun t => act (g t) t) '' T0).Finite := by
        apply sep_finite hK' Set.inter_subset_right hsym hdiag htri hcont
        · rintro _ ⟨t, ht, rfl⟩; exact hg t ht
        · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
          rw [key t ht t' ht' h]
      refine Set.Finite.of_finite_image hA ?_
      intro t ht t' ht' h
      have h' : act (g t) t = act (g t') t' := h
      apply key t ht t' ht'
      rw [← h', hdiag _ (Set.inter_subset_right (hg t ht))]; norm_num
    have horb : ∀ t ∈ T0, ((fun γ : G => act γ t) '' {γ | act γ t ∈ K ∩ Z}).Finite := by
      intro t ht
      apply Set.Finite.image
      have hL : IsCompact (insert t (K ∩ Z)) := hK'.insert t
      have hLZ : insert t (K ∩ Z) ⊆ Z := Set.insert_subset (hTZ ht.1) Set.inter_subset_right
      refine (hprop _ hLZ hL).subset ?_
      intro γ hγ
      exact ⟨act γ t, ⟨t, Set.mem_insert t _, rfl⟩, Set.mem_insert_of_mem t hγ⟩
    refine (hT0.biUnion horb).subset ?_
    rintro y ⟨⟨γ, t, ht, rfl⟩, hyK⟩
    have hy' : act γ t ∈ K ∩ Z := ⟨hyK, act_mem act hZ γ (hTZ ht)⟩
    exact Set.mem_biUnion (show t ∈ T0 from ⟨ht, γ, hy'⟩) ⟨γ, hy', rfl⟩
  refine ⟨S, hSZ, ?_, hinvS, hlf, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨s, hs, -⟩ := hdense x hx
    exact ⟨s, hs⟩
  · obtain ⟨s, hs, h⟩ := hdense x hx
    exact ⟨s, hs, by linarith⟩

end ArtinGaloisProofs.InvariantSeparatedNet
