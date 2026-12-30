import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.QuotientFactorization

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F G Γ : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [Group G] [TopologicalSpace G] [T2Space G] [Group Γ] [TopologicalSpace Γ] [T2Space Γ]

theorem co_surf_tr {W N : Subgroup F} (hW : IsOpen (W : Set F)) {U : Subgroup G} {π : W →* Γ} {ψ : W →* U}
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (hQ : Quo W N π) (hSr : IsProPSurfacePresentation p h a b) (hψ : Quo W N ψ)
    (h2 : 2 ≤ h) : ∃ a' b' : Fin h → U, SurfSys p U h a' b' := by
  classical
  choose w hw using fun i => hQ.2.1 (a i : Γ)
  choose z hz using fun i => hQ.2.1 (b i : Γ)
  let πT : W →* (⊤ : Subgroup Γ) := π.codRestrict ⊤ (fun _ => trivial)
  have hπT : Continuous πT := hQ.1.subtype_mk _
  have hwa : ∀ i, πT (w i) = a i := fun i => Subtype.ext (hw i)
  have hzb : ∀ i, πT (z i) = b i := fun i => Subtype.ext (hz i)
  refine ⟨fun i => ψ (w i), fun i => ψ (z i), h2, ?_, ?_⟩
  · have hR : πT (List.ofFn fun i => w i * z i * (w i)⁻¹ * (z i)⁻¹).prod = 1 := by
      rw [map_list_prod, List.map_ofFn]
      have : (πT ∘ fun i => w i * z i * (w i)⁻¹ * (z i)⁻¹) = fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹ := by
        funext i; simp [hwa, hzb]
      rw [this]; exact hSr.1
    have hN : ((List.ofFn fun i => w i * z i * (w i)⁻¹ * (z i)⁻¹).prod : F) ∈ N := by
      rw [← hQ.2.2]
      have := congrArg Subtype.val hR
      exact this
    have h1 := (hψ.2.2 _).2 hN
    rw [map_list_prod, List.map_ofFn] at h1
    rw [← h1]; congr 1; congr 1; funext i; simp
  · intro P _ _ hP α β hαβ
    obtain ⟨tΓ, ⟨htl, hta, htb⟩, huniq⟩ := hSr.2 P hP α β hαβ
    obtain ⟨t', ht'l, ht'⟩ := co_fac hW hψ (tΓ.comp πT) (htl.comp_continuous hπT)
      (fun v hv => by
        have : πT v = 1 := Subtype.ext ((hQ.2.2 v).2 hv)
        simp [this])
    let tU : U →* P :=
      { toFun := fun u => t' ⟨u, trivial⟩
        map_one' := map_one t'
        map_mul' := fun u v => map_mul t' ⟨u, trivial⟩ ⟨v, trivial⟩ }
    have htU : ∀ v : W, tU (ψ v) = tΓ (πT v) := fun v => ht' v
    refine ⟨tU, ⟨ht'l.comp_continuous (continuous_id.subtype_mk _), fun i => ?_, fun i => ?_⟩, ?_⟩
    · rw [htU, hwa, hta]
    · rw [htU, hzb, htb]
    · rintro s ⟨hsl, hsa, hsb⟩
      obtain ⟨s', hs'l, hs'⟩ := co_fac hW hQ (s.comp ψ) (hsl.comp_continuous hψ.1)
        (fun v hv => by simp [(hψ.2.2 v).2 hv])
      have hs'a : ∀ i, s' (a i) = α i := fun i => by
        have := hs' (w i)
        rw [show (⟨π (w i), trivial⟩ : (⊤ : Subgroup Γ)) = a i from Subtype.ext (hw i)] at this
        rw [this]; exact hsa i
      have hs'b : ∀ i, s' (b i) = β i := fun i => by
        have := hs' (z i)
        rw [show (⟨π (z i), trivial⟩ : (⊤ : Subgroup Γ)) = b i from Subtype.ext (hz i)] at this
        rw [this]; exact hsb i
      have hst : s' = tΓ := huniq s' ⟨hs'l, hs'a, hs'b⟩
      ext u
      obtain ⟨v, rfl⟩ := hψ.2.1 u
      have := hs' v
      rw [hst] at this
      rw [htU]; exact this.symm

end

end
end AbsoluteGrothendieck.UniformWeights.Core
