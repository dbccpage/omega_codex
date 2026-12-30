import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Main
open CategoryTheory Limits Pretriangulated Triangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower

section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {T C : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

lemma van_cone {A : Triangle C} (hA : A ∈ distTriang C) (N : C) (k : ℤ)
    (surj : ∀ n : ℤ, k - 1 ≤ n → ∀ ψ : _ ⟶ N⟦n⟧, ∃ φ, A.mor₁ ≫ φ = ψ)
    (inj : ∀ n : ℤ, k ≤ n → ∀ φ : _ ⟶ N⟦n⟧, A.mor₁ ≫ φ = 0 → φ = 0) : Van A.obj₃ N k := fun n hn χ => by
  obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₃ _ hA χ (inj n hn _ (by rw [comp_distTriang_mor_zero₁₂_assoc _ hA, zero_comp]))
  have e : N⟦n⟧ ≅ (N⟦n - 1⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app _
  obtain ⟨ψ', hψ⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (ψ ≫ e.hom)
  obtain ⟨φ, rfl⟩ := surj _ (by omega) ψ'
  refine zero_of_comp_mono e.hom ?_
  rw [Category.assoc, ← hψ, Functor.map_comp, comp_distTriang_mor_zero₃₁_assoc _ hA, zero_comp]

lemma exists_flip_under {K E M X Z : C} {i : K ⟶ E} {ρ : E ⟶ M} {δ} (h : Triangle.mk i ρ δ ∈ distTriang C) {φ : X ⟶ M} {b : M ⟶ Z} {c}
    (hA : Triangle.mk φ b c ∈ distTriang C) (hv : Van Z K 1) (f : X ⟶ E) (hf : f ≫ ρ = φ) :
    ∃ (σ : M ⟶ E) (π : E ⟶ K), σ ≫ ρ = 𝟙 M ∧ φ ≫ σ = f ∧ Triangle.mk σ π 0 ∈ distTriang C := by
  have h12 : i ≫ ρ = 0 := comp_distTriang_mor_zero₁₂ _ h
  have h23 : ρ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ h
  obtain ⟨o, ho⟩ : ∃ o, δ = b ≫ o := Triangle.yoneda_exact₂ _ hA δ (show φ ≫ δ = 0 by simp [← hf, h23])
  obtain ⟨σ, π, h1, hT⟩ := exists_flip h (by rw [ho, hv 1 le_rfl o, comp_zero])
  obtain ⟨k, hk⟩ : ∃ k, f - φ ≫ σ = k ≫ i := Triangle.coyoneda_exact₂ _ h (f - φ ≫ σ) (show _ ≫ ρ = 0 by simp [h1, hf])
  obtain ⟨l, hl⟩ : ∃ l, k⟦(1 : ℤ)⟧' = (-φ⟦(1 : ℤ)⟧') ≫ l := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hA) _ (hv 1 le_rfl _)
  obtain ⟨l, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective l
  obtain rfl : k = -(φ ≫ l) := (shiftFunctor C (1 : ℤ)).map_injective (by simp [hl])
  obtain ⟨θ, hθ⟩ : ∃ θ : E ≅ E, θ.inv = 𝟙 E - ρ ≫ l ≫ i :=
    ⟨⟨𝟙 E + ρ ≫ l ≫ i, 𝟙 E - ρ ≫ l ≫ i, by simp [reassoc_of% h12], by simp [reassoc_of% h12]⟩, rfl⟩
  refine ⟨σ ≫ θ.inv, θ.hom ≫ π, by simp [hθ, h12, h1], ?_,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) θ (Iso.refl _) (by simp) (by simp) (by simp))⟩
  rw [sub_eq_iff_eq_add'.1 hk]
  simp [hθ, reassoc_of% h1, sub_eq_add_neg]

variable {t : TStructure C} {F : T ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] (h : Frame t F)
include h

lemma Frame.exists_lim_under (A : ℕ → T) (hA : ∀ k, t.IsLE (F.obj (A k)) 0) (u : ∀ k, A (k + 1) ⟶ A k) {M : C} (ρ : ∀ k, F.obj (A k) ⟶ M)
    (σ : ∀ k, M ⟶ F.obj (A k)) (h1 : ∀ k, σ k ≫ ρ k = 𝟙 M) (hu : ∀ k, F.map (u k) = ρ (k + 1) ≫ σ k)
    {z : T} (f : ∀ k, z ⟶ A k) (hf : ∀ k, f (k + 1) ≫ u k = f k) :
    ∃ (X : T) (g : z ⟶ X) (e : F.obj X ≅ M), F.map g ≫ e.hom = F.map (f 0) ≫ ρ 0 := by
  obtain ⟨P, π, l, e, l', e'⟩ := h.exists_prod A hA
  obtain ⟨s, hs⟩ := l P fun k => π k - π (k + 1) ≫ u k
  have hs' (k : ℕ) : F.map s ≫ F.map (π k) = F.map (π k) - F.map (π (k + 1)) ≫ ρ (k + 1) ≫ σ k := by
    rw [← F.map_comp, hs]; simp [hu]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → (F.obj P ⟶ M), ∀ k, S (k + 1) = S k + F.map (π (k + 1)) ≫ ρ (k + 1) :=
    ⟨fun k => Nat.rec 0 (fun k x => x + F.map (π (k + 1)) ≫ ρ (k + 1)) k, fun _ => rfl⟩
  obtain ⟨r, hr⟩ := l' _ fun k => F.map (π k) - S k ≫ σ k
  have hrs : r ≫ F.map s = 𝟙 _ := e' _ _ _ fun k => by simp [hs', hr, reassoc_of% hr, reassoc_of% h1, hS]
  obtain ⟨X, i, δ, hT⟩ := distinguished_cocone_triangle₁ s
  have hT' := F.map_distinguished _ hT
  have : Mono (F.map i) := Triangle.mono₁ _ hT' (Triangle.mor₃_eq_zero_of_epi₂ _ hT' (epi_of_epi_fac hrs))
  have h0 : F.map i ≫ F.map s = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  obtain ⟨c, hc⟩ := l' M σ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : M ⟶ F.obj X, c = ψ ≫ F.map i := Triangle.coyoneda_exact₂ _ hT' c
    (show c ≫ F.map s = 0 from e' _ _ _ fun k => by simp [hs', hc, reassoc_of% hc, reassoc_of% h1])
  have h2 (k : ℕ) : F.map i ≫ F.map (π k) = F.map i ≫ F.map (π (k + 1)) ≫ ρ (k + 1) ≫ σ k := by
    rw [← sub_eq_zero, ← Preadditive.comp_sub, ← hs', reassoc_of% h0, zero_comp]
  have h3 (k : ℕ) : F.map i ≫ F.map (π k) ≫ ρ k = F.map i ≫ F.map (π 0) ≫ ρ 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, reassoc_of% (h2 k), h1, Category.comp_id]
  obtain ⟨g, hg⟩ := l z f
  obtain ⟨g, rfl⟩ : ∃ g' : z ⟶ X, g = g' ≫ i := Triangle.coyoneda_exact₂ _ hT g
    (show g ≫ s = 0 from e _ _ _ fun k => by simp [hs, hg, reassoc_of% hg, hf])
  refine ⟨X, g, ⟨F.map i ≫ F.map (π 0) ≫ ρ 0, ψ, (cancel_mono (F.map i)).1 (e' _ _ _ fun k => ?_), ?_⟩, by simp [← hg]⟩
  · rw [Category.assoc _ ψ, ← hψ, Category.assoc _ c, hc, Category.id_comp, h2 k, ← h3 (k + 1)]
    simp
  · rw [← Category.assoc, ← hψ, reassoc_of% hc, h1]

theorem Frame.exists_under [IsTriangulated C] {z : T} {M : C} (hz : t.IsLE (F.obj z) 0) (hM : t.IsLE M 0) (φ : F.obj z ⟶ M)
    (surj : ∀ n : ℤ, 1 ≤ n → ∀ ψ : _ ⟶ M⟦n⟧, ∃ χ, φ ≫ χ = ψ) (inj : ∀ n : ℤ, 2 ≤ n → ∀ χ : _ ⟶ M⟦n⟧, φ ≫ χ = 0 → χ = 0) :
    ∃ (X : T) (g : z ⟶ X) (e : F.obj X ≅ M), F.map g ≫ e.hom = φ := by
  obtain ⟨Z, b, c, hA⟩ := distinguished_cocone_triangle φ
  have hv : Van Z M 2 := van_cone hA M 2 surj inj
  let S := {x : Σ P, (z ⟶ P) × (F.obj P ⟶ M) // F.map x.2.1 ≫ x.2.2 = φ ∧
    ∃ (K : C) (i : K ⟶ _) (δ : _), Triangle.mk i x.2.2 δ ∈ distTriang C ∧ t.IsLE K 0 ∧ Van Z K 1}
  have le (x : S) : t.IsLE (F.obj x.1.1) 0 := by
    obtain ⟨K, i, δ, hT, hK, -⟩ := x.2.2
    exact t.isLE₂ _ hT 0 hK hM
  obtain ⟨E, ε, ⟨K, i, d, hK, hle, hv'⟩, hb⟩ := h.em M hM
  obtain ⟨f, hf⟩ := (hb z hz).2 φ
  obtain ⟨x, -, hx⟩ := exists_seq (S := fun _ => S)
    (fun _ x y => ∃ u σ, σ ≫ x.1.2.2 = 𝟙 M ∧ F.map u = y.1.2.2 ≫ σ ∧ y.1.2.1 ≫ u = x.1.2.1) (fun _ x => by
      obtain ⟨hx, K, i, δ, hT, hK, hv⟩ := x.2
      obtain ⟨σ, π, h1, h2, hT'⟩ := exists_flip_under hT hA hv _ hx
      obtain ⟨P', E, u, η, w, ε, ρ, hU, hη, hu, ⟨K', i', d, hK', hle, hv'⟩, hb⟩ := h.step hT' (le x) hK
      have h3 : σ ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      obtain ⟨g, hg⟩ : ∃ g : z ⟶ P', x.1.2.1 = g ≫ u := Triangle.coyoneda_exact₂ _ hU x.1.2.1
        (show x.1.2.1 ≫ η = 0 from (hb z hz).1 (by simp [hη, ← h2, h3]))
      exact ⟨⟨⟨P', g, ρ⟩, by simpa [hg, hu, h1] using hx, K', i', d, hK', hle, hv' Z 1 hv⟩, u, σ, h1, hu, hg.symm⟩)
    ⟨⟨E, f, ε⟩, hf, K, i, d, hK, t.isLE_of_le K (-1) 0, hv' Z 2 hv⟩
  choose u σ h1 hu hf using hx
  obtain ⟨X, g, e, he⟩ := h.exists_lim_under (fun k => (x k).1.1) (fun k => le _) u (fun k => (x k).1.2.2) σ h1 hu (fun k => (x k).1.2.1) hf
  exact ⟨X, g, e, he.trans (x 0).2.1⟩
end

theorem exists_under {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {X : I ⥤ GSp} {M : D (ZMod p) I} [M.IsLE 0]
    (φ : (chD (ZMod p) I).obj X ⟶ M) (surj : ∀ n : ℤ, 1 ≤ n → ∀ ψ : _ ⟶ M⟦n⟧, ∃ χ, φ ≫ χ = ψ)
    (inj : ∀ n : ℤ, 2 ≤ n → ∀ χ : _ ⟶ M⟦n⟧, φ ≫ χ = 0 → χ = 0) :
    ∃ (Y : I ⥤ GSp) (e : M ≅ (chD (ZMod p) I).obj Y), Spherical X Y (φ ≫ e.hom) := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨e, he⟩ := exists_chIso S
  obtain ⟨P, g, u, hg⟩ := (frame S).exists_under (isLE_ι S X) ‹M.IsLE 0› ((e X).hom ≫ φ)
    (fun n hn ψ => (surj n hn ((e X).inv ≫ ψ)).imp fun χ h => by simp [h]) fun n hn χ h => inj n hn χ (by simpa using h)
  obtain ⟨Y, ⟨v : S.ι.obj ((toHo p I).obj Y) ≅ P⟩⟩ := (S.connective P).1 (DerivedCategory.TStructure.t.isLE_of_iso u.symm 0)
  obtain ⟨f, hf⟩ := S.ι.map_surjective (g ≫ v.inv)
  refine ⟨Y, u.symm ≪≫ S.ch.mapIso v.symm ≪≫ e Y, (spherical_iff _).2 ⟨f, (cancel_epi (e X).hom).1 ?_⟩⟩
  rw [← he, hf, ← reassoc_of% hg]
  simp

end ArtinAllFields.GammaSpaceModel.AdamsTower
