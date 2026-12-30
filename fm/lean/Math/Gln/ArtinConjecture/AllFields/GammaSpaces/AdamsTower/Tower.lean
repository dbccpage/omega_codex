import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.LeftComplete
open CategoryTheory Limits Pretriangulated Triangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {T C : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

def Fib (t : TStructure C) {E M : C} (ε : E ⟶ M) (N : C) (k : ℤ) : Prop :=
  ∃ (K : C) (i : K ⟶ E) (δ : M ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i ε δ ∈ distTriang C ∧ t.IsLE K (-k) ∧ ∀ Z a, Van Z N a → Van Z K (a - k)

lemma Fib.iso {t : TStructure C} {E M N E' M' N' : C} {ε : E ⟶ M} {ε' : E' ⟶ M'} {k : ℤ} (h : Fib t ε N k) (e : E ≅ E') (m : M ≅ M')
    (n : N ≅ N') (w : ε ≫ m.hom = e.hom ≫ ε') : Fib t ε' N' k := by
  obtain ⟨K, i, δ, hT, hK, hv⟩ := h
  exact ⟨K, i ≫ e.hom, m.inv ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk (.mk i ε δ) (.mk (i ≫ e.hom) ε' (m.inv ≫ δ)) (Iso.refl _) e m (by simp) w (by simp)).symm, hK, fun Z a h => hv Z a (h.iso n.symm)⟩

structure Frame (t : TStructure C) (F : T ⥤ C) : Prop where
  prod (A : ℕ → T) : (∀ k, t.IsLE (F.obj (A k)) 0) → HasProduct A ∧ PreservesLimit (Discrete.functor A) F
  em (M : C) : t.IsLE M 0 → ∃ (E : T) (ε : F.obj E ⟶ M), Fib t ε M 1 ∧
    ∀ z, t.IsLE (F.obj z) 0 → Function.Bijective fun f : z ⟶ E => F.map f ≫ ε

lemma exists_flip {K E M : C} {i : K ⟶ E} {ρ : E ⟶ M} {δ} (h : Triangle.mk i ρ δ ∈ distTriang C) (h0 : δ = 0) :
    ∃ (σ : M ⟶ E) (π : E ⟶ K), σ ≫ ρ = 𝟙 M ∧ Triangle.mk σ π 0 ∈ distTriang C := by
  obtain ⟨e, -, he⟩ : ∃ e : E ≅ K ⊞ M, i ≫ e.hom = biprod.inl ∧ ρ = e.hom ≫ biprod.snd :=
    exists_iso_binaryBiproduct_of_distTriang _ h h0
  exact ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.fst, by simp [he], isomorphic_distinguished _ (binaryBiproductTriangle_distinguished M K) _
    (Triangle.isoMk _ _ (Iso.refl _) (e ≪≫ biprod.braiding K M) (Iso.refl _) (by apply biprod.hom_ext <;> simp) (by simp) (by simp))⟩

variable {t : TStructure C} {F : T ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] (h : Frame t F)
include h

lemma Frame.exists_prod (A : ℕ → T) (hA : ∀ k, t.IsLE (F.obj (A k)) 0) : ∃ (P : T) (π : ∀ k, P ⟶ A k),
    (∀ z (f : ∀ k, z ⟶ A k), ∃ g, ∀ k, g ≫ π k = f k) ∧ (∀ z (f g : z ⟶ P), (∀ k, f ≫ π k = g ≫ π k) → f = g) ∧
    (∀ z (f : ∀ k, z ⟶ F.obj (A k)), ∃ g, ∀ k, g ≫ F.map (π k) = f k) ∧
      ∀ z (f g : z ⟶ F.obj P), (∀ k, f ≫ F.map (π k) = g ≫ F.map (π k)) → f = g := by
  obtain ⟨_, _⟩ := h.prod A hA
  have l := isLimitOfHasProductOfPreservesLimit F A
  exact ⟨∏ᶜ A, Pi.π A, fun z f => ⟨Pi.lift f, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π f⟩, fun z => Pi.hom_ext,
    fun z f => ⟨l.lift (Fan.mk z f), fun k => l.fac (Fan.mk z f) ⟨k⟩⟩, fun z f g e => l.hom_ext fun k => e k.as⟩

lemma Frame.tower [F.ReflectsIsomorphisms] (A : ℕ → T) (hA : ∀ k, t.IsLE (F.obj (A k)) 0) (u : ∀ k, A (k + 1) ⟶ A k)
    (hu : ∀ k, F.map (u k) = 0) {z : T} (f : ∀ k, z ⟶ A k) :
    ((∀ k, f (k + 1) ≫ u k = f k) → f 0 = 0) ∧ ∃ x : ∀ k, z ⟶ A k, ∀ k, x k - x (k + 1) ≫ u k = f k := by
  obtain ⟨P, π, l, e, -, e'⟩ := h.exists_prod A hA
  obtain ⟨s, hs⟩ := l P fun k => π k - π (k + 1) ≫ u k
  obtain ⟨g, hg⟩ := l z f
  have : F.map s = 𝟙 _ := e' _ _ _ fun k => by rw [← F.map_comp, hs]; simp [hu]
  have : IsIso (F.map s) := by rw [this]; infer_instance
  have := isIso_of_reflects_iso s F
  refine ⟨fun hf => ?_, fun k => g ≫ inv s ≫ π k, fun k => ?_⟩
  · rw [← hg, zero_of_comp_mono (g := g) s (e _ _ _ fun k => by simp [hs, hg, reassoc_of% hg, hf]), CompatibilityTheory.CategoryTheory.Limits.zero_comp]
  · simp only [Category.assoc, ← Preadditive.comp_sub, ← hs, IsIso.inv_hom_id_assoc, hg]

lemma Frame.exists_lim (A : ℕ → T) (hA : ∀ k, t.IsLE (F.obj (A k)) 0) (u : ∀ k, A (k + 1) ⟶ A k) {M : C} (ρ : ∀ k, F.obj (A k) ⟶ M)
    (σ : ∀ k, M ⟶ F.obj (A k)) (h1 : ∀ k, σ k ≫ ρ k = 𝟙 M) (hu : ∀ k, F.map (u k) = ρ (k + 1) ≫ σ k) :
    ∃ X, Nonempty (F.obj X ≅ M) := by
  obtain ⟨P, π, l, -, l', e'⟩ := h.exists_prod A hA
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
  refine ⟨X, ⟨F.map i ≫ F.map (π 0) ≫ ρ 0, ψ, (cancel_mono (F.map i)).1 (e' _ _ _ fun k => ?_), ?_⟩⟩
  · rw [Category.assoc _ ψ, ← hψ, Category.assoc _ c, hc, Category.id_comp, h2 k, ← h3 (k + 1)]
    simp
  · rw [← Category.assoc, ← hψ, reassoc_of% hc, h1]

variable [IsTriangulated C]

lemma Frame.step {P : T} {M N : C} {σ : M ⟶ F.obj P} {π : F.obj P ⟶ N} {δ} (hT : Triangle.mk σ π δ ∈ distTriang C)
    (hP : t.IsLE (F.obj P) 0) (hN : t.IsLE N 0) : ∃ (P' E : T) (u : P' ⟶ P) (η : P ⟶ E) (w : _) (ε : F.obj E ⟶ N) (ρ : F.obj P' ⟶ M),
      Triangle.mk u η w ∈ distTriang T ∧ F.map η ≫ ε = π ∧ F.map u = ρ ≫ σ ∧ Fib t ρ N 0 ∧
        ∀ z, t.IsLE (F.obj z) 0 → Function.Bijective fun f : z ⟶ E => F.map f ≫ ε := by
  obtain ⟨E, ε, ⟨K, i, d, hK, hle, hv⟩, hb⟩ := h.em N hN
  obtain ⟨η, hη⟩ : ∃ η, F.map η ≫ ε = π := (hb P hP).2 π
  obtain ⟨P', u, w, hu⟩ := distinguished_cocone_triangle₁ η
  have O := someOctahedron' hη (F.map_distinguished _ hu) hK hT
  exact ⟨P', E, u, η, w, ε, O.m₁, hu, hη, O.comm₁.symm, ⟨_, _, _, inv_rot_of_distTriang _ O.mem, t.isLE_shift K (-1) (-1) _,
    fun Z a h => (hv Z a h).shift _ _ (by omega)⟩, hb⟩

lemma Frame.step₀ (P : T) (hP : t.IsLE (F.obj P) 0) : ∃ (P' E : T) (u : P' ⟶ P) (η : P ⟶ E) (w : _) (ε : F.obj E ⟶ F.obj P),
    Triangle.mk u η w ∈ distTriang T ∧ F.map η ≫ ε = 𝟙 _ ∧ F.map u = 0 ∧ t.IsLE (F.obj P') 0 ∧
      (∀ Z a, Van Z (F.obj P) a → Van Z (F.obj P') a) ∧ ∀ z, t.IsLE (F.obj z) 0 → Function.Bijective fun f : z ⟶ E => F.map f ≫ ε := by
  obtain ⟨P', E, u, η, w, ε, ρ, hT, hη, hu, ⟨K, i, d, hK, hle, hv⟩, hb⟩ := h.step (contractible_distinguished₁ (F.obj P)) hP hP
  have : IsIso i := (Triangle.isZero₃_iff_isIso₁ _ hK).1 (isZero_zero C)
  exact ⟨P', E, u, η, w, ε, hT, hη, by simpa using hu, t.isLE_of_iso (asIso i) (-0),
    fun Z a h => by simpa using (hv Z a h).iso (asIso i), hb⟩

theorem Frame.exists_obj (M : C) (hM : t.IsLE M 0) (hv : Van M M 2) : ∃ X, Nonempty (F.obj X ≅ M) := by
  let S := {x : Σ P, F.obj P ⟶ M // ∃ (K : C) (i : K ⟶ _) (δ : _), Triangle.mk i x.2 δ ∈ distTriang C ∧ t.IsLE K 0 ∧ Van M K 1}
  have le (x : S) : t.IsLE (F.obj x.1.1) 0 := by
    obtain ⟨K, i, δ, hT, hK, -⟩ := x.2
    exact t.isLE₂ _ hT 0 hK hM
  obtain ⟨E, ε, ⟨K, i, d, hK, hle, hv'⟩, -⟩ := h.em M hM
  obtain ⟨x, -, hx⟩ := exists_seq (S := fun _ => S) (fun _ x y => ∃ u σ, σ ≫ x.1.2 = 𝟙 M ∧ F.map u = y.1.2 ≫ σ) (fun _ x => by
    obtain ⟨K, i, δ, hT, hK, hv⟩ := x.2
    obtain ⟨σ, π, h1, hT'⟩ := exists_flip hT (hv 1 le_rfl _)
    obtain ⟨P', -, u, -, -, -, ρ, -, -, hu, ⟨K', i', d, hK', hle, hv'⟩, -⟩ := h.step hT' (le x) hK
    exact ⟨⟨⟨P', ρ⟩, K', i', d, hK', hle, hv' M 1 hv⟩, u, σ, h1, hu⟩) ⟨⟨E, ε⟩, K, i, d, hK, t.isLE_of_le K (-1) 0, hv' M 2 hv⟩
  choose u σ h1 hu using hx
  exact h.exists_lim (fun k => (x k).1.1) (fun k => le _) u (fun k => (x k).1.2) σ h1 hu

variable [F.ReflectsIsomorphisms]

theorem Frame.eq_zero {z y : T} (hz : t.IsLE (F.obj z) 0) (hy : t.IsLE (F.obj y) 0) (hv : Van (F.obj z) (F.obj y) 0) (f : z ⟶ y) :
    f = 0 := by
  obtain ⟨x, h0, hx⟩ := exists_seq (S := fun _ => Σ y : {y // t.IsLE (F.obj y) 0 ∧ Van (F.obj z) (F.obj y) 0}, z ⟶ y.1)
    (fun _ x y => ∃ u, F.map u = 0 ∧ y.2 ≫ u = x.2) (by
      rintro - ⟨⟨y, hy, hv⟩, f⟩
      obtain ⟨y', E, u, η, w, ε, hT, -, hu, hle, hv', hb⟩ := h.step₀ y hy
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f ((hb z hz).1 ((hv.eq_zero _).trans (hv.eq_zero _).symm))
      exact ⟨⟨⟨y', hle, hv' _ _ hv⟩, g⟩, u, hu, hg.symm⟩) ⟨⟨y, hy, hv⟩, f⟩
  choose u hu hf using hx
  have := (h.tower (fun k => (x k).1.1) (fun k => (x k).1.2.1) u hu fun k => (x k).2).1 hf
  beta_reduce at this
  rwa [h0] at this

theorem Frame.exists_map {s x y : T} (hs : t.IsLE (F.obj s) 0) (hx : t.IsLE (F.obj x) 0) (hy : t.IsLE (F.obj y) 0) (a : s ⟶ x)
    (surj : ∀ n : ℤ, 0 ≤ n → ∀ ψ : F.obj s ⟶ (F.obj y)⟦n⟧, ∃ φ, F.map a ≫ φ = ψ)
    (inj : ∀ n : ℤ, 1 ≤ n → ∀ φ : F.obj x ⟶ (F.obj y)⟦n⟧, F.map a ≫ φ = 0 → φ = 0)
    (φ : F.obj x ⟶ F.obj y) (g : s ⟶ y) (hg : F.map g = F.map a ≫ φ) : ∃ f, F.map f = φ := by
  have le (M : C) (_ : t.IsLE M 0) : t.IsLE (M⟦(1 : ℤ)⟧) 0 := have := t.isLE_of_le M 0 1; t.isLE_shift M 1 1 0
  obtain ⟨z, b, c, hA⟩ := distinguished_cocone_triangle a
  have hA' := F.map_distinguished _ hA
  have hv : Van (F.obj z) (F.obj y) 1 := fun n hn χ => by
    have h0 : F.map a ≫ F.map b = 0 := comp_distTriang_mor_zero₁₂ _ hA'
    obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₃ _ hA' χ (inj n hn (F.map b ≫ χ) (by rw [reassoc_of% h0, zero_comp]))
    have e : (F.obj y)⟦n⟧ ≅ ((F.obj y)⟦n - 1⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app _
    obtain ⟨ψ', hψ⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (ψ ≫ e.hom)
    obtain ⟨φ, rfl⟩ := surj _ (by omega) ψ'
    refine zero_of_comp_mono e.hom ?_
    rw [Category.assoc, ← hψ, Functor.map_comp]
    exact (comp_distTriang_mor_zero₃₁_assoc _ hA' _).trans zero_comp
  obtain ⟨y', E, u, η, w, ε, hT, hη, -, hle, hv', hb⟩ := h.step₀ y hy
  obtain ⟨f, hf⟩ : ∃ f, F.map f ≫ ε = φ := (hb x hx).2 φ
  have h1 : a ≫ f = g ≫ η := (hb s hs).1 (by simp [hf, hη, hg])
  have h2 : η ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ hT
  obtain ⟨o, ho⟩ : ∃ o, f ≫ w = b ≫ o := Triangle.yoneda_exact₂ _ hA (f ≫ w) (show a ≫ f ≫ w = 0 by rw [reassoc_of% h1, h2, comp_zero])
  have e : (F.obj y')⟦(1 : ℤ)⟧ ≅ F.obj (y'⟦(1 : ℤ)⟧) := ((F.commShiftIso (1 : ℤ)).app y').symm
  have := le _ hle
  rw [h.eq_zero (z := z) (t.isLE₂ _ (rot_of_distTriang _ hA') 0 hx (le _ hs)) (t.isLE_of_iso e 0)
    (((hv' _ _ hv).shift 1 0 le_rfl).iso e) o, comp_zero] at ho
  obtain ⟨k, rfl⟩ : ∃ k : x ⟶ y, f = k ≫ η := Triangle.coyoneda_exact₃ _ hT f ho
  exact ⟨k, by simpa [hη] using hf⟩

end ArtinAllFields.GammaSpaceModel.AdamsTower
