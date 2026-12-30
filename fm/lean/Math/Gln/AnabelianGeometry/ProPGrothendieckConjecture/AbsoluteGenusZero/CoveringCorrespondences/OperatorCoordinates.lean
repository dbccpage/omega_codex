import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial
section
variable {k K A : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup A] [Module K A] [Module k A] [IsScalarTower k K A]

omit [Algebra k K] [IsScalarTower k K A] in
theorem s4_coord (L : Submodule k A)
    (hL : ∀ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ L) → LinearIndependent k x → LinearIndependent K x) :
    ∃ (ι : Type) (b : Basis ι k L) (U : A →ₗ[K] (ι →₀ K)), ∀ c, U (Finsupp.linearCombination K (fun i => (b i : A)) c) = c := by
  let b := Basis.ofVectorSpace k L
  have h0 : LinearIndependent k (fun i => (b i : A)) := b.linearIndependent.map' L.subtype L.ker_subtype
  have h1 : LinearIndependent K (fun i => (b i : A)) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    rw [← linearIndependent_equiv s.equivFin.symm]
    exact hL _ _ (fun i => (b _).2) (h0.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
  obtain ⟨U, hU⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h1)
  exact ⟨_, b, U, fun c => LinearMap.congr_fun hU c⟩

theorem s4_ext {B : Type} [AddCommGroup B] [Module K B] [Module k B] [IsScalarTower k K B] (L : Submodule k A)
    (hL : ∀ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ L) → LinearIndependent k x → LinearIndependent K x)
    (u : A →ₗ[k] B) : ∃ v : A →ₗ[K] B, ∀ x ∈ L, v x = u x := by
  obtain ⟨ι, b, U, hU⟩ := s4_coord L hL
  refine ⟨Finsupp.linearCombination K (fun i => u (b i)) ∘ₗ U, fun x hx => ?_⟩
  have : ((Finsupp.linearCombination K (fun i => u (b i)) ∘ₗ U).restrictScalars k) ∘ₗ L.subtype = u ∘ₗ L.subtype := by
    refine b.ext fun i => ?_
    have := hU (Finsupp.single i 1)
    simp only [Finsupp.linearCombination_single, one_smul] at this
    simp [this]
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem s4_proj (L : Submodule k A)
    (hL : ∀ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ L) → LinearIndependent k x → LinearIndependent K x)
    (y : A) (hy : y ∈ Submodule.span K (L : Set A)) (h0 : y ≠ 0) :
    ∃ r : A →ₗ[k] A, r y ≠ 0 ∧ (∀ x, r x ∈ L) ∧ ∀ T : A →ₗ[K] A, (∀ x ∈ L, T x ∈ L) → ∀ x ∈ Submodule.span K (L : Set A), r (T x) = T (r x) := by
  obtain ⟨ι, b, U, hU⟩ := s4_coord L hL
  have hr : Submodule.span K (L : Set A) ≤ LinearMap.range (Finsupp.linearCombination K (fun i => (b i : A))) := by
    rw [Submodule.span_le, Finsupp.range_linearCombination]
    intro x hx
    apply Submodule.span_subset_span k K
    have : (⟨x, hx⟩ : L) ∈ Submodule.span k (Set.range b) := by simp
    have := Submodule.apply_mem_span_image_of_mem_span L.subtype this
    rwa [← Set.range_comp] at this
  obtain ⟨c, rfl⟩ := hr hy
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hc
  obtain ⟨la, hla⟩ := Module.Projective.exists_dual_ne_zero k (show c i ≠ 0 from hi)
  let r : A →ₗ[k] A := L.subtype ∘ₗ b.repr.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap la ∘ₗ U.restrictScalars k
  have key : ∀ (a : K), ∀ x ∈ L, r (a • x) = la a • x := by
    intro a x hx
    have : r ∘ₗ ((a • LinearMap.id : A →ₗ[K] A).restrictScalars k) ∘ₗ L.subtype = la a • L.subtype := by
      refine b.ext fun i => ?_
      have := hU (Finsupp.single i 1)
      simp only [Finsupp.linearCombination_single, one_smul] at this
      simp [r, this]
    exact LinearMap.congr_fun this ⟨x, hx⟩
  refine ⟨r, ?_, fun x => Subtype.prop _, fun T hT x hx => ?_⟩
  · intro h
    have h' : Finsupp.mapRange.linearMap la c = 0 := by
      simpa only [r, LinearMap.comp_apply, LinearMap.restrictScalars_apply, hU, Submodule.subtype_apply, ZeroMemClass.coe_eq_zero, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] using h
    exact hla (by simpa using DFunLike.congr_fun h' i)
  · have : ∀ a : K, r (T (a • x)) = T (r (a • x)) := by
      induction hx using Submodule.span_induction with
      | mem x hx => intro a; rw [map_smul, key a _ (hT x hx), key a x hx, LinearMap.map_smul_of_tower]
      | zero => simp
      | add x y _ _ h1 h2 => intro a; simp only [smul_add, map_add, h1, h2]
      | smul a' x _ h1 => intro a; rw [smul_smul, h1]
    simpa using this 1
end

theorem s4_dens {K A B ι : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (T : ι → End K A) (T' : ι → End K B) (D : Submodule K A) (D' : Submodule K B) (Φ : Submodule K (B →ₗ[K] A))
    (hD' : ∀ i, ∀ x ∈ D', T' i x ∈ D')
    (hs : ∀ N ≤ D, (∀ x ∈ N, ∀ i, T i x ∈ N) → N = ⊥ ∨ N = D)
    (hΦ : ∀ f ∈ Φ, ∀ x ∈ D', f x ∈ D ∧ ∀ i, f (T' i x) = T i (f x))
    (he : ∀ h : End K A, (∀ x ∈ D, h x ∈ D ∧ ∀ i, h (T i x) = T i (h x)) → ∀ f ∈ Φ, ∃ f' ∈ Φ, ∀ x ∈ D', f' x = h (f x))
    (s : List (B →ₗ[K] A)) (hsΦ : ∀ f ∈ s, f ∈ Φ) (φ : B →ₗ[K] A) (hφ : ∀ x ∈ D', φ x ∈ D ∧ ∀ i, φ (T' i x) = T i (φ x))
    (hk : ∀ x ∈ D', (∀ f ∈ s, f x = 0) → φ x = 0) : ∃ f ∈ Φ, ∀ x ∈ D', f x = φ x := by
  induction s generalizing φ with
  | nil => exact ⟨0, Φ.zero_mem, fun x hx => (hk x hx (by simp)).symm⟩
  | cons f s ih =>
    have hf : f ∈ Φ := hsΦ f (by simp)
    have hs' : ∀ f ∈ s, f ∈ Φ := fun f h => hsΦ f (by simp [h])
    let N : Submodule K B := D' ⊓ ⨅ f ∈ s, LinearMap.ker f
    have hN : ∀ x, x ∈ N ↔ x ∈ D' ∧ ∀ f ∈ s, f x = 0 := by simp [N]
    have hNT : ∀ x ∈ N, ∀ i, T' i x ∈ N := fun x hx i => by
      rw [hN] at hx ⊢
      exact ⟨hD' i x hx.1, fun f' h => by rw [(hΦ f' (hs' f' h) x hx.1).2, hx.2 f' h, map_zero]⟩
    have hk' : ∀ x ∈ N, f x = 0 → φ x = 0 := fun x hx h => by
      rw [hN] at hx
      exact hk x hx.1 (by simpa [h] using hx.2)
    rcases hs (N.map f) (by rintro _ ⟨x, hx, rfl⟩; exact (hΦ f hf x ((hN x).1 hx).1).1)
      (by rintro _ ⟨x, hx, rfl⟩ i; exact ⟨_, hNT x hx i, (hΦ f hf x ((hN x).1 hx).1).2 i⟩) with h | h
    · refine ih hs' φ hφ fun x hx h0 => hk' x ((hN x).2 ⟨hx, h0⟩) ?_
      have := Submodule.mem_map_of_mem (f := f) ((hN x).2 ⟨hx, h0⟩)
      rwa [h, Submodule.mem_bot] at this
    · obtain ⟨h0, hh0⟩ : ∃ h0 : End K A, ∀ x ∈ N, h0 (f x) = φ x := by
        let F := f ∘ₗ N.subtype
        obtain ⟨u, hu⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.ker F).liftQ F le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
        refine ⟨(LinearMap.ker F).liftQ (φ ∘ₗ N.subtype) (fun x hx => hk' x x.2 hx) ∘ₗ u, fun x hx => ?_⟩
        have := LinearMap.congr_fun hu (Submodule.Quotient.mk ⟨x, hx⟩)
        have e : u (f x) = Submodule.Quotient.mk ⟨x, hx⟩ := this
        rw [LinearMap.comp_apply, e]; rfl
      obtain ⟨f', hf', hff⟩ := he h0 (fun y hy => by
        rw [← h] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hx' := ((hN x).1 hx).1
        refine ⟨hh0 x hx ▸ (hφ x hx').1, fun i => ?_⟩
        rw [← (hΦ f hf x hx').2, hh0 _ (hNT x hx i), hh0 x hx, (hφ x hx').2]) f hf
      obtain ⟨f'', hf'', h2⟩ := ih hs' (φ - f') (fun x hx => ⟨D.sub_mem (hφ x hx).1 (hΦ f' hf' x hx).1, fun i => by
        simp only [LinearMap.sub_apply, map_sub, (hφ x hx).2, (hΦ f' hf' x hx).2]⟩)
        (fun x hx h0 => by rw [LinearMap.sub_apply, hff x hx, hh0 x ((hN x).2 ⟨hx, h0⟩), sub_self])
      exact ⟨f'' + f', Φ.add_mem hf'' hf', fun x hx => by simp [h2 x hx]⟩

def s4_op {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] (C : Cy p G E) {M : Type} [AddCommGroup M] [Module ℚ_[p] M]
    (g : G → End ℚ_[p] M) (S : Set G) : Fin 2 ⊕ S → End ℚ_[p] (M →ₗ[ℚ_[p]] E)
  | .inl i => LinearMap.llcomp ℚ_[p] M E E (C.q i)
  | .inr σ => LinearMap.llcomp ℚ_[p] M E E (C.t σ.1⁻¹) ∘ₗ LinearMap.lcomp ℚ_[p] E (g σ)

theorem stable_iff_forall_operator_mem {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] (C : Cy p G E) {M : Type} [AddCommGroup M] [Module ℚ_[p] M]
    (g : G → End ℚ_[p] M) (S : Set G) (N : Set (M →ₗ[ℚ_[p]] E)) : C.IsStableMapSet g S N ↔ ∀ x ∈ N, ∀ i, s4_op C g S i x ∈ N :=
  forall₂_congr fun _ _ => ⟨fun h i => match i with
    | .inl i => h.1 i
    | .inr σ => h.2 σ σ.2, fun h => ⟨fun i => h (.inl i), fun σ hσ => h (.inr ⟨σ, hσ⟩)⟩⟩

theorem s4_of (s1 : ProPGrothendieck.AbsoluteGenusZero.N.S1) : ProPGrothendieck.AbsoluteGenusZero.N.S4 := by
  intro p _ G E M _ _ _ _ _ C g L S d m N so W _ _ _ g' L' Ψ hI hne hK htop hΨ
  obtain ⟨-, -, hD, -, -, hs, he⟩ := s1 p G E M C g L S d m N so _ rfl
  have := so.ac.1
  set D := Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E))
  let D' := Submodule.span ℚ_[p] (L' : Set (W →ₗ[ℚ_[p]] E))
  let P : (M →ₗ[ℚ_[p]] W) →ₗ[ℚ_[p]] (W →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] (M →ₗ[ℚ_[p]] E) := (LinearMap.llcomp ℚ_[p] M W E).flip
  have hP : ∀ ψ j, P ψ j = j ∘ₗ ψ := fun _ _ => rfl
  have hinj : ∀ j : W →ₗ[ℚ_[p]] E, (∀ ψ ∈ Ψ, j ∘ₗ ψ = 0) → j = 0 := fun j h => by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop]
    exact iSup₂_le fun ψ hψ => LinearMap.range_le_ker_iff.2 (h ψ hψ)
  have hK' := (stable_iff_forall_operator_mem C g' S _).1 hK
  have hKL : ∀ i, ∀ x ∈ L, s4_op C g S i x ∈ L := fun i x hx =>
    (stable_iff_forall_operator_mem C g S _).1 (fun j hj => ⟨(so.la.2.2 j hj).1, fun σ hσ => (so.la.2.2 j hj).2 σ (so.dk.1 hσ)⟩) x hx i
  have hD' : ∀ i, ∀ x ∈ D', s4_op C g' S i x ∈ D' := fun i =>
    show D' ≤ D'.comap (s4_op C g' S i) from Submodule.span_le.2 fun x hx => Submodule.subset_span (hK' x hx i)
  have hPD : ∀ ψ ∈ Ψ, ∀ x ∈ D', P ψ x ∈ D := fun ψ hψ =>
    show D' ≤ D.comap (P ψ) from Submodule.span_le.2 fun x hx => by
      have := (hΨ ψ hψ).2.2 x hx
      rwa [← hD] at this
  have hPT : ∀ ψ ∈ Ψ, ∀ x i, P ψ (s4_op C g' S i x) = s4_op C g S i (P ψ x) := fun ψ hψ x i => match i with
    | .inl i => rfl
    | .inr σ => by
      change (C.t σ.1⁻¹ ∘ₗ x) ∘ₗ (g' σ ∘ₗ ψ) = (C.t σ.1⁻¹ ∘ₗ x) ∘ₗ (ψ ∘ₗ g σ)
      rw [(hΨ ψ hψ).2.1 σ σ.2]
  have hpoly : ∀ c : ℚ_[p][X], ∀ ψ ∈ Ψ, ψ ∘ₗ aeval (g d) c ∈ Ψ := fun c => by
    induction c using Polynomial.induction_on with
    | C a => intro ψ hψ; simpa [Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, End.one_eq_id] using Ψ.smul_mem a hψ
    | add a b h1 h2 => intro ψ hψ; rw [map_add, LinearMap.comp_add]; exact Ψ.add_mem (h1 ψ hψ) (h2 ψ hψ)
    | monomial n a h => intro ψ hψ; rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact (hΨ _ (h ψ hψ)).1
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨ψ, hψ, hjψ⟩ : ∃ ψ ∈ Ψ, j ∘ₗ ψ ≠ 0 := by
    by_contra h
    push Not at h
    exact hj0 (hinj j h)
  obtain ⟨r, hr0, hrL, hrT⟩ := s4_proj L so.la.1 (P ψ j) (hPD ψ hψ j (Submodule.subset_span hj)) hjψ
  obtain ⟨φ, hφ⟩ := s4_ext L' hI (r ∘ₗ (P ψ).restrictScalars (RationalSubfieldOfPadics p))
  replace hφ : ∀ x ∈ L', φ x = r (P ψ x) := hφ
  obtain ⟨s, hsΨ⟩ : Ψ.FG := IsNoetherian.noetherian Ψ
  have hsm : ∀ x ∈ s, x ∈ Ψ := fun x hx => hsΨ ▸ Submodule.subset_span hx
  obtain ⟨_, ⟨ψ', hψ', rfl⟩, h⟩ := s4_dens (s4_op C g S) (s4_op C g' S) D D' (Ψ.map P) hD'
    (fun N hN h => hs N hN ((stable_iff_forall_operator_mem C g S _).2 h))
    (by rintro _ ⟨ψ, hψ, rfl⟩ x hx; exact ⟨hPD ψ hψ x hx, hPT ψ hψ x⟩)
    (by
      rintro h hh _ ⟨ψ, hψ, rfl⟩
      obtain ⟨c, hc⟩ := he h fun j hj => ⟨(hh j hj).1, fun i => (hh j hj).2 (.inl i), fun σ hσ => (hh j hj).2 (.inr ⟨σ, hσ⟩)⟩
      exact ⟨_, ⟨_, hpoly c ψ hψ, rfl⟩, fun x hx => (hc _ (hPD ψ hψ x hx)).symm⟩)
    (s.toList.map P) (by simp only [List.mem_map, Finset.mem_toList]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hsm x hx, rfl⟩) φ
    (fun x hx => ⟨(show D' ≤ D.comap φ from Submodule.span_le.2 fun x hx => by
        have := Submodule.subset_span (R := ℚ_[p]) (hrL (P ψ x))
        rwa [← hφ x hx] at this) hx,
      fun i => LinearMap.eqOn_span' (f := φ ∘ₗ s4_op C g' S i) (g := s4_op C g S i ∘ₗ φ) (fun x hx => by
        change φ (s4_op C g' S i x) = s4_op C g S i (φ x)
        rw [hφ _ (hK' x hx i), hφ x hx, hPT ψ hψ, hrT _ (hKL i) _ (hPD ψ hψ x (Submodule.subset_span hx))]) hx⟩)
    (fun x _ h => by
      have : Ψ ≤ LinearMap.ker (P.flip x) := by
        rw [← hsΨ, Submodule.span_le]
        intro y hy
        exact h _ (List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩)
      rw [hinj x this, map_zero])
  refine ⟨ψ', hψ', ?_, fun x hx => ?_⟩
  · rintro rfl
    have := h j (Submodule.subset_span hj)
    rw [hφ j hj, map_zero] at this
    exact hr0 this.symm
  · rw [← hP, h x (Submodule.subset_span hx), hφ x hx]
    exact hrL _
end ProPGrothendieck.AbsoluteGenusZero.N
