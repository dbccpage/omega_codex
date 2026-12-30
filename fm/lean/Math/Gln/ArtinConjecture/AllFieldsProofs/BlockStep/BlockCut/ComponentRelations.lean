import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem isChainMap_sum_smul {X Z : Cx A} {𝔟 : Ideal A} {n : ℤ} {τ : Type*} (s : Finset τ) (a : τ → A) (N : τ → Mat X Z)
    (h : ∀ x ∈ s, IsChainMapMod 𝔟 n (N x)) : IsChainMapMod 𝔟 n (∑ x ∈ s, a x • N x) := by
  intro i j hij
  have h1 : ArtinAllFields.CyclicPatchedModules.comm n (∑ x ∈ s, a x • N x) i j = ∑ x ∈ s, a x • ArtinAllFields.CyclicPatchedModules.comm n (N x) i j := by
    ext v
    simp [ArtinAllFields.CyclicPatchedModules.comm, comp, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (a _)]
  rw [h1]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (h x hx i j hij)

section Dead
variable {Y : BoundarySequence A} {Φ : Maps r Y} {𝔟 : Ideal A} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)}
  {op : ι → Y.SequenceOperator} {own : Set ι}

theorem capB_mem_dead (core : Φ.Core p 𝔟 g Z dZ op own) (c : Cap r) {i j : ℤ} (h : i + capDeg c = j) {y : Y.B.X i}
    (hy : y ∈ Y.dead 𝔟 i) : Φ.capB c i j y ∈ Y.dead 𝔟 j := by
  refine ⟨(preserves_of_isChainMap (core.cap_isChainMap c).1 i j h).1 y hy.1, ?_⟩
  have h1 := null_app (core.cap_incl c) h hy.1
  simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app (Φ.capW c) (mat Y.incl) (add_zero i),
    comp_app (mat Y.incl) (Φ.capB c) h, mat_same] at h1
  exact (Submodule.sub_mem_iff_right _ ((preserves_of_isChainMap (core.cap_isChainMap c).2.1 i j h).2 _ hy.2)).1 h1

theorem word_capB_mem_dead (core : Φ.Core p 𝔟 g Z dZ op own) : ∀ (η : List (Cap r)) {i j : ℤ}, i + deg η = j →
    ∀ y ∈ Y.dead 𝔟 i, word Φ.capB η i j y ∈ Y.dead 𝔟 j
  | [], i, j, h, y, hy => by
    obtain rfl : i = j := by simp [deg] at h; omega
    simpa [word] using hy
  | c :: η, i, j, h, y, hy => by
    rw [deg_cons] at h
    rw [word, comp_app _ _ (rfl : i + deg η = _)]
    exact capB_mem_dead core c (by omega) (word_capB_mem_dead core η rfl y hy)

theorem push_cap (core : Φ.Core p 𝔟 g Z dZ op own) (ν : ι) (c : Cap r) {i j l : ℤ} (hij : i + capDeg c = j) (hjl : j + g = l)
    {z : Y.B.X i} (hz : z ∈ cyc Y.B 𝔟 i) :
    Φ.aug j l (Φ.capB c i j (app (op ν).B i z)) - Φ.c false • app (op ν).E l (Φ.aug j l (Φ.capB c i j z)) ∈ boundary₂ Y.E 𝔟 l := by
  have h1 := (preserves_of_isChainMap core.augmentation_compatibility j l hjl).2 _ (intertwinesModBoundaries_of_inter (core.op_capB ν c) i j hij z hz)
  have h2 := intertwinesModBoundaries_of_inter (core.op_aug ν) j l hjl _ ((preserves_of_isChainMap (core.cap_isChainMap c).1 i j hij).1 z hz)
  rw [map_sub] at h1
  exact sub_add_sub_cancel _ (Φ.aug j l (app (op ν).B j (Φ.capB c i j z))) _ ▸ add_mem h1 h2

theorem exists_isCh_sub_aug_mem_boundaries_of_dies {k : ℤ} {M : Mat Y.B Y.E} (hd : Φ.VanishesOnCommonKernel 𝔟 g k M) : ∃ N : Mat Y.E Y.E, IsChainMapMod 𝔟 k N ∧
    ∀ i j l, i + g = j → j + k = l → ∀ z ∈ Y.dead 𝔟 i, M i l z - N j l (Φ.aug i j z) ∈ boundary₂ Y.E 𝔟 l := by
  obtain ⟨N, Θ, hN, hΘ, hnull⟩ := hd
  refine ⟨N, hN, fun i j l hij hjl z hz => ?_⟩
  have h1 := null_app hnull (show i + (g + k) = l by omega) hz.1
  simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app N Φ.aug hij, comp_app Θ (mat Y.incl) (add_zero i), mat_same] at h1
  exact (Submodule.sub_mem_iff_left _ ((preserves_of_isChainMap hΘ i l (by omega)).2 _ hz.2)).1 h1

theorem rel_gen {τ : Type} [Fintype τ] {d : ℤ} (core : Φ.Core p 𝔟 g Z dZ op own) (D : τ → (Y.E ⟶ Y.E)) (cp : τ → Cap r)
    (hcp : ∀ a, capDeg (cp a) = d) (f : k → A) (ℓ : ι →₀ k) (M : ι → Mat Y.B Y.E) (hd : ∀ ν ∈ ℓ.support, Φ.VanishesOnCommonKernel 𝔟 g d (M ν))
    (hM : ∀ ν i j l, i + d = j → j + g = l → ∀ z,
      M ν i l z = ∑ a, app (D a : End Y.E) l (Φ.aug j l (Φ.capB (cp a) i j (app (op ν).B i z)))) :
    ∃ N : Mat Y.E Y.E, IsChainMapMod 𝔟 d N ∧ ∀ i, ∀ y ∈ Y.dead 𝔟 i, ∀ η : List (Cap r),
      Φ.c false • ∑ a, app (D a : End Y.E) (i + deg η + d + g) (app (evalLetters f (fun ν => (op ν).E) ℓ) (i + deg η + d + g)
          ((Φ.aug ∘[deg (cp a :: η)] word Φ.capB (cp a :: η)) i (i + deg η + d + g) y))
        - N (i + deg η + g) (i + deg η + d + g) ((Φ.aug ∘[deg η] word Φ.capB η) i (i + deg η + g) y) ∈ boundary₂ Y.E 𝔟 (i + deg η + d + g) := by
  classical
  choose! N hN hNM using fun ν hν => exists_isCh_sub_aug_mem_boundaries_of_dies (hd ν hν)
  refine ⟨_, isChainMap_sum_smul ℓ.support (fun ν => f (ℓ ν)) N hN, fun i y hy η => ?_⟩
  set m := i + deg η with hm
  have hz : word Φ.capB η i m y ∈ Y.dead 𝔟 m := word_capB_mem_dead core η rfl y hy
  have e : ∀ a, (Φ.aug ∘[deg (cp a :: η)] word Φ.capB (cp a :: η)) i (m + d + g) y
      = Φ.aug (m + d) (m + d + g) (Φ.capB (cp a) m (m + d) (word Φ.capB η i m y)) := fun a => by
    rw [comp_app _ _ (show i + deg (cp a :: η) = m + d by rw [deg_cons, hcp]; omega), word, comp_app _ _ hm.symm]
  rw [comp_app _ _ hm.symm, Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply]
  simp only [e, evalLetters, Finsupp.sum, app_sum, app_smul, map_sum, map_smul, Finset.smul_sum, Pi.smul_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun ν hν => ?_
  simp only [smul_comm (Φ.c false) (f (ℓ ν)), ← Finset.smul_sum, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have h1 := hNM ν hν m (m + g) (m + d + g) rfl (by omega) _ hz
  rw [hM ν m (m + d) (m + d + g) rfl rfl] at h1
  have h2 : ∑ a, app (D a : End Y.E) (m + d + g) (Φ.aug (m + d) (m + d + g) (Φ.capB (cp a) m (m + d) (app (op ν).B m (word Φ.capB η i m y))))
      - ∑ a, Φ.c false • app (D a : End Y.E) (m + d + g) (app (op ν).E (m + d + g) (Φ.aug (m + d) (m + d + g) (Φ.capB (cp a) m (m + d) (word Φ.capB η i m y))))
      ∈ boundary₂ Y.E 𝔟 (m + d + g) := by
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h3 := app_mem_boundaries (D a : End Y.E) (push_cap core ν (cp a) (show m + capDeg (cp a) = m + d by rw [hcp]) rfl hz.1)
    rw [map_sub, map_smul] at h3
    exact h3
  have h4 := sub_mem h1 h2
  rw [sub_sub_sub_cancel_left, ← Finset.smul_sum] at h4
  exact h4

end Dead

theorem app_Z_aug_word_mem_boundaries (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∀ i, ∀ y ∈ Y.dead (.span {ϖ}) i, ∀ η : List (Cap r),
      app (op t.Z).E (i + deg η + g) ((Φ.aug ∘[deg η] word Φ.capB η) i (i + deg η + g) y) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + g) := by
  intro i y hy η
  have hz := word_capB_mem_dead laws.toCore η (rfl : i + deg η = _) y hy
  rw [comp_app _ _ (rfl : i + deg η = _)]
  have h1 := null_app laws.Θ_incl (rfl : i + deg η + g = _) hz.1
  simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app Φ.Θ (mat Y.incl) (add_zero (i + deg η)),
    comp_app (mat (op t.Z).E) Φ.aug (rfl : i + deg η + g = _), mat_same] at h1
  exact (Submodule.sub_mem_iff_right _ ((preserves_of_isChainMap laws.Theta_isChainMap _ _ rfl).2 _ hz.2)).1 h1

theorem rel_one (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∃ N : Mat Y.E Y.E, IsChainMapMod (.span {ϖ}) 1 N ∧ ∀ i, ∀ y ∈ Y.dead (.span {ϖ}) i, ∀ η : List (Cap r),
      Φ.c false • ∑ a' : Fin (r + 1), app (show End Y.E from dZ a') (i + deg η + 1 + g) (app (evalLetters f (fun ν => (op ν).E) t.ℓ) (i + deg η + 1 + g)
          ((Φ.aug ∘[deg (some a' :: η)] word Φ.capB (some a' :: η)) i (i + deg η + 1 + g) y))
        - N (i + deg η + g) (i + deg η + 1 + g) ((Φ.aug ∘[deg η] word Φ.capB η) i (i + deg η + g) y) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + 1 + g) := by
  refine rel_gen (d := 1) laws.toCore dZ some (fun a => rfl) f t.ℓ _ (fun ν hν => laws.one ν (po hν)) fun ν i j l hij hjl z => ?_
  rw [Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comp_app _ (mat (op ν).B) (add_zero i), comp_app _ (Φ.capB (some a)) hij, comp_app (mat (dZ a)) Φ.aug hjl, mat_same, mat_same]
  rfl

theorem rel_two (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∃ N : Mat Y.E Y.E, IsChainMapMod (.span {ϖ}) 2 N ∧ ∀ i, ∀ y ∈ Y.dead (.span {ϖ}) i, ∀ η : List (Cap r),
      Φ.c false • app (show End Y.E from dZ 0) (i + deg η + 2 + g) (app (evalLetters f (fun ν => (op ν).E) t.ℓ) (i + deg η + 2 + g) ((Φ.aug ∘[deg (none :: η)] word Φ.capB (none :: η)) i (i + deg η + 2 + g) y))
        - N (i + deg η + g) (i + deg η + 2 + g) ((Φ.aug ∘[deg η] word Φ.capB η) i (i + deg η + g) y) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + 2 + g) := by
  have h := rel_gen (τ := Unit) (d := 2) laws.toCore (fun _ => dZ 0) (fun _ => none) (fun _ => rfl) f t.ℓ _ (fun ν hν => laws.two ν (po hν))
    fun ν i j l hij hjl z => ?_
  · simpa using h
  rw [comp_app _ (mat (op ν).B) (add_zero i), comp_app _ (Φ.capB none) hij, comp_app (mat (dZ 0)) Φ.aug hjl, mat_same, mat_same]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rfl

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
