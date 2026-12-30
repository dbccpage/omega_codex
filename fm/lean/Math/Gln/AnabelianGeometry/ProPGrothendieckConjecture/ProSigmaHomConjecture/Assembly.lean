import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem hs_ext {X S T : Type} [Field X] [Field S] [Field T] [Algebra X S] [Algebra.IsAlgebraic X S] [IsAlgClosed T] (F : X →+* T) :
    ∃ w : S →+* T, ∀ x, w (algebraMap X S x) = F x := by
  let _ : Algebra X T := F.toAlgebra
  let w : S →ₐ[X] T := IsAlgClosed.lift
  exact ⟨w, w.commutes⟩
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Ω' E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {L' : IntermediateField K Ω'}
  [Algebra.IsAlgebraic L' Ω'] {C' : Set (ValuationSubring L')} {A : Finset Ω} {e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}

omit [Fact p.Prime] [CharZero K] [IsAlgClosed Ω] [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω] [IsTopologicalGroup E] [T2Space E] [TopologicalSpace E] in
theorem hs_tw (ov : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x))
    {M1 M2 : IntermediateField K Ω'} (h1 : L' ≤ M1) (h2 : L' ≤ M2) {s0 t0} (e0 : φ s0 = j t0) (h : ∀ z ∈ M1, t0 z ∈ M2)
    {B θ} (hθ : hsG p C' e φ j M2 h2 B θ) : ∃ B' θ', hsG p C' e φ j M1 h1 B' θ' ∧ ∀ x, s0 (θ' x) = θ (t0 x) := by
  classical
  have := hs_alg h2
  refine ⟨B.image s0.symm, (s0.symm.restrictScalars K).toAlgHom.comp (θ.comp (t0.restrictScalars K).toAlgHom),
    ⟨fun x => s0.symm_apply_eq.2 ?_, fun s hs => ?_⟩, fun x => s0.apply_symm_apply _⟩
  · let y : algebraicClosure K Ω' := ⟨t0 x, mem_algebraicClosure_iff.2
      ((mem_algebraicClosure_iff.1 x.2).algHom (t0.restrictScalars K).toAlgHom)⟩
    exact (hθ.1 y).trans (ov s0 t0 e0 x y rfl)
  · obtain ⟨a, b⟩ := hθ.2 (s0 * s * s0⁻¹) fun x hx =>
      (congrArg s0 (hs _ (Finset.mem_image_of_mem _ hx))).trans (s0.apply_symm_apply x)
    refine ⟨fun z hz => s0.eq_symm_apply.2 (a _ (h z hz)), fun t t' e1 e2 => ?_⟩
    have c := hsN_conj_of_maps_to h1 h2 t0 h (b (t0 * t * t0⁻¹) (t0 * t' * t0⁻¹) (by simp [e0, e1]) fun x => by
      have d : s0.symm (θ (t0 (t' (t0.symm x)))) = s (s0.symm (θ (t0 (t0.symm x)))) := e2 (t0.symm x)
      rw [t0.apply_symm_apply] at d
      exact s0.symm_apply_eq.1 d)
    rwa [show t0⁻¹ * ((t0 * t' * t0⁻¹)⁻¹ * (t0 * t * t0⁻¹)) * t0 = t'⁻¹ * t by group] at c

theorem hs_core (hn : HomConjectureSinglePrime) (kl : ProSigmaHomLevels) (H : hsD p P C' A e φ j) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  classical
  have := hs_gal L
  have := hs_gal L'
  let X := fixedField j.ker
  have hX : ∀ x, x ∈ X ↔ ∀ u ∈ j.ker, u x = x := fun x => mem_fixedField_iff _ x
  let M : Finset X → IntermediateField K Ω' := fun S => L' ⊔ adjoin K (S.image Subtype.val : Finset Ω')
  have m1 : ∀ S, L' ≤ M S := fun S => le_sup_left
  have m2 : ∀ S, (M S).FG := fun S => fg_sup H.fg ⟨_, rfl⟩
  have m4 : ∀ S (x : X), x ∈ S → (x : Ω') ∈ M S := fun S x hx =>
    (le_sup_right : _ ≤ M S) (subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have m5 : ∀ S (N : IntermediateField K Ω') (t : Ω' ≃ₐ[L'] Ω'), L' ≤ N → (∀ x : X, x ∈ S → t x ∈ N) → ∀ z ∈ M S, t z ∈ N := fun S N t a b =>
    (sup_le (fun z hz => show t z ∈ N from (t.commutes ⟨z, hz⟩).symm ▸ a hz) (adjoin_le_iff.2 fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact b x hx) : M S ≤ N.comap (t.restrictScalars K).toAlgHom)
  have m3 : ∀ S, ∀ u ∈ j.ker, ∀ x ∈ M S, u x = x := fun S u hu x hx =>
    (hX x).1 (m5 S (X.restrictScalars K) 1 (fun z hz => X.algebraMap_mem ⟨z, hz⟩) (fun x _ => x.2) x hx) u hu
  have uq : ∀ S B B' θ θ', hsG p C' e φ j (M S) (m1 S) B θ → hsG p C' e φ j (M S) (m1 S) B' θ' → ∀ z ∈ M S, θ z = θ' z :=
    fun S B B' θ θ' a b => by
      obtain ⟨B2, c, -, d⟩ := hs_lev hn kl H (m1 S) (m2 S) (m3 S) (B ∪ B')
      exact d θ θ' ⟨a.1, fun s hs => a.2 s fun x hx => hs x (c (Finset.mem_union_left _ hx))⟩
        ⟨b.1, fun s hs => b.2 s fun x hx => hs x (c (Finset.mem_union_right _ hx))⟩
  choose B θ hθ using fun S => (hs_lev hn kl H (m1 S) (m2 S) (m3 S) ∅).imp fun _ h => h.2.1
  have tw : ∀ S (x : X) s0 t0, φ s0 = j t0 → t0 x ∈ M S → s0 (θ {x} x) = θ S (t0 x) := fun S x s0 t0 e0 hx => by
    obtain ⟨B', θ', a, b⟩ := hs_tw H.ov (m1 {x}) (m1 S) e0 (m5 _ _ t0 (m1 S) fun y hy => Finset.mem_singleton.1 hy ▸ hx) (hθ S)
    rw [uq _ _ _ _ _ (hθ {x}) a x (m4 _ x (Finset.mem_singleton_self x)), b]
  have t1 : ∀ S (x : X), (x : Ω') ∈ M S → θ {x} x = θ S x := fun S x hx => tw S x 1 1 (by simp) hx
  have p1 : ∀ x y : X, (x : Ω') ∈ M {x, y} := fun x y => m4 _ _ (by simp)
  have p2 : ∀ x y : X, (y : Ω') ∈ M {x, y} := fun x y => m4 _ _ (by simp)
  let F : X →+* Ω :=
    { toFun := fun x => θ {x} x
      map_one' := map_one _
      map_zero' := map_zero _
      map_mul' := fun x y => by
        rw [t1 _ x (p1 x y), t1 _ y (p2 x y), t1 _ (x * y) (mul_mem (p1 x y) (p2 x y))]
        exact map_mul _ _ _
      map_add' := fun x y => by
        rw [t1 _ x (p1 x y), t1 _ y (p2 x y), t1 _ (x + y) (add_mem (p1 x y) (p2 x y))]
        exact map_add _ _ _ }
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Ω' →ₐ[K] Ω, ∀ x : X, Θ x = θ {x} x := by
    obtain ⟨w, hw⟩ := hs_ext (S := Ω') F
    exact ⟨⟨w, fun c => (hw (algebraMap K X c)).trans ((θ _).commutes c)⟩, hw⟩
  have eqv : ∀ s t, φ s = j t → ∀ x ∈ X, Θ (t x) = s (Θ x) := fun s t e0 x hx => by
    have hy : t x ∈ X := (hX _).2 fun u hu => t.symm_apply_eq.1 ((hX x).1 hx (t⁻¹ * u * t) (j.normal_ker.conj_mem' u hu t))
    rw [hΘ ⟨x, hx⟩, hΘ ⟨_, hy⟩]
    exact (tw _ ⟨x, hx⟩ s t e0 (m4 _ ⟨_, hy⟩ (Finset.mem_singleton_self _))).symm
  have mL : ∀ z : L', Θ z ∈ L := fun z => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (Θ z)).2 fun s => by
      obtain ⟨t, ht⟩ := H.js (φ s)
      rw [← eqv s t ht.symm z (X.algebraMap_mem z)]
      exact congrArg Θ (t.commutes z)
    exact hy ▸ y.2
  have sol : ∀ (f : L' →ₐ[K] L) (θ1 : Ω' →ₐ[K] Ω), (∀ x : algebraicClosure K Ω', θ1 x = e x) → (∀ z : L', θ1 z = f z) →
      (∀ s t, (∀ x, θ1 (t x) = s (θ1 x)) → j t = φ s) → hsG p C' e φ j (M ∅) (m1 ∅) ∅ θ1 := fun f θ1 a b c =>
    ⟨a, fun s _ => ⟨fun z hz => by
      rw [b ⟨z, m5 ∅ L' 1 le_rfl (by simp) z hz⟩]
      exact s.commutes _, fun t t' e1 e2 => hs_ker kl H _ (m2 ∅) (m3 ∅) (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, c s t' e2, e1, inv_mul_cancel])⟩⟩
  refine existsUnique_of_exists_of_unique ⟨(Θ.comp L'.val).codRestrict L.toSubalgebra mL, Θ, fun x => ?_, fun _ => rfl, fun s t e1 => ?_⟩
    fun f f' ⟨θ1, a, b, c⟩ ⟨θ2, a', b', c'⟩ => AlgHom.ext fun z => Subtype.ext ?_
  · refine (hΘ ⟨x, (hX _).2 fun u hu => ?_⟩).trans ((hθ _).1 x)
    rw [H.jk] at hu
    obtain ⟨v, -, rfl⟩ := hu
    exact (hs_mem _).1 v.2 _ (mem_algebraicClosure_iff.1 x.2)
  · obtain ⟨t0, h0⟩ := H.js (φ s)
    have k : t0⁻¹ * t ∈ X.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      t0.symm_apply_eq.2 (Θ.toRingHom.injective ((e1 x).trans (eqv s t0 h0.symm x hx).symm))
    have k2 := (InfiniteGalois.fixingSubgroup_fixedField ⟨j.ker, isClosed_singleton.preimage H.jc⟩).le k
    rw [← h0]
    exact (inv_mul_eq_one.1 (by simpa using (show j (t0⁻¹ * t) = 1 from k2))).symm
  · rw [← b, ← b']
    exact uq ∅ _ _ _ _ (sol f θ1 a b c) (sol f' θ2 a' b' c') z (m1 ∅ z.2)

theorem hs_of (hn : HomConjectureSinglePrime) (kl : ProSigmaHomLevels) : HS := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6
  exact hs_core hn kl ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6⟩
end ProPGrothendieck
