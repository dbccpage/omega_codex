import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.LiftToLayer

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B D E : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  {χ : B →* ℤ_[p]ˣ} {j : D →ₜ* E} {π : E →ₜ* B} {m : Fin n → Multiplicative ℤ_[p] →ₜ* D} {a : Fin n → ℤ_[p]} {L : Lo p n} {f : L.E →ₜ* E} {O : Subgroup D} [Pf O]
omit [Pf D] [Pf O] in
theorem Nv_of_isOpen_subgroup₂ (hN : NotVirtuallyCommutative D) (oo : IsOpen (O : Set D)) : NotVirtuallyCommutative O := fun U => by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ := hN ⟨U.toSubgroup.map O.subtype, oo.isOpenMap_subtype_val _ U.isOpen⟩
  exact ⟨x, hx, y, hy, fun c => h (c.map O.subtype)⟩
theorem layer_loc (hS : ProPSurfaceSubgroupLemma) (hF : OrbifoldQuotientLemma1) (hT : OrbifoldQuotientLemma2) (hL : LocalCurveCoverLemma) (hM : LocalCurveExtensionLemma) (ji : Function.Injective j) (hN : NotVirtuallyCommutative D) (ha : ∀ i t, m i (ofAdd t) = 1 ↔ a i ∣ t) (hO : MapsCuspsToMarks χ j π m a L.N f)
    (hn : 0 < n) (oo : IsOpen (O : Set D)) (tf : IsTorsionFreeSubgroup O) (no : (O.map j.toMonoidHom).Normal) :
    ∃ (g k : ℕ) (T : ProPSurfaceGroup p g k O), (∀ b, ∃ i q t, a i = 0 ∧ (T.c b (ofAdd 1) : D) = q * m i t * q⁻¹) ∧
      (∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * T.c b r * v⁻¹ : O)) ∧
      (∀ e (σ : O →ₜ* O), (∀ q, j (σ q) = f e * j q * (f e)⁻¹) → T.HasCuspExponent σ (χ (π (f e)))) ∧
      ∀ (B₁ : Type) [Group B₁] [TopologicalSpace B₁] [Pf B₁] (u : B₁ →* ℤ_[p]ˣ) (g' k' : ℕ) (M : Mx u g' k' O E) (τ : Fin k' ≃ Fin k) (v : ℤ_[p]ˣ), g' = g → (∀ q, M.j q = j q) →
        (∀ e, u (M.π (f e)) = χ (π (f e))) → (∀ b, IsConj (M.S.c b (ofAdd (v : ℤ_[p]))) (T.c (τ b) (ofAdd 1))) → IsImageOfCurveGroupOver M (M.π.comp f).toMonoidHom.range := by
  classical
  obtain ⟨k, L', ι, φ, a', ιs, hφ, ιχ, fj, h1, h2, h3⟩ := layer_cusp_conj_of_mem_openSubgroup hS hT hL ji hN ha hO hn oo tf no
  let s : Fin _ ↪ Fin k := (Fintype.equivFin {b // a' b = 0}).symm.toEmbedding.trans (.subtype _)
  have s1 (i) : a' (s i) = 0 := ((Fintype.equivFin {b // a' b = 0}).symm i).2
  have s2 (b) (h : a' b = 0) : b ∈ Set.range s := ⟨Fintype.equivFin _ ⟨b, h⟩, by simp [s]⟩
  have s3 (b) (h : b ∉ Set.range s) := h1 b fun c => h (s2 b c)
  obtain ⟨T, ta, tb, tc⟩ := hF p _ k _ O L'.N.S φ a' _ s hφ s1 s3
  have tc' (i t) : IsConj (T.c i (ofAdd t)) (φ (L'.N.S.c (s i) (ofAdd t))) := by simpa only [one_mul] using isConj_ofAdd_mul_map_of_isConj _ _ φ _ (tc i) t
  have s4 (b t) (h : b ∉ Set.range s) : φ (L'.N.S.c b (ofAdd t)) = 1 := map_ofAdd_eq_ofAdd_mul_of_map_one φ.toMonoidHom φ.continuous _ 1 1 (s3 b h) t
  refine ⟨_, _, T, fun b => ?_, fun i q t h0 hq => ?_, fun e σ hσ => ?_, fun B₁ _ _ _ u g' k' M τ v hg hj hu hc => ?_⟩
  · obtain ⟨i, q, t, h0, h⟩ := h2 _ (s1 b)
    obtain ⟨w, hw⟩ := isConj_iff.1 (tc b).symm
    exact ⟨i, w * q, t, h0, by rw [← hw]; push_cast; rw [h]; group⟩
  · obtain ⟨b, v, r, h0, h⟩ := h3 i q t h0 hq
    obtain ⟨b, rfl⟩ := s2 b h0
    obtain ⟨w, hw⟩ := isConj_iff.1 (tc' b r)
    exact ⟨b, v * w, ofAdd r, by rw [h, ← hw]; congr 1; group⟩
  · obtain ⟨e, rfl⟩ := ιs e
    have c (x) : φ (KernelConj L'.N e x) = σ (φ x) := Subtype.ext (ji (by rw [hσ, ← fj, ← fj, j_kernelConj]; simp))
    obtain ⟨k1, k2⟩ := L'.N.mark e _ (j_kernelConj L'.N e)
    rw [ιχ]
    refine ⟨fun b => ?_, fun l l' hl hl' => ?_⟩
    · obtain ⟨b', hb⟩ := k1 (s b)
      have hb' := (φ.toMonoidHom.map_isConj hb).trans (b := φ _) (c _ ▸ σ.toMonoidHom.map_isConj (tc b).symm)
      by_cases h : b' ∈ Set.range s
      · obtain ⟨b', rfl⟩ := h
        exact ⟨b', (tc' _ _).trans hb'⟩
      change IsConj (φ _) (σ _) at hb'
      rw [s4 _ _ h, isConj_one_right] at hb'
      have := hσ (T.c b (ofAdd 1))
      rw [hb', eq_comm, OneMemClass.coe_one, map_one j, conj_eq_one_iff, map_eq_one_iff _ ji, OneMemClass.coe_eq_one] at this
      exact ((cusp_ne_one_and_eq_of_isConj hT (Nv_of_isOpen_subgroup₂ hN oo) T b).1 this).elim
    have z (l : O →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (T.c i t) = 1) (b t) : l.comp φ (L'.N.S.c b t) = 1 := by
      change l (φ (L'.N.S.c b (ofAdd (toAdd t)))) = 1
      by_cases h : b ∈ Set.range s
      · obtain ⟨b, rfl⟩ := h
        exact (isConj_iff_eq.1 (l.toMonoidHom.map_isConj (tc' b _))).symm.trans (hl _ _)
      rw [s4 _ _ h, map_one]
    have := k2 _ _ (z l hl) (z l' hl')
    simp only [ProPSurfaceGroup.om, ta, tb, Function.comp, ← c] at this ⊢
    exact this
  subst hg
  have := hM p k k' L' B₁ O E u M (f.comp ι) φ a' (τ.toEmbedding.trans s) v hφ (fun i => s1 _)
    (fun b h => s3 b fun ⟨c, hc⟩ => h ⟨τ.symm c, by simpa using hc⟩) (fun q => (fj q).trans (hj _).symm) (fun e => (hu _).trans (ιχ e)) fun i => (hc i).trans (tc _)
  convert this using 1
  ext x
  exact ⟨fun ⟨e, h⟩ => by obtain ⟨e, rfl⟩ := ιs e; exact ⟨e, h⟩, fun ⟨e, h⟩ => ⟨ι e, h⟩⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
