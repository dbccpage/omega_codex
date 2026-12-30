import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem orthogonal_weights_of_two_embeddings {H0 : Subgroup (padicInertiaSubgroup p)} {F D : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (ρ : H0 →* MulAut F) (hp2 : p ≠ 2) (j1 j2 : F →* D) (hj1 : Continuous j1)
    (hj2 : Continuous j2) {W : Subgroup D} (hWn : W.Normal) (hWo : IsOpen (W : Set D)) {g' : ℕ}
    {a' b' : Fin g' → W} (hS : SurfSys p W g' a' b')
    (hPHI : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧
        (∃ s1 ∈ W, ∀ z, φ (j1 z) = s1 * j1 (ρ σ z) * s1⁻¹) ∧
        (∃ s2 ∈ W, ∀ z, φ (j2 z) = s2 * j2 (ρ σ z) * s2⁻¹) ∧ (∀ z, z⁻¹ * φ z ∈ W) ∧
        ∀ l l', IsHom p W l → IsHom p W l' →
          om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l')
    {c c' : F} {w w' : ℤ} (hw : WtC p ρ c w) (hw' : WtC p ρ c' w') (hww : w + w' ≠ 1)
    {y y' : D} (hy : ∃ (s : D) (y0 : F), y = s * j1 y0 * s⁻¹ ∧ IsLift (W.comap j1) c y0)
    (hy' : ∃ (s : D) (y0 : F), y' = s * j2 y0 * s⁻¹ ∧ IsLift (W.comap j2) c' y0) :
    Orth p a' b' y y' := by
  obtain ⟨s, y0, rfl, hy0⟩ := hy
  obtain ⟨s', y0', rfl, hy0'⟩ := hy'
  intro l hl hdual
  have hWo1 : IsOpen ((W.comap j1 : Subgroup F) : Set F) := hWo.preimage hj1
  have hWo2 : IsOpen ((W.comap j2 : Subgroup F) : Set F) := hWo.preimage hj2
  obtain ⟨H1, a, hH1o, hH1H0, -, ha, h1⟩ := hw (W.comap j1) (hWn.comap j1) hWo1 y0 hy0
  obtain ⟨H2, a2, hH2o, hH2H0, -, ha2, h2⟩ := hw' (W.comap j2) (hWn.comap j2) hWo2 y0' hy0'
  obtain ⟨H3, hH3o, hH3H0, h3⟩ := hPHI
  have hmem0 : y0 ∈ W.comap j1 := mem_of_isLift hy0
  have hmem0' : y0' ∈ W.comap j2 := mem_of_isLift hy0'
  have hyW' : s' * j2 y0' * s'⁻¹ ∈ W := hWn.conj_mem _ hmem0' s'
  by_contra hne
  refine tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one p (H0 := H0) (diffQuotientLimitZero_of_ne_two hp2) (H := H1 ⊓ H2 ⊓ H3) ?_ ?_ ha ha2 hww ?_
  · simp only [Subgroup.coe_inf]; exact (hH1o.inter hH2o).inter hH3o
  · exact fun z hz => hH1H0 hz.1.1
  intro σ hσ
  obtain ⟨u, hua, hu⟩ := h1 σ hσ.1.1
  obtain ⟨u', hua', hu'⟩ := h2 σ hσ.1.2
  obtain ⟨φ, hφc, ⟨s1, hs1, hφ1⟩, ⟨s2, hs2, hφ2⟩, hφW, hφom⟩ := h3 σ hσ.2
  refine ⟨u, u', hua, hua', ?_⟩
  have hφWm : ∀ z ∈ W, φ z ∈ W := fun z hz => by
    have := W.mul_mem hz (hφW z); simpa using this
  have hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (φ z)) := fun l hl =>
    ⟨hl.1.comp hφc.continuousOn hφWm, fun z hz z' hz' => by
      simp only [map_mul]; exact hl.2 _ (hφWm z hz) _ (hφWm z' hz')⟩
  have key := mul_sub_cyclotomic_mul_dual_eq_zero p hS φ hφWm hφh (Units.ne_zero _) hφom hyW'
    (multiplier_conj_image_in_double p ρ j1 hj1 hWn φ hφW hs1 σ hφ1 hmem0 s hu)
    (multiplier_conj_image_in_double p ρ j2 hj2 hWn φ hφW hs2 σ hφ2 hmem0' s' hu') hl hdual
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

def actionExtendsToDoubleMirror : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys p W g' a' b' → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧
        (∃ s ∈ W, ∀ z, φ (i' z) = s * i' (ρ σ z) * s⁻¹) ∧
        (∀ z, z⁻¹ * φ z ∈ W) ∧ ∀ l l', IsHom p W l → IsHom p W l' →
          om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l'

def mirrorLiftsDescend : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    ∀ (W : Subgroup D) (c : F) (y : D), W.Normal → IsOpen (W : Set D) → IsLift W (i' c) y →
      ∃ (s : D) (y0 : F), y = s * i' y0 * s⁻¹ ∧ IsLift (W.comap i') c y0

theorem weights_orthogonal_in_double_mirror (hGRP : MaximalityPassesToDouble p) (hliftsDescend : mirrorLiftsDescend p) (hactionExtends : actionExtendsToDoubleMirror p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (hM : MarkedGaloisHypotheses p H0 F ρ α β x)
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n) (hD : Dbl p x A B i i' r t c0)
    (hn1 : n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j))))
    (c c' : F) (w w' : ℤ) (hw : WtC p ρ c w) (hw' : WtC p ρ c' w') (hww : w + w' ≠ 1) :
    OrthAll p (i c) (i' c') ∧ OrthAll p (i' c) (i c') ∧ OrthAll p (i' c) (i' c') := by
  have hPF : ProP p F := hM.1.2.2.1
  have hp2 : p ≠ 2 := hM.1.1
  have hi : Continuous i := hD.2.2.1
  have hi' : Continuous i' := hD.2.2.2.1
  obtain ⟨-, -, hd1⟩ := hGRP F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  have hd2 := hliftsDescend F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  have hP : ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
      SurfSys p W g' a' b' → ∀ (j1 j2 : F →* D), (j1 = i ∨ j1 = i') → (j2 = i ∨ j2 = i') →
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧
          (∃ s1 ∈ W, ∀ z, φ (j1 z) = s1 * j1 (ρ σ z) * s1⁻¹) ∧
          (∃ s2 ∈ W, ∀ z, φ (j2 z) = s2 * j2 (ρ σ z) * s2⁻¹) ∧ (∀ z, z⁻¹ * φ z ∈ W) ∧
          ∀ l l', IsHom p W l → IsHom p W l' →
            om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l' := by
    intro W hWn hWo g' a' b' hS j1 j2 h1 h2
    obtain ⟨H, hHo, hHH0, hH⟩ := hactionExtends H0 F ρ g n α β x hM D G A B i i' r t c0 hD hn1 W hWn hWo
      g' a' b' hS
    refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
    obtain ⟨φ, hφc, hφi, ⟨s, hs, hφi'⟩, hφW, hφom⟩ := hH σ hσ
    have hj : ∀ j : F →* D, (j = i ∨ j = i') → ∃ s1 ∈ W, ∀ z, φ (j z) = s1 * j (ρ σ z) * s1⁻¹ := by
      rintro j (rfl | rfl)
      · exact ⟨1, W.one_mem, fun z => by simp [hφi]⟩
      · exact ⟨s, hs, hφi'⟩
    exact ⟨φ, hφc, hj j1 h1, hj j2 h2, hφW, hφom⟩
  refine ⟨fun W hWn hWo g' a' b' hS y y' hy hy' => ?_, fun W hWn hWo g' a' b' hS y y' hy hy' => ?_,
    fun W hWn hWo g' a' b' hS y y' hy hy' => ?_⟩
  · exact orthogonal_weights_of_two_embeddings p ρ hp2 i i' hi hi' hWn hWo hS (hP W hWn hWo g' a' b' hS i i' (.inl rfl) (.inr rfl))
      hw hw' hww (hd1 W c y hWn hWo hy) (hd2 W c' y' hWn hWo hy')
  · exact orthogonal_weights_of_two_embeddings p ρ hp2 i' i hi' hi hWn hWo hS (hP W hWn hWo g' a' b' hS i' i (.inr rfl) (.inl rfl))
      hw hw' hww (hd2 W c y hWn hWo hy) (hd1 W c' y' hWn hWo hy')
  · exact orthogonal_weights_of_two_embeddings p ρ hp2 i' i' hi' hi' hWn hWo hS
      (hP W hWn hWo g' a' b' hS i' i' (.inr rfl) (.inr rfl))
      hw hw' hww (hd2 W c y hWn hWo hy) (hd2 W c' y' hWn hWo hy')

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
