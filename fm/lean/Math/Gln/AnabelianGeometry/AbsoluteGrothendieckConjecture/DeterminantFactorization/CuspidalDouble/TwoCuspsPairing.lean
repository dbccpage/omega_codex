import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.ConjugateUniversalProperty
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem two_W {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    {N : Subgroup F} (hF : ProP p F) (hM : MarkSys p α β x) (hn : 2 ≤ n)
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] {A B : Fin (2 * g + n - 1) → (⊤ : Subgroup D)} {i i' : F →* D}
    {r : D →* F} {t : Fin n → D} {c0 : Fin n} (hD : Dbl p x A B i i' r t c0)
    {W : Subgroup D} (hWn : W.Normal) (hWo : IsOpen (W : Set D)) {U : Subgroup F}
    (hUo : IsOpen (U : Set F)) (hWr : ∀ w ∈ W, r w ∈ U) (hiW : ∀ f, i f ∈ W ↔ f ∈ U)
    {g'' m' : ℕ} {α'' β'' : Fin g'' → U} {y'' : Fin (m' + 1) → U} (hM'' : MarkSys p α'' β'' y'')
    (hC'' : CuspsOf x U y'') (hOB : ∀ s s' d d' : F, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N →
      s'⁻¹ * d' * s' ∈ N → IsCappedOrthogonal p α'' β'' y'' d d')
    {g' : ℕ} {a' b' : Fin g' → W} (hS : SurfSys p W g' a' b') {s s' y y' : D} (hy : y ∈ W)
    (hy' : y' ∈ W) (hsy : s⁻¹ * y * s ∈ N.map i) (hsy' : s'⁻¹ * y' * s' ∈ N.map i) :
    Orth p a' b' y y' := by
  obtain ⟨hPD, -, hi, hi', hr, hri, -, ht0, hit, hUP0, -⟩ := id hD
  have hUP : doubleUniversalProperty p x i i' t c0 := hUP0
  have hWc : IsClosed (W : Set D) := Subgroup.isClosed_of_isOpen W hWo
  obtain ⟨n0, hn0, hn0e⟩ := Subgroup.mem_map.mp hsy
  obtain ⟨n1, hn1, hn1e⟩ := Subgroup.mem_map.mp hsy'
  have hye : y = s * i n0 * s⁻¹ := by rw [hn0e]; group
  have hye' : y' = s' * i n1 * s'⁻¹ := by rw [hn1e]; group
  set j := (MulAut.conj s).toMonoidHom.comp i with hj
  have hjx : ∀ f, j f = s * i f * s⁻¹ := fun f => rfl
  have hjc : Continuous j := (continuous_mulAut_conj_toMonoidHom₂ s).comp hi
  have hiWj : ∀ f, j f ∈ W ↔ f ∈ U := fun f => by
    rw [hjx, ← hiW f]
    refine ⟨fun h => ?_, fun h => hWn.conj_mem _ h s⟩
    have := hWn.conj_mem _ h s⁻¹
    rwa [show s⁻¹ * (s * i f * s⁻¹) * s⁻¹⁻¹ = i f by group] at this
  have hd : n0 ∈ U := (hiWj n0).mp (by rw [hjx, ← hye]; exact hy)
  have e2 : (s' * s⁻¹) * j n1 * (s' * s⁻¹)⁻¹ = s' * i n1 * s'⁻¹ := by rw [hjx]; group
  have hd' : (s' * s⁻¹) * j n1 * (s' * s⁻¹)⁻¹ ∈ W := by rw [e2, ← hye']; exact hy'
  have hres := dual_pairing_conj_eq_zero p (UP_conj p hUP s) hjc ((continuous_mulAut_conj_toMonoidHom₂ s).comp hi')
    (by show s * t c0 * s⁻¹ = 1; rw [ht0]; group)
    (fun c => by
      show s * i (x c) * s⁻¹ = (s * t c * s⁻¹) * (s * i' (x c) * s⁻¹) * (s * t c * s⁻¹)⁻¹
      rw [hit c]; group)
    hPD hWo hUo (r := r.comp (MulAut.conj s⁻¹).toMonoidHom) (hr.comp (continuous_mulAut_conj_toMonoidHom₂ s⁻¹))
    (fun f => by
      show r (s⁻¹ * (s * i f * s⁻¹) * s⁻¹⁻¹) = f
      rw [show s⁻¹ * (s * i f * s⁻¹) * s⁻¹⁻¹ = i f by group, hri])
    (fun w hw => hWr _ (hWn.conj_mem w hw s⁻¹)) hiWj hM'' hC'' hS hd (s' * s⁻¹) hd' ?_ ?_
  · rw [hye, hye', ← e2]
    exact hres
  · intro lam hlam hlamy hlamd f hf
    refine hOB 1 f⁻¹ n0 (f⁻¹ * n1 * f) hd hf (by simpa using hn0) ?_ lam hlam hlamy hlamd
    rw [show f⁻¹⁻¹ * (f⁻¹ * n1 * f) * f⁻¹ = n1 by group]; exact hn1
  · intro s0 f0 hmem m hm hmd e
    obtain ⟨c1, hc1⟩ := hC''.1 e
    have h1 : IsLift W (s * i (x c1) * s⁻¹) (j (y'' e)) := isLift_map_of_continuous j hjc hiWj hc1
    have hlx : IsLift W (i (x c1)) (j (y'' e)) := isLift_of_isLift_conj₂ h1
    have e3 : s0 * j f0 * s0⁻¹ = (s0 * s) * i f0 * (s0 * s)⁻¹ := by rw [hjx]; group
    have hly : IsLift W (i f0) (s0 * j f0 * s0⁻¹) := by
      rw [e3]; exact isLift_conj_self hWc (e3 ▸ hmem)
    exact (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC.cusp_lifts_orthogonal p F g n α β x hF hM D _ A B i i' r t c0 hD hn c1 f0).1 W hWn hWo
      g' a' b' hS _ _ hly hlx m hm hmd

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
