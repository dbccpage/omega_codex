import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ApproxIdentitySeparation
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SpectralComparison SimpleTraceFormula.Sep JacquetLanglandsIdentity
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} (s : L2Setting K n c) (hn : 0 < n) (hc : 0 < c)
include hn hc
theorem compactApproximateIdentity₂ : CompactApproximateIdentity s.π s.μ :=
  have : NeZero n := ⟨hn.ne'⟩
  compactApproximateIdentity_of_smoother _ s.hD ((soft K n).disc hn c hc) (((soft K n).fd hn c hc s.μ inferInstance).2 _ s.hD)
    (CuspidalSpectrum.smoother (soft K n) (smoothedCuspFormsBounded_of_adelicGroupProperties soft K n c s.μ s.D s.hD hn hc))
theorem irr {τ} (t : Triv c τ) : s.π.IrrSub (s.Z τ) := ((cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc).2.2.1 _).2 ⟨τ, t, rfl⟩
theorem expand {W : s.π.E →L[ℂ] s.π.E} {a} (h : HasTr W a) (g : Finset (Cusp K (Fin n))) (x : Cusp K (Fin n) → ℂ)
    (h1 : ∀ τ ∈ g, Triv c τ ∧ HasTr (s.p τ * W * s.p τ) (x τ)) (h2 : ∀ τ ∉ g, Triv c τ → ∀ y ∈ s.Z τ, W y = 0) :
    a = ∑ τ ∈ g, x τ := by
  have b := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  have inj : ∀ τ ∈ g, ∀ τ' ∈ g, s.Z τ = s.Z τ' → τ = τ' := fun τ a τ' a' => b.2.2.2.1 τ τ' (h1 τ a).1 (h1 τ' a').1
  let p : Submodule ℂ s.π.E → s.π.E →L[ℂ] s.π.E := fun Z => if h : ∃ τ, s.Z τ = Z then s.p h.choose else 0
  have pe : ∀ τ, p (s.Z τ) = s.p τ := fun τ => by
    have h : ∃ τ', s.Z τ' = s.Z τ := ⟨τ, rfl⟩
    have e := h.choose_spec
    simp only [p, dif_pos h, L2Setting.p]
    congr 1
  obtain ⟨t, t1, t2⟩ := (exp _ s.π b.2.2.2.2.1 b.2.2.2.2.2.1).2 W a (g.image s.Z) p h (fun Z hZ => by
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hZ
    have := (irr s hn hc (h1 τ hτ).1).1.hop
    exact ⟨irr s hn hc (h1 τ hτ).1, fun y => by
      rw [pe]; exact ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩⟩)
    fun Z hZ m => by
      obtain ⟨τ, a, rfl⟩ := (b.2.2.1 _).1 hZ
      exact h2 τ (fun e => m (Finset.mem_image_of_mem _ e)) a
  rw [t2, Finset.sum_image inj]
  exact Finset.sum_congr rfl fun τ hτ => uniq (pe τ ▸ t1 _ (Finset.mem_image_of_mem _ hτ)) (h1 τ hτ).2
theorem p_mem (τ) (y) : s.p τ y ∈ s.Z τ :=
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.starProjection_apply_mem _ _
theorem loc_iso {F : Type} [Field F] [NumberField F] {u : Pl F} {w : Pl K} (ι : GLv (Fin n) u →* GLv (Fin n) w)
    (ci : Continuous ι) (si : Function.Surjective ι) {P} (t : Triv c P) {ρ : Rp (GLv (Fin n) u)} (g : ρ.Good)
    (ψ : ρ.Y →ₗ[ℂ] s.π.E) (ψ0 : ψ ≠ 0) (m : ∀ y, ψ y ∈ s.Z P) (it : ∀ g y, ψ (ρ.π g y) = s.π.ρ (finitePlaceEmbeddingGL w (ι g)) (ψ y)) :
    IsIsomorphicRep ρ ⟨(P.loc w).Y, (P.loc w).π.comp ι⟩ := by
  obtain ⟨il, φ, φ0, iφ, iφ'⟩ := (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc).2.2.2.2.2.2.1 P t w
  obtain ⟨E, -, -, -, e4⟩ := Glob.ex_E (soft K n) w
  have lS := (soft K n).lgS {w}
  have j2 : ∀ g, TensorTestFunction.j2 E g = finitePlaceEmbeddingGL w g := fun g => by
    show E.symm (1, g) = _
    rw [e4]; exact one_mul _
  have G := generates_factorInclusions E
  have G' : Gen2 (j1 E) ((finitePlaceEmbeddingGL w).comp ι) := ⟨G.c1, (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w).comp ci, fun a b => by
    simpa only [j2] using! G.comm a (ι b), fun h => by
      obtain ⟨a, b, e⟩ := G.surj h
      obtain ⟨b, rfl⟩ := si b
      exact ⟨a, b, by rw [e, j2]; rfl⟩⟩
  have gd : (⟨(P.loc w).Y, (P.loc w).π.comp ι⟩ : Rp (GLv (Fin n) u)).Good :=
    ⟨fun y => (il.1.1 y).preimage ci, il.1.2.1, fun W h => il.1.2.2 W fun g => by obtain ⟨g, rfl⟩ := si g; exact h g⟩
  obtain ⟨q, hq⟩ := (fac traceCalculus_holds _ _ _ (mv n u) _ _ G' lGrp_GLv s.π _ (irr s hn hc t) _ φ gd (adm_gl gd) φ0 iφ
    fun g y => iφ' (ι g) y).1 ρ ψ g ψ0 m it
  exact ⟨q.symm, fun g y => q.injective (by rw [hq, q.apply_symm_apply, q.apply_symm_apply])⟩
end
theorem transfer {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ} {c c' : ℝ} (s : L2Setting F n c)
    (s' : L2Setting K n c') (hn : 0 < n) (hc : 0 < c) (hc' : 0 < c') {G G' : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {j : G →* GA F (Fin n)} {j' : G' →* _}
    (f : Gen2 j j') {i : G →* GA K (Fin n)} (X : URep G) {τ P} (t : Triv c τ) (t' : Triv c' P) (a : Has X s.π j (s.Z τ))
    (a' : Has X s'.π i (s'.Z P)) :
    (∀ (u : Pl F) (w : Pl K) (ι : GLv (Fin n) u →* GLv (Fin n) w), Continuous ι → Function.Surjective ι →
      (∀ g, ∃ x, j x = finitePlaceEmbeddingGL u g ∧ i x = finitePlaceEmbeddingGL w (ι g)) → IsIsomorphicRep (τ.loc u) ⟨(P.loc w).Y, (P.loc w).π.comp ι⟩) ∧
    ∀ (l : ArchimedeanGL₄ F n →* GA K (Fin n)), Continuous l → (∀ g, ∃ x, j x = archimedeanInclusion g ∧ i x = l g) → ∀ h lam, Integrable h (mI F n) →
      s.Eig τ archimedeanInclusion (mI F n) h lam → s'.Eig P l (mI F n) h lam := by
  have hZ := irr s hn hc t
  have dc := (compactApproximateIdentity₂ s hn hc).disc
  refine ⟨fun u w ι ci si e => ?_, fun l cl e h lam ih ⟨cj, x, hx, x0, ev⟩ => ?_⟩
  · obtain ⟨il, φ, φ0, iφ, iφ'⟩ := (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) F n c s.μ s.D s.hD hn hc).2.2.2.2.2.2.1 τ t u
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by by_contra! h; exact φ0 (LinearMap.ext h)
    obtain ⟨B, B0, BZ, Bi⟩ := ex_map f X dc hZ a a' (iφ y) hy
    refine loc_iso s' hn hc' ι ci si t' il.1 (B.toLinearMap ∘ₗ φ) (fun z => B0 (congrArg (· y) z)) (fun y => BZ _)
      fun g y => ?_
    obtain ⟨x, e1, e2⟩ := e g
    show B (φ _) = _
    rw [iφ', ← e1, Bi, e2]; rfl
  · obtain ⟨B, B0, BZ, Bi⟩ := ex_map f X dc hZ a a' hx x0
    refine ⟨cl, B x, BZ _, B0, ?_⟩
    rw [← op_int (s.π.comp archimedeanInclusion cj) (s'.π.comp l cl) B (fun g y => ?_) ih, ev, map_smul]
    obtain ⟨x, e1, e2⟩ := e g
    show B (s.π.ρ (archimedeanInclusion g) y) = s'.π.ρ (l g) (B y)
    rw [← e1, Bi, e2]
theorem two {H H' G G'' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group H'] [TopologicalSpace H']
    [IsTopologicalGroup H'] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G''] [TopologicalSpace G'']
    [IsTopologicalGroup G''] {m : ℕ} {Λ : Fin (m + 1) → Subgroup H} {j : Fin (m + 1) → G →* H}
    (f : ∀ k, Gen2 (j k) (Λ k).subtype) {i : G →* H'} {i' : G'' →* H'} (f' : Gen2 i i') {π : UnitaryContinuousRep H} {π' : UnitaryContinuousRep H'} (dc : π.Disc)
    (dc' : π'.Disc) (X : URep G) (I R : π.E →L[ℂ] π.E) (hI : ∀ k g y, I (π.ρ (j k g) y) = π.ρ (j (k + 1) g) (I y))
    (hR : ∀ B, (∀ h, Commute (π.L h) B) → Commute R B) (T' : π'.E →L[ℂ] π'.E) (t : G → ℂ)
    (tr : ∀ g, HasTr (π.L (j 0 g) * (I * R)) (t g) ∧ HasTr (π'.L (i g) * T') (t g)) :
    ∃ (a : ℂ) (Q : π.E →L[ℂ] π.E) (P : π'.E →L[ℂ] π'.E), HasTr (I * R * Q) a ∧ HasTr (P * T') a ∧
      (∀ Z, π.IrrSub Z → ∀ y ∈ Z, ((∀ k, Has X π (j k) Z) → Q y = y) ∧ ((¬ ∀ k, Has X π (j k) Z) → Q y = 0)) ∧
      ∀ Z, π'.IrrSub Z → ∀ y ∈ Z, (Has X π' i Z → P y = y) ∧ (¬ Has X π' i Z → P y = 0) := by
  obtain ⟨a, a1, a2⟩ := exists_common_trace_isotypicProj_mul X (π.comp _ (f 0).c1) (π'.comp _ f'.c1) (I * R) T' t tr
  have h₀ := (tr 1).1
  rw [map_one, show π.L 1 = 1 from ContinuousLinearMap.ext π.one, one_mul] at h₀
  obtain ⟨Q, q1, q2, q3⟩ := all_P (fun k => IsotypicProjection₂ X (π.comp _ (f k).c1)) (I * R)
    (fun k k' => commute_isotypicProj_of_commute_action X (π.comp _ (f k').c1) _ fun g => (commute_isotypicProjection (f k) X _).symm)
    (fun k => ContinuousLinearMap.ext fun y => isotypicProj_eq_self X (isotypicProj_mem X (π.comp _ (f k).c1) y)) (fun k => ContinuousLinearMap.ext fun y =>
      (isotypicProj_intertwiner_apply X (π := π.comp _ (f k).c1) (π' := π.comp _ (f (k + 1)).c1) I (hI k) _).trans
        (congrArg I (congrArg (· y) (hR _ (commute_isotypicProjection (f k) X)).eq).symm)) h₀ a1
  refine ⟨a, Q, _, q1, a2, fun Z hZ y hy => ⟨fun q => q3 _ fun k => isotypicProjection_eq_self (f k) dc X hZ (q k) hy, fun q => ?_⟩,
    fun Z hZ y hy => ⟨fun q => isotypicProjection_eq_self f' dc' X hZ q hy, fun q => isotypicProjection_eq_zero f' dc' X hZ q hy⟩⟩
  obtain ⟨k, q⟩ := not_forall.1 q
  rw [← q2 k, mul_apply_eq_comp, isotypicProjection_eq_zero (f k) dc X hZ q hy, map_zero]
end SimpleTraceFormula.ApproxIdentitySeparation
namespace SimpleTraceFormula.SpectralComparison
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity ApproxIdentitySeparation
set_option maxHeartbeats 600000 in
theorem separationAndCuspidalExpansion_of_places (dict : PlacesAndIwahoriCommutation) : SeparationAndCuspidalExpansion := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd ho hn c sF sL I hc hI T N b v τ ok t
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨inj, rg, -⟩ := dict F L σ m n hp hd ho hn c sF sL I hc hI T N b ok
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u a a' => ok.2.1 u a' (ok.1 u a)
  have hZ := irr sF hn hc' t
  obtain ⟨X, hX⟩ := exX (flF b v) sF.π hZ sF.μ (CuspidalSpectrum.compactApproximateIdentity_sub (compactApproximateIdentity₂ sF hn hc') hZ.1)
  have mk : ∀ u : T, u ≠ v → ∀ g, ((1, Pi.mulSingle u g) : G0 n T) ∈ (ev (n := n) v).ker := fun u h g =>
    Pi.mulSingle_eq_of_ne (M := fun u : T => GLv (Fin n) u.1) h.symm g
  have dF := (compactApproximateIdentity₂ sF hn hc').disc
  have dL := (compactApproximateIdentity₂ sL hn hc).disc
  refine ⟨fun τ' => Has X sF.π (ApproxIdentitySeparation.iF b v) (sF.Z τ'), fun P => ∀ k, Has X sL.π (iL b v k) (sL.Z P), hX,
    fun τ' t' a => ?_, fun P t' a k => ?_, fun φ f C gF gL xF xL tr f1 f2 l1 l2 => ?_⟩
  · have r := transfer sF sF hn hc' hc' (generates_baseInclusion_ker_baseProj b v) X t t' hX a
    exact ⟨fun u hu => r.1 u u (MonoidHom.id _) continuous_id Function.surjective_id fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, j0_loc b dj u g⟩, r.2 archimedeanInclusion (continuous_id.prodMk continuous_const) fun g =>
      ⟨⟨(g, 1), rfl⟩, j0_inf b g, j0_inf b g⟩⟩
  · have r := transfer sF sL hn hc' hc (generates_baseInclusion_ker_baseProj b v) X t t' hX (a k)
    refine ⟨fun u hu => r.1 u _ _ (Units.continuous_map (continuous_matrix fun i j => (b.ιT_ext u k).1.1.comp
      (continuous_id.matrix_elem i j))) (fun g => ⟨GeneralLinearGroup.map (b.ιT u k).symm.toRingHom g, Units.ext
        (Matrix.ext fun i j => (b.ιT u k).apply_symm_apply _)⟩) fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, extensionEmbedding_mulSingle b inj rg k u g⟩, r.2 _ ((continuous_extensionEmbedding b k).comp
        (continuous_id.prodMk continuous_const)) fun g => ⟨⟨(g, 1), rfl⟩, j0_inf b g, rfl⟩⟩
  choose x hx using tr
  obtain ⟨a, Q, P, q1, a2, q, p⟩ := ApproxIdentitySeparation.two (generates_extensionInclusion_ker_proj b v) (generates_baseInclusion_ker_baseProj b v) dL dF X (cl I) (sL.R φ) (fun k g y =>
    (congrArg (fun h => I (sL.π.ρ h y)) (galoisConj_extensionEmbedding_succ b k g.1).symm).trans (hI.int _ y)) (fun B h => op_comm sL.π h φ)
    (C • sF.R f) (fun g => C * x g.1 g.2) fun g => ⟨(hx g.1 g.2).1, by
      rw [mul_smul_comm]; exact tr_smul C (hx g.1 g.2).2⟩
  have eF := expand sF hn hc' a2 gF (fun τ' => C * xF τ') (fun τ' h => ⟨(f1 τ' h).1, by
    have i := irr sF hn hc' (f1 τ' h).1
    refine (congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (tr_smul C (f1 τ' h).2.2)
    simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul]
    rw [(p _ i _ (op_mem' _ i.1 f (p_mem sF hn hc' τ' y))).1 (f1 τ' h).2.1]⟩) fun τ' h t' y hy => by
    have i := irr sF hn hc' t'
    simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul]
    by_cases q : Has X sF.π (ApproxIdentitySeparation.iF b v) (sF.Z τ')
    · rw [f2 τ' h t' q y hy, map_zero, smul_zero]
    · rw [(p _ i _ (op_mem' _ i.1 f hy)).2 q, smul_zero]
  have eL := expand sL hn hc q1 gL xL (fun R h => ⟨(l1 R h).1, by
    refine (congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (l1 R h).2.2
    simp only [mul_apply_eq_comp]
    rw [(q _ (irr sL hn hc (l1 R h).1) _ (p_mem sL hn hc R y)).1 (l1 R h).2.1]⟩)
    fun R h t' y hy => by
      have i := irr sL hn hc t'
      simp only [mul_apply_eq_comp]
      by_cases r : ∀ k, Has X sL.π (iL b v k) (sL.Z R)
      · rw [(q _ i y hy).1 r, l2 R h t' r y hy, map_zero]
      · rw [(q _ i y hy).2 r, map_zero, map_zero]
  rw [← eL, eF, Finset.mul_sum]
end SimpleTraceFormula.SpectralComparison
