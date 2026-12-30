import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.Identities

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {m k r : ℕ}

theorem exists_left_inverse_of_linearIndependent_map {K F : Type} [Field K] [Field F] (ι : K →+* F) (b : Matrix (Fin k) (Fin r) K)
    (h : LinearIndependent F fun j i => ι (b i j)) : ∃ c : Matrix (Fin r) (Fin k) K, c * b = 1 := by
  have hk : LinearMap.ker (Matrix.toLin' b) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    funext j
    refine ι.injective ?_
    rw [Pi.zero_apply, map_zero]
    refine Fintype.linearIndependent_iff.1 h (fun j => ι (w j)) ?_ j
    funext i
    have h1 := congrArg ι (congrFun hw i)
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h2 := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h2

theorem left_ev {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {T : Fin (m + 1) → Prop}
    {ρ : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) Ψ T ρ) (b : Matrix (Fin k) (Fin r) (LeafSeriesFractionField m CC))
    (h : LinearIndependent (LeafSeriesFractionField m CC) fun j i => b i j)
    (hb : ∀ i j, ∃ f g : PS m CC, Cv T ρ f ∧ Cv T ρ g ∧ kill T f = f ∧ kill T g = g ∧ g ≠ 0 ∧ b i j * ik g = ik f) :
    entriesMemLocalRing x b ∧ ∃ c : Matrix (Fin r) (Fin k) Ψ, c * b.map x.ev = 1 := by
  let A0 : Subring (PS m CC) := faceConvergentSubring T ρ ⊓ (kill T).eqLocus (RingHom.id _)
  let K0 : Subfield (LeafSeriesFractionField m CC) := Subfield.closure (A0.map ik : Set (LeafSeriesFractionField m CC))
  have hle : K0.toSubring ≤ x.L := by
    intro y hy
    obtain ⟨u, hu, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hy
    rw [Subring.closure_eq] at hu hw
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨g, hg, rfl⟩ := hw
    by_cases hg0 : g = 0
    · rw [hg0, map_zero, div_zero]
      exact x.L.zero_mem
    · have h2 : kill T g = g := hg.2
      refine x.mem_L_of_mul_ik_eq hf.1 hg.1 (by rwa [h2]) (div_mul_cancel₀ _ ?_)
      exact (map_ne_zero_iff _ (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC))).2 hg0
  have hm : ∀ i j, b i j ∈ K0 := fun i j => by
    obtain ⟨f, g, h1, h2, h3, h4, h5, h6⟩ := hb i j
    have h7 : (ik g : LeafSeriesFractionField m CC) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC))).2 h5
    rw [eq_div_of_mul_eq h7 h6]
    exact K0.div_mem (Subfield.subset_closure ⟨f, ⟨h1, h3⟩, rfl⟩) (Subfield.subset_closure ⟨g, ⟨h2, h4⟩, rfl⟩)
  refine ⟨fun i j => hle (hm i j), ?_⟩
  obtain ⟨c, hc⟩ := exists_left_inverse_of_linearIndependent_map K0.subtype (Matrix.of fun i j => (⟨b i j, hm i j⟩ : K0)) h
  let ev0 : K0 →+* Ψ := x.gaussPointEvalHom.comp (Subring.inclusion hle)
  refine ⟨c.map ev0, ?_⟩
  rw [← matrix_map_ringHom_one ev0, ← hc, Matrix.map_mul]
  rfl

theorem isRestricted_radius_top_anti (S : Con p CC μ0 m k r) {n n' : ℕ} (hn : n' ≤ n) {f : PS m CC}
    (hf : MvPowerSeries.IsRestricted (S.rad n ⊤) f) : MvPowerSeries.IsRestricted (S.rad n' ⊤) f := by
  refine (tateRestrictionBound_thm (S.rad n ⊤) (S.rad n' ⊤) (fun i => (radius_pos_and_lt_one₂ S _ _ i).1) fun i => ?_).1 hf
  refine Fin.cases ?_ (fun j => ?_) i
  · exact S.ρ_mono _ hn
  · exact S.ρ_mono _ (Nat.sub_le_sub_right hn _)

variable [CompleteSpace CC] {S : Con p CC μ0 m k r}

theorem exists_disc_matrix_gauge (W : Tw2 S) (hL : S.Lat) (b : ∀ z, Matrix (Fin k) (Fin r) (W.fd z).Ψ)
    (c : ∀ z, Matrix (Fin r) (Fin k) (W.fd z).Ψ) (hf : ∀ z, W.toTw0.Frame z (b z) (c z))
    (z : Ix m) (hz : z.a = ⊤) : ∃ AD : Matrix (Fin r) (Fin r) (T1 CC),
      ∀ z' hz' hn, ∃ B, (W.toTw0.pt z' (b z') (c z')).Gauge B (AD.map (W.ψ z hz z' hz' hn)) := by
  obtain ⟨β, B, hli, hβ, hB, hna⟩ := hL z.n
  have cv : ∀ z' : Ix m, z'.a = ⊤ → z'.n ≤ z.n → ∀ f : PS m CC, MvPowerSeries.IsRestricted (S.rad z.n ⊤) f →
      Cv (dead z'.a) (S.rad z'.n z'.a) f := fun z' hz' hn f h => by
    rw [hz']
    exact Cv_of_isRestricted _ (isRestricted_radius_top_anti S hn h)
  choose t ht using fun i j => W.ψ_lift z hz (B i j) (cv z hz le_rfl _ (hB i j).1)
  refine ⟨Matrix.of t, fun z' hz' hn => ?_⟩
  let bm : Matrix (Fin k) (Fin r) (LeafSeriesFractionField m CC) := Matrix.of fun i j => β j i
  obtain ⟨hb, c', hc'⟩ := left_ev (W.pl z') bm hli fun i j => by
    obtain ⟨K, f, g, h1, h2, h3, h4, h5, h6, -⟩ := (hβ j).2 i
    exact ⟨f, g, cv z' hz' hn f h1, cv z' hz' hn g h2, by rw [← sp_apply_eq_kill_dead, hz', h3], by rw [← sp_apply_eq_kill_dead, hz', h4], h5, h6⟩
  obtain ⟨mE, eE⟩ := entriesMemLocalRing_and_map_ev_eq_pointMatrix W.toTw0 z' S.e_mem
  obtain ⟨mA, eA⟩ := entriesMemLocalRing_and_map_ev_eq_pointMatrix W.toTw0 z' S.A_mem
  have mB : entriesMemLocalRing (W.pl z') (B.map ik) := fun i j => (W.pl z').ik_mem_L_of_Cv (cv z' hz' hn _ (hB i j).1)
  have k1 : S.mK z'.a S.e * bm = bm := by
    rw [hz']
    ext i j
    exact congrFun (hβ j).1 i
  have k2 : bm.map S.D + S.mK z'.a S.A * bm = bm * B.map ik := by
    rw [hz']
    ext i j
    refine (congrFun (hna j) i).trans ?_
    rw [Finset.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have p1 : W.toTw0.mat z' S.e * bm.map (W.pl z').ev = bm.map (W.pl z').ev := by
    rw [← eE, ← matrix_map_ev_mul _ mE hb, k1]
  have eB : (Matrix.of t).map (W.ψ z hz z' hz' hn) = (B.map ik).map (W.pl z').ev := by
    ext i j
    exact (ht i j).2 z' hz' hn
  have p2 : (bm.map (W.pl z').ev).map (W.fd z').D + W.toTw0.mat z' S.A * bm.map (W.pl z').ev =
      bm.map (W.pl z').ev * (Matrix.of t).map (W.ψ z hz z' hz' hn) := by
    rw [eB, ← eA, ← matrix_map_derivation_map_ev W.toTw0 z' hb, ← matrix_map_ev_mul _ mA hb,
      ← matrix_map_ev_add _ (In_D W.toTw0 z' hb) (entriesMemLocalRing_mul _ mA hb), k2, matrix_map_ev_mul _ hb mB]
  exact ⟨_, gauge_of_frame_change (W.toTw0.pt z' (b z') (c z')) (b z') _ (c z') _ _ _ rfl (hf z').1 (hf z').2 p1 p2
    (det_of_left _ _ _ c' _ (hf z').2 p1 hc')⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
