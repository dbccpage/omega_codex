import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem ringHom_map_sy {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) : φ (sy u v) = sy (fun t => φ (u t)) fun t => φ (v t) := by simp [sy]
theorem sy_add_sum_mul_right {R : Type} [CommRing R] {h n : ℕ} (u v : Ix h → R) (c : Fin n → R) (w : Fin n → Ix h → R) : sy u (fun t => v t + ∑ m, c m * w m t) = sy u v + ∑ m, c m * sy u (w m) := by
  simp only [sy, Finset.mul_sum, mul_add]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by ring)
theorem exists_norm_sy_eq_norm_coord {h : ℕ} (C : Type) [NormedField C] (t : Ix h) : ∃ β : Ix h → C, ∀ y, ‖sy y β‖ = ‖y t‖ := by
  rcases t with i | i
  · exact ⟨Pi.single (.inr i) 1, by simp [sy, Pi.single_apply]⟩
  · exact ⟨Pi.single (.inl i) 1, by simp [sy, Pi.single_apply]⟩
theorem linearIndependent_of_sy_dual {D : Type} [Field D] {h n : ℕ} (γ β : Fin n → Ix h → D) (e : ∀ l m, sy (γ l) (β m) = if l = m then 1 else 0) : LinearIndependent D γ := by
  refine Fintype.linearIndependent_iff.2 fun c hc m => ?_
  have k : ∀ u v : Ix h → D, sy u v = -sy v u := fun u v => by
    simp only [sy, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have := sy_add_sum_mul_right (β m) 0 c γ
  rw [show (fun t => (0 : Ix h → D) t + ∑ m, c m * γ m t) = 0 from funext fun t => by simpa using congrFun hc t] at this
  simpa [k (β m) (γ _), e] using this
theorem fn_of_det_ne_zero {I C D : Type} [NormedField C] [NormedField D] {𝒰 : Ultrafilter I} {l : (I → C) → D} (H : IsStandardPartMap 𝒰 l) {n : ℕ} (A : Matrix (Fin n) (Fin n) (fnR C 𝒰)) (w : Fin n → fnR C 𝒰)
    (v : I → Fin n → C) (e : ∀ᶠ i in 𝒰, ∀ a, (w a).1 i = ∑ m, (A a m).1 i * v i m) (d : (A.map H.hom).det ≠ 0) (m : Fin n) : Fn 𝒰 (v · m) := by
  have d0 : 0 < ‖l A.det‖ := norm_pos_iff.2 (by rwa [← H.hom_apply, RingHom.map_det])
  obtain ⟨M, hM⟩ := (A.adjugate.mulVec w m).2
  refine ⟨M / (‖l A.det‖ / 2), ?_⟩
  filter_upwards [e, hM, (H.nrm _ A.det.2).eventually (lt_mem_nhds (half_lt_self d0))] with i e1 e2 e3
  have e4 : fnEv 𝒰 i ∘ w = (A.map (fnEv 𝒰 i)).mulVec (v i) := funext e1
  have e5 : A.adjugate.map (fnEv 𝒰 i) = (A.map (fnEv 𝒰 i)).adjugate := RingHom.map_adjugate _ _
  have e6 : (A.map (fnEv 𝒰 i)).det = A.det.1 i := (RingHom.map_det _ _).symm
  rw [← fnEv_apply, RingHom.map_mulVec, e4, e5, Matrix.mulVec_mulVec, Matrix.adjugate_mul, e6] at e2
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul] at e2
  rw [le_div_iff₀' (half_pos d0)]
  exact (mul_le_mul_of_nonneg_right e3.le (norm_nonneg _)).trans e2
theorem eventually_ultrafilter_map_sum_smul {I C K : Type} [Field C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} {X B} {Y : NodalCurve K} {B' f q} (u : IsUltraproductCurve 𝒰 κ X B Y B' f q) {n : ℕ} (a : Fin n → I → C) (ω : Fin n → Y.Fn)
    (s : Finset (Fin n)) : ∀ᶠ i in 𝒰, f (∑ m ∈ s, κ (a m) • ω m) i = ∑ m ∈ s, a m i • f (ω m) i := by
  induction s using Finset.cons_induction with
  | empty => filter_upwards [u.hom 0 0 0] with i e using by simpa using e.2.1
  | cons m s _ ih =>
    filter_upwards [ih, u.hom (κ (a m) • ω m) (∑ m ∈ s, κ (a m) • ω m) 0, u.hom (ω m) 0 (a m)] with i e1 e2 e3
    rw [Finset.sum_cons, Finset.sum_cons, e2.1, e1, e3.2.1]

theorem gea_of_nrm_gen_overValuationSubring_per : FunctionAndNormValues₂ → DualisingSheafSections → ReductionSecondAuxiliaryStatement → PeriodStatement → GEa := by
  intro _ _ ovs per p h C _ _ _ _ hp hn I C₀ D K _ _ _ _ _ _ _ j 𝒰 l ν X B y Φ b κ O π Y B' f q ω hj H hν hX gs nt ⟨U₀, u1, u2⟩
  have nj : ∀ a, ‖j a‖ = ‖a‖ := hj.norm_map_of_map_zero (map_zero j)
  have : IsUltrametricDist C₀ := ⟨fun a b c => by simpa only [hj.dist_eq] using dist_triangle_max (j a) (j b) (j c)⟩
  have ov := fun g => ovs I C₀ K 𝒰 κ O ν X B Y B' f q g gs.uk (fun a => (gs.fn a).1) hν gs.ul
  have fj : ∀ a, κ a ∈ O → ∃ c : fnR C 𝒰, c.1 = j ∘ a ∧ H.hom c = π (κ a) := fun a m => by
    obtain ⟨M, hM⟩ := (gs.fn a).1.1 m
    exact ⟨⟨j ∘ a, M, hM.mono fun i e => (nj _).trans_le e⟩, rfl, ((gs.fn a).2 ⟨M, hM⟩).symm⟩
  have bs := gs.ul.bs h ω gs.bs
  choose! γ g1 g2 using fun i => per p h C hp hn C₀ j (X i) (B i) (y i) (Φ i) b (fun m => f (ω m) i) (hX i).2 (hX i).1
  have hβ : ∀ m, ∃ β : Ix h → fnR C 𝒰, ∀ᶠ i in 𝒰, ∀ a, sy (γ i a) (fun t => (β t).1 i) = if a = m then 1 else 0 := fun m => by
    obtain ⟨η, hη⟩ := (ov (ω m)).1 (nt m)
    have k : ∀ᶠ i in 𝒰, ∃ β : Ix h → C, ‖β‖ ≤ b * η ∧ ∀ a, sy (γ i a) β = if a = m then 1 else 0 := by
      filter_upwards [hη, bs] with i e1 e2
      obtain ⟨β, b1, b2⟩ := (hX i).2.fb _ (e2.2 ▸ Submodule.subset_span ⟨m, rfl⟩) η e1
      refine ⟨β, b1, fun a => ?_⟩
      rw [(g2 i e2 (Pi.single m 1) β).1 (by simpa [Pi.single_apply] using b2) a, Pi.single_apply]
      split_ifs <;> simp
    obtain ⟨β, e⟩ := k.choice
    exact ⟨fun t => ⟨(β · t), _, e.mono fun i e => (norm_le_pi_norm _ t).trans e.1⟩, e.mono fun i e => e.2⟩
  choose β hβ using hβ
  have sh : ∀ (U : Y.Sk (sm O) (sm O) B') (r : I → C₀), κ r = U.ρ → (∀ m, U.jt 0 (ω m) ∈ O) → (∀ᶠ i in 𝒰, CoordinatisedFunctionField.LiesOutside (q U.P i).2 (B i)) ∧ (∀ t, Fn 𝒰 fun i => j (r i) * y i (q U.P i) t) ∧
      ∃ c : Fin h → fnR C 𝒰, (∀ m, H.hom (c m) = π (U.jt 0 (ω m))) ∧ ∀ᶠ i in 𝒰, ∀ t, j (r i) * y i (q U.P i) t = ∑ m, (c m).1 i * γ i m t := fun U r hr hU => by
    obtain ⟨ε, ε0, _, -, e⟩ := (ov 0).2 1 (fun _ => U) (fun _ => r) fun _ => hr
    have o : ∀ᶠ i in 𝒰, CoordinatisedFunctionField.LiesOutside (q U.P i).2 (B i) := e.mono fun i ⟨S, s, _⟩ => (s 0).1 ▸ ⟨(S 0).ok.2.1.1, ((S 0).ok.2.2 _ (S 0).ok.2.1.2.1).1⟩
    refine ⟨o, fun t => ?_, ?_⟩
    · obtain ⟨α, hα⟩ := exists_norm_sy_eq_norm_coord C t
      refine ⟨b * ‖α‖ / ‖ε‖, e.mono fun i ⟨S, s, _⟩ => ?_⟩
      have := (hX i).2.ub (S 0) α
      rw [hα, (s 0).1, (s 0).2, norm_mul, mul_assoc] at this
      rwa [le_div_iff₀' (norm_pos_iff.2 ε0), norm_mul, nj]
    · have k : ∀ m, κ (r * fun i => NodalCurve.ev (f (ω m) i) (q U.P i)) = U.jt 0 (ω m) := fun m => by
        rw [map_mul, hr, (gs.ul.od _ _).1]; simp [NodalCurve.Sk.jt]
      choose c c1 c2 using fun m => fj _ (k m ▸ hU m)
      refine ⟨c, fun m => k m ▸ c2 m, ?_⟩
      filter_upwards [o, bs] with i e1 e2 t
      simp [g1 i e2 _ e1, cb, c1, Finset.mul_sum, mul_assoc]
  have gb : ∀ m t, Fn 𝒰 (γ · m t) := fun m t => by
    choose r hr using fun a => gs.uk.1 (U₀ a).ρ
    choose _ s2 c c1 c2 using fun a => sh (U₀ a) (r a) (hr a) (u1 a)
    refine fn_of_det_ne_zero H (Matrix.of c) (fun a => ⟨_, s2 a t⟩) (fun i m => γ i m t) (eventually_all.2 fun a => (c2 a).mono fun i e => e t) ?_ m
    convert u2 using 2
    ext a m
    exact c1 a m
  obtain ⟨G, hG⟩ : ∃ G : Fin h → Ix h → fnR C 𝒰, ∀ i m t, fnEv 𝒰 i (G m t) = γ i m t := ⟨fun m t => ⟨_, gb m t⟩, fun _ _ _ => rfl⟩
  have cg : ∀ (a : fnR C 𝒰) (c : I → C), (∀ᶠ i in 𝒰, fnEv 𝒰 i a = c i) → Fn 𝒰 c ∧ l c = H.hom a := fun a c e => by
    obtain ⟨M, hM⟩ := a.2
    exact ⟨⟨M, (hM.and e).mono fun i k => k.2 ▸ k.1⟩, (H.congr a.2 e).symm⟩
  refine ⟨fun m t => H.hom (G m t), linearIndependent_of_sy_dual _ (fun m t => H.hom (β m t)) fun a m => ?_, fun α a ha => ?_, fun U r hr hU => ?_⟩
  · rw [← ringHom_map_sy, ← (cg _ (if a = m then 1 else 0) ((hβ m).mono fun i e => by
      rw [ringHom_map_sy]; simp only [hG]; exact (e a).trans (by split_ifs <;> rfl))).2]
    split_ifs
    exacts [H.one, H.zero]
  · choose r hr using fun m => gs.uk.1 (a m)
    choose c c1 c2 using fun m => fj (r m) (hr m ▸ (ha m).1)
    choose A A1 A2 using fun t => H.sur (α t)
    obtain ⟨E, e1, e2⟩ : ∃ E : Ix h → fnR C 𝒰, (∀ t, H.hom (E t) = α t) ∧ ∀ᶠ i in 𝒰, FunctionVectorRelation j (X i) (B i) (y i) (f (∑ m, a m • ω m) i) fun t => fnEv 𝒰 i (E t) := by
      refine ⟨fun t => ⟨A t, A1 t⟩ + ∑ m, (c m - sy (G m) fun t => ⟨A t, A1 t⟩) * β m t, fun t => ?_, ?_⟩
      · have k : ∀ t, H.hom ⟨A t, A1 t⟩ = α t := A2
        simp [ringHom_map_sy, c2, hr, (ha _).2, k]
      · filter_upwards [eventually_ultrafilter_map_sum_smul gs.ul r ω Finset.univ, bs, eventually_all.2 hβ] with i k1 k2 k3
        simp only [hr] at k1
        rw [k1, g2 i k2]
        intro m
        simp only [map_add, map_sum, map_mul, map_sub, ringHom_map_sy, hG]
        rw [sy_add_sum_mul_right]
        simp [fnEv_apply, k3, c1]
    by_cases n : ‖α‖ < 1
    · have k : ∀ᶠ i in 𝒰, ‖fun t => fnEv 𝒰 i (E t)‖ ≤ 1 := by
        have : ∀ t, ∀ᶠ i in 𝒰, ‖fnEv 𝒰 i (E t)‖ < 1 := fun t => (H.nrm _ (E t).2).eventually (gt_mem_nhds (by
          rw [← H.hom_apply, e1]; exact (norm_le_pi_norm α t).trans_lt n))
        exact (eventually_all.2 this).mono fun i e => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t => (e t).le
      refine ⟨fun i => if ‖fun t => fnEv 𝒰 i (E t)‖ ≤ 1 then fun t => fnEv 𝒰 i (E t) else 0, fun t => e1 t ▸ cg _ _ (k.mono fun i e => by beta_reduce; rw [if_pos e]), fun _ i => ?_,
        (k.and e2).mono fun i e => by beta_reduce; rw [if_pos e.1]; exact e.2⟩
      beta_reduce
      split_ifs with e
      exacts [e, by simp]
    · exact ⟨fun i t => fnEv 𝒰 i (E t), fun t => e1 t ▸ cg _ _ (.of_forall fun _ => rfl), fun k => (n k).elim, e2⟩
  · obtain ⟨s1, s2, c, c1, c2⟩ := sh U r hr hU
    refine ⟨s1, fun t => ⟨s2 t, ?_⟩⟩
    rw [(cg (∑ m, c m * G m t) _ (c2.mono fun i e => by rw [e t]; simp only [map_sum, map_mul, hG]; rfl)).2]
    simp [cb, c1]
end ProPGrothendieck.NodalCurveReduction
