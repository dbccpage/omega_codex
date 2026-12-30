import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem s1_of (lg' : LogarithmsOnPolynomialFunctions) (cg : CompactAutomorphismGroups) (ju : NoPlaneInnerError) (ph : WeightSignsExist) (fm : LogarithmsOnLayer) (pl : PlanesFromVectors) (sx : CommutingPairsBilinearForm) : C.S1 := by
  classical
  unfold PlanesFromVectors VirtuallySolubleAction.ForAllGroupRingPairs at pl
  unfold NoPlaneInnerError P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at ju
  intro p _ Y s t q hs q0 ht cm ps pt O cr
  obtain ⟨c0, c1, c2⟩ := cg p Y
  obtain ⟨V, ω, Λ, hV, _, nd, f⟩ := fm p Y O cr
  obtain ⟨A, a1, a2, a3, -⟩ := f s q hs
  obtain ⟨D, d1, d2, d3, d4, -⟩ := f t 1 ht
  have ss := (c1 s).1 ps
  have st := (c1 t).1 pt
  replace a1 (l : V) : lg s l.1 = A l := by simpa using a1 1 one_ne_zero (by simpa using ss) l
  replace d1 (l : V) : lg t l.1 = D l := by simpa using d1 1 one_ne_zero (by simpa using st) l
  have ni (k : MulAut Y.Q) : k ∈ Subgroup.normalizer (In Y : Set _) := by
    have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨g y, by ext; simp⟩⟩
    exact (In Y).normalizer_eq_top.ge trivial
  obtain ⟨G, g1, -, g3, g4, g5⟩ := ((c2 _ c0).2.1 ((c2 _ c0).1.1.trans inf_le_right)).2 s (ni s) ss
  obtain ⟨Γ, e1, e2, e3, e4, -⟩ := ((c2 _ g1).2.1 (g4.trans inf_le_left)).2 t (g5 t (ni t) ht.1 cm) st
  have ag := ((c2 _ e1).2.1 (e4.trans inf_le_left)).1
  have w (a b : ℂ_[p]) (φ) : lw (.single s a + .single t b) φ = a • lg s φ + b • lg t φ := by
    rw [lw, Finsupp.sum_add_index' (by simp) (by simp [add_smul])]; simp
  have su (a b : ℂ_[p]) : ∀ k ∈ (Finsupp.single s a + .single t b).support, k ∈ Γ := fun k h => (Finset.mem_union.1 (Finsupp.support_add h)).elim
    (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ e2 g3) fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ e3
  have K (φ) (h : IsPolynomialAlongLayer φ) (a b c d : ℂ_[p]) : br (lw (.single s a + .single t b)) (lw (.single s c + .single t d)) φ = 0 := by
    obtain ⟨W, ρ, L, m, _, -, k, -⟩ := ag _ lg' {φ} (by simpa using h)
    have i (ψ : W) : L ⟨s, e2 g3⟩ (L ⟨t, e3⟩ ψ) = L ⟨t, e3⟩ (L ⟨s, e2 g3⟩ ψ) := by
      have c (ψ : W) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (ρ (⟨t, e3⟩ ^ p ^ n) ψ - ψ)) atTop (nhds (L ⟨t, e3⟩ ψ)) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => by
        simpa [(k _ ψ).1, (k _ ψ).2.1] using (k ⟨t, e3⟩ ψ).2.2 y)
      refine tendsto_nhds_unique ((((L _).continuous_of_finiteDimensional.tendsto _).comp (c ψ)).congr fun n => ?_) (c _)
      rw [Function.comp, map_smul, map_sub]
      congr 2
      refine Subtype.ext (funext fun y => ?_)
      rw [(k _ _).1, (k _ _).2.1, (k _ _).2.1, (k _ _).1]
      simp only [lg, Function.comp, Subgroup.coe_pow, ← MulAut.mul_apply, (cm.pow_pow _ _).eq]
    have j (a b : ℂ_[p]) (ψ : W) : lw (.single s a + .single t b) ψ.1 = (a • L ⟨s, e2 g3⟩ ψ + b • L ⟨t, e3⟩ ψ).1 := by simp [w, (k _ ψ).2.1]
    lift φ to W using m φ (by simp)
    rw [br, j, j, j, j, ← Submodule.coe_sub, Submodule.coe_eq_zero]
    simp only [map_add, map_smul, i]; module
  have pq (l : V) : IsPolynomialAlongLayer l.1 := ⟨((hV _).1 l.2).1, O, 2, cr, fun z a b => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 a
    have u := (hV _).1 l.2
    have x1 := b x (by simp); have y1 := b y (by simp)
    ext z
    by_cases o : z ∈ O
    · simp [SurfaceGroupOuterActions.IteratedDifference₂, u.2.2, mul_mem, *]
    · simp [SurfaceGroupOuterActions.IteratedDifference₂, u.2.1, mul_mem_cancel_left, *]⟩
  have co : Commute A D := LinearMap.ext fun l => Subtype.ext (sub_eq_zero.1 (by simpa [br, lw, a1, d1] using K _ (pq l) 1 0 0 1))
  refine d4 (sx _ V ω A D _ nd (mt a3.1 q0) co (fun u v => ⟨a2 u v, by rw [d2, d3.2 .one, zero_mul]⟩) ?_)
  rintro a b c d β _ _ u m rfl rfl b0 v1 v3 v4
  by_contra v2
  have z := fun k h => (Finset.mem_union.1 h).elim (su a b k) (su c d k)
  obtain ⟨x, y, pn⟩ := ag _ pl _ _ O z cr.1 O V _ _ β 0 u m le_rfl (fun l => ⟨(hV _).1 l.2, by simp [w, a1, d1], by simp [w, a1, d1]⟩) (by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, co.eq]; module) v1 v2 v3 (by rwa [sub_zero])
  rw [sub_zero] at pn
  exact ag _ ju _ _ O z cr.1 β β x y b0 pn 0 e1.1 (fun S h => ⟨0, by simp, fun φ o => by simpa [ad, lw.eq_1 0] using K φ (h φ o) a b c d⟩) (fun _ => .inl rfl) (ph _ β β 0 b0 b0 (by simpa using fun _ _ => b0))
end ProPGrothendieck.SO.P
