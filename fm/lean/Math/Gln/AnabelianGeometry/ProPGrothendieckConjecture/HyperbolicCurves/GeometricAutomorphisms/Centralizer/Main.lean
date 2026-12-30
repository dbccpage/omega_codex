import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GeometricAutomorphisms.Centralizer.LinearityOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GeometricAutomorphisms.Centralizer.GroupAutomorphism

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem auxiliaryStatement_of_steps (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (x0 : ProPGrothendieck.HyperbolicCurves.X0) (x3 : ProPGrothendieck.HyperbolicCurves.X3) : ProPGrothendieck.HyperbolicCurves.FiniteImageNongeometricAutomorphism := by
  rintro p _ P K Ω E _ _ _ _ _ L _ C _ _ _ _ j p2 pP ⟨k, _, _, _, sp⟩ f d c jc js jk ⟨x, y, ab⟩ ni
  obtain ⟨t, t1, t2⟩ : ∃ t ∈ L, Transcendental K t := let ⟨t, o⟩ := (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero)).1; ⟨t, t.2, fun m => o (isAlgebraic_iff.2 m)⟩
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero k := (algebraMap k K).charZero
  have tr : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, ← hs_tr L, d]
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero tr k⟮t⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen k t, fun o => t2 ((isAlgebraic_iff.1 o).tower_top K)⟩⟩)
  obtain ⟨M, D, m1, m2, m3, m4, m5, -, m7⟩ := fg_mod (k := k) f d c t1
  have := hs_alg m2
  have tm := (hs_tr M).trans tr
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have fx : ∀ g : Ω ≃ₐ[M] Ω, (∀ x ∈ Set.range (algebraMap K Ω), g x = x) → ∀ x ∈ L, g x = x := fun g o x m =>
    (adjoin_le_iff.2 fun z w => g.commutes ⟨z, w⟩ : adjoin K (M : Set Ω) ≤ (RingHom.eqLocusField (g : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : K => o _ ⟨c, rfl⟩) (m4 m)
  have ak : ∀ x ∈ Set.range (algebraMap K Ω), IsAlgebraic k x := fun _ ⟨c, e⟩ => e ▸ (isAlgebraic_iff_of_constantExtension k K _).1 (isAlgebraic_algebraMap c)
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := M) (C := D) (M := L) (isAlgebraic_iff_of_constantExtension k K) ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M D = klJ L C := r3.trans (Set.ext fun u => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (m7 V v)))
  have r5 : Function.Surjective ρ := fun u => r4 u (fx u fun x m => (hs_mem _).1 u.2 x (ak x m))
  have nu : ∀ P u, ρ u ∈ NuS M D P ↔ u ∈ NuS L C P := fun P u => by
    rw [klE, klE]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  obtain ⟨-, k2, k3, -⟩ := kl_main p P k Ω M M le_rfl D _ m1 m1 tm m5 rfl
  obtain ⟨F, _, _, _, _, i, j1, j2, j3⟩ := mvQ k2 k3
  have jn : ∀ u, i (ρ u).1 = 1 ↔ u ∈ NuS L C P := fun u => (SetLike.ext_iff.1 j3 _).trans ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).trans (nu P u))
  have ab' : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := ⟨ρ x, ρ y, fun o => ab ((nu _ _).1 (by simpa using o))⟩
  have H : fgD p P D i := ⟨p2, pP, sp, m1, tm, m5, j1, j2, j3, ab', fun u m o => j3.ge (((sm p P k Ω M D p2 pP ⟨k, _, Algebra.id k, inferInstance, sp⟩ m1 tm m5 ab' M le_rfl D m1
    (fun _ h => h) m5).2.2 u fun v w _ => j3.le (by simp [MonoidHom.mem_ker, ← o v w])).2 m)⟩
  obtain ⟨ι, e0⟩ : ∃ ι : (Ω ≃ₐ[L] Ω) →* Ω ≃ₐ[M] Ω, ∀ g x, ι g x = g x :=
    ⟨.mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x, m3 x x.2⟩) fun _ _ => rfl, fun _ _ => rfl⟩
  have e1 : ∀ u, (ρ u).1 = ι u := fun u => AlgEquiv.ext fun x => (r0 u x).trans (e0 _ x).symm
  have e2 : ∀ g, ι g ∈ ProPGrothendieck.Ge M ↔ g ∈ ProPGrothendieck.Ge L := fun g => by simp only [hs_mem, e0, isAlgebraic_iff_of_constantExtension k K]
  have e3 : ∀ v ∈ ProPGrothendieck.Ge M, ∃ u, ι u = v := fun v m => let ⟨u, o⟩ := r5 ⟨v, m⟩; ⟨u, (e1 u).symm.trans (congrArg Subtype.val o)⟩
  have e4 : ∀ g, j g = 1 → i (ι g) = 1 := fun g o => by
    obtain ⟨n, a, rfl⟩ := jk.le o
    exact (congrArg i (e1 n)).symm.trans ((jn n).2 a)
  have n0 := Ge_normal₃ M
  have := n0.map i j2
  have := hs_gal L
  obtain ⟨Z, n1, z1, z2⟩ : ∃ Z : Subgroup (Ω ≃ₐ[M] Ω), Z.Normal ∧ IsClosed (Z : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ u, u ∈ Z ↔ ∀ v ∈ ProPGrothendieck.Ge M, i v * i u = i u * i v :=
    ⟨(Subgroup.centralizer ((ProPGrothendieck.Ge M).map i : Set F)).comap i, inferInstance, (Set.isClosed_centralizer _).preimage j1, fun u => ⟨fun h v m => h _ ⟨v, m, rfl⟩, by
      rintro h _ ⟨v, m, rfl⟩
      exact h v m⟩⟩
  have kj : ∀ g, j g = 1 ↔ ι g ∈ ProPGrothendieck.Ge M ∧ ι g ∈ Z := fun g => ⟨fun o => ⟨(e2 g).2 (let ⟨n, _, w⟩ := jk.le o; w ▸ n.2), (z2 _).2 fun v _ => by simp [e4 g o]⟩,
    fun ⟨a, b⟩ => jk.ge ⟨⟨g, (e2 g).1 a⟩, (jn _).1 ((congrArg i (e1 _)).trans (H.ct _ a ((z2 _).1 b))), rfl⟩⟩
  simp only [HasInfiniteOuterImage₂, not_forall, not_exists, not_and, not_not] at ni
  obtain ⟨U, hU⟩ := ni
  obtain ⟨Δ, d1, d2⟩ := exists_finiteIndex_conj_inv_mul_mem ι ⟨by
    rintro _ ⟨g, rfl⟩ s
    refine ⟨.ofRingEquiv (f := (s * ι g * s⁻¹).toRingEquiv) fun z => fx _ ?_ z z.2, AlgEquiv.ext fun _ => e0 _ _⟩
    rintro _ ⟨c, rfl⟩
    obtain ⟨b, o⟩ : ∃ b, algebraMap K Ω b = s.symm (algebraMap K Ω c) := ⟨_, (s.symm.restrictScalars k).restrictNormal_commutes K c⟩
    refine s.eq_symm_apply.1 ((e0 _ _).trans ?_)
    change g (s.symm _) = _
    rw [← o]
    exact (g.restrictScalars K).commutes b⟩ (ProPGrothendieck.Ge M ⊔ Z) U fun g m => by
      obtain ⟨u, u1, u2⟩ := hU g m
      have : ι (u * g) ∈ Z := (z2 _).2 fun v o => by
        obtain ⟨w, rfl⟩ := e3 v o
        have := e4 _ (jk.ge (u2 w ((e2 w).1 o)))
        rw [map_mul, map_mul, map_mul ι, map_mul, map_mul ι, map_mul, map_inv, map_inv, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
        exact this.symm
      simpa using mul_mem (Subgroup.mem_sup_left (inv_mem ((e2 u).2 u1))) (Subgroup.mem_sup_right this : _ ∈ ProPGrothendieck.Ge M ⊔ Z)
  by_contra h
  refine not_forall_exists_lift_of_index_ne_zero x0 x3 H Δ d1 fun s => ?_
  obtain ⟨z, y1, y2⟩ := exists_continuous_mulAut_of_mem_sup ι (continuous_galois_monoidHom_of_apply_eq ι e0) (ProPGrothendieck.Ge M) Z (isClosed_Ge M) z1 e3 j jc js kj s.1 (d2 _ s.2)
  obtain ⟨θ, a1, a2⟩ := not_not.1 (fun o => h ⟨z, y1, fun e => by
    obtain ⟨g, rfl⟩ := js e
    obtain ⟨t, b1, b2, -⟩ := y2 g
    exact ⟨_, (Ge_normal₃ L).conj_mem _ ((e2 (g⁻¹ * t)).1 (by simpa using b2)) g, by simp [b1]⟩, o⟩)
  refine ⟨θ.restrictScalars k, fun x o => a1 x ((isAlgebraic_iff_of_constantExtension k K x).2 o), fun v o => ?_⟩
  obtain ⟨g, rfl⟩ := e3 v o
  obtain ⟨t, b1, b2, b3⟩ := y2 g
  obtain ⟨w, w1, w2⟩ := a2 g
  have b4 : ι t ∈ ProPGrothendieck.Ge M := by simpa using mul_mem o b2
  have b5 : j (t⁻¹ * w) = 1 := by simp [w2, b1]
  refine ⟨ι w, by simpa using mul_mem b4 ((kj _).1 b5).1, fun x => by rw [e0, e0]; exact w1 x, ?_⟩
  have b6 := e4 _ b5
  have b7 := H.ct _ (mul_mem (inv_mem (n0.conj_mem _ o s.1)) b4) ((z2 _).1 b3)
  simp only [map_mul, map_inv, inv_mul_eq_one] at b6 b7
  exact (b7.trans b6).symm
end ProPGrothendieck.HyperbolicCurves
