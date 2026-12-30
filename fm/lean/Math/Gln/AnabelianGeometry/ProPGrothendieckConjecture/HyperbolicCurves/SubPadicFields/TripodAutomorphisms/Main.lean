import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.Graph
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.NonAbelian
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine
attribute [local instance] Ge_normal₃
section
variable (sm : TrivialCentraliserInfiniteImageUp) (nf : FullGroupMapsGeometric) {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group Q] [TopologicalSpace Q] [T2Space Q] {h : Ge L →* Q} (hp : p ≠ 2) (g : IsGaloisOverSubPadic p K) (mi : MissesAlgebraicNumber K) (ht : Transcendental K t) (e : K⟮t⟯ = L) (cv : Cv L C)
  (c : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap L Ω) ∉ C ↔ V.valuation (t * (1 - t)) = 1)) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS L C Set.univ)
  (na : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) {κ : (Ω ≃ₐ[L] Ω) →* MulAut Q} (hκ : ∀ s u, κ s (h u) = h (MulAut.conjNormal s u))
omit [TopologicalSpace Q] [T2Space Q] in
include sm hp g cv hs hk na in
theorem injective_mulAut_conj : Function.Injective (MulAut.conj : Q →* _) := (injective_iff_map_eq_one _).2 (hs.forall.2 fun s o => by
  obtain ⟨v, a, b⟩ := ((sm p Set.univ K Ω L C hp trivial g cv.1 cv.2.1 cv.2.2.2.2 na L le_rfl C cv.1 (fun _ => id) cv.2.2.2.2).2.2 s fun u m _ =>
    ⟨s * ⟨u, m⟩ * s⁻¹ * (⟨u, m⟩ : Ge L)⁻¹, hk.le (by simpa [mul_inv_eq_one] using DFunLike.congr_fun o (h ⟨u, m⟩)), rfl⟩).2 s.2
  exact hk.ge (Subtype.ext b ▸ a))
include sm nf hp g mi ht e cv c hc hs hk na hκ
theorem n6_key {z : MulAut Q} (zc : Continuous z) (H : n6H κ z) : ∃! f : L →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ y : L, θ y = f y) ∧
    ∀ s r : Ω ≃ₐ[L] Ω, (∀ x, θ (r x) = s (θ x)) → conjugationGraphRel (Ge L) κ z s r := by
  have := isGalois_of_isAlgClosed_of_charZero L
  have : T2Space (Ω ≃ₐ[L] Ω) := krullTopology_t2
  have : (h.ker.map (Ge L).subtype).Normal := hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L C _
  have : IsClosed (h.ker.map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hc)
  have ce := injective_mulAut_conj sm hp g cv hs hk na
  obtain ⟨φ, f1, f2, f3⟩ := exists_hom_graph_eq_conjugationGraphRel hs hκ ce (isClosed_Ge L) hc zc H
  obtain ⟨A, a1, a2⟩ := ModelsAndCentres.dn_mod cv.1 cv.2.2.2.2
  have m : t ∈ L := e ▸ mem_adjoin_simple_self K t
  refine (existsUnique_congr fun f => ⟨fun ⟨θ, a, b, d⟩ => ⟨.ofBijective θ (ModelsAndCentres.dn_bij ((hs_tr L).symm.trans cv.2.1) θ), fun x o => a ⟨x, mem_algebraicClosure_iff.2 o⟩, b,
    fun s r o => (f3 s r).1 (d s r o).symm⟩, fun ⟨θ, a, b, d⟩ => ⟨θ, fun x => a _ (mem_algebraicClosure_iff.1 x.2), b, fun s r o => ((f3 s r).2 (d s r o)).symm⟩⟩).1
    (nf p Set.univ K Ω Ω _ L L C A .refl φ (QuotientGroup.mk' _) hp trivial g a1 cv.1 cv.2.1 cv.2.2.2.2 QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      ((QuotientGroup.ker_mk' _).trans (by rw [hk])) na f1 (by rw [MonoidHom.range_eq_top.2 f2]; exact isOpen_univ) (fun V v1 v2 s i => ?_) (fun s r o x y q => ?_) rfl
      ⟨t, ⟨ht, fun s _ => s.1.commutes ⟨t, m⟩, fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).1⟩, (transcendental_inv_and_one_sub ht).2.2, fun s _ => s.1.commutes (1 - ⟨t, m⟩), fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).2⟩ mi)
  · obtain ⟨u, o, rfl⟩ := a2 Set.univ V v1 v2 s i
    exact (f3 u 1).2 ((conjugationGraphRel_iff_apply_eq hs hκ ce (v := 1)).2 (by rw [show h u = 1 from hk.ge o, map_one, map_one]))
  · have := (mem_Ge_iff_fixes_algebraic _ _).1 ((f3 s r).1 o).1 _ (isAlgebraic_algEquiv_apply L s (mem_algebraicClosure_iff.1 x.2))
    exact q.trans ((congrArg r (s.symm_apply_apply _).symm).trans this)
theorem exists_algEquiv_mem_anharmonic_inducing {z : MulAut Q} (zc : Continuous z) (H : n6H κ z) : ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧
    θ t ∈ ({t, 1 - t, t⁻¹, 1 - t⁻¹, (1 - t)⁻¹, (1 - t⁻¹)⁻¹} : Set Ω) ∧ ∀ u v : Ge L, (∀ x, u.1 (θ x) = θ (v.1 x)) → z (h u) = h v := by
  have key := @n6_key sm nf p _ K Ω Q _ _ _ _ _ t L _ C _ _ _ h hp g mi ht e cv c hc hs hk na κ hκ
  have := compactSpace_Ge L
  have : CompactSpace Q := hs.compactSpace hc
  obtain ⟨f, ⟨θ, a, b, d⟩, -⟩ := key zc H
  obtain ⟨f', ⟨θ', a', b', d'⟩, -⟩ := key (Continuous.homeoOfEquivCompactToT2 (f := z.toEquiv) zc).symm.continuous (n6_inv H)
  have m : ∀ y ∈ L, θ y ∈ L := fun y o => b ⟨y, o⟩ ▸ (f _).2
  have i : f.comp f' = .id K L := (key (z := 1) continuous_id fun s => by simp).unique ⟨θ'.trans θ, fun x o => (congrArg θ (a' x o)).trans (a x o), fun y => (congrArg θ (b' y)).trans (b _), fun s r o => by
      obtain ⟨w, w1, -⟩ := exists_conj_algEquiv_of_mapsTo θ m s
      simpa using conjugationGraphRel_trans (d s w w1) (d' w r fun x => θ.injective ((o x).trans (w1 _).symm))⟩
    ⟨1, fun _ _ => rfl, fun _ => rfl, fun s r o => by
      obtain rfl : r = s := AlgEquiv.ext o
      exact ⟨by simp, by simp⟩⟩
  have G : ∀ w, K⟮w⟯ = L → K⟮θ w⟯ = L := fun w o => by
    have := adjoin_map K {w} (θ : Ω →ₐ[K] Ω)
    rw [Set.image_singleton, o] at this
    exact this.symm.trans (le_antisymm (fun _ ⟨y, o, q⟩ => q ▸ m y o) fun y o => ⟨_, (f' ⟨y, o⟩).2, (b _).trans (congrArg Subtype.val (DFunLike.congr_fun i ⟨y, o⟩))⟩)
  have Z : ∀ u v : Ge L, (∀ x, u.1 (θ x) = θ (v.1 x)) → z (h u) = h v := fun u v o => (conjugationGraphRel_iff_apply_eq hs hκ (injective_mulAut_conj sm hp g cv hs hk na)).1 (d _ _ fun x => (o x).symm)
  refine ⟨θ, a, mem_anharmonic_orbit_of_valuation_eq_one p ht e (G t e) fun V v o => ?_, Z⟩
  have W : ∀ w, Transcendental K w → K⟮w⟯ = L → (∀ V : ValuationSubring Ω, V.valuation (t * (1 - t)) = 1 → V.valuation w = 1) → 1 ≤ V.valuation (θ w) := fun w w1 w2 w3 => not_lt.1 fun l => by
    obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (NeZero.pos p)
    obtain ⟨s, s1, s2⟩ := ((exists_inertia_moving_root_of_coordinate p (mt (isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 w1) (G _ w2)).2 (θ r) (map_pow ..).symm).1 V v l
    obtain ⟨u, u1, u2⟩ := exists_conj_algEquiv_of_mapsTo θ m s
    have q := Z s ⟨u, u2 s.2⟩ fun x => (u1 x).symm
    rw [show h s = 1 from hk.ge (Subgroup.mem_sInf.2 fun U k => k.2.2.2 V v ((c V v).2 o) s s1), map_one] at q
    exact s2 ((u1 r).symm.trans (congrArg θ (((exists_inertia_moving_root_of_coordinate p w1 w2).2 r rfl).2 C (fun V v o => w3 V ((c V v).1 o)) _ (hk.le q.symm))))
  have w1 := W t ht e fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).1
  have w2 := W _ (transcendental_inv_and_one_sub ht).2.1 (adjoin_inv_and_one_sub_eq e).1 fun V v => by rw [map_inv₀, (valuation_mul_one_sub_eq_one_iff.1 v).1, inv_one]
  have w3 := W _ (transcendental_inv_and_one_sub ht).2.2 (adjoin_inv_and_one_sub_eq e).2 fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).2
  rw [map_inv₀, map_inv₀, one_le_inv₀ (zero_lt_one.trans_le w1)] at w2
  rw [map_sub, map_one] at w3
  exact valuation_mul_one_sub_eq_one_iff.2 ⟨w2.antisymm w1, (V.valuation.map_sub_le (map_one _).le w2).antisymm w3⟩
end
theorem n6_main (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (nf : FullGroupMapsGeometric) : N6 := by
  intro p _ K Ω Q _ _ _ _ _ t L _ C _ _ _ _ h z hp g mi ht e c hc hs hk zc
  replace e := e.symm
  have m : t ∈ L := e ▸ mem_adjoin_simple_self K t
  refine ⟨fun H => ?_, fun ⟨θ, a, b, d⟩ s κ k => ?_⟩
  · have cv : Cv L ∅ := by subst e; exact FinitelyGeneratedFields.Cv_adjoin_of_transcendental t ht
    let y : L := ⟨t * (1 - t), mul_mem m (sub_mem (one_mem _) m)⟩
    have y0 : y.1 ≠ 0 := mul_ne_zero (transcendental_inv_and_one_sub ht).1 (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub ht).2.2).1
    have y1 : y ≠ 0 := fun o => y0 (congrArg Subtype.val o)
    have fD := (rationalPointDecomposition_holds K Ω L ∅ ⊤ cv).2.2 y y1
    generalize hD : {W : ValuationSubring L | _} = D at fD
    have c' : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap L Ω) ∉ D ↔ V.valuation (t * (1 - t)) = 1) := fun V v => by
      rw [← hD, Set.mem_ofPred_eq, and_iff_right fun c => by exact v.2 _ (isAlgebraic_algebraMap c), not_not, valuation_eq_one_iff_mem_and_inv_mem₁₀ y1, valuation_eq_one_iff_mem_and_inv_mem₁₀ y0]
      rfl
    have : NuS L C Set.univ = NuS L D Set.univ := congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_right'
      (forall₂_congr fun V v => by rw [c V v, c' V v]))))
    obtain ⟨κ, hκ⟩ := exists_mulAut_action_conjNormal hs (hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L C _)
    replace cv : Cv L D := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, fD⟩
    exact exists_algEquiv_mem_anharmonic_inducing sm nf hp g mi ht e cv c' hc hs (hk.trans this) (exists_commutator_notMem_tripod p ht e (gs p K K g).1 cv c') hκ zc
      fun s => H s _ fun u v o => (congrArg h (Subtype.ext o)).trans (hκ s u).symm
  · have l : ∀ y ∈ L, θ y ∈ L := fun y o => (adjoin_simple_le_iff (K := L.comap (θ : Ω →ₐ[K] Ω))).2 (show θ t ∈ L by
      rcases b with b | b | b | b | b | (b : _ = _) <;> simp only [b, inv_mem_iff, m, sub_mem (one_mem L), inv_mem m]) (e.ge o)
    obtain ⟨r, r1, -⟩ := exists_conj_algEquiv_of_mapsTo θ l s
    have w : r * s⁻¹ ∈ Ge L := (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => θ.injective (by
      rw [AlgEquiv.mul_apply, r1, a _ (isAlgebraic_algEquiv_apply L _ o), a x o]; exact s.apply_symm_apply x)
    refine ⟨h ⟨_, w⟩, ?_⟩
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    refine MulEquiv.ext (hs.forall.2 fun u => ?_)
    obtain ⟨v, v1, v2⟩ := exists_conj_algEquiv_of_mapsTo θ l u
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, d u ⟨v, v2 u.2⟩ fun x => (v1 x).symm, ← k _ (MulAut.conjNormal s _) rfl, ← k _ (MulAut.conjNormal s _) rfl,
      d _ (MulAut.conjNormal r ⟨v, v2 u.2⟩) (fun x => ?_), MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    · exact congrArg h (Subtype.ext (show r * s⁻¹ * (s * v * s⁻¹) * (r * s⁻¹)⁻¹ = r * v * r⁻¹ by group))
    · obtain ⟨x, rfl⟩ := r.surjective x
      show s (u.1 (s.symm _)) = θ (r (v (r.symm _)))
      rw [r1, r1, v1, s.symm_apply_apply, r.symm_apply_apply]
theorem n6_of (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (cf : TrivialActionPreservesCusps) (nf : FullGroupMapsGeometric) : N6 := (fun _ : TrivialActionPreservesCusps => n6_main gs sm nf) cf
end ProPGrothendieck.HyperbolicCurves
