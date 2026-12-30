import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative Filter Topology ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q)
theorem p0_rel {D : Type} [Group D] (a b : Fin 0 → D) (c : Fin 4 → D) : CuspidalExtension.rel a b c = c 0 * c 1 * c 2 * c 3 := by
  simp [CuspidalExtension.rel, List.ofFn_succ, mul_assoc]
theorem p0_dn (H : Subgroup Q) (c : IsClosed (H : Set Q)) (h0 : S.c 0 (ofAdd 1) ∈ H) (h1 : S.c 1 (ofAdd 1) ∈ H) (h3 : S.c 3 (ofAdd 1) ∈ H) (q : Q) : q ∈ H := by
  refine closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le H).2 ?_)) c (S.dense q)
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
  · exact i.elim0
  · exact i.elim0
  have := S.one
  rw [p0_rel] at this
  have h2 : S.c 2 (ofAdd 1) ∈ H := by
    rw [← H.mul_mem_cancel_left (H.mul_mem h0 h1), ← H.mul_mem_cancel_right h3, this]
    exact H.one_mem
  fin_cases i
  exacts [h0, h1, h2, h3]
theorem p0_ext {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] {f g : Q →* M} (cf : Continuous f) (cg : Continuous g)
    (h0 : f (S.c 0 (ofAdd 1)) = g (S.c 0 (ofAdd 1))) (h1 : f (S.c 1 (ofAdd 1)) = g (S.c 1 (ofAdd 1))) (h3 : f (S.c 3 (ofAdd 1)) = g (S.c 3 (ofAdd 1))) (q : Q) : f q = g q :=
  p0_dn S (f.eqLocus g) (isClosed_eq cf cg) h0 h1 h3 q
theorem p0_free {D : Type} [Group D] [TopologicalSpace D] [Pf D] (hD : IsProPGroup₃ p D) (u v w : D) :
    ∃ t : Q →ₜ* D, t (S.c 0 (ofAdd 1)) = u ∧ t (S.c 1 (ofAdd 1)) = v ∧ t (S.c 3 (ofAdd 1)) = w := by
  obtain ⟨t, -, -, h⟩ := (surfaceUniversalProperty_holds p 0 4 Q S D hD Fin.elim0 Fin.elim0 ![u, v, (u * v)⁻¹ * w⁻¹, w] (by rw [p0_rel]; simp [mul_assoc])).exists
  exact ⟨t, h 0, h 1, h 3⟩
variable {R : Type} [CommRing R] [TopologicalSpace R] {ψ : Q →* R}
theorem cocycle_eq_zero_of_cusps_eq_zero [T2Space R] {c : Q → R} (cc : Continuous c) (h : ∀ u v, c (u * v) = c u + ψ u * c v)
    (h0 : c (S.c 0 (ofAdd 1)) = 0) (h1 : c (S.c 1 (ofAdd 1)) = 0) (h3 : c (S.c 3 (ofAdd 1)) = 0) (q : Q) : c q = 0 :=
  p0_dn S ⟨⟨⟨{q | c q = 0}, fun {a b} (ha : c a = 0) (hb : c b = 0) => show c _ = 0 by rw [h, ha, hb, mul_zero, add_zero]⟩, twistedCocycle_one h⟩,
    fun {a} (ha : c a = 0) => show c _ = 0 by rw [twistedCocycle_inv h, ha, mul_zero, neg_zero]⟩ (isClosed_eq cc continuous_const) h0 h1 h3 q
theorem p0_ex [IsTopologicalRing R] {A : AddSubgroup R} [CompactSpace A] [TotallyDisconnectedSpace A] (hA : ∀ v, ∀ a ∈ A, ψ v * a ∈ A) (cψ : Continuous ψ)
    (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) {u v w : R} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) : ∃ c : Q → R, Continuous c ∧ (∀ x y, c (x * y) = c x + ψ x * c y) ∧
      c (S.c 0 (ofAdd 1)) = u ∧ c (S.c 1 (ofAdd 1)) = v ∧ c (S.c 3 (ofAdd 1)) = w := by
  have c1 : Continuous fun a : fxA hA => a.1 := continuous_fst
  have c2 : Continuous fun a : fxA hA => a.2 := continuous_snd
  have : IsTopologicalGroup (fxA hA) :=
    { continuous_mul := ((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).neg.prodMk c2.inv }
  have : CompactSpace (fxA hA) := inferInstanceAs (CompactSpace (A × Q))
  have : TotallyDisconnectedSpace (fxA hA) := inferInstanceAs (TotallyDisconnectedSpace (A × Q))
  have : Pf (fxA hA) := {}
  let π : fxA hA →* Q := .mk' (·.2) fun _ _ => rfl
  let ι : Q →* fxA hA := .mk' (fun v => (0, v)) fun u v => Prod.ext (Subtype.ext (show 0 = 0 + ψ u * 0 by simp)) rfl
  let κ : Multiplicative A →* fxA hA := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 by simp)) (mul_one _).symm
  have hG : AbsoluteGrothendieck.SecondMomentDistributions.ProP p (fxA hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ := S.pro ⟨N.comap ι, o.preimage (continuous_const.prodMk continuous_id)⟩
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) :=
      ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (Subtype.ext (show _ = (q ^ p ^ e).1.1 + ψ 1 * 0 by simp)) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using hp.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  obtain ⟨s, s0, s1, s3⟩ := p0_free S (D := fxA hA) (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) (⟨u, hu⟩, S.c 0 (ofAdd 1)) (⟨v, hv⟩, S.c 1 (ofAdd 1)) (⟨w, hw⟩, S.c 3 (ofAdd 1))
  have s4 := p0_ext S (f := π.comp s.toMonoidHom) (g := .id Q) (c2.comp s.continuous_toFun) continuous_id (congrArg π s0) (congrArg π s1) (congrArg π s3)
  refine ⟨fun v => (s v).1.1, continuous_subtype_val.comp (c1.comp s.continuous_toFun), fun x y => ?_, congrArg (·.1.1) s0, congrArg (·.1.1) s1, congrArg (·.1.1) s3⟩
  have : (s x * s y).1.1 = (s x).1.1 + ψ (π (s x)) * (s y).1.1 := rfl
  rwa [← map_mul, show π (s x) = x from s4 x] at this
omit [Pf Q] in
theorem exists_compact_stable_addSubgroup_containing {K : Type} [CommRing K] [TopologicalSpace K] [CompactSpace K] [CompactSpace Q] [IsTopologicalRing R] (f : K →+* R) (cf : Continuous f) (lc : IsLocallyConstant ψ) {T : Set R} (hT : T.Finite) :
    ∃ A : AddSubgroup R, CompactSpace A ∧ (∀ v, ∀ a ∈ A, ψ v * a ∈ A) ∧ ∀ z ∈ T, z ∈ A := by
  let _ := f.toAlgebra
  have : ContinuousSMul K R := ⟨(cf.comp continuous_fst).mul continuous_snd⟩
  let A := Submodule.span K (Set.image2 (· * ·) (Set.range ψ) T)
  refine ⟨A.toAddSubgroup, isCompact_iff_compactSpace.1 (Submodule.isCompact_of_fg (Submodule.fg_span (lc.range_finite.image2 _ hT))), fun q a (ha : a ∈ A) => show _ ∈ A from ?_,
    fun z h => Submodule.subset_span ⟨_, ⟨1, rfl⟩, z, h, by simp⟩⟩
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨_, ⟨r, rfl⟩, z, h, rfl⟩ := h; exact Submodule.subset_span ⟨_, ⟨q * r, rfl⟩, z, h, by simp [mul_assoc]⟩
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add]; exact A.add_mem i j
  | smul r z _ i => rw [mul_smul_comm]; exact A.smul_mem r i
theorem exists_cocycle_cusp_values_of_finite_character {ψ : Q →* ℂ_[p]} (lc : IsLocallyConstant ψ) (u v w : ℂ_[p]) : ∃ c : Q → ℂ_[p], Continuous c ∧ (∀ x y, c (x * y) = c x + ψ x * c y) ∧
    c (S.c 0 (ofAdd 1)) = u ∧ c (S.c 1 (ofAdd 1)) = v ∧ c (S.c 3 (ofAdd 1)) = w := by
  let f : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have cf : Continuous f := (continuous_algebraMap _ _).comp continuous_subtype_val
  obtain ⟨A, _, hA, m⟩ := exists_compact_stable_addSubgroup_containing f cf lc (Set.toFinite {u, v, w})
  refine p0_ex S hA lc.continuous ?_ (m _ (by simp)) (m _ (by simp)) (m _ (by simp))
  simpa [Function.comp_def] using (cf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
end ProPGrothendieck.FourPuncturedLine
