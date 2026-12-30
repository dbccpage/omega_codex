import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TranscendenceInduction.OuterImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
section
variable (p n : ℕ) [Fact p.Prime] {K Ω' E : Type} [Field K] [Field Ω'] [Algebra K Ω'] [Group E] [TopologicalSpace E] {L' : IntermediateField K Ω'}
  (C' : Set (ValuationSubring L')) (j : (Ω' ≃ₐ[L'] Ω') →* E)
structure commonClosureTargetHypotheses : Prop where
  odd : p ≠ 2
  gs : IsGaloisTowerOverSubPadic p n K
  cv : ProPGrothendieck.Cv L' C'
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (ProPGrothendieck.Ge L').subtype
  nab : ∃ x ∈ ProPGrothendieck.Ge L', ∃ y ∈ ProPGrothendieck.Ge L', j (x * y) ≠ j (y * x)
  hy : C' = ∅
  ix : ((ProPGrothendieck.Ge L').map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L').map j)).index = 0
variable {p n C' j}
theorem nonempty_relAlgebraicClosure_ringHom_padicAlgCl (gs : GT') (g : IsGaloisTowerOverSubPadic p n K) : Nonempty (algebraicClosure K Ω' →+* PadicAlgCl p) := by
  obtain ⟨k, _, _, _, sp⟩ := (gs p n K K g).2.2
  have : CharZero k := let ⟨F, _, _, _, ⟨j⟩⟩ := sp; have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective; j.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Algebra.IsAlgebraic.trans k K (AlgebraicClosure K)
  have h : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) := (emb p _ k sp).1
  exact h.map fun i => i.comp (IsAlgClosed.lift (R := K) (M := AlgebraicClosure K) (S := algebraicClosure K Ω')).toRingHom
theorem geometric_image_proP_big_infinite (gs : GT') [CharZero K] [IsAlgClosed Ω'] [IsTopologicalGroup E] [T2Space E] (t : commonClosureTargetHypotheses p n C' j) :
    CompactSpace ((ProPGrothendieck.Ge L').map j) ∧ TotallyDisconnectedSpace ((ProPGrothendieck.Ge L').map j) ∧ SecondMomentDistributions.ProP p ((ProPGrothendieck.Ge L').map j) ∧ Big p ((ProPGrothendieck.Ge L').map j) ∧
      Infinite ((ProPGrothendieck.Ge L').map j) := by
  have em := nonempty_relAlgebraicClosure_ringHom_padicAlgCl (Ω' := Ω') gs t.gs
  obtain ⟨-, -, cv, jc, -, jk, ab, -, -⟩ := t
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have jn : ∀ s : ProPGrothendieck.Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective
  have q := qt_hmH_of_trivial_on_Nu p C' j jc fun s hs => (jn s).2 hs
  obtain ⟨h1, h2, h3⟩ := (prp_holds p K Ω' L' C' cv).2 _ _ q
  refine ⟨h1, h2, h3, (curveProP_openSubgroups_holds p _ K Ω' L' C' _ cv q).2.2 em (Subgroup.ext fun s => ?_) ?_⟩
  · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
  · obtain ⟨x, hx, y, hy, h⟩ := ab
    refine ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h ?_⟩
    rw [map_mul, map_mul]; exact congrArg Subtype.val h'
end
theorem hasInfiniteOuterImage_of_index_eq_zero {P : Set ℕ} {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C}
    [Group E] {j : (Ω ≃ₐ[L] Ω) →* E} (js : Function.Surjective j)
    (jk : j.ker = (NuS L C P).map (ProPGrothendieck.Ge L).subtype) (h : ((ProPGrothendieck.Ge L).map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L).map j)).index = 0) : HasInfiniteOuterImage₂ P L C := by
  intro U
  by_contra o
  push Not at o
  have := isGalois_of_isAlgClosed_of_charZero L
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  rw [← Subgroup.index_comap_of_surjective _ js] at h
  refine Subgroup.index_ne_zero_of_finite (H := U.toSubgroup) (zero_dvd_iff.1 (h ▸ Subgroup.index_dvd_of_le fun s m => ?_))
  obtain ⟨t, ht, a⟩ := o s m
  rw [Subgroup.mem_comap, show j s = j t⁻¹ * j (t * s) by rw [← map_mul, inv_mul_cancel_left]]
  refine Subgroup.mul_mem_sup ⟨_, inv_mem ht, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have b := jk.ge (a u hu)
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at b
  exact b.symm
theorem finiteIndex_of_finite_quotient_comap {G E : Type} [Group G] [Group E] (f : G →* E) (H : Subgroup E) [Finite (G ⧸ H.comap f)] (h : ∀ x, ∃ g, (f g)⁻¹ * x ∈ H) : H.FiniteIndex := by
  have : Finite (E ⧸ H) := Finite.of_surjective (α := G ⧸ H.comap f) (Quotient.map' f fun a b o => by
    rw [QuotientGroup.leftRel_apply] at o ⊢
    simpa using o) fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g, o⟩ := h x
      exact ⟨g, QuotientGroup.eq.2 o⟩
  exact Subgroup.finiteIndex_of_finite_quotient
theorem mem_geometric_of_inertia {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} (V : ValuationSubring Ω) (h : ∀ c, algebraMap K Ω c ∈ V)
    (s : Ω ≃ₐ[L] Ω) (hs : ∀ x ∈ V, V.valuation (s x - x) < 1) : s ∈ ProPGrothendieck.Ge L := by
  have m : ∀ x, IsAlgebraic K x → x ∈ V := fun x hx => by
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.isIntegral.map_of_comp_eq ((algebraMap K Ω).codRestrict V h) (RingHom.id Ω) rfl)
    exact y.2
  refine (hm_mem s).2 fun x hx => sub_eq_zero.1 (by_contra fun o => ?_)
  have a := (isAlgebraic_algEquiv_apply₂ s hx).sub hx
  exact (hs x (m x hx)).ne ((n1_val V o).2 ⟨m _ a, m _ a.inv⟩)
theorem exists_algEquiv_inducing_in_common_closure {n : ℕ} (sc : TowerCompleteTargetOnePrime n) {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {L L' : IntermediateField K Ω} {C C'} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E) (A : Finset Ω) (t : commonClosureTargetHypotheses p n C' j) (cv : ProPGrothendieck.Cv L C) (hA : L = adjoin K A) (pc : Continuous φ) (po : IsOpen (φ.range : Set E))
    (un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    (cmp : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  have := cv.2.2.2.1
  have := t.cv.2.2.2.1
  have jk := t.jk
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' C' Fact.out] at jk
  obtain ⟨f, ⟨θ, h1, h2, h3⟩, u⟩ := sc p {p} K Ω Ω E L L' C' A AlgEquiv.refl φ j t.odd rfl t.gs hA t.cv.1 t.cv.2.1 t.cv.2.2.2.2 t.jc t.js jk (by
      obtain ⟨x, hx, y, hy, h⟩ := t.nab
      refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun o => h ?_⟩
      have b := jk.ge ⟨_, o, rfl⟩
      rw [MonoidHom.mem_ker] at b
      simp only [map_mul, map_inv, Subgroup.coe_subtype, mul_inv_eq_iff_eq_mul, one_mul] at b ⊢
      exact b) pc po un
    (fun s t h x y e => e.trans (cmp s t h x (mem_algebraicClosure_iff.1 x.2)).symm) rfl t.hy cv.2.1 (hasInfiniteOuterImage_of_index_eq_zero t.js jk t.ix)
  have sj : Function.Surjective θ := by
    obtain ⟨y, -, hy, -⟩ := exists_transcendental_over_algebraicClosure L cv.2.1
    have hy1 : Transcendental K (θ y) := fun h => hy (((isAlgebraic_algHom_iff θ θ.toRingHom.injective).1 h).tower_top _)
    have := isAlgebraic_subfield_of_transcendental_mem cv _ hy1 θ.toRingHom.fieldRange (fun c => ⟨_, θ.commutes c⟩) ⟨y, rfl⟩
    have : IsAlgClosed θ.toRingHom.fieldRange := IsAlgClosed.of_ringEquiv Ω _ θ.toRingHom.rangeRestrictFieldEquiv
    intro x
    obtain ⟨⟨_, z, rfl⟩, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := θ.toRingHom.fieldRange) (K := Ω)).2 x
    exact ⟨z, rfl⟩
  refine ⟨f, ⟨.ofBijective θ ⟨θ.toRingHom.injective, sj⟩, fun x hx => h1 ⟨x, mem_algebraicClosure_iff.2 hx⟩, h2, h3⟩, ?_⟩
  rintro g ⟨η, k1, k2, k3⟩
  exact u g ⟨η.toAlgHom, fun x => k1 _ (mem_algebraicClosure_iff.1 x.2), k2, k3⟩
end ProPGrothendieck.HyperbolicCurves
