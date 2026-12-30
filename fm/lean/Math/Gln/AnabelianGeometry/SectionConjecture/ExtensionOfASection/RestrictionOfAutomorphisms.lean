import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Basic

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

instance profinite_galoisGroup (F L : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L] : Pf (L ≃ₐ[F] L) := {}

section fields
variable {k F E Φ L T M : Type} [Field k] [Field F] [Field E] [Field Φ] [Field L] [Field T] [Field M] [Algebra F E]

theorem exists_res [Normal F E] [Algebra Φ L] (i : F →+* Φ) (e : E →+* L) (h : ∀ a, e (algebraMap F E a) = algebraMap Φ L (i a)) :
    ∃ r : (L ≃ₐ[Φ] L) →ₜ* (E ≃ₐ[F] E), ∀ γ x, e (r γ x) = γ (e x) := by
  let := i.toAlgebra
  let := e.toAlgebra
  let := ((algebraMap Φ L).comp i).toAlgebra
  have : IsScalarTower F Φ L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F E L := .of_algebraMap_eq fun a => (h a).symm
  let p := IntermediateField.restrictRestrictAlgEquivMapHom F E Φ L
  have hp (g a) : e (p g a) = g (e a) := AlgEquiv.restrictNormal_commutes (g.restrictScalars F) E a
  refine ⟨⟨p, continuous_of_continuousAt_one p (continuousAt_def.2 fun N hN => ?_)⟩, hp⟩
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨l, _, hl⟩ := hN
  let b := Module.finBasis F l
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.adjoin Φ (Set.range fun j => e (b j)), IntermediateField.finiteDimensional_adjoin ?_,
    fun g hg => hl ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := F) (b j : E)).algHom (IsScalarTower.toAlgHom F E L)).isIntegral.tower_top
  · have : ((p g : E →ₐ[F] E).comp l.val).toLinearMap = l.val.toLinearMap :=
      b.ext fun j => e.injective ((hp g _).trans (hg ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩))
    exact fun x => congr($this x)

theorem exists_restr [Normal F E] (φ ψ : E →+* T) (h : ∀ a, φ (algebraMap F E a) = ψ (algebraMap F E a)) :
    ∃ σ : E ≃ₐ[F] E, ∀ x, φ (σ x) = ψ x := by
  let := φ.toAlgebra
  let := (φ.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E T := .of_algebraMap_eq fun _ => rfl
  let ψ' : E →ₐ[F] T := { ψ with commutes' := fun a => (h a).symm }
  exact ⟨ψ'.restrictNormal' E, fun x => ψ'.restrictNormal_commutes E x⟩

theorem exists_lift [Normal F E] (e u : M →+* E) (h : ∀ b, ∃ m, e m = algebraMap F E b ∧ u m = algebraMap F E b) :
    ∃ σ : E ≃ₐ[F] E, ∀ m, σ (e m) = u m := by
  choose m hm hm' using h
  let j : F →+* M :=
    { toFun := m
      map_one' := e.injective (by simp [hm])
      map_mul' := fun a b => e.injective (by simp [hm])
      map_zero' := e.injective (by simp [hm])
      map_add' := fun a b => e.injective (by simp [hm]) }
  let := j.toAlgebra
  let := e.toAlgebra
  have : IsScalarTower F M E := .of_algebraMap_eq fun a => (hm a).symm
  let u' : M →ₐ[F] E := { u with commutes' := hm' }
  exact ⟨AlgEquiv.ofBijective (u'.liftNormal E) (Algebra.IsAlgebraic.algHom_bijective _), fun x => u'.liftNormal_commutes E x⟩

theorem hom_ext {k' F' : Type} [Field k'] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F'] {i : F →+* F'}
    (h : IsConstExt k F k' F' i) (u v : F' →+* T) (h₁ : ∀ a, u (i a) = v (i a))
    (h₂ : ∀ b, u (algebraMap k' F' b) = v (algebraMap k' F' b)) : u = v := by
  ext y
  have hy : y ∈ IntermediateField.adjoin k' (Set.range i) := h.top ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact h₁ a
  | algebraMap b => exact h₂ b
  | add _ _ _ _ a b => rw [map_add, map_add, a, b]
  | inv _ _ a => rw [map_inv₀, map_inv₀, a]
  | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]

theorem normal_of_constExt [Algebra k F] [Algebra (AlgebraicClosure k) E]
    (h : IsConstExt k F (AlgebraicClosure k) E (algebraMap F E)) : Normal F E := by
  let := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure k) E := .of_algebraMap_eq h.comm
  let A := IntermediateField.adjoin F (Set.range (algebraMap (AlgebraicClosure k) E))
  have hA (y : E) : y ∈ A := by
    have hy : y ∈ IntermediateField.adjoin (AlgebraicClosure k) (Set.range (algebraMap F E)) := h.top ▸ IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact A.algebraMap_mem a
    | algebraMap b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have hS : ∀ x ∈ Set.range (algebraMap (AlgebraicClosure k) E), IsIntegral F x ∧ ((minpoly F x).map (algebraMap F E)).Splits := by
    rintro _ ⟨b, rfl⟩
    have hb : IsIntegral k b := Algebra.IsIntegral.isIntegral b
    have hb' : IsIntegral k (algebraMap _ E b) := hb.algebraMap
    refine ⟨hb'.tower_top, hb'.minpoly_splits_tower_top ?_⟩
    rw [IsScalarTower.algebraMap_eq k (AlgebraicClosure k) E, ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  have := IntermediateField.isAlgebraic_adjoin fun x hx => (hS x hx).1
  exact normal_iff.2 fun y => ⟨((Algebra.IsAlgebraic.isAlgebraic (R := F) (⟨y, hA y⟩ : A)).algHom A.val).isIntegral,
    IntermediateField.splits_of_mem_adjoin F E hS (hA y)⟩

theorem trdeg_eq_one [Algebra k F] [Algebra k E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsCurve k F) :
    Algebra.trdeg k E = 1 := by
  obtain ⟨t, ht, hfin⟩ := hF.finite
  have h1 : IsTranscendenceBasis k ![t] := by
    rw [(algebraicIndependent_iff_transcendental.2 ht).isTranscendenceBasis_iff_isAlgebraic,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    have : Set.range ![t] = {t} := by simp
    rw [this]
    infer_instance
  simpa using (h1.algebraMap_comp (A := E)).cardinalMk_eq_trdeg.symm

theorem card_alg [Algebra.IsAlgebraic F E] (h : #F ≤ 𝔠) : #E ≤ 𝔠 := by
  exact (Algebra.IsAlgebraic.cardinalMk_le_max F E).trans (max_le h Cardinal.aleph0_le_continuum)

theorem card_curve [Algebra k F] (hF : IsCurve k F) (h : #k ≤ 𝔠) : #F ≤ 𝔠 := by
  obtain ⟨t, -, hfin⟩ := hF.finite
  refine card_alg (F := k⟮t⟯) ((IntermediateField.cardinalMk_adjoin_le k {t}).trans (max_le (max_le h ?_) Cardinal.aleph0_le_continuum))
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum

theorem mem_of_alg [Algebra.IsAlgebraic F E] (w : ValuationSubring L) (e : E →+* L) (h : ∀ a, e (algebraMap F E a) ∈ w) (x : E) :
    e x ∈ w := by
  rcases eq_or_ne (w.comap e) ⊤ with h' | h'
  · exact (h' ▸ ValuationSubring.mem_top x : x ∈ w.comap e)
  · exact IsPlace.mem_of_isAlgebraic (k := F) (w := w.comap e) ⟨h', h⟩ (Algebra.IsAlgebraic.isAlgebraic x)

theorem eq_of_sub (w : ValuationSubring L) (e : E →+* L) (h : ∀ x, e x ∈ w) {a b : E} (hab : e a - e b ∈ w.nonunits) : a = b := by
  rw [← map_sub, w.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at hab
  exact sub_eq_zero.1 (hab.resolve_right fun h' => h' (h _))

theorem comap_nonunits (w : ValuationSubring L) (e : E →+* L) (x : E) : x ∈ (w.comap e).nonunits ↔ e x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]

theorem arch [CharZero k] [Algebra k F] [Algebra k E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsCurve k F)
    (w : ValuationSubring E) (h : ∀ a : k, algebraMap k E a ∈ w) : Arch w := by
  intro a ha b hb
  by_cases hb' : b⁻¹ ∈ w
  · exact ⟨0, by simpa using hb'⟩
  have hw : IsPlace k w := ⟨fun e => hb' (e ▸ ValuationSubring.mem_top _), h⟩
  let N : IntermediateField F E := IntermediateField.adjoin F {a, b}
  have : FiniteDimensional F N := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : Algebra.IsAlgebraic N E := .tower_top (K := F) N
  have : IsScalarTower k N E := .of_algebraMap_eq fun _ => rfl
  have hv : IsPlace k (w.comap (algebraMap N E)) := (isPlace_comap_iff w).2 hw
  have := hv.isDiscreteValuationRing hF
  let a' : w.comap (algebraMap N E) := ⟨⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩, w.nonunits_subset ha⟩
  let b' : w.comap (algebraMap N E) := ⟨⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩, (w.mem_or_inv_mem b).resolve_right hb'⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.comap (algebraMap N E))
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := b') (fun e => hb congr(($e).1.1)) hϖ
  have h1 : ϖ ∣ a' := by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← ValuationSubring.coe_mem_nonunits_iff, comap_nonunits]
    exact ha
  obtain ⟨c, hc⟩ := hn.dvd.trans (pow_dvd_pow_of_dvd h1 n)
  have h2 : a ^ n = b * c.1.1 := by simpa using congr(($hc).1.1)
  exact ⟨n, by rw [h2, mul_div_cancel_left₀ _ hb]; exact c.2⟩

theorem exists_geo [Algebra k F] [Algebra k E] [IsScalarTower k F E] (hF : IsCurve k F) (ι : AlgebraicClosure k →ₐ[k] E) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra F F₀) (_ : Algebra (AlgebraicClosure k) F₀) (_ : Algebra F₀ E) (_ : IsScalarTower F F₀ E),
      (∀ a, algebraMap F₀ E (algebraMap _ F₀ a) = ι a) ∧ IsConstExt k F (AlgebraicClosure k) F₀ (algebraMap F F₀) := by
  let A := IntermediateField.adjoin F (Set.range ι)
  let j : AlgebraicClosure k →+* A := (ι : AlgebraicClosure k →+* E).codRestrict A fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let := j.toAlgebra
  have hc (a : k) : algebraMap F A (algebraMap k F a) = algebraMap (AlgebraicClosure k) A (algebraMap k _ a) :=
    Subtype.ext ((IsScalarTower.algebraMap_apply k F E a).symm.trans (ι.commutes a).symm)
  have : IsScalarTower k (AlgebraicClosure k) A := .of_algebraMap_eq fun a => (IsScalarTower.algebraMap_apply k F A a).trans (hc a)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => rfl, hc, ?_, ?_⟩
  · obtain ⟨t, ht, -⟩ := hF.finite
    exact ⟨t, fun h => ht ((isAlgebraic_algebraMap_iff (algebraMap F A).injective).1 (h.restrictScalars k))⟩
  · refine eq_top_iff.2 fun ⟨y, hy⟩ _ => ?_
    induction hy using IntermediateField.adjoin_induction with
    | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact IntermediateField.algebraMap_mem _ a
    | algebraMap b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
    | add _ _ _ _ a b => exact add_mem (a trivial) (b trivial)
    | inv _ _ a => exact inv_mem (a trivial)
    | mul _ _ _ _ a b => exact mul_mem (a trivial) (b trivial)

theorem isLocalHom (z : Red L T) : IsLocalHom z.r :=
  ⟨fun x hx => by_contra fun h => hx.ne_zero ((z.ker x).2 (ValuationSubring.coe_mem_nonunits_iff.2 h))⟩

theorem sends_unique {z : Red L T} {x : L} {y y' : T} (h : z.Sends x y) (h' : z.Sends x y') : y = y' := by
  exact h.2.symm.trans h'.2

theorem sends_sub {z : Red L T} {x x' : L} {y : T} (h : z.Sends x y) (h' : z.Sends x' y) : x - x' ∈ z.W.nonunits := by
  exact (z.ker (⟨x, h.1⟩ - ⟨x', h'.1⟩)).1 (by rw [map_sub, h.2, h'.2, sub_self])

theorem exists_comap (z : Red L T) (e : E →+* L) : ∃ z' : Red E T, z'.W = z.W.comap e ∧ ∀ x y, z'.Sends x y ↔ z.Sends (e x) y := by
  exact ⟨⟨z.W.comap e, z.r.comp ((e.comp (z.W.comap e).subtype).codRestrict z.W fun x => x.2),
    fun x => (z.ker _).trans (comap_nonunits _ _ _).symm⟩, rfl, fun _ _ => Iff.rfl⟩

theorem exists_map (z : Red L T) (h : T ≃+* T) : ∃ z' : Red L T, ∀ x y, z'.Sends x y ↔ z.Sends x (h y) := by
  exact ⟨⟨z.W, (h.symm : T →+* T).comp z.r, fun x => by simpa using z.ker x⟩,
    fun _ _ => exists_congr fun _ => h.symm_apply_eq⟩

theorem exists_ofHom (e : L →+* T) : ∃ z : Red L T, ∀ x y, z.Sends x y ↔ e x = y := by
  exact ⟨⟨⊤, e.comp (⊤ : ValuationSubring L).subtype, fun x => by simp [ValuationSubring.mem_nonunits_iff_or]⟩,
    fun _ _ => ⟨fun h => h.2, fun h => ⟨ValuationSubring.mem_top _, h⟩⟩⟩

theorem exists_ofPlace [Algebra k F] [Algebra k E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsCurve k F)
    (ι : AlgebraicClosure k →ₐ[k] E) {w : ValuationSubring E} (hw : IsPlace k w) :
    ∃ z : Red E (AlgebraicClosure k), z.W = w ∧ ∀ x a, z.Sends x a ↔ x - ι a ∈ w.nonunits := by
  refine ⟨⟨w, red hF ι hw, red_eq_zero_iff hF ι hw⟩, rfl, fun x a => ⟨fun h => (red_eq_iff hF ι hw _ _).1 h.2, fun h => ?_⟩⟩
  exact ⟨by simpa using add_mem (w.nonunits_subset h) (hw.ι_mem ι a), (red_eq_iff hF ι hw _ _).2 h⟩

theorem exists_extend [Algebra.IsAlgebraic F E] [IsAlgClosed T] (z₀ : Red F T) :
    ∃ z : Red E T, ∀ a b, z.Sends (algebraMap F E a) b ↔ z₀.Sends a b := by
  obtain ⟨w, hw⟩ := exists_comap_eq (E := E) z₀.W
  have hm (a : F) : algebraMap F E a ∈ w ↔ a ∈ z₀.W := SetLike.ext_iff.1 hw a
  have := incl_isLocalHom z₀.W w hm
  have := isLocalHom z₀
  let f := incl z₀.W w fun a => (hm a).2
  let := (IsLocalRing.ResidueField.map f).toAlgebra
  let := (IsLocalRing.ResidueField.lift z₀.r).toAlgebra
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField z₀.W) (IsLocalRing.ResidueField w) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨p, hp, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x.1
    obtain ⟨s, hs, hmax⟩ := p.support.exists_max_image (fun n => z₀.W.valuation (p.coeff n)) (Polynomial.support_nonempty.2 hp)
    have hs0 : p.coeff s ≠ 0 := Polynomial.mem_support_iff.1 hs
    obtain ⟨q, hq⟩ : Polynomial.C (p.coeff s)⁻¹ * p ∈ Polynomial.lifts z₀.W.subtype := by
      refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨(p.coeff s)⁻¹ * p.coeff n, ?_⟩, (Polynomial.coeff_C_mul p).symm⟩
      by_cases hn : n ∈ p.support
      · rw [← z₀.W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hs0))]
        exact hmax n hn
      · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]
        exact zero_mem _
    rw [Polynomial.coe_mapRingHom] at hq
    refine ⟨q.map (IsLocalRing.residue _), fun h0 => ?_, ?_⟩
    · have h1 : q.coeff s = 1 := Subtype.ext (by simpa [hs0] using congr(($hq).coeff s))
      simpa [h1] using congr(($h0).coeff s)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ ((IsLocalRing.residue w).comp f) _ _ = 0
      rw [← Polynomial.hom_eval₂]
      have : Polynomial.eval₂ f x q = 0 := by
        apply w.subtype_injective
        rw [Polynomial.hom_eval₂, map_zero]
        change Polynomial.eval₂ ((algebraMap F E).comp z₀.W.subtype) x.1 q = 0
        rw [← Polynomial.eval₂_map, hq, ← Polynomial.aeval_def, map_mul, e, mul_zero]
      rw [this, map_zero]
  let u : IsLocalRing.ResidueField w →ₐ[IsLocalRing.ResidueField z₀.W] T := IsAlgClosed.lift
  have hu (a : z₀.W) : u (IsLocalRing.residue w (f a)) = z₀.r a := u.commutes (IsLocalRing.residue _ a)
  refine ⟨⟨w, (u : _ →+* T).comp (IsLocalRing.residue w), fun x => ?_⟩, fun a b =>
    ⟨fun h => ⟨(hm a).1 h.1, (hu _).symm.trans h.2⟩, fun h => ⟨(hm a).2 h.1, (hu ⟨a, h.1⟩).trans h.2⟩⟩⟩
  rw [RingHom.comp_apply, map_eq_zero, IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]

theorem exists_conj_red [Normal F E] (z z' : Red E T) (h : ∀ a b, z.Sends (algebraMap F E a) b ↔ z'.Sends (algebraMap F E a) b) :
    ∃ g : E ≃ₐ[F] E, ∀ y y', z.Sends y y' ↔ z'.Sends (g y) y' := by
  have := isLocalHom z
  have := isLocalHom z'
  obtain ⟨g, hg, hr⟩ := exists_conj_residue (F := F) (w := z.W) (w' := z'.W)
    (fun a => ⟨fun ha => ((h a _).1 ⟨ha, rfl⟩).1, fun ha => ((h a _).2 ⟨ha, rfl⟩).1⟩) z.r z'.r
    fun a ha => ((h a _).1 ⟨ha, rfl⟩).2.symm
  exact ⟨g, fun y y' => ⟨fun e => ⟨(hg y).2 e.1, (hr ⟨y, e.1⟩).trans e.2⟩, fun e => ⟨(hg y).1 e.1, (hr ⟨y, (hg y).1 e.1⟩).symm.trans e.2⟩⟩⟩
end fields

end SectionsAndComplements.FunctionField₂.SectionExtension₂
