import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Integral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Rigidity StableReduction
open WithZero hiding map
open scoped Pointwise Polynomial

variable {k G G' : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Group G'] {n g : ℕ} {π : G' →* G}

structure GaloisCurve.IsQuotient (C : GaloisCurve k g G) (π : G' →* G) (C' : GaloisCurve k g G') (ι : C.F →ₐ[k] C'.F) :
    Prop where
  surjective : Function.Surjective π
  map_smul : ∀ γ f, ι (π γ • f) = γ • ι f
  exists_eq : ∀ f' : C'.F, (∀ γ ∈ π.ker, γ • f' = f') → ∃ f, ι f = f'

namespace StableReduction

theorem smul_place_injective (C : GaloisCurve k g G) (v : Place k C.F) : Function.Injective fun γ : G => γ • v :=
  fun γ δ (e : γ • v = δ • v) => inv_mul_eq_one.1 (C.free v _ (by rw [← Place.ring_smul, mul_smul, ← e, inv_smul_smul]))

theorem faithful_action (C : GaloisCurve k g G) : FaithfulSMul G C.F :=
  faithfulSMul_iff.2 fun γ h => C.free (Classical.arbitrary _) γ <| SetLike.ext fun f => by
    simp [ValuationSubring.mem_smul_pointwise_iff_exists, h]

variable {C' : GaloisCurve k g G'} {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] [MulSemiringAction G F]
  {ι : F →ₐ[k] C'.F} (hι : ∀ γ f, ι (π γ • f) = γ • ι f)
include hι

theorem comap_smul_place [SMulCommClass G k F] (γ : G') (w : Place k C'.F) : (γ • w).comap ι = π γ • w.comap ι := by
  ext f
  change γ⁻¹ • ι f ∈ w.ring ↔ ι ((π γ)⁻¹ • f) ∈ w.ring
  rw [← hι, map_inv]

theorem quotient_unramified (h : ∀ f' : C'.F, (∀ γ ∈ π.ker, γ • f' = f') → ∃ f, ι f = f') :
    (∀ w : Place k C'.F, w.ramificationIndex ι = 1) ∧
      (∀ w w' : Place k C'.F, w.comap ι = w'.comap ι → ∃ γ ∈ π.ker, γ • w = w') ∧
      (genus k C'.F : ℤ) - 1 = Nat.card π.ker * (genus k F - 1) := by
  let := ι.toAlgebra
  have : IsScalarTower k F C'.F := .of_algHom ι
  have := faithful_action C'
  have : IsGaloisGroup π.ker F C'.F := ⟨inferInstance,
    ⟨fun γ f u => show γ.1 • (ι f * u) = ι f * γ.1 • u by rw [smul_mul', ← hι, MonoidHom.mem_ker.1 γ.2, one_smul]⟩,
    ⟨fun f hf => h f fun γ hγ => hf ⟨γ, hγ⟩⟩⟩
  have e (w : Place k C'.F) : w.ramificationIndex (IsScalarTower.toAlgHom k F C'.F) = 1 := by
    rw [ramificationIndex_eq_card_stabilizer π.ker, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    exact fun γ hγ => Subtype.ext (C'.free w γ hγ)
  refine ⟨e, fun w w' H => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comap_eq (F := F) π.ker H
    exact ⟨γ, γ.2, Place.ext ((w.ring_smul γ.1).trans hγ)⟩
  · obtain ⟨R, hR, H⟩ := riemannHurwitz k F C'.F
    rw [show R = 0 from Finsupp.ext fun w => by simp [hR, e], map_zero] at H
    rw [IsGaloisGroup.card_eq_finrank π.ker F C'.F]
    linarith

end StableReduction

variable [Fintype G']

theorem GaloisCurve.exists_isQuotient (C' : GaloisCurve k g G') (hπ : Function.Surjective π) :
    ∃ (C : GaloisCurve k g G) (ι : C.F →ₐ[k] C'.F), C.IsQuotient π C' ι := by
  obtain ⟨F, _, _, _, ι, h⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsFunctionField k F) (ι : F →ₐ[k] C'.F),
      ∀ f' : C'.F, (∀ γ ∈ π.ker, γ • f' = f') ↔ ∃ f, ι f = f' := by
    let F : IntermediateField k C'.F := FixedPoints.intermediateField π.ker
    have : FiniteDimensional F C'.F := inferInstanceAs (FiniteDimensional (FixedPoints.subfield π.ker C'.F) C'.F)
    exact ⟨F, _, _, .of_isAlgebraic k F C'.F, F.val, fun f =>
      ⟨fun h => ⟨⟨f, fun γ => h γ γ.2⟩, rfl⟩, fun ⟨f, e⟩ γ hγ => e ▸ f.2 ⟨γ, hγ⟩⟩⟩
  have inj : Function.Injective ι := ι.injective
  have congr {γ δ : G'} (e : π γ = π δ) (f : F) : γ • ι f = δ • ι f := by
    rw [← inv_smul_eq_iff, ← mul_smul]; exact (h _).2 ⟨f, rfl⟩ _ (by simp [e])
  choose a ha using fun (γ : G) (f : F) => (h (Function.surjInv hπ γ • ι f)).1 fun δ hδ => by
    rw [← mul_smul]; exact congr (by simpa) f
  let : SMul G F := ⟨a⟩
  have hι (γ f) : ι (π γ • f) = γ • ι f := (ha _ _).trans (congr (Function.surjInv_eq hπ _) f)
  let : MulSemiringAction G F :=
    { one_smul f := inj (by rw [← π.map_one, hι, one_smul])
      mul_smul := hπ.forall₂.2 fun γ δ f => inj (by rw [← map_mul, hι, hι, hι, mul_smul])
      smul_zero := hπ.forall.2 fun γ => inj (by simp [hι])
      smul_one := hπ.forall.2 fun γ => inj (by simp [hι])
      smul_add := hπ.forall.2 fun γ _ _ => inj (by simp [hι])
      smul_mul := hπ.forall.2 fun γ _ _ => inj (by simp [hι]) }
  have : SMulCommClass G k F := ⟨hπ.forall.2 fun γ c f => inj (by simp [hι, smul_comm γ c])⟩
  obtain ⟨-, h₁, h₂⟩ := quotient_unramified hι fun f => (h f).1
  refine ⟨{ F, free := ?_, genus_eq := ?_ }, ι, hπ, hι, fun f => (h f).1⟩
  · refine (Place.comap_surjective ι).forall.2 fun w => hπ.forall.2 fun γ e => ?_
    obtain ⟨δ, hδ, e⟩ := h₁ w (γ • w) (Place.ext (by rw [comap_smul_place hι, Place.ring_smul, e]))
    exact smul_place_injective C' w e ▸ hδ
  · refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := π.ker)).ne') ?_
    rw [← h₂, C'.genus_eq, ← π.ker.card_mul_index, Subgroup.index_ker, π.range_eq_top.2 hπ, Subgroup.card_top,
      Nat.cast_mul, mul_assoc]

variable [Fintype G]

namespace StableReduction

theorem isAdmissible_of_different {A : Type} [CommRing A] [Algebra ℚ A] {W : Cover G n A} {W' : Cover G' n A} {Δ : A[X]}
    (hW : W.IsAdmissible Δ) (hq : ∀ {w}, comap π w ∈ W'.ring ↔ w ∈ W.ring)
    (h₁ : ∀ h ∈ W.dualizing, comap π h ∈ W'.dualizing)
    (h₂ : ∀ d ∈ W.ring.toSubmodule / W.dualizing, ∀ f ∈ W'.dualizing, comap π d * f ∈ W'.ring) :
    W'.IsAdmissible Δ := by
  obtain ⟨h, mem, inv, dvd, cyclic, gen⟩ := hW.exists_generator
  refine ⟨hW.monic, comap π h, h₁ h mem, fun γ => Series.ext fun i l => ?_, fun p => ?_, fun w hw hi => ?_, fun f hf => ?_⟩
  · simpa using congrArg (coeff (π i.1, i.2) l) (inv (π γ))
  · rw [← dvd, ← hq, map_mul, comap_poly]
  · have e : comap π (comap (fun _ : G => 1) w) = w := Series.ext fun i l => by simpa using congrArg (coeff i l) (hi i.1)
    obtain ⟨p, hp⟩ := cyclic _ (hq.1 (e.symm ▸ hw)) fun _ => rfl
    exact ⟨p, by simpa only [map_mul, map_sub, e, comap_poly] using hq.2 hp⟩
  suffices comap π 1 * f ∈ Covers.multiples W' (comap π h) W'.ring.toSubmodule by rwa [map_one, one_mul] at this
  refine Submodule.mul_induction_on (hW.dualizing_mul_div.ge W.ring.one_mem) (fun a ha d hd => ?_)
    fun a b ha hb => by rw [map_add, add_mul]; exact add_mem ha hb
  obtain ⟨w, hw, H⟩ := gen a ha
  refine ⟨_, W'.ring.mul_mem (hq.2 hw) (h₂ d hd f hf), ?_⟩
  convert mul_mem (hq.2 H) (h₂ d hd f hf) using 1
  simp only [map_mul, map_sub]; ring

section normal
variable {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] [MulSemiringAction G F] [SMulCommClass G k F]
  (N : NormalCover k G n F)

theorem NormalCover.valuation_different {d : F} (hd : ∀ h ∈ N.cover.dualizing, N.expand d * h ∈ N.cover.ring)
    {v : Place k F} (hv : N.x ∈ v.ring) : v.valuation d * exp (canonicalDivisor k N.x v) ≤ 1 := by
  have ne {u : Place k F} (hu : N.x ∈ u.ring) : N.pole N.first ≠ u := fun e => N.notMem_pole _ (e ▸ hu)
  obtain ⟨h, hh, e⟩ := exists_mem_sections_valuation_eq (D := canonicalDivisor k N.x + .single (N.pole N.first) 2)
    (by simp [degree_canonicalDivisor N.transcendental]) v
  have := hd _ ((N.mem_dualizing (f := h)).2 fun u hu => by simpa [ne hu] using hh u)
  rw [← map_mul, N.mem_ring] at this
  simpa [e, ne hv] using v.valuation_le_one_iff.2 (this v hv)

theorem NormalCover.canonicalDivisor_eq_zero {Δ : k[X]} (h : N.cover.IsAdmissible Δ) {v : Place k F} (hv : N.x ∈ v.ring)
    (hΔ : Δ.eval (v.eval N.x) ≠ 0) : canonicalDivisor k N.x v = 0 := by
  obtain ⟨_, H⟩ := Covers.exists_isGenerator h
  have hx := isNonconstant_of_transcendental N.transcendental
  have hP := mem_stalk_toPoint.2 hv
  have e : (toPoint v).eval N.x = v.eval N.x := Nodal.Point.eval_ofPlace _ _ _ hv
  have := N.valuation_different (d := Polynomial.aeval N.x Δ) (fun f hf => N.expand_aeval Δ ▸ H.poly_mul_mem hf) hv
  rw [← valuation_toPoint, Nodal.Point.valuation_eq (Nodal.Point.aeval_mem hP Δ)
    ((Nodal.Point.eval_aeval hP Δ).trans_ne (e ▸ hΔ)), exp_zero, one_mul, ← exp_zero, exp_le_exp] at this
  exact this.antisymm ((Nodal.Point.ordDiff_nonneg hx hP).trans_eq (Nodal.Point.ordDiff_ofPlace _ _ _ hx))

end normal
end StableReduction

namespace GaloisCurve.IsQuotient

section field
variable {C : GaloisCurve k g G} {C' : GaloisCurve k g G'} {ι : C.F →ₐ[k] C'.F} (h : C.IsQuotient π C' ι)
include h

omit [Fintype G] [Fintype G'] in
theorem valuation_eq (w : Place k C'.F) (f : C.F) : w.valuation (ι f) = (w.comap ι).valuation f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [Place.valuation_eq_exp _ hf, w.valuation_eq_exp (by simpa), Place.ord_map,
    (quotient_unramified h.map_smul h.exists_eq).1, Nat.cast_one, one_mul]

omit [Fintype G] [Fintype G'] in
theorem canonicalDivisor_eq {x : C.F} (hx : Transcendental k x) (w : Place k C'.F) :
    canonicalDivisor k (ι x) w = canonicalDivisor k x (w.comap ι) := by
  simpa [(quotient_unramified h.map_smul h.exists_eq).1] using canonicalDivisor_map ι hx w

theorem exists_normalCover (N : NormalCover k G n C.F) :
    ∃ N' : NormalCover k G' n C'.F, N'.x = ι N.x ∧ ∀ f, N'.expand (ι f) = comap π (N.expand f) := by
  choose w hw using fun j => Place.comap_surjective ι (N.pole (1, j))
  have below (γ : G') (j) : (γ • w j).comap ι = N.pole (π γ, j) := by simp [comap_smul_place h.map_smul, hw, N.smul_pole]
  have inj : Function.Injective fun i : G' × Fin n => i.1 • w i.2 := by
    rintro ⟨γ, i⟩ ⟨δ, j⟩ (e : γ • w i = δ • w j)
    obtain ⟨-, rfl⟩ : π γ = π δ ∧ i = j := by simpa [below] using congrArg (Place.comap ι) e
    rw [smul_place_injective C' _ e]
  obtain ⟨N', hx, hp⟩ := NormalCover.exists_pole_eq (x := ι N.x) N.pos (fun γ => by rw [← h.map_smul, N.smul_x]) ⟨_, inj⟩
    (fun γ i => (mul_smul ..).symm) (fun i => by simp [h.valuation_eq, below, N.valuation_pole]) fun v hv => by
      obtain ⟨⟨γ, j⟩, e⟩ := N.exists_pole (v.comap ι) hv
      obtain ⟨γ, rfl⟩ := h.surjective γ
      obtain ⟨δ, -, rfl⟩ := (quotient_unramified h.map_smul h.exists_eq).2.1 _ _ ((below γ j).trans e)
      exact ⟨(δ * γ, j), mul_smul ..⟩
  refine ⟨N', hx, fun f => ext_sheet fun i => (N.coordinate.sheet_expand (π i.1, i.2)
    ((sheet i).comp (N'.expand.comp ι : C.F →+* Series G' n k)) (by simp) ?_ (fun f hf => ?_) f).symm⟩
  · simp [NormalCover.coordinate, ← hx, N'.expand_x]
  · refine ((N'.isExpansion i).le_exp_iff (f := ι f) (m := 0)).1 ?_
    simpa [hp, h.valuation_eq, below, Place.valuation_le_one_iff] using mem_stalk_toPoint.1 hf

variable {N : NormalCover k G n C.F} {N' : NormalCover k G' n C'.F} (hx : N'.x = ι N.x)
  (he : ∀ f, N'.expand (ι f) = comap π (N.expand f))
include hx he

theorem comap_mem_ring {w : Series G n k} : comap π w ∈ N'.cover.ring ↔ w ∈ N.cover.ring := by
  have key (f : C.F) : comap π (N.expand f) ∈ N'.cover.ring ↔ N.expand f ∈ N.cover.ring := by
    rw [← he, N.mem_ring, N'.mem_ring, (Place.comap_surjective ι).forall, hx]; rfl
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨f, e⟩ := N'.exists_expand_eq hw
    obtain ⟨f, rfl⟩ := h.exists_eq f fun γ hγ => N'.injective <| Series.ext fun i l => by
      simp [N'.expand_smul, e, MonoidHom.mem_ker.1 hγ]
    obtain rfl : N.expand f = w := ext_sheet <| Prod.forall.2 <| h.surjective.forall.2 fun γ j =>
      congrArg (sheet (γ, j)) ((he f).symm.trans e)
    exact (key f).1 hw
  · obtain ⟨f, rfl⟩ := N.exists_expand_eq hw
    exact (key f).2 hw

theorem comap_mem_dualizing {w : Series G n k} (hw : w ∈ N.cover.dualizing) : comap π w ∈ N'.cover.dualizing := by
  obtain ⟨f, rfl⟩ := N.expand.mem_range.1 (N.range_eq.ge (N.cover.dualizing_le_fractions hw))
  simp only [← he, N'.mem_dualizing, hx, h.valuation_eq, h.canonicalDivisor_eq N.transcendental]
  exact fun v => N.mem_dualizing.1 hw (v.comap ι)

theorem comap_mul_mem {d : Series G n k} (hd : ∀ h ∈ N.cover.dualizing, d * h ∈ N.cover.ring) {f : Series G' n k}
    (hf : f ∈ N'.cover.dualizing) : comap π d * f ∈ N'.cover.ring := by
  obtain ⟨d, rfl⟩ := N.exists_expand_eq (mul_one d ▸ hd 1 (N.cover.ring_le_dualizing N.cover.ring.one_mem))
  obtain ⟨f, rfl⟩ := N'.expand.mem_range.1 (N'.range_eq.ge (N'.cover.dualizing_le_fractions hf))
  rw [N'.mem_dualizing, hx] at hf
  rw [← he, ← map_mul, N'.mem_ring, hx]
  refine fun v hv => v.valuation_le_one_iff.1 (le_trans ?_ (N.valuation_different hd (v := v.comap ι) hv))
  rw [map_mul, h.valuation_eq, ← h.canonicalDivisor_eq N.transcendental]
  exact mul_le_mul' le_rfl (hf v hv)

theorem isStable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {η : A →+* k} (hη : Function.Injective η)
    {W : Cover G n A} {W' : Cover G' n A} {Δ : A[X]} (hW : W.IsStable g Δ) (e : N.cover = W.map η)
    (e' : N'.cover = W'.map η) : W'.IsStable g Δ ∧ W.IsQuotient π W' := by
  have comm (w : Series G n A) : map η (comap π w) = comap π (map η w) := rfl
  have hq {w} : comap π w ∈ W'.ring ↔ w ∈ W.ring := by
    rw [← W.map_mem_iff η hη, ← W'.map_mem_iff η hη, ← e, ← e', comm, h.comap_mem_ring hx he]
  have H : W.IsQuotient π W' := ⟨h.surjective, SetLike.ext fun _ => hq.symm⟩
  refine ⟨H.isStable_cover hW (isAdmissible_of_different hW.toIsAdmissible hq (fun a ha w hw => hη ?_)
    fun d hd f hf => ?_) (connected_map ℚ (e' ▸ N'.connected)), H⟩
  · rw [← residue_map, map_mul, comm, map_zero]
    exact h.comap_mem_dualizing hx he (e ▸ Covers.map_dualizing η ha) _ (e' ▸ W'.map_mem η hw)
  · rw [← W'.map_mem_iff η hη, ← e', map_mul, comm]
    refine h.comap_mul_mem hx he ?_ (e' ▸ Covers.map_dualizing η hf)
    rw [e]
    exact fun _ => Covers.apply_mem (W.dualizing_map η) (LinearMap.mulLeft k (map η d)) (W.map η).ring.toSubmodule
      fun a ha => by simpa using W.map_mem η (hd a ha)

omit hx he in
theorem exists_presentation {W : Cover G n k} {Δ : k[X]} (hW : W.IsStable g Δ) (hΔ : Δ.Separable) (j : C.Presentation W) :
    ∃ (W' : Cover G' n k) (j' : C'.Presentation W'), W'.IsStable g Δ ∧ W.IsQuotient π W' ∧
      ∀ f, j'.expand (ι f) = Series.comap π (j.expand f) := by
  obtain ⟨N, hj, e⟩ := NormalCover.exists_of_isSmooth ⟨Δ, hW, hΔ⟩ j
  obtain ⟨N', hx, he⟩ := h.exists_normalCover N
  have := h.isStable hx he (η := .id k) Function.injective_id hW (e.trans W.map_id.symm) N'.cover.map_id.symm
  exact ⟨N'.cover, ⟨N'.expand, N'.expand_smul, N'.range_eq⟩, this.1, this.2, hj ▸ he⟩

end field

omit [IsAlgClosed k] in
theorem exists_stable_model {T : Trait k} {C : GaloisCurve T.K g G} {C' : GaloisCurve T.K g G'} {ι : C.F →ₐ[T.K] C'.F}
    (h : C.IsQuotient π C' ι) {W : Cover G n T.O} {Δ : T.O[X]} (hW : W.IsStable g Δ)
    (hΔ : (Δ.map (algebraMap T.O T.K)).Separable) (j : C.Presentation (W.map (algebraMap T.O T.K))) :
    ∃ (W' : Cover G' n T.O) (j' : C'.Presentation (W'.map (algebraMap T.O T.K))), W'.IsStable g Δ ∧
      W.IsQuotient π W' ∧ ∀ f, j'.expand (ι f) = Series.comap π (j.expand f) := by
  let := Algebra.compHom T.O (Rat.castHom k)
  have hV := hW.map (algebraMap T.O T.K)
  obtain ⟨N, hj, e⟩ := NormalCover.exists_of_isSmooth ⟨_, hV, hΔ⟩ j
  obtain ⟨N', hx, he⟩ := h.exists_normalCover N
  have hV' := (h.isStable hx he (η := .id _) Function.injective_id hV (e.trans (Cover.map_id _).symm) N'.cover.map_id.symm).1
  obtain ⟨W', e'⟩ := N'.exists_model fun v hv H => N'.canonicalDivisor_eq_zero hV'.toIsAdmissible hv fun root =>
    H.not_ge (T.abs_le_one_iff.2 (IsIntegrallyClosed.isIntegral_iff.1 ⟨Δ, hW.monic, by rwa [← Polynomial.eval_map]⟩))
  have := h.isStable hx he (IsFractionRing.injective T.O T.K) hW e e'.symm
  exact ⟨W', ⟨N'.expand, N'.expand_smul, e' ▸ N'.range_eq⟩, this.1, this.2, hj ▸ he⟩

end GaloisCurve.IsQuotient
end MainClauses.AnabelianReciprocity.Forms.Moduli
