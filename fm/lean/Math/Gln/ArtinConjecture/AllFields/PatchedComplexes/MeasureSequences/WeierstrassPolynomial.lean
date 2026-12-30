import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.Polynomial
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.WeierstrassDivision₂
open ArtinSoluble Iwasawa IsLocalRing AdicCompletionLimits Polynomial Fld.Lev EisensteinLadder EisensteinLadder.WeierstrassPreparation₂
variable {p : ℕ} [Fact p.Prime] {O Γ G A R R' : Type} [CommRing O] [IsCoef p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A] [CommRing R] [CommRing R']
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S T : F.Lev} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}

variable (O n) in
theorem main' (le : S.DeepLE T) (hc : T.IsAxis c) : ∃ W₀, EisensteinLadder.WeierstrassPreparation₂.Dist W₀ ∧
    (∀ {R : Type} [CommRing R] (z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × _) R), Associated (W₀.eval₂ z.fst (uu z)) (∏ i, ((z.along c).pull (mulTw le.le i)).zp T.zeta)) ∧
    ∀ {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}, Reduces θ →
    IsWeierstrassPolynomial₃ (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) (c.comp (.snd _ _)) W₀ (fun _ _ y => θ.val T y) fun _ _ y => θ.weier c y := by
  obtain ⟨W₀, d, ass⟩ := exists_dist (a := ∏ i : Fin (n + 1),
      push O (.prod (.id _) (c.comp (.snd _ _))) (push O (mulTw le.le i) (mapCoeff _ (padicIntHom p O) T.zeta))) (by
    rw [map_prod, map_prod]
    have := Iwasawa.charP_residueField O (Fact.out : p.Prime)
    refine Finset.prod_ne_zero_iff.2 fun i _ z => hc.zeta ?_
    rw [push_push, push_push, push_mapCoeff, mapCoeff_mapCoeff, ← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _)] at z
    have := Ideal.map_mono (le_maximalIdeal (RingHom.ker_ne_top _)) z
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
    exact this)
  refine ⟨W₀, d, fun z => by have := ass z; rwa [map_prod] at this, fun {𝔰 θ} hθ => ?_⟩
  obtain ⟨w, h⟩ := exists_isWeierstrassPolynomial (I := ExtendedEisensteinIdeal O n S T) (M := MM T 𝔰) (c := c.comp (.snd _ _)) (f := fun _ _ y => θ.val T y) d
    (fun z g o o' => θ.val_map T (z.along c) g (ov_fst_iff_over_along.1 o) ((ov_fst_iff_over_along (c := c)).1 o')) fun z o => by
      obtain ⟨k, hk⟩ := hθ T le
      obtain ⟨u, e⟩ := (ass z).trans (associated_unit_mul_right _ _ (k.isUnit.map (z.along c)))
      have := hk (z.along c) (ov_fst_iff_over_along.1 o)
      rw [along_fst] at this
      exact ⟨u, by rw [e, map_prod, AdicCompletionLimits.map_pull]; exact this⟩
  have e {R : Type} [CommRing R] {y : Pt O _ R} (o : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) y) := weier_eq (h.isWeier o)
  exact ⟨d, fun o => by rw [e o]; exact h.monic o, fun o => by rw [e o, h.deg o], fun o => by rw [e o]; exact h.red o,
    fun o o' => by rw [e o, e o', h.map o o'], fun o => by rw [e o]; exact h.ass o⟩


theorem fin_comp (x : Pt O Γ R) (g : R →+* R') (U : OpenSubgroup G) : (x.map g).fin U = (MonoidAlgebra.mapRingHom _ g).comp (x.fin U) := RingHom.ext fun a => by
  ext; simp [Pt.fin, Pt.germ_map, Pt.map_apply, coeff_proj_mapCoeff]

theorem fst_fin (x : Pt O Γ R) (U : OpenSubgroup G) (g : _ →+* R') : ((x.fin U).map g).fst = x.map (g.comp (algebraMap R _)) := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, Pt.map_pull, ← Pt.fst, Pt.germ_fst]; exact RingHom.ext fun _ => congrArg g ((proj U).commutes _)

theorem exists_frac [IsLocalRing R] (x : A →+* R) : ∃ (B : Type) (_ : CommRing B) (y : A →+* B) (g : B →+* R), g.comp y = x ∧ RingHom.ker x ≤ RingHom.ker y ∧
    (∀ a, IsUnit (x a) → IsUnit (y a)) ∧ ∀ b, ∃ s a, IsUnit (x s) ∧ x a = x s * g b := by
  let M := (IsUnit.submonoid R).comap x
  have u (a : M) : IsUnit (x a) := a.2
  let g : Localization M →+* R := IsLocalization.lift u
  refine ⟨g.range, inferInstance, g.rangeRestrict.comp (algebraMap A _), g.range.subtype, by ext; simp [g], fun a h => Subtype.ext (by simpa [g] using h),
    fun a h => (IsLocalization.map_units (Localization M) (⟨a, h⟩ : M)).map g.rangeRestrict, g.rangeRestrict_surjective.forall.2 fun b => ?_⟩
  obtain ⟨a, e⟩ := IsLocalization.surj M b
  exact ⟨a.2, a.1, a.2.2, by simpa [g, mul_comm] using congrArg g e.symm⟩

theorem weier_fin [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor (n + 1)) R) {c W₀ f w} (h : IsWeierstrassPolynomial₃ (p := p) (ExtendedEisensteinIdeal O n S T) (MM T x.centre) c W₀ f w)
    (le : S.eis O _ ≤ x.centre) (U : OpenSubgroup T.LevelClassGroup) : (∀ {D : Type} [CommRing D] (g : _ →+* D), Ov (ExtendedEisensteinIdeal O n S T) (MM T x.centre) ((x.fin U).map g)) ∧
    ∃ N, w _ (x.fin U) ∣ W₀.map (x.fin U) ^ (N + 1) ∧ ∀ (P : (MonoidAlgebra (S.𝔸 O (n + 1)) (T.LevelClassGroup ⧸ U.toSubgroup))[X]) j q,
      ∃ s a, IsUnit (x s) ∧ x a = x s * ((P.map (MonoidAlgebra.mapRingHom _ x) %ₘ w _ (x.fin U)).coeff j).coeff q := by
  obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have nil {B D : Type} [CommRing B] [CommRing D] (y : Pt O _ B) (k : RingHom.ker x ≤ RingHom.ker y) (g : _ →+* D) : (S.eis O _).map ((y.fin U).map g).fst ^ N = ⊥ := by
    rw [fst_fin, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro a m
    rw [RingHom.mem_ker, Pt.map_apply, show y a = 0 from k (hN.le (Ideal.le_comap_pow x N (Ideal.pow_right_mono le N m))), map_zero]
  have o {B D : Type} [CommRing B] [CommRing D] (y : Pt O _ B) (k : RingHom.ker x ≤ RingHom.ker y) (u : ∀ a, IsUnit (x a) → IsUnit (y a)) (g : _ →+* D) :
      Ov (ExtendedEisensteinIdeal O n S T) (MM T x.centre) ((y.fin U).map g) :=
    liesOver_eisensteinIdeal_iff_over_fst.2 ⟨complete_of_nilpotent ⟨N, nil y k g⟩, fun a m => by rw [fst_fin, Pt.map_apply]; exact (u a (not_not.1 m)).map _⟩
  have ox : Ov _ _ (x.fin U) := o x le_rfl (fun _ => id) (.id _)
  obtain ⟨M, hM⟩ : IsNilpotent (W₀.map (x.fin U) - w _ (x.fin U)) := Polynomial.isNilpotent_iff.2 fun i => ⟨N, (nil x le_rfl (.id _)).le (Ideal.pow_mem_pow (by
    have := neg_mem (h.red ox i)
    rw [AdicCompletionLimits.map_pull, neg_sub] at this
    rw [coeff_sub, coeff_map]; exact this) N)⟩
  refine ⟨o x le_rfl fun _ => id, M, ?_, fun P j q => ?_⟩
  · have := sub_dvd_pow_sub_pow (W₀.map (x.fin U)) (W₀.map (x.fin U) - w _ (x.fin U)) M
    rw [hM, sub_sub_cancel, sub_zero] at this
    exact this.trans (pow_dvd_pow _ M.le_succ)
  obtain ⟨B, _, y, g, e, k, u, fr⟩ := exists_frac x
  have oy : Ov _ _ (Pt.fin y U) := o y k u (.id _)
  have := h.map oy (o y k u (MonoidAlgebra.mapRingHom _ g))
  rw [Pt.map, ← fin_comp, Pt.map, e] at this
  rw [this, ← congrArg (MonoidAlgebra.mapRingHom (T.LevelClassGroup ⧸ U.toSubgroup)) e, MonoidAlgebra.mapRingHom_comp, ← map_map, ← map_modByMonic _ (h.monic oy), coeff_map,
    MonoidAlgebra.coeff_mapRingHom]
  exact fr _
end ArtinAllFields.CyclicPatchedModules.MeasureSequences.WeierstrassDivision₂
