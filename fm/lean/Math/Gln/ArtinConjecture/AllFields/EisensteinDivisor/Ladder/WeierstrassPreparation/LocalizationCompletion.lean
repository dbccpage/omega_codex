import Gln.ArtinConjecture.AllFields.CharacterSpaces.NaturalFunctions
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
open ArtinSoluble Iwasawa IsLocalRing AdicCompletionLimits Polynomial
variable {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R']

lemma complete_free [Algebra R A] [Module.Free R A] [Module.Finite R A] {I : Ideal R} (h : IsAdicComplete I R) :
    IsAdicComplete (I.map (algebraMap R A)) A := by
  let b := Module.Free.chooseBasis R A
  have key (J : Ideal R) (x y : A) : x ≡ y [SMOD J • (⊤ : Submodule R A)] ↔ ∀ i, b.equivFun x i ≡ b.equivFun y i [SMOD J • (⊤ : Submodule R R)] := by
    simp only [SModEq.sub_mem]
    refine ⟨fun m i => by simpa using Submodule.smul_top_le_comap_smul_top J (b.coord i) m, fun m => ?_⟩
    rw [← b.sum_equivFun (x - y)]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (by simpa using m i) trivial
  refine (IsAdicComplete.map_algebraMap_iff I A).2 { haus' x m := ?_, prec' f m := ?_ }
  · exact b.equivFun.map_eq_zero_iff.1 (funext fun i => h.haus' _ fun n => by simpa using (key _ _ _).1 (m n) i)
  · choose L hL using fun i => h.prec' (fun n => b.equivFun (f n) i) fun l => (key _ _ _).1 (m l) i
    exact ⟨b.equivFun.symm L, fun n => (key _ _ _).2 fun i => by rw [LinearEquiv.apply_symm_apply]; exact hL i n⟩

lemma prepare [IsNoetherianRing A] (φ : R →+* A) {I : Ideal R} [IsAdicComplete I R] (jac : I.map φ ≤ Ideal.jacobson ⊥) {u t : A} {W : R[X]}
    (m : W.Monic) (ht : W.eval₂ φ u - t ∈ I.map φ) (div : ∀ a, ∃ (P : R[X]) (q : A), P.eval₂ φ u + q * W.eval₂ φ u - a ∈ I.map φ) :
    ∃ r : R[X], r.degree < W.natDegree ∧ (∀ i, r.coeff i ∈ I) ∧ Associated t ((W - r).eval₂ φ u) := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R A, algebraMap R A = φ := ⟨φ.toAlgebra, rfl⟩
  simp only [← aeval_def] at *
  have : IsHausdorff I (A ⧸ Ideal.span {t}) := IsHausdorff.map_algebraMap_iff.1 (.of_le_jacobson _ _ jac)
  have := (IsAdicComplete.map_algebraMap_iff I _).1 (complete_free (A := Fin W.natDegree → R) ‹IsAdicComplete I R›)
  let π := (Ideal.Quotient.mkₐ R (.span {t})).toLinearMap
  let e := (degreeLTEquiv R W.natDegree).symm
  have s := surjective_of_mkQ_comp_surjective (I := I) (f := π ∘ₗ (aeval u).toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ e.toLinearMap) (by
    rintro ⟨⟨a⟩⟩
    obtain ⟨P, q, h⟩ := div a
    obtain ⟨v, hv⟩ := e.surjective ⟨P %ₘ W, mem_degreeLT.2 (by nontriviality R; exact (degree_modByMonic_lt P m).trans_le degree_le_natDegree)⟩
    have z (b) : π (b * t) = 0 := by simp [π]
    have := Submodule.smul_top_le_comap_smul_top I π (x := aeval u (e v).1 - a + (q + aeval u (P /ₘ W)) * t) (by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hv]
      convert sub_mem h (Ideal.mul_mem_left _ (q + aeval u (P /ₘ W)) ht) using 1
      simp only [modByMonic_eq_sub_mul_div, map_sub, map_mul]; ring)
    rw [Submodule.mem_comap, map_add, z, add_zero] at this
    exact ⟨v, (Submodule.Quotient.eq _).2 this⟩)
  obtain ⟨r, d, c, q, hq, h⟩ : ∃ r ∈ degreeLT R W.natDegree, (∀ i, r.coeff i ∈ I) ∧ ∃ q ∈ I.map (algebraMap R A), aeval u r - t * q = aeval u W - t := by
    generalize aeval u W - t = a at ht
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at ht
    refine Submodule.smul_induction_on ht (fun i hi a _ => ?_) ?_
    · obtain ⟨v, hv⟩ := s (π a)
      obtain ⟨q, hq⟩ : t ∣ aeval u (e v).1 - a := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hv)
      exact ⟨i • (e v).1, (i • e v).2, fun _ => by rw [coeff_smul]; exact I.mul_mem_right _ hi, _, Ideal.mul_mem_left _ q (Ideal.mem_map_of_mem _ hi),
        by rw [map_smul, Algebra.smul_def, Algebra.smul_def]; linear_combination algebraMap R A i * hq⟩
    · rintro _ _ ⟨r, d, c, q, h, rfl⟩ ⟨r', d', c', q', h', rfl⟩
      exact ⟨_, add_mem d d', fun i => by rw [coeff_add]; exact add_mem (c i) (c' i), _, add_mem h h', by rw [map_add]; ring⟩
  exact ⟨r, mem_degreeLT.1 d, c, (Ideal.mem_jacobson_bot.1 (jac hq) (-1)).unit, by rw [IsUnit.unit_spec, map_sub]; linear_combination h⟩

lemma mem_of_forall_artinian_map_eq_zero [IsNoetherianRing A] {I J : Ideal A} (c : IsAdicComplete I A) {b : A} (h : ∀ (C : Type) [CommRing C] [IsLocalRing C]
    [IsArtinianRing C] (q : A →+* C), IsAdicComplete (I.map q) C → J ≤ RingHom.ker q → q b = 0) : b ∈ J := by
  refine Ideal.mem_of_localization_maximal fun P m => mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => h C (q.comp (algebraMap _ _))
    (complete_of_le (J := maximalIdeal C) inferInstance (IsNoetherian.noetherian _) (le_trans (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) Ideal.le_radical))
    (fun _ m => le (Ideal.mem_map_of_mem _ m))
  exact map_nonunit q _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).2 (Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot I ha) ⟨bot_le, m⟩))

section
variable {I : Ideal B} [IsAdicComplete I B] {f : B[X]}

lemma series_div (h : f.IsDistinguishedAt I) (s : PowerSeries B) : ∃ (P : B[X]) (q : PowerSeries B), P + q * f = s := by
  obtain ⟨⟨P⟩, e⟩ := h.algEquivQuotient.surjective (Ideal.Quotient.mk _ s)
  obtain ⟨q, e⟩ : ∃ q : PowerSeries B, q * f = s - P := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e.symm)
  exact ⟨P, q, by rw [e]; ring⟩

lemma series_eval (h : f.IsDistinguishedAt I) (y : B →+* R) (J : Ideal R) [IsAdicComplete J R] {a : R} (m : f.eval₂ y a ∈ J) :
    ∃ z : PowerSeries B →+* R, ∀ P : B[X], z P = P.eval₂ y a := by
  have d (k : ℕ) : (f ^ (k + 1)).IsDistinguishedAt I := by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact ih.mul h
  have z (k : ℕ) : Ideal.Quotient.mk (J ^ k) ((f ^ (k + 1)).eval₂ y a) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, eval₂_pow]; exact Ideal.pow_le_pow_right k.le_succ (Ideal.pow_mem_pow m _)
  have this (k : ℕ) : ∃ F : PowerSeries B →+* R ⧸ J ^ k, ∀ P : B[X], F P = Ideal.Quotient.mk _ (P.eval₂ y a) := by
    obtain ⟨F, e⟩ := exists_factor (Ideal.Quotient.mk_surjective (I := .span {f ^ (k + 1)})) (g := (Ideal.Quotient.mk (J ^ k)).comp (eval₂RingHom y a))
      (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact z k)
    exact ⟨F.comp ((d k).algEquivQuotient.symm.toAlgHom.toRingHom.comp (Ideal.Quotient.mk _)), fun P =>
      (congrArg F ((d k).algEquivQuotient.symm_apply_apply (Ideal.Quotient.mk _ P))).trans (RingHom.congr_fun e P).symm⟩
  choose F hF using this
  refine ⟨IsAdicComplete.liftRingHom J F fun {k l} le => RingHom.ext fun s => ?_, fun P => eq_of_forall_mk_eq J fun k => ?_⟩
  · obtain ⟨P, q, rfl⟩ := series_div (d k) s
    simp only [map_add, map_mul, RingHom.comp_apply, hF, Ideal.Quotient.factor_mk, z, mul_zero]
  · rw [IsAdicComplete.mk_liftRingHom, hF]
end

variable {p : ℕ} [Fact p.Prime] {O G H : Type} [CommRing O] [IsCoef p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

def uu (z : Pt O (G × Multiplicative ℤ_[p]) R) : R := z (of O (1, .ofAdd 1))

omit [IsCoef p O] [IsFiniteZpModule p G] in
lemma snd_chr (z : Pt O (G × Multiplicative ℤ_[p]) R) : (z.snd.chr (.ofAdd 1) : R) = uu z := by rw [Pt.chr_pull]; rfl

variable (O G) in
lemma exists_series : ∃ e : PowerSeries (Iwasawa O G) ≃+* Iwasawa O (G × Multiplicative ℤ_[p]),
    (∀ P : (Iwasawa O G)[X], e P = P.eval₂ (push O (.inl _ _)).toRingHom (of O (1, .ofAdd 1) - 1)) ∧
      ∀ s, mapCoeff _ (residue O) (push O (.snd _ _) (e s)) ≠ 0 → s.map (residue _) ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c : Multiplicative ℤ_[p] ≃ₜ* Multiplicative (Unit → ℤ_[p]), c.symm (.ofAdd (Pi.single () 1)) = .ofAdd 1 :=
    ⟨⟨(AddEquiv.funUnique Unit ℤ_[p]).symm.toMultiplicative, (Homeomorph.funUnique Unit ℤ_[p]).symm.continuous, (Homeomorph.funUnique Unit ℤ_[p]).continuous⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : PowerSeries (Iwasawa O G) ≃+* _, ∀ a, e.symm a = coords _ c (prodEquiv O G _ a) :=
    ⟨((prodEquiv O G _).toRingEquiv.trans (coords _ c).toRingEquiv).symm, fun _ => rfl⟩
  refine ⟨e, fun P => e.eq_symm_apply.1 ((hom_eval₂ P _ e.symm.toRingHom _).trans ?_).symm, fun s ne z => ?_⟩
  · rw [← eval₂_C_X_eq_coe]
    refine congrArg₂ (eval₂ · · P) (RingHom.ext fun a => (he _).trans ?_) ((he _).trans ?_)
    · exact (congrArg _ (prodEquiv_push_inl a)).trans (AlgEquiv.commutes _ a)
    · simp [← hc, PowerSeries.X]
  · let ψ := (mapCoeff _ (residue O)).comp (push O (.snd G (Multiplicative ℤ_[p]))).toRingHom
    have := Iwasawa.charP_residueField O (Fact.out : p.Prime)
    refine IsPrimitive.of_map_ne_zero (θ := prodEquiv O G _ (e s)) (ψ.comp (prodEquiv O G _).symm.toAlgHom.toRingHom) (fun a ha => ?_)
      (by simpa [ψ] using ne) ⟨1, (coords _ c).injective ?_⟩
    · have : maximalIdeal (Iwasawa O G) ≤ RingHom.ker (ψ.comp (push O (.inl _ _)).toRingHom) := by
        rw [Iwasawa.maximalIdeal_eq]
        exact sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa [ψ] using h) (augIdeal_le.2 (by simp [ψ]))
      simpa [← prodEquiv_push_inl] using this ha
    · rw [pow_one, coords_mapCoeff, ← he, e.symm_apply_apply, map_zero]; exact z

def Dist (W : (Iwasawa O G)[X]) : Prop := ∃ f : (Iwasawa O G)[X], f.IsDistinguishedAt (maximalIdeal _) ∧ f.comp (X - C 1) = W

variable {W : (Iwasawa O G)[X]}

lemma Dist.monic : Dist W → W.Monic := fun ⟨_, h, e⟩ => e ▸ h.monic.comp_X_sub_C 1

lemma Dist.coeff (h : Dist W) (i) : ¬ IsUnit ((W - (X - 1) ^ W.natDegree).coeff i) := by
  obtain ⟨f, h, rfl⟩ := h
  refine (Ideal.Quotient.eq_zero_iff_mem (I := maximalIdeal (Iwasawa O G))).1 ?_
  rw [← coeff_map, natDegree_comp_eq_of_mul_ne_zero (by rw [leadingCoeff_X_sub_C]; simp [h.monic]), natDegree_X_sub_C, Polynomial.map_sub, map_comp, h.map_eq_X_pow]; simp

lemma Dist.map (h : Dist W) (φ : G →ₜ* H) : Dist (W.map (push O φ).toRingHom) := by
  obtain ⟨f, h, rfl⟩ := h
  refine ⟨f.map (push O φ).toRingHom, ⟨⟨fun l => ?_⟩, h.monic.map _⟩, by simp [map_comp]⟩
  rw [coeff_map]
  exact fun u => h.mem (l.trans_le natDegree_map_le) (.of_map (push O φ) _ u)

lemma Dist.div (h : Dist W) (z : Pt O (G × Multiplicative ℤ_[p]) R) (a) :
    ∃ (P : (Iwasawa O G)[X]) (q : R), P.eval₂ z.fst (uu z) + q * W.eval₂ z.fst (uu z) = z a := by
  obtain ⟨f, h, rfl⟩ := h
  obtain ⟨e, he, -⟩ := exists_series O G
  obtain ⟨s, rfl⟩ := e.surjective a
  obtain ⟨P, q, rfl⟩ := series_div h s
  exact ⟨P.comp (X - 1), z (e q), by simp [he, hom_eval₂, eval₂_comp, uu, Pt.fst, Pt.pull]⟩

lemma Dist.point (h : Dist W) (y : Pt O G R) {J : Ideal R} (c : IsAdicComplete J R) {a : R} (m : W.eval₂ y a ∈ J) :
    ∃ z : Pt O (G × Multiplicative ℤ_[p]) R, z.fst = y ∧ uu z = a := by
  obtain ⟨f, h, rfl⟩ := h
  obtain ⟨e, he, -⟩ := exists_series O G
  obtain ⟨z, hz⟩ := series_eval h y J (a := a - 1) (by simpa [eval₂_comp] using m)
  simp only [← e.eq_symm_apply] at he
  simp only [he] at hz
  exact ⟨z.comp e.symm.toRingHom, RingHom.ext fun b => by simpa [Pt.pull_apply] using hz (C b), by simpa [uu] using hz X⟩

lemma exists_dist {a : Iwasawa O (G × Multiplicative ℤ_[p])} (h : mapCoeff _ (residue O) (push O (.snd _ _) a) ≠ 0) :
    ∃ W : (Iwasawa O G)[X], Dist W ∧ ∀ {R : Type} [CommRing R] (z : Pt O _ R), Associated (W.eval₂ z.fst (uu z)) (z a) := by
  obtain ⟨e, he, ne⟩ := exists_series O G
  obtain ⟨s, rfl⟩ := e.surjective a
  obtain ⟨f, v, d, u, rfl⟩ := s.exists_isWeierstrassFactorization (ne s h)
  exact ⟨_, ⟨f, d, rfl⟩, fun z => ⟨((u.map e).map z).unit, by simp [he, hom_eval₂, eval₂_comp, uu, Pt.fst, Pt.pull]⟩⟩

end ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
