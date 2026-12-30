import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.Nakayama
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter Polynomial

theorem mem_adjoin {A B ι : Type} [CommRing A] [IsCNL A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Fintype ι]
    {x : ι → B} (m : ∀ i, ¬ IsUnit (x i)) (int : ∀ i, IsIntegral A (x i)) (h : ∀ b, ∃ a, b - algebraMap A B a ∈ Ideal.span (.range x)) (b) :
    b ∈ Algebra.adjoin A (.range x) := by
  set E := Algebra.adjoin A (.range x)
  have dense (N : ℕ) (b) : ∃ e ∈ E, b - e ∈ Ideal.span (.range x) ^ N := by
    induction N generalizing b with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ N ih =>
      choose e me k using ih
      obtain ⟨a, h⟩ := h b
      obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
      refine ⟨algebraMap A B a + ∑ i, e (c i) * x i, add_mem (E.algebraMap_mem a) (sum_mem fun i _ => mul_mem (me _) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
      simp only [← sub_sub, ← h, ← Finset.sum_sub_distrib, ← sub_mul, pow_succ]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (k _) (Ideal.subset_span ⟨i, rfl⟩)
  have rad : Ideal.span (.range x) ≤ ((maximalIdeal A).map (algebraMap A B)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun 𝔮 ⟨le, q⟩ => Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by_contra fun no => m i ?_)
    have e := (maximalIdeal.isMaximal A).eq_of_le (q.comap _).ne_top (Ideal.map_le_iff_le_comap.1 le)
    exact ((e ▸ CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (le_maximalIdeal q.ne_top) ⟨m i, no⟩ (int i)).not_ge (le_maximalIdeal Ideal.IsPrime.ne_top')).elim
  obtain ⟨N, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  have : Module.Finite A E := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x) (Set.forall_mem_range.2 int)
  have := Sh.WeightEigenvalues.precomplete (M := E) (maximalIdeal A)
  have : IsHausdorff (maximalIdeal A) B := IsHausdorff.of_map (J := maximalIdeal B) (map_maximalIdeal_le _)
  obtain ⟨e, rfl⟩ := surjective_of_mkQ_comp_surjective (I := maximalIdeal A) (f := E.val.toLinearMap) ((Submodule.mkQ_surjective _).forall.2 fun b => by
    obtain ⟨e, m, k⟩ := dense N b
    exact ⟨⟨e, m⟩, ((Submodule.Quotient.eq _).2 (by rw [Ideal.smul_top_eq_map]; exact le k)).symm⟩) b
  exact e.2

section
variable {O k : Type} [CommRing O] [IsCNL O] [Field k]

theorem local_ext {A B ι : Type} [CommRing A] [IsCNL A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Fintype ι] (j : A →+* B) (l : IsLocalHom j)
    {x : ι → B} (m : ∀ i, ¬ IsUnit (x i)) (h : ∀ b, ∃ a, b - j a ∈ Ideal.span (.range x)) {f g : B →+* k} (ej : f.comp j = g.comp j)
    (e : ∀ i, f (x i) = g (x i) ∧ (f.comp j).IsIntegralElem (f (x i))) (b) : f b = g b := by
  let := j.toAlgebra
  let I := RingHom.ker (f.prod g)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top _)
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have lq := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have : IsLocalHom (algebraMap A (B ⧸ I)) := ⟨fun a u => l.1 _ (lq.1 _ u)⟩
  have := mem_adjoin (A := A) (x := fun i => Ideal.Quotient.mk I (x i)) (fun i u => m i (lq.1 _ u)) (fun i => (e i).2.imp fun P z => ⟨z.1,
    (hom_eval₂ P j _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Prod.ext ((hom_eval₂ P j f _).trans z.2) ((hom_eval₂ P j g _).trans (by rw [← ej, ← (e i).1]; exact z.2))))⟩)
    (Ideal.Quotient.mk_surjective.forall.2 fun b => (h b).imp fun a h => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h
      rwa [Ideal.map_span, ← Set.range_comp] at this) (Ideal.Quotient.mk I b)
  refine RingHom.eqOn_set_closure (f := (RingHom.fst k k).comp (f.prod g).kerLift) (g := (RingHom.snd k k).comp (f.prod g).kerLift) ?_ (Algebra.mem_adjoin_iff.1 this)
  rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
  exacts [congr($ej a), (e i).1]

open SerAux in
theorem ser_ext {σ τ ι : Type} (j : Ser O τ →ₐ[O] Ser O σ) (h : Ser O ι →ₐ[O] Ser O σ) {f g : Ser O σ →+* k} (ej : ∀ r, f (j r) = g (j r))
    (e : ∀ i, f (h (Ser.X O i)) = g (h (Ser.X O i)) ∧ (f.comp j.toRingHom).IsIntegralElem (f (h (Ser.X O i)))) (r) : f (h r) = g (h r) := by
  obtain ⟨s, x, rfl⟩ := exists_inc r
  choose e P mo z using e
  obtain ⟨t, ht⟩ := (eventually_all.2 fun i : s => (P i).coeffs.eventually_all.2 fun r _ => inc_res r).exists
  obtain ⟨E, -⟩ := Ser.exists_equiv (O := O) (σ := t ⊕ s)
  obtain ⟨Et, hEt⟩ := Ser.exists_equiv (O := O) (σ := t)
  obtain ⟨Es, hEs⟩ := Ser.exists_equiv (O := O) (σ := s)
  have := isNoetherianRing_of_ringEquiv _ E.symm.toRingEquiv
  have : IsCNL (MvPowerSeries t O) := {}
  obtain ⟨Φ, hΦ⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i : t => j (Ser.X O i.1)) fun i : s => h (Ser.X O i.1))
    (Sum.rec (fun i u => Ser.X_mem i.1 (.of_map j _ u)) fun i u => Ser.X_mem i.1 (.of_map h _ u))
  obtain ⟨a, ha⟩ := AnalyticLocalRing.ex (O := O) (fun i => Ser.X O (.inl i : t ⊕ s)) fun _ => Ser.X_mem _
  obtain ⟨b, hb⟩ := AnalyticLocalRing.ex (O := O) (fun i => Ser.X O (.inr i : t ⊕ s)) fun _ => Ser.X_mem _
  have ea (y) : Φ (a (Et.symm y)) = j (inc O t y) := by
    simpa using AlgHom.congr_fun (Ser.hom_ext (Φ.comp a) (j.comp ((inc O t).comp Et.toAlgHom)) (by simp [ha, hΦ, hEt])) (Et.symm y)
  have eb : Φ (b (Es.symm x)) = h (inc O s x) := by
    simpa using AlgHom.congr_fun (Ser.hom_ext (Φ.comp b) (h.comp ((inc O s).comp Es.toAlgHom)) (by simp [hb, hΦ, hEs])) (Es.symm x)
  rw [← eb]
  refine local_ext (f := f.comp Φ.toRingHom) (g := g.comp Φ.toRingHom) (a.comp Et.symm.toAlgHom).toRingHom ⟨fun y u => .of_map Et.symm _ (.of_map a _ u)⟩ Ser.X_mem
    (fun r => ⟨algebraMap O _ (Ser.const O r), by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using Ser.sub_const_mem r⟩)
    (RingHom.ext fun y => by simp [ea, ej]) ?_ _
  rw [show (f.comp Φ.toRingHom).comp (a.comp Et.symm.toAlgHom).toRingHom = (f.comp j.toRingHom).comp (inc O t).toRingHom from RingHom.ext fun y => congrArg f (ea y)]
  rintro (i | i)
  · exact ⟨by simp [hΦ, ej], X - C (.X i), monic_X_sub_C _, by simp [hΦ]⟩
  refine ⟨by simp [hΦ, e], _, (mo i).map (res O t).toRingHom, ?_⟩
  rw [← eval₂_map, show ((P i).map (res O t).toRingHom).map (inc O t).toRingHom = P i from Polynomial.ext fun m => by
    by_cases z : (P i).coeff m = 0
    · simp [z]
    · simpa using ht i _ (coeff_mem_coeffs z)]
  simpa [hΦ] using z i
end

variable {p n : ℕ} [Fact p.Prime] {O k : Type} [CommRing O] [IsScal p O] [Field k] {D : Setting p} {C : Cut n}

theorem Q_monic {R : Type} [CommRing R] (P : Dat D.K n R) (v) : (P.Q v).Monic := monic_X_pow_add (degree_sum_fin_lt _)
theorem Q_coeff {R : Type} [CommRing R] (P : Dat D.K n R) (v) (i : Fin (n + 1)) : (P.Q v).coeff i = P.a v i := by simp [Dat.Q, Summands₂.coeff_poly, i.2.ne]

abbrev Qat (g : 𝕋 O D.K n →+* k) (v : TamePrime D.K) : k[X] := ((uT O D.K n).map g).Q v

def Within (V : Set D.K.Prime) : TCo D.K n → Prop | .par _ => True | .η v _ | .a v _ => v.1 ∈ V

structure Part {m : ℕ} (g : 𝕋 O D.K n →+* k) (c : ℕ) (w : 𝕋 O D.K n) (A : 𝕋 O D.K m →+* k) : Prop where
  w : A (Ser.X O (.par .w)) = g w
  δ : ∀ v a i, A (Ser.X O (.par (.δ v a i))) = g (Ser.X O (.par (.δ v a (sh c i))))
  dvd : ∀ v, Qat A v ∣ Qat g v
  η : ∀ v i, A (Ser.X O (.η v i)) = (poly (((uT O D.K n).map g).η v) %ₘ Qat A v).coeff i

section
variable {m c : ℕ} {g : 𝕋 O D.K n →+* k} {w : 𝕋 O D.K n} {A B : 𝕋 O D.K m →+* k} (h : Part g c w A)
include h
theorem Part.int (a) : g.IsIntegralElem (A (Ser.X O a)) := by
  let := g.toAlgebra
  have q (v i) : IsIntegral (𝕋 O D.K n) ((Qat A v).coeff i) :=
    isIntegral_coeff_of_dvd _ _ (Q_monic (uT O D.K n) v) (Q_monic ..) ((h.dvd v).trans (Summands₂.Q_map g _ v).dvd) i
  rcases a with (_ | _) | ⟨v, i⟩ | ⟨v, i⟩
  · rw [h.w]; exact g.isIntegralElem_map
  · rw [h.δ]; exact g.isIntegralElem_map
  · obtain ⟨P, e, -, mo⟩ := lifts_and_degree_eq_and_monic (f := algebraMap (integralClosure (𝕋 O D.K n) k) k) ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, q v i⟩, rfl⟩) (Q_monic ..)
    rw [h.η, Qat, ← e, Summands₂.η_map, show (poly ((uT O D.K n).η v)).map g = _ from (Polynomial.map_map (algebraMap _ (integralClosure (𝕋 O D.K n) k)) (algebraMap _ k) _).symm,
      ← map_modByMonic _ mo, coeff_map]
    exact Subtype.prop (p := (· ∈ integralClosure (𝕋 O D.K n) k)) _
  · have := q v i
    rwa [Q_coeff] at this

theorem Part.eq (h' : Part g c w B) {V} (e : ∀ v : TamePrime D.K, v.1 ∈ V → Qat A v = Qat B v) {a} (m : Within V a) : A (Ser.X O a) = B (Ser.X O a) := by
  rcases a with (_ | _) | ⟨v, i⟩ | ⟨v, i⟩
  · rw [h.w, h'.w]
  · rw [h.δ, h'.δ]
  · rw [h.η, h'.η, e v m]
  · have := congrArg (coeff · i) (e v m)
    rwa [Q_coeff, Q_coeff] at this
end

variable {f g : C.𝕋₃ O D.K →+* k} (hf : C.prod ⊥ (.span {(uT O D.K _).w}) ≤ RingHom.ker f)
include hf

theorem Q_mul (v) : Qat (f.comp (C.in₀ O _).toRingHom) v = Qat (f.comp (C.in₁ O _).toRingHom) v * Qat (f.comp (C.in₂ O _).toRingHom) v :=
  sub_eq_zero.1 <| Polynomial.ext fun i => by
    have : f _ = 0 := hf (Ideal.mem_sup_right (Ideal.subset_span (Cut.Eqn.Q v i)))
    rwa [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, ← Summands₂.Q_map, ← Summands₂.Q_map, ← Summands₂.Q_map] at this

theorem parts : Part (f.comp (C.in₀ O _).toRingHom) C.c (uT O _ n).w (f.comp (C.in₁ O _).toRingHom) ∧ Part (f.comp (C.in₀ O _).toRingHom) C.c' 0 (f.comp (C.in₂ O _).toRingHom) := by
  have z {a b} (h : C.Eqn ((uT O D.K n).map (C.in₀ O _)) ((uT O D.K _).map (C.in₁ O _)) ((uT O D.K _).map (C.in₂ O _)) (a - b)) : f b = f a :=
    ((RingHom.sub_mem_ker_iff f).1 (hf (Ideal.mem_sup_right (Ideal.subset_span h)))).symm
  refine ⟨⟨z .w, fun v a i => ?_, fun v => ⟨_, Q_mul hf v⟩, fun v i => (z (.η v i)).trans ?_⟩,
    ?_, fun v a i => ?_, fun v => Dvd.intro_left _ (Q_mul hf v).symm, fun v i => (z (.η' v i)).trans ?_⟩
  · simpa [uT, Dat.of, Par.of] using z (.δ v a i)
  · rw [← coeff_map, map_modByMonic _ (Q_monic ..), ← Summands₂.Q_map, ← Summands₂.η_map]; rfl
  · rw [RingHom.map_zero]; exact hf (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))))
  · simpa [uT, Dat.of, Par.of] using z (.δ' v a i)
  · rw [← coeff_map, map_modByMonic _ (Q_monic ..), ← Summands₂.Q_map, ← Summands₂.η_map]; rfl

variable (hg : C.prod ⊥ (.span {(uT O D.K _).w}) ≤ RingHom.ker g) (e : f.comp (C.in₀ O _).toRingHom = g.comp (C.in₀ O _).toRingHom)
include hg e

theorem Q_iff {v} : Qat (f.comp (C.in₁ O _).toRingHom) v = Qat (g.comp (C.in₁ O _).toRingHom) v ↔ Qat (f.comp (C.in₂ O _).toRingHom) v = Qat (g.comp (C.in₂ O _).toRingHom) v := by
  have := Q_mul hg v
  rw [← e, Q_mul hf] at this
  constructor <;> intro h <;> rw [h] at this
  exacts [mul_left_cancel₀ (Q_monic ..).ne_zero this, mul_right_cancel₀ (Q_monic ..).ne_zero this]

theorem eq_within {V} (q : ∀ v : TamePrime D.K, v.1 ∈ V → Qat (f.comp (C.in₁ O _).toRingHom) v = Qat (g.comp (C.in₁ O _).toRingHom) v) {ι : Type} {var : ι → TCo D.K C.k'}
    (m : ∀ i, Within V (var i)) (r) : f (C.in₂ O _ (Ser.ev O (fun i => Ser.X O (var i)) r)) = g (C.in₂ O _ (Ser.ev O (fun i => Ser.X O (var i)) r)) := by
  refine ser_ext (C.in₀ O _) ((C.in₂ O _).comp (Ser.ev O _)) (RingHom.congr_fun e) (fun i => ?_) r
  rw [AlgHom.comp_apply, Ser.ev_X fun _ => Ser.X_mem _]
  exact ⟨(parts hf).2.eq (e ▸ (parts hg).2) (fun v m => (Q_iff hf hg e).1 (q v m)) (m i), (parts hf).2.int _⟩

theorem eq_of_Q (q : ∀ v, Qat (f.comp (C.in₁ O _).toRingHom) v = Qat (g.comp (C.in₁ O _).toRingHom) v) : f = g := by
  refine RingHom.ext (ser_ext (C.in₀ O _) (.id O _) (RingHom.congr_fun e) ?_)
  rintro (a | a | a)
  · rw [← show C.in₀ O D.K (Ser.X O a) = Ser.X O (.inl a) from Ser.ev_X (fun _ => Ser.X_mem _) a]
    exact ⟨RingHom.congr_fun e _, (f.comp (C.in₀ O _).toRingHom).isIntegralElem_map⟩
  · rw [← show C.in₁ O D.K (Ser.X O a) = Ser.X O (.inr (.inl a)) from Ser.ev_X (fun _ => Ser.X_mem _) a]
    exact ⟨(parts hf).1.eq (V := .univ) (e ▸ (parts hg).1) (fun v _ => q v) (by cases a <;> trivial), (parts hf).1.int _⟩
  · rw [← show C.in₂ O D.K (Ser.X O a) = Ser.X O (.inr (.inr a)) from Ser.ev_X (fun _ => Ser.X_mem _) a]
    exact ⟨(parts hf).2.eq (V := .univ) (e ▸ (parts hg).2) (fun v _ => (Q_iff hf hg e).1 (q v)) (by cases a <;> trivial), (parts hf).2.int _⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
