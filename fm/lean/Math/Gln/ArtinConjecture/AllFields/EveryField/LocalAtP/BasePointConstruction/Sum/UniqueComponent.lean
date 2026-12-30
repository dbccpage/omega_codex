import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble.CA IsLocalRing Ideal.Quotient
open scoped ArtinAllFields.EF.Smo

theorem loc_alg_of {O σ A : Type} [CommRing O] [IsCNL O] [CommRing A] [Algebra O A] (φ : Ser O σ →ₐ[O] A) [IsLocalHom φ] :
    IsLocalHom (algebraMap O A) :=
  ⟨fun r u => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 r (isUnit_of_map_unit φ _ (by rwa [φ.commutes]))⟩

theorem smooth_free_vars {O σ τ : Type} [CommRing O] [IsCNL O] (ι : Ser O σ →ₐ[O] Ser O τ) (v : σ → τ)
    (hv : Function.Injective v) (hι : ∀ a, ι (Ser.X O a) = Ser.X O (v a)) {𝔠 : Ideal (Ser O σ)} {I 𝔭 : Ideal (Ser O τ)}
    [IsCNL (Ser O σ ⧸ 𝔠)] [IsCNL (Ser O τ ⧸ I)] (q : 𝔭.IsPrime) (m : I ≤ 𝔭) (l : 𝔠 ≤ I.comap ι)
    (pt : ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (ψ : Ser O τ →ₐ[O] C) [IsLocalHom ψ],
      𝔠 ≤ RingHom.ker (ψ.comp ι) → I ≤ RingHom.ker ψ) :
    SmoothAt ι 𝔠 I 𝔭 := by
  obtain ⟨n, π, s, hc⟩ := Smo.pres (f := ι) l
  have mkI' : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective
  have mkc' : IsLocalHom (Ideal.Quotient.mk 𝔠) := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔠) mk_surjective
  have mkc : IsLocalHom (Ideal.Quotient.mkₐ O 𝔠) := ⟨fun a u => mkc'.1 a u⟩
  have mkI : IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨fun a u => mkI'.1 a u⟩
  have lQ : IsLocalHom (algebraMap O (Ser O σ ⧸ 𝔠)) := loc_alg_of (Ideal.Quotient.mkₐ O 𝔠)
  have lI : IsLocalHom (algebraMap O (Ser O τ ⧸ I)) := loc_alg_of (Ideal.Quotient.mkₐ O I)
  have lP : IsLocalHom (algebraMap O (Smo.PS n (Ser O σ ⧸ 𝔠))) := ⟨fun r u => by
    have := MvPowerSeries.isUnit_iff_constantCoeff.1 u
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C] at this
    exact lQ.1 r this⟩
  have : AnalyticLocalRing O (Smo.PS n (Ser O σ ⧸ 𝔠)) := AnalyticLocalRing.of_isCNL
  have : AnalyticLocalRing O (Ser O τ ⧸ I) := AnalyticLocalRing.of_isCNL
  have : Nontrivial (Ser O τ ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  have Cmem : ∀ x : Ser O σ ⧸ 𝔠, x ∈ maximalIdeal _ → (MvPowerSeries.C x : Smo.PS n (Ser O σ ⧸ 𝔠)) ∈ maximalIdeal _ :=
    fun x h u => h (by simpa using MvPowerSeries.isUnit_iff_constantCoeff.1 u)
  have ex : ∀ i : τ, ∃ w : Smo.PS n (Ser O σ ⧸ 𝔠), π w = Ideal.Quotient.mk I (Ser.X O i) ∧ w ∈ maximalIdeal _ ∧
      ∀ a, v a = i → w = MvPowerSeries.C (Ideal.Quotient.mk 𝔠 (Ser.X O a)) := by
    intro i
    by_cases h : ∃ a, v a = i
    · obtain ⟨a, rfl⟩ := h
      exact ⟨_, by rw [hc, hι], Cmem _ (map_nonunit _ _ (Ser.X_mem a)), fun a' e => by rw [hv e]⟩
    · obtain ⟨w, hw⟩ := s (Ideal.Quotient.mk I (Ser.X O i))
      exact ⟨w, hw, fun u => Ser.X_mem (O := O) i (isUnit_of_map_unit (Ideal.Quotient.mk I) _ (hw ▸ u.map π)),
        fun a e => (h ⟨a, e⟩).elim⟩
  choose y hyπ hym hyb using ex
  let s' : Ser O τ →ₐ[O] Smo.PS n (Ser O σ ⧸ 𝔠) := Ser.ev O y
  have s'X : ∀ i, s' (Ser.X O i) = y i := Ser.ev_X hym
  have s'loc : IsLocalHom s' := (Ser.isLocalHom_iff s').2 fun i => (s'X i).symm ▸ hym i
  let cQ : Ser O σ →ₐ[O] Smo.PS n (Ser O σ ⧸ 𝔠) :=
    { (MvPowerSeries.C).comp (Ideal.Quotient.mk 𝔠) with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap] }
  have cQa : ∀ a, cQ a = MvPowerSeries.C (Ideal.Quotient.mk 𝔠 a) := fun _ => rfl
  have sιloc : IsLocalHom (s'.comp ι) := (Ser.isLocalHom_iff _).2 fun a => by
    rw [AlgHom.comp_apply, hι, s'X]; exact hym _
  have hs'ι : s'.comp ι = cQ := Ser.hom_ext _ _ fun a => by
    rw [AlgHom.comp_apply, hι, s'X, hyb _ a rfl, cQa]
  have kerI : I ≤ RingHom.ker s' := pt _ s' (by
    rw [hs'ι]; intro x hx; rw [RingHom.mem_ker, cQa, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero])
  let t : Ser O τ ⧸ I →+* Smo.PS n (Ser O σ ⧸ 𝔠) := Ideal.Quotient.lift I s'.toRingHom fun a h => kerI h
  have tmk : ∀ r, t (Ideal.Quotient.mk I r) = s' r := fun _ => rfl
  let πA : Smo.PS n (Ser O σ ⧸ 𝔠) →ₐ[O] Ser O τ ⧸ I :=
    { π with
      commutes' := fun r => by
        change π (algebraMap O _ r) = _
        rw [MvPowerSeries.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap, hc, AlgHom.commutes, Ideal.Quotient.mk_algebraMap] }
  have πAa : ∀ x, πA x = π x := fun _ => rfl
  have πsloc : IsLocalHom (πA.comp s') := (Ser.isLocalHom_iff _).2 fun i => by
    rw [AlgHom.comp_apply, s'X, πAa, hyπ]; exact map_nonunit _ _ (Ser.X_mem i)
  have e : πA.comp s' = Ideal.Quotient.mkₐ O I := Ser.hom_ext _ _ fun i => by
    rw [AlgHom.comp_apply, s'X, πAa, hyπ, Ideal.Quotient.mkₐ_eq_mk]
  have πt : ∀ x, π (t x) = x := fun x => by
    obtain ⟨r, rfl⟩ := mk_surjective x
    rw [tmk, ← πAa, ← AlgHom.comp_apply, e, Ideal.Quotient.mkₐ_eq_mk]
  have kmem : ∀ x, x - t (π x) ∈ RingHom.ker π := fun x => by rw [RingHom.mem_ker, map_sub, πt, sub_self]
  refine Smo.of_pres q m l π s hc fun L hL => ?_
  have L0 : L 0 = 0 := by simpa using hL.mul 0 0 (zero_mem _)
  refine ⟨1, one_ne_zero, fun x => L (x - t (π x)), ⟨fun x y => ?_, fun x y => ?_⟩, fun a => ?_, fun x hx => ?_⟩
  · rw [show x + y - t (π (x + y)) = (x - t (π x)) + (y - t (π y)) by rw [map_add, map_add]; ring]
    exact hL.add _ (kmem x) _ (kmem y)
  · have ex : x * y - t (π (x * y)) = x * (y - t (π y)) + t (π y) * (x - t (π x)) := by rw [map_mul, map_mul]; ring
    rw [ex, hL.add _ (Ideal.mul_mem_left _ _ (kmem y)) _ (Ideal.mul_mem_left _ _ (kmem x)), hL.mul _ _ (kmem y),
      hL.mul _ _ (kmem x)]
    simp only [RingHom.comp_apply, πt]
  · obtain ⟨a, rfl⟩ := mk_surjective a
    show L (_ - t (π _)) = 0
    rw [hc, tmk, ← AlgHom.comp_apply, hs'ι, cQa, sub_self, L0]
  · show L (x - t (π x)) = 1 * L x
    rw [hx, map_zero, sub_zero, one_mul]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {J : Type} [Fintype J]

theorem dmul_eq_dmul_zero_of_diagonal {R : Type} [CommRing R] {d : Exp J n} (o : d.Ok) (t : Fin n → R) (l : J → R) {y : Mat n R}
    (hy : ∀ i k, i ≠ k → y i k = 0) (z : Mat n R) : scaledMul d t l y z = scaledMul (0 : Exp Empty n) t Empty.elim y z := by
  ext i k
  simp only [scaledMul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : i = m
  · subst h; simp [o.self]
  · simp [hy i m h]

theorem star_diag {R : Type} [CommRing R] {d : Exp J n} (o : d.Ok) (t : Fin n → R) (l : J → R) (g : 𝔾 p) {y : Mat n R}
    (hy : ∀ i k, i ≠ k → y i k = 0) : star D d t l g y = star D (0 : Exp Empty n) t Empty.elim g y := by
  have hyT : ∀ i k, i ≠ k → yᵀ i k = 0 := fun i k h => hy k i (Ne.symm h)
  simp only [LocalAtP.star, dmul_eq_dmul_zero_of_diagonal o t l hyT]

theorem isPlLoc_diag {R : Type} [CommRing R] {d : Exp J n} (o : d.Ok) (H : Subgroup (𝔾 p)) (Λ : Type) [CommRing Λ]
    [Algebra Λ R] {P : Loc D.K n R} (l : J → R) (l' : Empty → R) (hy : ∀ v g i k, i ≠ k → (P.c v g).y i k = 0) :
    IsPlainLocalData d H Λ P l ↔ IsPlainLocalData (0 : Exp Empty n) H Λ P l' := by
  obtain rfl : l' = Empty.elim := funext fun a => a.elim
  constructor
  · intro h
    exact { h with
      c_mul := fun v g g' => by rw [h.c_mul, dmul_eq_dmul_zero_of_diagonal o _ _ (hy v g)]
      link := fun v hv g g' e => by rw [← star_diag o _ l _ (hy _ g')]; exact h.link v hv g g' e }
  · intro h
    exact { h with
      c_mul := fun v g g' => by rw [h.c_mul, dmul_eq_dmul_zero_of_diagonal o _ l (hy v g)]
      link := fun v hv g g' e => by rw [star_diag o _ l _ (hy _ g')]; exact h.link v hv g g' e }

theorem diag_of {𝔠 : Cond D.K} {B : Type} [CommRing B] [Algebra O B] {P : Loc D.K n B} (z : Cond.ideal O 𝔠.diag P = ⊥)
    (v : WildPrime D.K) (g : Dec v.1) (i k : Fin (n + 1)) (h : i ≠ k) : (P.c v g).y i k = 0 := by
  have : (P.c v g).y i k ∈ Cond.ideal O 𝔠.diag P :=
    Ideal.subset_span (Cond.Eqn.cut v g i k (FlaggedLoci.across_univ fun e => h (Fin.ext e)))
  rwa [z, Ideal.mem_bot] at this

variable (O D J n) in
def localCoordInclusion : PlainLocalUniversalRing O D Empty n →ₐ[O] PlainLocalUniversalRing O D J n := Ser.ev O fun a => Ser.X O (Sum.elim Sum.inl Empty.elim a)

omit [Fintype J] in
theorem localCoordInclusion_X (a : LCo D.K n ⊕ Empty) : localCoordInclusion O D n J (Ser.X O a) = Ser.X O (Sum.elim Sum.inl Empty.elim a) :=
  Ser.ev_X (fun _ => Ser.X_mem _) a

omit [Fintype J] in
theorem sum_elim_inl_empty_injective : Function.Injective (Sum.elim Sum.inl Empty.elim : LCo D.K n ⊕ Empty → LCo D.K n ⊕ J) := by
  rintro (a | a) (b | b) e
  · exact congrArg Sum.inl (Sum.inl_injective e)
  · exact b.elim
  · exact a.elim
  · exact a.elim

omit [Fintype J] in
theorem map_comp_localCoordInclusion {B : Type} [CommRing B] [Algebra O B] (ψ : PlainLocalUniversalRing O D J n →ₐ[O] B) :
    (uQ O D Empty n).map (ψ.comp (localCoordInclusion O D n J)) = (uQ O D J n).map ψ := by
  simp only [uQ, Lo.map_of, AlgHom.comp_apply, localCoordInclusion_X, Sum.elim_inl]

omit [Fintype J] in
theorem uQ_map_plainLocalToUniversal : (uQ O D J n).map (plainLocalToUniversal O D J n) = (uP O D J n).toLoc := by
  have h : ∀ a, (uP O D J n).toLoc.co a ∈ maximalIdeal (PlainUniversalRing O D J n) := fun a => by
    simp only [uP, Pl.of, Sol.of, Lo.co_of]; exact Ser.X_mem _
  have hl : ∀ a, (uP O D J n).l a ∈ maximalIdeal (PlainUniversalRing O D J n) := fun a => by simp only [uP, Pl.of]; exact Ser.X_mem _
  show (uQ O D J n).map (Ser.ev O (Sum.elim (uP O D J n).toLoc.co (uP O D J n).l)) = _
  simp only [uQ, Lo.map_of, Ser.ev_X (O := O) (a := Sum.elim (uP O D J n).toLoc.co (uP O D J n).l) (Sum.forall.2 ⟨h, hl⟩),
    Sum.elim_inl, Lo.of_co]

theorem le_ker_of {d : Exp J n} (o : d.Ok) {𝔠 : Cond D.K} {C : Type} [CommRing C] [Algebra O C] [IsCNL C]
    (ψ : PlainLocalUniversalRing O D J n →ₐ[O] C) [IsLocalHom ψ] (h : conditionLocalIdeal₂ O n 𝔠.diag ≤ RingHom.ker (ψ.comp (localCoordInclusion O D n J))) :
    plainLocalIdeal O D d D.F ⊔ Cond.ideal O 𝔠.diag (uQ O D J n) ≤ RingHom.ker ψ := by
  have : IsLocalHom (ψ.comp (localCoordInclusion O D n J)) := Lo.localComp _ _
  rw [conditionLocalIdeal₂, sup_le_iff] at h
  have z0 := (Lo.ideal_le_ker _).1 h.2
  rw [map_comp_localCoordInclusion] at z0
  have p0 := (Lo.std.plainLocalIdeal_le (ψ.comp (localCoordInclusion O D n J))).1 h.1
  rw [map_comp_localCoordInclusion] at p0
  exact sup_le ((Std.plainLocalIdeal_le ⟨o, .inr rfl⟩ ψ).2 ((isPlLoc_diag o _ C _ _ (diag_of z0)).2 p0)) ((Lo.ideal_le_ker ψ).2 z0)

theorem ploc_diag_le_comap_incJ {d : Exp J n} (o : d.Ok) {𝔠 : Cond D.K} :
    conditionLocalIdeal₂ O n 𝔠.diag ≤ (plainLocalIdeal O D d D.F ⊔ Cond.ideal O 𝔠.diag (uQ O D J n)).comap (localCoordInclusion O D n J) := fun r hr => by
  have st : Std D d D.F := ⟨o, .inr rfl⟩
  have : IsCNL (PlainLocalUniversalRing O D J n ⧸ plainLocalIdeal O D d D.F) := st.isCNL_quotient_plainLocalIdeal
  refine Ideal.mem_comap.2 (Lo.mem_of_forall_isLocalHom_eq_zero (FlaggedLoci.noeth le_sup_left inferInstance) fun C _ _ _ ψ _ l => ?_)
  have : IsLocalHom (ψ.comp (localCoordInclusion O D n J)) := Lo.localComp _ _
  rw [sup_le_iff] at l
  have z := (Lo.ideal_le_ker ψ).1 l.2
  have pd := (st.plainLocalIdeal_le ψ).1 l.1
  have p0 : IsPlainLocalData (0 : Exp Empty n) D.F C ((uQ O D Empty n).map (ψ.comp (localCoordInclusion O D n J)))
      fun a => ψ.comp (localCoordInclusion O D n J) (Ser.X O (Sum.inr a)) := by
    rw [map_comp_localCoordInclusion]; exact (isPlLoc_diag o _ C _ _ (diag_of z)).1 pd
  have k : conditionLocalIdeal₂ O n 𝔠.diag ≤ RingHom.ker (ψ.comp (localCoordInclusion O D n J)) :=
    sup_le ((Lo.std.plainLocalIdeal_le _).2 p0) ((Lo.ideal_le_ker _).2 (by rw [map_comp_localCoordInclusion]; exact z))
  exact k hr

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem uniq_comp {n : ℕ} {J : Type} [Fintype J] {d : Exp J n} {𝔭 : Ideal (PlainUniversalRing O D J n)} {X : Set (WildPrime D.K)} (o : d.Ok)
    (h : IsPBase d A 𝔭 X) :
    ∀ᶠ S in far A, conditionSolutionIdeal O d D.F (.diag { modp := True }) S ≤ 𝔭 ∧ (sat (conditionSolutionIdeal O d D.F (.diag { modp := True }) S) 𝔭).IsPrime ∧
      ∀ 𝔠 : Ideal (PlainUniversalRing O D J n), 𝔠.IsPrime → conditionSolutionIdeal O d D.F (.diag { modp := True }) S ≤ 𝔠 → 𝔠 ≤ 𝔭 →
        sat (conditionSolutionIdeal O d D.F (.diag { modp := True }) S) 𝔭 ≤ 𝔠 := by
  obtain ⟨T, hT⟩ := h.level
  have c : IsPar ({ modp := True } : Cond D.K) n :=
    ⟨⟨fun _ _ _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩, fun _ _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have st : Std D d D.F := ⟨o, .inr rfl⟩
  filter_upwards [Lo.far_core o T hT, h.smoothAt o] with S hc hs
  have sub : Cond.ideal O (Cond.diag ({ modp := True } : Cond D.K)) (uP O D J n).toLoc ≤
      Cond.ideal O (Cond.diag ({ zero := .univ, modp := True } : Cond D.K)) (uP O D J n).toLoc := by
    refine Ideal.span_mono fun r (e : Cond.Eqn O _ _ r) => ?_
    cases e with
    | w => exact .w
    | tri v g i k a => exact .tri v g i k a
    | chr v g i => exact .chr v g i
    | tors v g j a => exact .tors v g j a
    | wt v g i h a b => exact .wt v g i h a b
    | zero j _ => exact .zero j trivial
    | cut v g i k a => exact .cut v g i k a
    | half v g i k a b => exact .half v g i k a b
    | tie v g i k a => exact .tie v g i k a
    | modp a a' b => exact .modp a a' b
  have le𝔭 : conditionSolutionIdeal O d D.F (.diag { modp := True }) S ≤ 𝔭 := ((sup_le_sup_left sub _).trans le_sup_left).trans hc
  refine ⟨le𝔭, ?_, fun 𝔠 q l l' => sat_le q l l'⟩
  have hp : 𝔭.IsPrime := h.prime
  have q' : (𝔭.comap (plainLocalToUniversal O D J n)).IsPrime := hp.comap _
  have hI : Cond.ideal O (Cond.diag ({ modp := True } : Cond D.K)) (uQ O D J n) ≤ 𝔭.comap (plainLocalToUniversal O D J n) := by
    rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal, uQ_map_plainLocalToUniversal]; exact le_sup_right.trans le𝔭
  have s1 := hs.sup hI
  rw [Cond.map_ideal, uQ_map_plainLocalToUniversal] at s1
  have Kle : plainLocalIdeal O D d D.F ⊔ Cond.ideal O (Cond.diag ({ modp := True } : Cond D.K)) (uQ O D J n) ≤
      𝔭.comap (plainLocalToUniversal O D J n) := sup_le (hs.le.trans (Ideal.comap_mono hs.mem)) hI
  have : IsCNL (PlainLocalUniversalRing O D J n ⧸ plainLocalIdeal O D d D.F) := st.isCNL_quotient_plainLocalIdeal
  have : IsCNL (PlainLocalUniversalRing O D J n ⧸ (plainLocalIdeal O D d D.F ⊔ Cond.ideal O (Cond.diag ({ modp := True } : Cond D.K)) (uQ O D J n))) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left Kle q'
  have : IsCNL (PlainLocalUniversalRing O D Empty n ⧸ plainLocalIdeal O D 0 D.F) := Lo.std.isCNL_quotient_plainLocalIdeal
  have kle : conditionLocalIdeal₂ O n (Cond.diag ({ modp := True } : Cond D.K)) ≤ (𝔭.comap (plainLocalToUniversal O D J n)).comap (localCoordInclusion O D n J) :=
    (ploc_diag_le_comap_incJ o).trans (Ideal.comap_mono Kle)
  have : IsCNL (PlainLocalUniversalRing O D Empty n ⧸ conditionLocalIdeal₂ O n (Cond.diag ({ modp := True } : Cond D.K))) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left kle (q'.comap _)
  have fv := smooth_free_vars (localCoordInclusion O D n J) _ sum_elim_inl_empty_injective localCoordInclusion_X q' Kle (ploc_diag_le_comap_incJ o) fun C _ _ _ ψ _ k => le_ker_of o ψ k
  have s2 := fv.comp (Lo.smooth_diag c (q'.comap (localCoordInclusion O D n J)) kle)
  rw [Algebra.comp_ofId] at s2
  have s3 := s1.comp s2
  rw [Algebra.comp_ofId] at s3
  exact (s3.regAt FlaggedLoci.reg_coef).isPrime_sat

end ArtinAllFieldsProofs.GrowthAtP
end
end
