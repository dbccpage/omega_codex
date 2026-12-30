import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.SemilinearTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Injective

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
noncomputable section

theorem finrank_map_add_finrank_inf_ker₃ {k A Q : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup Q] [Module k Q]
    (f : A →ₗ[k] Q) (K : Submodule k A) [FiniteDimensional k K] :
    finrank k (K.map f) + finrank k ↥(K ⊓ LinearMap.ker f) = finrank k K := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq K, Submodule.map_comap_subtype]

theorem finrank_le_of_image_le_of_finrank_ker_le {k A B Q : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup Q] [Module k Q] (f : A →ₗ[k] Q) (g : B →ₗ[k] Q) (K : Submodule k A) (K' : Submodule k B)
    [FiniteDimensional k K] [FiniteDimensional k K'] (h1 : ∀ v ∈ K, ∃ v0 ∈ K', g v0 = f v)
    (h2 : finrank k ↥(K ⊓ LinearMap.ker f) ≤ finrank k ↥(K' ⊓ LinearMap.ker g)) : finrank k K ≤ finrank k K' := by
  rw [← finrank_map_add_finrank_inf_ker₃ f K, ← finrank_map_add_finrank_inf_ker₃ g K']
  refine add_le_add (Submodule.finrank_mono ?_) h2
  rintro _ ⟨v, hv, rfl⟩
  exact h1 v hv

theorem finrank_eq_of_maps_inj_surj {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (S : Submodule k A) (T : Submodule k B) (h1 : ∀ u ∈ S, f u ∈ T)
    (h2 : ∀ u ∈ S, f u = 0 → u = 0) (h3 : ∀ w ∈ T, ∃ u ∈ S, w = f u) : finrank k S = finrank k T :=
  (LinearEquiv.ofBijective ((f.domRestrict S).codRestrict T fun w => h1 w.1 w.2)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (h2 a.1 a.2 (congrArg Subtype.val ha)),
      fun w => by
        obtain ⟨u, hu, e⟩ := h3 w.1 w.2
        exact ⟨⟨u, hu⟩, Subtype.ext e.symm⟩⟩).finrank_eq

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R n h' R' n' : ℕ}

abbrev saturatedSpan (w : Fin n → Fin R → PowerSeries CC) : Submodule (PowerSeries CC) (Fin R → PowerSeries CC) :=
  powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))

structure splitsAgreeingModSaturation (β : (Fin h → ℤ_[p]) → CC) (T0 T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → Fin h → ℤ_[p]) (y : Fin n → CC) (w : Fin n → Fin R → PowerSeries CC) : Prop where
  fam : independentEigensectionFamily β T δ y w
  spl : ∃ xu u, EigBasis p β T xu u
  ker : ∀ v, dd β δ v = 0 → T *ᵥ v - T0 *ᵥ v ∈ saturatedSpan w
  raw : ∀ f, T *ᵥ w f = T0 *ᵥ w f
  hol : ∀ i j, Hol β (T0 i j)

structure holomorphicCycleBijection (β : (Fin h → ℤ_[p]) → CC) (T0 : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → Fin h → ℤ_[p]) (w : Fin n → Fin R → PowerSeries CC)
    (β' : (Fin h' → ℤ_[p]) → CC) (T0' : Matrix (Fin R') (Fin R') (PowerSeries CC))
    (δ' : Fin R' → Fin h' → ℤ_[p]) (w' : Fin n' → Fin R' → PowerSeries CC)
    (Φ : Matrix (Fin R) (Fin R') (PowerSeries CC)) : Prop where
  hol : ∀ u, (∀ l, Hol β' (u l)) → ∀ r, Hol β ((Φ *ᵥ u) r)
  cyc : ∀ u, dd β' δ' u = 0 → dd β δ (Φ *ᵥ u) = 0
  th : ∀ u, ThetaConnection T0 (Φ *ᵥ u) = Φ *ᵥ ThetaConnection T0' u
  cuspCondition₂ : ∀ f, Φ *ᵥ w' f ∈ Submodule.span (PowerSeries CC) (Set.range w)
  inj : ∀ u, (∀ l, Hol β' (u l)) → Φ *ᵥ u = 0 → u = 0
  onto : ∀ v, (∀ r, Hol β (v r)) → dd β δ v = 0 → ∃ u, (∀ l, Hol β' (u l)) ∧ dd β' δ' u = 0 ∧ v = Φ *ᵥ u
  back : ∀ u, (∀ l, Hol β' (u l)) → Φ *ᵥ u ∈ saturatedSpan w → u ∈ saturatedSpan w'

variable {β : (Fin h → ℤ_[p]) → CC} {T0 T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}
  {y : Fin n → CC} {w : Fin n → Fin R → PowerSeries CC}
  {β' : (Fin h' → ℤ_[p]) → CC} {T0' T' : Matrix (Fin R') (Fin R') (PowerSeries CC)} {δ' : Fin R' → Fin h' → ℤ_[p]}
  {y' : Fin n' → CC} {w' : Fin n' → Fin R' → PowerSeries CC} {Φ : Matrix (Fin R) (Fin R') (PowerSeries CC)}

theorem mulVec_mem_sat_of_mem_saturatedSpan (A : Matrix (Fin R) (Fin R') (PowerSeries CC))
    {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hA : ∀ f, A *ᵥ w' f ∈ N)
    {u : Fin R' → PowerSeries CC} (hu : u ∈ saturatedSpan w') : A *ᵥ u ∈ powerSeriesSaturation N := by
  obtain ⟨c, c0, hc⟩ := hu
  refine ⟨c, c0, ?_⟩
  rw [← mulVec_smul]
  have : Submodule.span (PowerSeries CC) (Set.range w') ≤ N.comap A.mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨f, rfl⟩; exact hA f)
  exact this hc

theorem splitsAgreeingModSaturation.sat (H : splitsAgreeingModSaturation β T0 T δ y w) {v : Fin R → PowerSeries CC} (hv : v ∈ saturatedSpan w) (x : CC) :
    eigenDefectOperator T x v = eigenDefectOperator T0 x v := by
  obtain ⟨c, c0, hc⟩ := mulVec_mem_sat_of_mem_saturatedSpan (N := ⊥) (T - T0) (fun f => by rw [sub_mulVec, H.raw, sub_self]; rfl) hv
  rw [Submodule.mem_bot, smul_eq_zero, sub_mulVec] at hc
  rw [eucl_D_sub (T0 := T0), hc.resolve_left c0, add_zero]

theorem splitsAgreeingModSaturation.fin (H : splitsAgreeingModSaturation β T0 T δ y w) (x : CC) : FiniteDimensional CC (KK β T δ x) := by
  obtain ⟨_, _, hE⟩ := H.spl
  have := (hE.2.2.2.2 x).2.2.1
  exact Submodule.finiteDimensional_of_le (S₂ := Eig β T x) (Submodule.span_mono fun _ hv => hv.1)

theorem splitsAgreeingModSaturation.mem (H : splitsAgreeingModSaturation β T0 T δ y w) {x : CC} {v : Fin R → PowerSeries CC} :
    v ∈ KK β T δ x ↔ (∀ r, Hol β (v r)) ∧ eigenDefectOperator T x v = 0 ∧ dd β δ v = 0 := by
  rw [mem_KK_iff_isEig_and_dd_eq_zero H.fam.ex.cl, IsEig, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun e => funext fun i => sub_eq_zero.2 (e i), fun e i => sub_eq_zero.1 (congrFun e i)⟩

theorem splitsAgreeingModSaturation.D_mem_saturatedSpan_of_mem_KK (H : splitsAgreeingModSaturation β T0 T δ y w) {x : CC} {v : Fin R → PowerSeries CC}
    (hv : v ∈ KK β T δ x) : eigenDefectOperator T0 x v ∈ saturatedSpan w := by
  obtain ⟨-, a, b⟩ := H.mem.1 hv
  rw [eucl_D_sub (T0 := T0)] at a
  rw [eq_neg_of_add_eq_zero_left a]
  exact Submodule.neg_mem _ (H.ker v b)

theorem splitsAgreeingModSaturation.lift (H : splitsAgreeingModSaturation β T0 T δ y w) {x : CC} {v : Fin R → PowerSeries CC} (h1 : ∀ r, Hol β (v r))
    (h2 : dd β δ v = 0) (h3 : eigenDefectOperator T0 x v ∈ saturatedSpan w) : ∃ v0 ∈ KK β T δ x, v - v0 ∈ saturatedSpan w := by
  obtain ⟨_, _, hE⟩ := H.spl
  refine H.fam.last hE.1 h1 h2 (show eigenDefectOperator T x v ∈ saturatedSpan w from ?_)
  rw [eucl_D_sub (T0 := T0)]
  exact Submodule.add_mem _ h3 (H.ker v h2)

theorem splitsAgreeingModSaturation.hol_D (H : splitsAgreeingModSaturation β T0 T δ y w) (x : CC) {v : Fin R → PowerSeries CC} (h1 : ∀ r, Hol β (v r))
    (r : Fin R) : Hol β (eigenDefectOperator T0 x v r) := by
  have c := H.fam.ex.cl
  exact (holomorphicSubring c).sub_mem ((holomorphicSubring c).add_mem ((holomorphicSubring c).mul_mem (hol_X c.zero) (hol_deriv c (h1 r)))
    (mulVec_apply_mem_of_mem (holomorphicSubring c) H.hol h1 r)) ((holomorphicSubring c).mul_mem ((holomorphicSubring c).add_mem (holomorphicSubring c).one_mem
      ((holomorphicSubring c).mul_mem (hol_C₂ c.zero x) (hol_X c.zero))) (h1 r))

theorem holomorphicCycleBijection.D (A : holomorphicCycleBijection β T0 δ w β' T0' δ' w' Φ) (x : CC) (u : Fin R' → PowerSeries CC) :
    eigenDefectOperator T0 x (Φ *ᵥ u) = Φ *ᵥ eigenDefectOperator T0' x u := by
  rw [eigenDefectOperator, eigenDefectOperator, A.th, mulVec_sub, mulVec_smul]

variable (H : splitsAgreeingModSaturation β T0 T δ y w) (H' : splitsAgreeingModSaturation β' T0' T' δ' y' w') (A : holomorphicCycleBijection β T0 δ w β' T0' δ' w' Φ)
include H H' A

theorem exists_mem_KK_mulVec_sub_mem_saturatedSpan {x : CC} {u : Fin R' → PowerSeries CC} (hu : u ∈ KK β' T' δ' x) :
    ∃ v0 ∈ KK β T δ x, Φ *ᵥ u - v0 ∈ saturatedSpan w :=
  H.lift (A.hol u (H'.mem.1 hu).1) (A.cyc u (H'.mem.1 hu).2.2)
    (by rw [A.D]; exact mulVec_mem_sat_of_mem_saturatedSpan Φ A.cuspCondition₂ (H'.D_mem_saturatedSpan_of_mem_KK hu))

theorem exists_eigensection_preimage_mod_saturation {x : CC} {v : Fin R → PowerSeries CC} (hv : v ∈ KK β T δ x) :
    ∃ u ∈ KK β' T' δ' x, Φ *ᵥ u - v ∈ saturatedSpan w := by
  obtain ⟨u, u1, u2, rfl⟩ := A.onto v (H.mem.1 hv).1 (H.mem.1 hv).2.2
  obtain ⟨u0, a, b⟩ := H'.lift u1 u2 (A.back _ (H'.hol_D x u1) (by rw [← A.D]; exact H.D_mem_saturatedSpan_of_mem_KK hv))
  refine ⟨u0, a, ?_⟩
  rw [← neg_sub, ← mulVec_sub]
  exact Submodule.neg_mem _ (mulVec_mem_sat_of_mem_saturatedSpan Φ A.cuspCondition₂ b)

theorem finrank_KK_inf_saturatedSpan_eq (x : CC) : finrank CC ↥(KK β' T' δ' x ⊓ (saturatedSpan w').restrictScalars CC) =
    finrank CC ↥(KK β T δ x ⊓ (saturatedSpan w).restrictScalars CC) := by
  refine finrank_eq_of_maps_inj_surj (Φ.mulVecLin.restrictScalars CC) _ _ (fun u hu => ?_)
    (fun u hu => A.inj u (H'.mem.1 hu.1).1) fun v hv => ?_
  · obtain ⟨a, b, c⟩ := H'.mem.1 hu.1
    have e : Φ *ᵥ u ∈ saturatedSpan w := mulVec_mem_sat_of_mem_saturatedSpan Φ A.cuspCondition₂ hu.2
    exact ⟨H.mem.2 ⟨A.hol u a, show eigenDefectOperator T x (Φ *ᵥ u) = 0 by rw [H.sat e, A.D, ← H'.sat hu.2, b, mulVec_zero],
      A.cyc u c⟩, e⟩
  · obtain ⟨a, b, c⟩ := H.mem.1 hv.1
    obtain ⟨u, u1, u2, rfl⟩ := A.onto v a c
    have e := A.back u u1 hv.2
    refine ⟨u, ⟨H'.mem.2 ⟨u1, ?_, u2⟩, e⟩, rfl⟩
    rw [H'.sat e]
    exact A.inj _ (H'.hol_D x u1) (by rw [← A.D, ← H.sat hv.2, b])

theorem finrank_le_of_mulVec_sub_mem_saturatedSpan {x : CC} {K1' : Submodule CC (Fin R' → PowerSeries CC)} {K1 : Submodule CC (Fin R → PowerSeries CC)}
    (a' : K1' ≤ KK β' T' δ' x) (a : K1 ≤ KK β T δ x) (b : KK β T δ x ⊓ (saturatedSpan w).restrictScalars CC ≤ K1)
    (c : ∀ u ∈ K1', ∃ v0 ∈ K1, Φ *ᵥ u - v0 ∈ saturatedSpan w) : finrank CC K1' ≤ finrank CC K1 := by
  have := H.fin x
  have := H'.fin x
  have := Submodule.finiteDimensional_of_le a
  have := Submodule.finiteDimensional_of_le a'
  refine finrank_le_of_image_le_of_finrank_ker_le (((saturatedSpan w).restrictScalars CC).mkQ ∘ₗ Φ.mulVecLin.restrictScalars CC)
    ((saturatedSpan w).restrictScalars CC).mkQ K1' K1 (fun u hu => ?_) ?_
  · obtain ⟨v0, e1, e2⟩ := c u hu
    exact ⟨v0, e1, ((Submodule.Quotient.eq _).2 e2).symm⟩
  · rw [Submodule.ker_mkQ]
    refine le_trans (Submodule.finrank_mono fun u hu => ?_) ((finrank_KK_inf_saturatedSpan_eq H H' A x).le.trans
      (Submodule.finrank_mono (le_inf b inf_le_right)))
    exact ⟨a' hu.1, A.back u (H'.mem.1 (a' hu.1)).1 ((Submodule.Quotient.mk_eq_zero _).1 hu.2)⟩

theorem finrank_KK_eq_of_cycle_map (x : CC) : finrank CC (KK β' T' δ' x) = finrank CC (KK β T δ x) := by
  refine le_antisymm (finrank_le_of_mulVec_sub_mem_saturatedSpan H H' A le_rfl le_rfl inf_le_left fun u hu => exists_mem_KK_mulVec_sub_mem_saturatedSpan H H' A hu) ?_
  have := H.fin x
  have := H'.fin x
  refine finrank_le_of_image_le_of_finrank_ker_le ((saturatedSpan w).restrictScalars CC).mkQ
    (((saturatedSpan w).restrictScalars CC).mkQ ∘ₗ Φ.mulVecLin.restrictScalars CC) _ _ (fun v hv => ?_) ?_
  · obtain ⟨u, e1, e2⟩ := exists_eigensection_preimage_mod_saturation H H' A hv
    exact ⟨u, e1, (Submodule.Quotient.eq _).2 e2⟩
  · rw [Submodule.ker_mkQ, ← finrank_KK_inf_saturatedSpan_eq H H' A x]
    exact Submodule.finrank_mono fun u hu =>
      ⟨hu.1, (Submodule.Quotient.mk_eq_zero _).2 (mulVec_mem_sat_of_mem_saturatedSpan Φ A.cuspCondition₂ hu.2)⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
