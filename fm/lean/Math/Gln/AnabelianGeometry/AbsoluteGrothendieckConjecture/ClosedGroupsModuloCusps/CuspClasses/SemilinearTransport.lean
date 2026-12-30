import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.IndependentEigensections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SemilinearMaps

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix
noncomputable section

theorem eucl_quo_rank {k V : Type} [Field k] [AddCommGroup V] [Module k V] (N K : Submodule k V)
    [FiniteDimensional k K] : Module.finrank k (K.map N.mkQ) + Module.finrank k ↥(K ⊓ N) = Module.finrank k K := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.mkQ.domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq K, Submodule.map_comap_subtype]

theorem eucl_quo_le {k V : Type} [Field k] [AddCommGroup V] [Module k V] (N K K' : Submodule k V)
    [FiniteDimensional k K'] (σ : k ≃+* k) (Φ : V →+ V) (h1 : ∀ (a : k) v, Φ (a • v) = σ a • Φ v)
    (h2 : ∀ v, Φ v ∈ N ↔ v ∈ N) (h3 : ∀ v ∈ K, ∃ v0 ∈ K', Φ v - v0 ∈ N) :
    Module.finrank k (K.map N.mkQ) ≤ Module.finrank k (K'.map N.mkQ) := by
  let Ψ : V ⧸ N →+ V ⧸ N := QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup Φ fun v hv => (h2 v).2 hv
  have hΨ : ∀ v, Ψ (N.mkQ v) = N.mkQ (Φ v) := fun _ => rfl
  let j : K.map N.mkQ →+ K'.map N.mkQ := (Ψ.comp (K.map N.mkQ).subtype.toAddMonoidHom).codRestrict _ (by
    rintro ⟨_, v, hv, rfl⟩
    obtain ⟨v0, h4, h5⟩ := h3 v hv
    exact ⟨v0, h4, ((Submodule.Quotient.eq N).2 h5).symm⟩)
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 (by
    rintro ⟨_, v, hv, rfl⟩ h
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero N).2 ((h2 v).1
      ((Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val h)))))
  have hr := rank_le_of_injective_injective (σ.symm : k → k) j
    (fun r hr => by simpa using hr) hj (by
      rintro r ⟨_, v, hv, rfl⟩
      refine Subtype.ext ?_
      show Ψ (σ.symm r • N.mkQ v) = r • Ψ (N.mkQ v)
      rw [← map_smul, hΨ, hΨ, h1, RingEquiv.apply_symm_apply, map_smul])
  exact Module.finrank_le_finrank_of_rank_le_rank (by simpa using hr) (Module.rank_lt_aleph0 _ _)

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R n : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T T0 : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}
  {y : Fin n → CC} {w : Fin n → Fin R → PowerSeries CC}

theorem eucl_Th_A (σ : CC →+* CC) (χ : CC) {U : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    (hT : U * T0.map (rescaleMapHom σ χ) = U.map (fun f => X * derivative (R := CC) f) + T0 * U) (v : Fin R → PowerSeries CC) :
    ThetaConnection T0 (U *ᵥ fun r => rescaleMapHom σ χ (v r)) = U *ᵥ fun r => rescaleMapHom σ χ (ThetaConnection T0 v r) := by
  have h1 : (fun r => rescaleMapHom σ χ (ThetaConnection T0 v r)) =
      (fun r => X * derivative (R := CC) (rescaleMapHom σ χ (v r))) + T0.map (rescaleMapHom σ χ) *ᵥ fun r => rescaleMapHom σ χ (v r) := by
    funext r
    simp [ThetaConnection, semilinearMap_X_mul_derivative, Matrix.mulVec, dotProduct, -map_mul]
    simp
  rw [h1, mulVec_add, mulVec_mulVec, hT, add_mulVec, ← add_assoc]
  funext i
  simp only [ThetaConnection, mulVec_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem eucl_D_sub (x : CC) (v : Fin R → PowerSeries CC) : eigenDefectOperator T x v = eigenDefectOperator T0 x v + (T *ᵥ v - T0 *ᵥ v) := by
  funext i
  simp only [eigenDefectOperator, ThetaConnection, Pi.add_apply, Pi.sub_apply]
  ring

theorem eucl_K_sat (H : independentEigensectionFamily β T δ y w) (x : CC) : KK β T δ x ⊓
    (powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))).restrictScalars CC = shiftedSectionSpan β y w x := by
  refine le_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨c, c0, hc⟩ := hv.2
    exact H.sat ((mem_KK_iff_isEig_and_dd_eq_zero H.ex.cl _ _ x v).1 hv.1).1 c0 hc
  · rw [← H.cu x] at hv
    exact ⟨hv.1, 1, one_ne_zero, by rw [one_smul]; exact hv.2⟩

theorem eucl_can (H : independentEigensectionFamily β T δ y w) {xu : Fin R → CC} {u : Fin R → Fin R → PowerSeries CC}
    (hu : Split p β T xu u)
    (h0 : ∀ v, dd β δ v = 0 → T *ᵥ v - T0 *ᵥ v ∈ Submodule.span (PowerSeries CC) (Set.range w))
    (σ : CC ≃+* CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖) {χ : CC} (hχ : ‖χ‖ = 1) (hb : ∀ a, ∃ a', χ * σ (β a) = β a')
    {U V : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hUV : U * V = 1) (hU : ∀ i j, Hol β (U i j))
    (hT : U * T0.map (rescaleMapHom σ χ) = U.map (fun f => X * derivative (R := CC) f) + T0 * U)
    (hd : ∀ v, dd β δ v = 0 → dd β δ (U *ᵥ fun r => rescaleMapHom σ χ (v r)) = 0)
    (hw : ∀ f, ∃ c : PowerSeries CC, IsUnit c ∧ (U *ᵥ fun r => rescaleMapHom σ χ (w f r)) = c • w f) (x : CC)
    (hx : ∀ f, Eqv β (y f) x → Eqv β (y f) (χ * σ x))
    [FiniteDimensional CC (KK β T δ x)] [FiniteDimensional CC (KK β T δ (χ * σ x))] :
    Module.finrank CC (KK β T δ x) ≤ Module.finrank CC (KK β T δ (χ * σ x)) := by
  classical
  set A := rescaleMapHom (σ : CC →+* CC) χ with hA
  set S := Submodule.span (PowerSeries CC) (Set.range w) with hS
  have χ0 : χ ≠ 0 := norm_pos_iff.mp (hχ ▸ one_pos)
  have hAi : Function.Injective A := (injective_iff_map_eq_zero A).2 fun f hf => by
    ext m
    simpa [hA, A_coeff, χ0] using congrArg (coeff m) hf
  have hAs : ∀ f, ∃ g, A g = f := fun f => ⟨rescaleMapHom (σ.symm : CC →+* CC) (σ.symm χ⁻¹) f, by
    ext m
    simp [hA, A_coeff, χ0]⟩
  let Φ : (Fin R → PowerSeries CC) →+ (Fin R → PowerSeries CC) :=
    { toFun := fun v => U *ᵥ fun r => A (v r)
      map_zero' := by simp [← Pi.zero_def]
      map_add' := fun a b => by simp only [Pi.add_apply, map_add, ← mulVec_add]; rfl }
  have hΦ : ∀ v, Φ v = U *ᵥ fun r => A (v r) := fun _ => rfl
  have hm : ∀ (c : PowerSeries CC) v, Φ (c • v) = A c • Φ v := fun c v => by
    simp only [hΦ, Pi.smul_apply, smul_eq_mul, map_mul, ← mulVec_smul]
    rfl
  have hi : Function.Injective Φ := fun a b e => by
    have h3 := congrArg (fun z => V *ᵥ z) e
    simp only [hΦ, mulVec_mulVec, mul_eq_one_comm.mp hUV, one_mulVec] at h3
    exact funext fun r => hAi (congrFun h3 r)
  choose c hc1 hc2 using hw
  have h1 : ∀ v ∈ S, Φ v ∈ S := fun v hv => by
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    rw [map_sum]
    exact S.sum_mem fun f _ => by
      rw [hm, hΦ, hc2]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨f, rfl⟩))
  have h2 : ∀ v, Φ v ∈ S → v ∈ S := fun v hv => by
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    choose g' hg' using fun f => hAs (g f * (hc1 f).unit⁻¹)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨g', hi ?_⟩
    rw [← hg, map_sum]
    exact Finset.sum_congr rfl fun f _ => by
      rw [hm, hΦ, hc2, hg', smul_smul, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have h3 := eucl_quo_le ((powerSeriesSaturation S).restrictScalars CC) (KK β T δ x) (KK β T δ (χ * σ x)) σ Φ
    (fun a v => by
      have e : ∀ (a : CC) (v : Fin R → PowerSeries CC), a • v = (C a : PowerSeries CC) • v :=
        fun a v => funext fun r => smul_eq_C_mul _ _
      rw [e, e, hm, hA, rescaleMapHom_C]
      rfl)
    (fun v => ⟨fun ⟨d, d0, hd⟩ => by
      obtain ⟨d', rfl⟩ := hAs d
      exact ⟨d', fun e => d0 (by rw [e, map_zero]), h2 _ (by rwa [hm])⟩,
      fun ⟨d, d0, hd⟩ => ⟨A d, fun e => d0 (hAi (by rw [e, map_zero])), hm d v ▸ h1 _ hd⟩⟩)
    (fun v hv => by
      obtain ⟨v1, v2⟩ := (mem_KK_iff_isEig_and_dd_eq_zero H.ex.cl _ _ x v).1 hv
      refine H.last hu (mulVec_apply_mem_of_mem (holomorphicSubring H.ex.cl) hU fun r => A_hol hσ hχ hb H.ex.cl (v1.1 r)) (hd v v2)
        ⟨1, one_ne_zero, ?_⟩
      have e1 : eigenDefectOperator T0 (χ * σ x) (Φ v) = Φ (eigenDefectOperator T0 x v) := by
        rw [eigenDefectOperator, eigenDefectOperator, map_sub, hm, hΦ v, eucl_Th_A _ _ hT]
        simp only [hA, map_add, map_one, map_mul, rescaleMapHom_C, A_X, RingHom.coe_coe, mul_assoc, mul_left_comm (C χ)]
        rfl
      have e2 : eigenDefectOperator T0 x v ∈ S := by
        have e3 := eucl_D_sub (T := T) (T0 := T0) x v
        rw [show eigenDefectOperator T x v = 0 from funext fun i => sub_eq_zero.2 (v1.2 i)] at e3
        rw [eq_neg_of_add_eq_zero_left e3.symm]
        exact S.neg_mem (h0 v v2)
      rw [one_smul]
      show eigenDefectOperator T (χ * σ x) (Φ v) ∈ S
      rw [eucl_D_sub (T0 := T0), e1]
      exact S.add_mem (h1 _ e2) (h0 _ (hd v v2)))
  rw [← eucl_quo_rank ((powerSeriesSaturation S).restrictScalars CC) (KK β T δ x),
    ← eucl_quo_rank ((powerSeriesSaturation S).restrictScalars CC) (KK β T δ (χ * σ x)), eucl_K_sat H, eucl_K_sat H, H.rank, H.rank]
  exact add_le_add h3 (Finset.card_le_card (Finset.monotone_filter_right _ fun f _ => hx f))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
