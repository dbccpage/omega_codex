import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open MvPowerSeries TrivSqZeroExt Matrix Module
open scoped MvPowerSeries.WithPiTopology
theorem root_of_unity_mem_range_algebraMap {p : ℕ} [Fact p.Prime] {z : ℂ_[p]} {n : ℕ} (h : z ^ p ^ n = 1) : z ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range :=
  minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible
    (IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) (h ▸ isIntegral_one))))
theorem generalTorsionPointsSuffice_holds : GeneralTorsionPointsSuffice := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 O h x χ hO hx l ir H
  classical
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  have jm := foxMatrixStatement_holds p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  obtain ⟨κ, τ, hκ, hτ, τ0⟩ := (surfaceIrreducibleIffGram_holds p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx).1 ir
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, zero_lt_two.trans_le hx.2.1.1⟩
  have X0 : (X i0 : SurfacePowerSeriesRing p h) ≠ 0 := fun z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single i0 1)) z
  obtain ⟨L, hL⟩ : ∃ L : Q → ℂ_[p], L = fun y => algebraMap _ ℂ_[p] (l y).toAdd := ⟨_, rfl⟩
  have lc : Continuous L := hL ▸ e0_iso.continuous.comp (continuous_toAdd.comp l.continuous)
  have la u v : L (u * v) = L u + L v := by simp [hL]
  have l1 : L 1 = 0 := by simp [hL]
  rw [← hL]
  refine (y_KL p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx (x i0) L (by simpa [hx.2.2.2] using X0) ⟨?_, fun y => Set.indicator_of_notMem (s := (O : Set Q)) (f := L), fun u hu v hv => ?_⟩).2.1.2 ?_
  · rw [← Set.piecewise_eq_indicator]
    exact lc.piecewise (by simp [IsClopen.frontier_eq ⟨O.isClosed_of_isOpen hO.1, hO.1⟩]) continuous_const
  · rw [Set.indicator_of_mem (s := (O : Set Q)) hu, Set.indicator_of_mem (s := (O : Set Q)) hv, Set.indicator_of_mem (s := (O : Set Q)) (O.mul_mem hu hv), la]
  intro k hk J t δ γ d hJ e
  simp only [← kl_co]
  refine kl_div _ (mul_ne_zero X0 τ0) _ _ (seriesVanishingAtTorsionPoints_holds p _ _ _ _ fun e0 c0 ⟨n, hn⟩ => ?_) d
  by_cases y1 : e0 (X i0 * τ.det) = 0
  · simp only [map_mul e0 (X i0 * τ.det), y1, zero_mul, mul_zero, Finset.sum_const_zero]
  rw [map_mul, mul_eq_zero, not_or] at y1
  have cc : Continuous fun v => e0 (χ v) := c0.comp hx.2.2.1
  let ψ : O →* DualNumber ℂ_[p] :=
    { toFun := fun v => inl (e0 (χ v)) + inr (e0 (χ v) * L v)
      map_one' := by rw [OneMemClass.coe_one, l1]; ext <;> simp
      map_mul' := fun u v => by
        rw [Subgroup.coe_mul, la]
        ext
        · simp
        · simp; ring }
  have cψ : Continuous ψ := (TrivSqZeroExt.continuous_inl.comp cc).add (TrivSqZeroExt.continuous_inr.comp (cc.mul (lc.comp continuous_subtype_val)))
  have p1 v : (ψ v).fst = e0 (χ v) := by simp [ψ]
  have p2 v : (ψ v).snd = (ψ v).fst * L v := by simp [ψ]
  have p3 v : (ψ v).fst ^ p ^ n = 1 := by
    obtain ⟨ev, -, he⟩ := f3 ((powMonoidHom (p ^ n)).comp ψ) (cψ.pow _)
    have he' v : klF ev (χ v) = (ψ v).fst ^ p ^ n := by
      rw [← fst_pow]; exact congrArg fst (DFunLike.congr_fun he v)
    rw [← he']
    refine kl_one f1 _ (fun i => ?_) v
    have := he' (x i)
    rwa [p1, hx.2.2.2, map_add, map_add, map_one, map_one, hn, add_eq_left] at this
  clear_value ψ
  obtain ⟨ev, hev, rfl⟩ := f3 ψ cψ
  obtain rfl : klF ev = e0 := continuous_eval_mvPowerSeries_ext (continuous_fst_eval hev) c0 fun i => by
    have : klF ev (χ (x i)) = _ := p1 (x i)
    rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
  obtain ⟨E, cE, rfl⟩ := e0_lift ev hev fun i => by
    have : ev (χ (x i)) - 1 ∈ (dualNumberToCompletion p).range := sub_mem (e0_mem (root_of_unity_mem_range_algebraMap (p3 _)) (p2 (x i) ▸ mul_mem (root_of_unity_mem_range_algebraMap (p3 _)) ⟨_, (congrFun hL _).symm⟩)) (one_mem _)
    simpa only [hx.2.2.2, map_add, map_one, add_sub_cancel_left] using this
  let F : SurfacePowerSeriesRing p h →+* PadicAlgCl p := (fstHom (PadicAlgCl p) (PadicAlgCl p) (PadicAlgCl p)).toRingHom.comp E
  have cF : Continuous F := TrivSqZeroExt.continuous_fst.comp cE
  have hF f : klF ((dualNumberToCompletion p).comp E) f = algebraMap _ ℂ_[p] (F f) := e0_fst _
  have j := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  rw [hF, hF, map_eq_zero_iff _ j, map_eq_zero_iff _ j] at y1
  have u : ∃ i, IsUnit (F (X i)) := ⟨i0, Ne.isUnit y1.1⟩
  obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (jm k hk).2 J t δ hJ _ E _ cE rfl (u.imp fun i => isUnit_iff_isUnit_fst.2)
  have := H (E.toMonoidHom.comp χ) (F.toMonoidHom.comp χ) n (cE.comp hx.2.2.1) (fun z => y1.1 (by
      have : F (χ (x i0)) = 1 := DFunLike.congr_fun z (x i0)
      rwa [hx.2.2.2, map_add, map_one, add_eq_left] at this))
    (MonoidHom.ext fun v => j (by rw [MonoidHom.pow_apply, map_pow, MonoidHom.one_apply, map_one, ← p3 v]; exact congrArg (· ^ p ^ n) (hF _).symm))
    (fun v => ⟨rfl, j (by rw [map_mul, ← e0_snd]; exact (p2 v).trans (congrArg₂ _ (hF _) (congrFun hL _)))⟩) (by
      obtain ⟨β⟩ := ((jm k hk).2 J t δ hJ _ F _ cF rfl u).1
      have := Module.Finite.of_basis β
      choose A o using fun i => show ∃ A, IsActionOnCohomology (F.toMonoidHom.comp χ) (κ i) A by
        obtain ⟨⟨J, t, δ, s⟩, r⟩ := jm _ (hκ i)
        exact (r J t δ s _ F _ cF rfl u).2.imp fun _ s => s.1
      refine (span_top_iff_trace_gram_det_ne_zero (by rw [finrank_eq_card_basis β, Fintype.card_fin])).2 ⟨A, fun i => ⟨_, hκ i, o i⟩, fun z => y1.2 ?_⟩
      rw [← z, RingHom.map_det]
      congr 1
      ext i i'
      obtain ⟨J, δ, s⟩ := hτ i i'
      obtain ⟨B, o', s, -⟩ := ((jm _ (gi_comp (hκ i) (hκ i'))).2 J _ δ s _ F _ cF rfl u).2
      rw [of_apply, gi_uniq (gi_mul (o i) (o i')) o']
      exact s.symm) k hk (E γ) ⟨A, A1, by rw [A2, A3, finrank_eq_card_basis B, Fintype.card_fin, ← map_mul, e, map_pow]⟩
  replace : ((dualNumberToCompletion p).comp E γ).snd = 0 := (e0_snd _).trans (by rw [this, map_zero])
  rw [snd_eval_eq_sum_onePlusXMulPderiv_surface hx hev p2] at this
  simp only [map_mul (klF _) (X i0 * τ.det), mul_left_comm (L _), ← Finset.mul_sum, this, mul_zero]
theorem generalTorsionPointsSuffice_of (_ : E0) : GeneralTorsionPointsSuffice := generalTorsionPointsSuffice_holds
end ProPGrothendieck.IR.SingleIrreducibleLayer
