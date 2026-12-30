import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Coordinates

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

theorem exists_padicInt_lift_of_kills_torsion (R V : Subgroup Φ) (hVo : IsOpen (V : Set Φ)) (hRV : R ≤ V) {n : ℕ}
    {a : Fin n → V} (ha : FreeSys p V n a) (χ : Φ → ZMod p) (hχ : IsContinuousHomOn V χ)
    (hχR : ∀ r ∈ R, χ r = 0)
    (htor : ∀ g ∈ V, ∀ k : ℕ, (∀ t : Φ → ZMod (p ^ (k + 1)), IsContinuousHomOn V t → (∀ r ∈ R, t r = 0) →
      t (g ^ p ^ k) = 0) → χ g = 0) :
    ∃ l : Φ → ℤ_[p], IsContinuousHomOn V l ∧ (∀ r ∈ R, l r = 0) ∧ ∀ g ∈ V, PadicInt.toZMod (l g) = χ g := by
  classical
  obtain ⟨π, h1, h2, h3⟩ := MM.exists_dual_homs p (MM.gen_of_free p ha)
  let pv : Φ → Fin n → ℤ_[p] := fun y m => π m y
  let J : Submodule ℤ_[p] (Fin n → ℤ_[p]) := Submodule.span ℤ_[p] (pv '' R)
  have rep : ∀ (N : ℕ) [NeZero N] (_ : ∃ j : ℕ, N = p ^ j) (f : ℤ_[p] →+* ZMod N) (_ : Continuous f) (t : Φ → ZMod N),
      IsContinuousHomOn V t → ∀ y ∈ V, t y = ∑ m, f (π m y) * t (a m) := fun N _ hN f hf t ht =>
    hom_zmod_eq_of_eq_on_freeSys p V ha N hN ht ⟨continuousOn_finsetSum _ fun m _ =>
      (hf.comp_continuousOn (h1 m).1).mul continuousOn_const, fun y hy z hz => by
        simp only [(h1 _).2 y hy z hz, map_add, add_mul, Finset.sum_add_distrib]⟩
      fun m => by simp [h2, apply_ite f]
  have kill : ∀ (N : ℕ) (f : ℤ_[p] →+* ZMod N) (c : Fin n → ZMod N), (∀ r ∈ R, ∑ m, f (π m r) * c m = 0) →
      ∀ v ∈ J, ∑ m, f (v m) * c m = 0 := fun N f c h v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨r, hr, rfl⟩ := hv; exact h r hr
    | zero => simp
    | add v w _ _ k1 k2 => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, k1, k2, add_zero]
    | smul c v _ k => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, k, mul_zero]
  let _ : Module ℤ_[p] (ZMod p) := Module.compHom _ (PadicInt.toZMod (p := p))
  let red : ℤ_[p] →ₗ[ℤ_[p]] ZMod p :=
    { toFun := PadicInt.toZMod, map_add' := map_add _, map_smul' := fun c x => map_mul _ c x }
  let cb : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ZMod p :=
    { toFun := fun v => ∑ m, PadicInt.toZMod (v m) * χ (a m)
      map_add' := fun v w => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        show _ = PadicInt.toZMod c * _
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] }
  have hcb : ∀ y ∈ V, χ y = cb (pv y) :=
    rep p ⟨1, (pow_one p).symm⟩ _ (ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).continuous χ hχ
  let T := Submodule.torsion ℤ_[p] ((Fin n → ℤ_[p]) ⧸ J)
  let q : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ((Fin n → ℤ_[p]) ⧸ J) ⧸ T := T.mkQ.comp J.mkQ
  have qs : Function.Surjective q := T.mkQ_surjective.comp J.mkQ_surjective
  have hk : LinearMap.ker q ≤ LinearMap.ker cb := fun v hv => by
    obtain ⟨⟨c, hc⟩, h0⟩ := (Submodule.Quotient.mk_eq_zero T).1 hv
    have c0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hJ : c • v ∈ J := (Submodule.Quotient.mk_eq_zero J).1 h0
    have hJ' : (p : ℤ_[p]) ^ c.valuation • v ∈ J := by
      have := J.smul_mem ((PadicInt.unitCoeff c0)⁻¹ : ℤ_[p]ˣ) hJ
      rw [smul_smul] at this
      have e : (((PadicInt.unitCoeff c0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c = (p : ℤ_[p]) ^ c.valuation :=
        (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec c0)
      rwa [e] at this
    obtain ⟨g, hg, e⟩ := MM.exists_coords_eq_of_dual_homs p hVo π h1 h2 v
    have e' : pv g = v := funext e
    rw [LinearMap.mem_ker, ← e', ← hcb g hg]
    refine htor g hg c.valuation fun t ht htR => ?_
    let j := c.valuation + 1
    have rp := rep (p ^ j) ⟨j, rfl⟩ _ (MM.isLocallyConstant_toZModPow₄ p j).continuous t ht
    rw [rp _ (V.pow_mem hg _), ← kill _ _ (fun m => t (a m)) (fun r hr => by rw [← rp r (hRV hr), htR r hr]) _ hJ']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MM.isHom_map_pow₂ p (h1 m) hg, e]
    simp
  let cq := ((LinearMap.ker q).liftQ cb hk).comp (q.quotKerEquivOfSurjective qs).symm.toLinearMap
  have hcq : ∀ v, cq (q v) = cb v := fun v => by
    have : (q.quotKerEquivOfSurjective qs).symm (q v) = Submodule.Quotient.mk v :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    show (LinearMap.ker q).liftQ cb hk ((q.quotKerEquivOfSurjective qs).symm (q v)) = _
    rw [this]; rfl
  obtain ⟨lf, hlf⟩ := Module.projective_lifting_property red cq (ZMod.ringHom_surjective _)
  have lin : ∀ y, lf (q (pv y)) = ∑ m, lf (q (Pi.single m 1)) * π m y := fun y => by
    conv_lhs => rw [pi_eq_sum_univ' (pv y)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm, pv]
  refine ⟨fun y => ∑ m, lf (q (Pi.single m 1)) * π m y, MM.isHom_comb p π h1 _, fun r hr => ?_, fun g hg => ?_⟩
  · have : J.mkQ (pv r) = 0 := (Submodule.Quotient.mk_eq_zero J).2 (Submodule.subset_span ⟨r, hr, rfl⟩)
    beta_reduce
    rw [← lin, LinearMap.comp_apply, this, map_zero, map_zero]
  · beta_reduce
    rw [← lin, hcb g hg, ← hcq, ← hlf]
    rfl
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
