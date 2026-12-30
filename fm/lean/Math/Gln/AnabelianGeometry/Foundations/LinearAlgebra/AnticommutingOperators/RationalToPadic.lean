import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Part01

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingRationalToPadic

open Module Polynomial AnticommutingRightComposition

variable {l : ℕ} [Fact l.Prime]

theorem irr_rat (p : ℤ[X]) (h : Irreducible (p.map (Int.castRingHom ℚ_[l]))) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have hq : (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[l]) = p.map (Int.castRingHom ℚ_[l]) := by
    rw [Polynomial.map_map]; congr 1
  rw [← hq] at h
  refine ⟨fun hu => h.not_isUnit ((Polynomial.isUnit_map _).mpr hu), fun f g hfg => ?_⟩
  rcases h.isUnit_or_isUnit (by rw [hfg, Polynomial.map_mul]) with hf | hg
  · exact Or.inl ((Polynomial.isUnit_map _).mp hf)
  · exact Or.inr ((Polynomial.isUnit_map _).mp hg)

theorem id_sa {Y : Type} [AddCommGroup Y] [Module ℚ_[l] Y] (L0 : AddSubgroup Y)
    (hId : PreservesLinearIndependence l L0) {ι : Type} [Fintype ι] (x : ι → Y) (hx : ∀ i, IsInSaturation L0 (x i))
    (hz : ∀ z : ι → ℤ, ∑ i, z i • x i = 0 → ∀ i, z i = 0) : LinearIndependent ℚ_[l] x := by
  choose N hN hNx using hx
  have hyz : LinearIndependent ℤ (fun i => N i • x i) := by
    rw [Fintype.linearIndependent_iff]
    intro z hs i
    have h1 := hz (fun i => z i * N i) (by simpa [mul_smul] using hs) i
    exact (mul_eq_zero.mp h1).resolve_right (hN i)
  let e := Fintype.equivFin ι
  have h1 := hId (Fintype.card ι) ((fun i => N i • x i) ∘ e.symm) (fun i => hNx _)
    (hyz.comp _ e.symm.injective)
  have h2 : LinearIndependent ℚ_[l] (fun i => N i • x i) := by
    have := h1.comp e e.injective
    simpa [Function.comp_def] using this
  have hN' : ∀ i, (N i : ℚ_[l]) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hN i)
  have h3 := h2.units_smul (fun i => Units.mk0 ((N i : ℚ_[l])⁻¹) (inv_ne_zero (hN' i)))
  convert h3 using 1
  funext i
  show x i = ((N i : ℚ_[l])⁻¹) • (N i • x i)
  rw [← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, inv_mul_cancel₀ (hN' i), one_smul]

noncomputable def ιr (l : ℕ) [Fact l.Prime] (p : ℤ[X]) :
    AdjoinRoot (p.map (Int.castRingHom ℚ)) →+* AdjoinRoot (p.map (Int.castRingHom ℚ_[l])) :=
  Ideal.Quotient.lift _ ((AdjoinRoot.mk _).comp (mapRingHom (algebraMap ℚ ℚ_[l]))) (fun r hr => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have e : (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[l]) = p.map (Int.castRingHom ℚ_[l]) := by
      rw [Polynomial.map_map]; congr 1
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_mul, e, map_mul,
      AdjoinRoot.mk_self, mul_zero])

theorem ιr_mk (p : ℤ[X]) (r : ℚ[X]) :
    ιr l p (AdjoinRoot.mk _ r) = AdjoinRoot.mk _ (r.map (algebraMap ℚ ℚ_[l])) := rfl

theorem ιr_root (p : ℤ[X]) : ιr l p (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [← AdjoinRoot.mk_X, ιr_mk, Polynomial.map_X, AdjoinRoot.mk_X]

variable {E V : Type} [AddCommGroup E] [AddCommGroup V] [Module ℚ_[l] E] [Module ℚ_[l] V]

theorem κ_ιr (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0)
    (c : AdjoinRoot (p.map (Int.castRingHom ℚ))) :
    κ (E := E) (K0 := ℚ_[l]) p a hp (ιr l p c) = κ (E := E) (K0 := ℚ) p a hp c := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
  refine LinearMap.ext fun x => ?_
  rw [ιr_mk, κ_mk, κ_mk, Algebra.algebraMap_self, Polynomial.map_id]

theorem Rc_aeval_int (a : Module.End ℚ_[l] V) (r : ℤ[X]) :
    aeval (RightComp₂ (E := E) a) r = RightComp₂ (aeval a (r.map (algebraMap ℤ ℚ_[l]))) := by
  induction r using Polynomial.induction_on with
  | C c =>
    refine LinearMap.ext fun j => LinearMap.ext fun v => ?_
    simp [Rc_apply, Algebra.algebraMap_eq_smul_one, Module.End.intCast_apply]
  | add f g hf hg =>
    rw [map_add, hf, hg, Polynomial.map_add, map_add]
    refine LinearMap.ext fun j => ?_
    simp [Rc_apply, LinearMap.comp_add]
  | monomial k c ih =>
    have e1 : aeval (RightComp₂ (E := E) a) (C c * X ^ (k + 1)) = aeval (RightComp₂ (E := E) a) (C c * X ^ k) * RightComp₂ a := by
      simp [pow_succ, mul_assoc]
    rw [e1, ih]
    refine LinearMap.ext fun j => ?_
    simp only [Module.End.mul_apply, Rc_apply, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_mul, map_pow, aeval_X, aeval_C, pow_succ]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, LinearMap.comp_assoc]
    congr 1
    rw [LinearMap.comp_smul]
    congr 1
    exact (pow_succ' a k).symm.trans (pow_succ a k)

end AnticommutingRationalToPadic
end PadicSections.G.LocalCurveModels
