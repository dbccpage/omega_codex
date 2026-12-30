import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
set_option autoImplicit false
open scoped Matrix TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace ArtinGaloisProofs.KisinCrystallineQuotient
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem exists_crystalline_restrictScalars {C : Type} [CommRing C] [Algebra ℤ_[p] C] (hC : BreuilKisin.FF p C) {d n : ℕ}
    (e : Module.Basis (Fin d) ℤ_[p] C) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (ρ : Γ p → GL (Fin n) C) (hom : BreuilKisin.Hom H ρ) {h : ℕ} (ad : BreuilKisin.TPowMemSpanInvariants H ρ h) :
    ∃ ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p], (∀ g, (ρ₀ g).val = rM e (ρ g).val) ∧
      PerfectRingCohomology.IsCrystallineWithWeights H (PerfectRingCohomology.toQ ρ₀) (Set.Ici 0) := by
  have hA : Coef p C := ((BreuilKisin.fn p) C hC).1
  obtain ⟨r, r₀, c, c1, c2, c3, c4, -, c6⟩ := (BreuilKisin.ops p).res C n d e
  have c0 : ∀ y : Fin (n * d) → ℤ_[p], c (aB ℤ_[p] ∘ y) = aB C ∘ (bb n e).equivFun.symm y := fun y => by
    ext i
    simp only [c1, Function.comp_apply, x_aB, bb_equivFun_symm_eq_sum, map_sum, Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hr : ∀ a, r₀ a = rM e a := fun a => Matrix.toLin'.injective (LinearMap.ext fun y => by
    have := c2 (a.map (aB C)) (aB ℤ_[p] ∘ y)
    rw [c3, c0, show (r₀ a).map (aB (p := p) ℤ_[p]) *ᵥ (aB ℤ_[p] ∘ y) = aB ℤ_[p] ∘ (r₀ a *ᵥ y) from
      funext fun i => (RingHom.map_mulVec _ _ _ _).symm, c0] at this
    have h2 : (bb n e).equivFun.symm (r₀ a *ᵥ y) = a *ᵥ (bb n e).equivFun.symm y := funext fun i =>
      aB_inj hA ((congrFun this i).trans (RingHom.map_mulVec _ _ _ _).symm)
    obtain ⟨x, rfl⟩ := (bb n e).equivFun.surjective y
    simp only [Matrix.toLin'_apply, rM]
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply] at h2
    rw [h2]
    exact (LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p]) x).symm)
  let ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p] := fun g => Units.map r₀.toMonoidHom (ρ g)
  refine ⟨ρ₀, fun g => hr _, ?_⟩
  have hom0 : BreuilKisin.Hom H ρ₀ := fun a ha b hb => by
    simp only [ρ₀, hom a ha b hb, map_mul]
  obtain ⟨s, P, Q, inv, PQ⟩ := ad
  let Pm : Fin s → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p C) := fun m =>
    Matrix.of fun a b => if b.val = 0 then P a m else 0
  let Qm : Fin s → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p C) := fun m =>
    Matrix.of fun a b => if a.val = 0 then Q m b else 0
  have sum0 : ∀ (a : Fin n) (f : Fin n → BmaxPlusWithCoefficients p C), ∑ c : Fin n, (if c.val = 0 then f c else 0) = f ⟨0, a.pos⟩ :=
    fun a f => by
      rw [Finset.sum_eq_single ⟨0, a.pos⟩ (fun c _ hc => if_neg fun h0 => hc (Fin.ext h0))
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
  have sumPQ : ∑ m, Pm m * Qm m = P * Q := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Pm, Qm, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum0 a (fun c => P a m * Q m b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have invm : ∀ m, ∀ g ∈ H, (ρ g).val.map (aB C) * (Pm m).map (gB C g) = Pm m := fun m g hg => by
    ext a b
    have := congrFun (congrFun (inv g hg) a) m
    simp only [Matrix.mul_apply, Matrix.map_apply, Pm, Matrix.of_apply] at this ⊢
    split_ifs
    · exact this
    · simp
  have invZ : ∀ m, ∀ g ∈ H, (ρ₀ g).val.map (aB ℤ_[p]) * (r (Pm m)).map (gB ℤ_[p] g) = r (Pm m) :=
    fun m g hg => by
      have := congrArg r (invm m g hg)
      rw [map_mul, c3, c4] at this
      exact this
  have sumZ : ∑ m, r (Pm m) * r (Qm m) = tB p ℤ_[p] ^ h • (1 : Matrix (Fin (n * d)) (Fin (n * d)) (B0 p)) := by
    simp only [← map_mul, ← map_sum, sumPQ, PQ]
    rw [← c6, map_pow, coeffMap_period_t]
  obtain ⟨cc, u, hu⟩ := den (fun x : (Fin s × Fin (n * d) × Fin (n * d)) ⊕ (Fin s × Fin (n * d) × Fin (n * d)) =>
    Sum.elim (fun y => r (Pm y.1) y.2.1 y.2.2) (fun y => r (Qm y.1) y.2.1 y.2.2) x)
  have huP : ∀ m a l, mB p ℤ_[p] (u (Sum.inl (m, a, l))) = (p : B0 p) ^ cc * r (Pm m) a l :=
    fun m a l => (hu (Sum.inl (m, a, l))).symm
  have huQ : ∀ m a l, mB p ℤ_[p] (u (Sum.inr (m, a, l))) = (p : B0 p) ^ cc * r (Qm m) a l :=
    fun m a l => (hu (Sum.inr (m, a, l))).symm
  let b : AmaxWithCoefficients p ℤ_[p] := (p : AmaxWithCoefficients p ℤ_[p]) ^ (2 * cc) * cM p ℤ_[p] (tC p) ^ h
  have mBb : mB p ℤ_[p] b = (p : B0 p) ^ (2 * cc) * tB p ℤ_[p] ^ h := by
    simp only [b, map_mul, map_pow, map_natCast]; rfl
  have pne : (p : B0 p) ≠ 0 := by
    have : IsUnit (mB p ℤ_[p] (p : AmaxWithCoefficients p ℤ_[p])) := IsLocalization.Away.algebraMap_isUnit _
    rw [map_natCast] at this
    exact this.ne_zero
  have b0 : b ≠ 0 := fun h0 => by
    have := congrArg (mB p ℤ_[p]) h0
    rw [mBb, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ pne) (pow_ne_zero _ tBmax_ne_zero) this
  have hz : ∀ a, mB p ℤ_[p] (PerfectRingCohomology.zM p a) = aB ℤ_[p] a := fun _ => rfl
  refine PerfectRingCohomology.PhiModuleAlgebra.span (n * d) H ρ₀ b hH hom0 b0 fun J k => ?_
  let U : Fin s → Fin (n * d) → Fin (n * d) → AmaxWithCoefficients p ℤ_[p] := fun m l a => u (Sum.inl (m, a, l))
  let Wq : Fin s → Fin (n * d) → AmaxWithCoefficients p ℤ_[p] := fun m l => u (Sum.inr (m, l, J))
  have invU : ∀ m l, U m l ∈ PerfectRingCohomology.InvM H ρ₀ := fun m l g hg => funext fun a => amax_to_bmaxPlus_injective (by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hz, ← galois_mB, U, huP,
      map_pow, map_natCast]
    have := congrFun (congrFun (invZ m g hg) a) l
    simp only [Matrix.mul_apply, Matrix.map_apply] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring)
  have eq : ∑ m, ∑ l, Wq m l • U m l = Pi.single J b := funext fun a => amax_to_bmaxPlus_injective (by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Wq, U, huP, huQ]
    have := congrFun (congrFun sumZ a) J
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [Pi.single_apply]
    split_ifs with haJ
    · subst haJ
      rw [mBb, Matrix.one_apply_eq, mul_one] at *
      rw [two_mul, pow_add, mul_assoc, ← this, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    · rw [Matrix.one_apply_ne haJ, mul_zero] at this
      rw [map_zero]
      calc _ = (p : B0 p) ^ cc * ((p : B0 p) ^ cc * ∑ m, ∑ l, r (Pm m) a l * r (Qm m) l J) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
        _ = 0 := by rw [this, mul_zero, mul_zero])
  refine ⟨∑ m, ∑ l, Wq m l • U m l, Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (invU m l)), fun a => ?_⟩
  rw [eq, sub_self]
  exact dvd_zero _
section
variable {C : Type} [CommRing C] [Algebra ℤ_[p] C] {d n : ℕ} (e : Module.Basis (Fin d) ℤ_[p] C)
theorem padicRestrictScalarsMatrix_mul (X Y : Matrix (Fin n) (Fin n) C) : rM e (X * Y) = rM e X * rM e Y := by
  simp only [rM, Matrix.toLin'_mul, LinearMap.restrictScalars_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _
theorem padicRestrictScalarsMatrix_one : rM e (1 : Matrix (Fin n) (Fin n) C) = 1 := by
  simp only [rM, Matrix.toLin'_one]
  exact LinearMap.toMatrix_id _
theorem padicRestrictScalarsMatrix_smul (z : ℤ_[p]) (X : Matrix (Fin n) (Fin n) C) :
    rM e (algebraMap ℤ_[p] C z • X) = z • rM e X := by
  have : (Matrix.toLin' (algebraMap ℤ_[p] C z • X)).restrictScalars ℤ_[p] =
      z • (Matrix.toLin' X).restrictScalars ℤ_[p] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [LinearMap.smul_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      algebraMap_smul]
  simp only [rM]
  rw [this, LinearEquiv.map_smul]
def restrictScalarsMatrixHom₂ : Matrix (Fin n) (Fin n) C →* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] where
  toFun := rM e
  map_one' := padicRestrictScalarsMatrix_one e
  map_mul' := padicRestrictScalarsMatrix_mul e
end

theorem crys_down {C : Type} [CommRing C] [Algebra ℤ_[p] C] (hC : BreuilKisin.FF p C) {d n : ℕ}
    (e : Module.Basis (Fin d) ℤ_[p] C) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (ρ : Γ p → GL (Fin n) C) (hom : BreuilKisin.Hom H ρ) {a : ℤ} {h : ℕ} (ad : BreuilKisin.TPowMemSpanInvariants H (BreuilKisin.tw (-a) ρ) h) :
    Crys H (PerfectRingCohomology.toQ fun g => Units.map (restrictScalarsMatrixHom₂ e) (ρ g)) := by
  obtain ⟨ρ₀, h0, cw⟩ := exists_crystalline_restrictScalars hC e hH (BreuilKisin.tw (-a) ρ) (BreuilKisin.PointClosedness.hom_tw hom (-a)) ad
  refine ((local_admissibility_laws p).twist _ H (PerfectRingCohomology.toQ ρ₀) _ a fun g _ => ?_).1 cw.1
  have e1 : (BreuilKisin.tw (-a) ρ g).val =
      algebraMap ℤ_[p] C ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-a) : ℤ_[p]ˣ) : ℤ_[p]) • (ρ g).val := by
    rw [BreuilKisin.tw, Units.val_mul, Matrix.smul_eq_diagonal_mul]; rfl
  change (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] (Qp p)) (Units.map (restrictScalarsMatrixHom₂ e) (ρ g))).val =
    _ • (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] (Qp p)) (ρ₀ g)).val
  simp only [Matrix.GeneralLinearGroup.map, Units.coe_map, h0, e1, padicRestrictScalarsMatrix_smul]
  have hε : ((epsL g ^ a : (Qp p)ˣ) : Qp p) *
      algebraMap ℤ_[p] (Qp p) ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-a) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have : (epsL g ^ a : (Qp p)ˣ) =
        Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ a) := by
      rw [epsL, map_zpow]
    rw [this, Units.coe_map]
    change algebraMap ℤ_[p] (Qp p) _ * algebraMap ℤ_[p] (Qp p) _ = 1
    rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one]
  ext i j
  change algebraMap ℤ_[p] (Qp p) (rM e (ρ g).val i j) = _ *
    algebraMap ℤ_[p] (Qp p) ((((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-a) : ℤ_[p]ˣ) : ℤ_[p]) •
      rM e (ρ g).val) i j)
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, hε, one_mul]
end ArtinGaloisProofs.KisinCrystallineQuotient
