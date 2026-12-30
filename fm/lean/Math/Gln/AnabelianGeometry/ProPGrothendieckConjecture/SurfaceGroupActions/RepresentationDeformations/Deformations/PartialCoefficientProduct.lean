import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.PartialCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
section
variable {R n m G : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Group G]
def blockTriangularUnit (s : G →* Matrix n n R) (x : G) (v : Matrix n m R) (c : GL m R) : GL (n ⊕ m) R :=
  ⟨fromBlocks (s x) v 0 c.1, fromBlocks (s x⁻¹) (-(s x⁻¹ * v * c⁻¹.1)) 0 c⁻¹.1,
    by simp [fromBlocks_multiply, ← map_mul, ← Matrix.mul_assoc], by simp [fromBlocks_multiply, ← map_mul, Matrix.mul_assoc]⟩
theorem exists_surfaceRelation_fromBlocks {g : ℕ} (h : 2 ≤ g) : ∃ o o' : Fin g, o ≠ o' ∧ ∀ (s : G →* Matrix n n R) (a b : Fin g → G) (V : Fin g ⊕ Fin g → Matrix n m R) (K : Fin g ⊕ Fin g → Matrix m m R),
    rel a b = 1 → (∀ i, IsUnit (K i)) → (∀ i ≠ .inl o, K i = 1) → (∀ i ≠ .inr o, i ≠ .inl o' → V i = 0) →
    s (b o * a o * (b o)⁻¹) * V (.inr o) - V (.inr o) * K (.inl o) = (s (a o' * b o' * (a o')⁻¹) - 1) * V (.inl o') * K (.inl o) →
    ∃ α β : Fin g → GL (n ⊕ m) R, rel α β = 1 ∧ ∀ i, (Sum.elim α β i).1 = fromBlocks (s (Sum.elim a b i)) (V i) 0 (K i) := by
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  refine ⟨0, 1, zero_ne_one, fun s a b V K r u k1 v0 e => ?_⟩
  choose K' u using u
  obtain rfl := funext u
  rename' K' => K
  refine ⟨fun i => blockTriangularUnit s (a i) (V (.inl i)) (K (.inl i)), fun i => blockTriangularUnit s (b i) (V (.inr i)) (K (.inr i)), ?_, by rintro (_ | _) <;> rfl⟩
  let D : G →* GL (n ⊕ m) R := ⟨⟨fun x => blockTriangularUnit s x 0 1, Units.ext (by simp [blockTriangularUnit])⟩, fun x y => Units.ext (by simp [blockTriangularUnit, fromBlocks_multiply])⟩
  have k2 : ∀ i ≠ .inl 0, K i = 1 := fun i n => Units.ext (k1 i n)
  rw [← D.map_one, ← r, ProSigmaSurfaceGroups.map_surfaceRel]
  simp only [rel, List.ofFn_succ, List.prod_cons]
  rw [← mul_assoc _ _ (List.prod _), ← mul_assoc _ _ (List.prod _)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [v0 (.inl 0) (by simp) (by simp), k2 (.inr 0) (by simp), v0 (.inr (Fin.succ 0)) (by simp) (by simp), k2 (.inr (Fin.succ 0)) (by simp), k2 (.inl (Fin.succ 0)) (by simp)]
    have := congrArg (s (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) * · * (K (.inl 0))⁻¹.1) e
    refine Units.ext ?_
    simp [blockTriangularUnit, D, fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at this ⊢
    simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, ← map_mul, ← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right] at this ⊢
    rw [sub_eq_iff_eq_add.1 this]; abel
  · refine congrArg _ (congrArg _ (funext fun i => ?_))
    have : ∀ i : Fin g, i.succ.succ ≠ 1 := fun i => (Fin.succ_injective _).ne i.succ_ne_zero
    rw [v0 (.inl _) (by simp) (by simp [this]), k2 (.inr _) (by simp), v0 (.inr _) (by simp) (by simp), k2 (.inl _) (by simp)]
    rfl
omit [Group G] in
theorem exists_mul_sub_mul_diagonal_eq_mul_diagonal_det (a : Matrix n n R) (c : m → R) (w : Matrix n m R) : ∃ v : Matrix n m R, a * v - v * diagonal c = w * diagonal fun j => (a - scalar n (c j)).det := by
  refine ⟨of fun k j => ((a - scalar n (c j)).adjugate * w) k j, Matrix.ext fun k j => ?_⟩
  have := congrFun₂ (Matrix.mul_assoc (a - scalar n (c j)) (a - scalar n (c j)).adjugate w).symm k j
  rw [mul_adjugate, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, scalar_apply, Matrix.sub_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, mul_comm (w k j), scalar_apply, ← this, mul_comm (c j)]
  rfl
theorem intertwine_of_intertwine_generators {p : ℕ} [Fact p.Prime] {X : Fr p} [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ρ : X.Q →* Matrix n n R) (ρ' : X.Q →* Matrix m m R)
    (c : Continuous ρ) (c' : Continuous ρ') (P : Matrix n m R) (h : ∀ i, ρ (X.z i) * P = P * ρ' (X.z i)) (q) : ρ q * P = P * ρ' q :=
  M.mk_ind X.pro X.sf ⟨⟨{q | ρ q * P = P * ρ' q}, fun {x y} u v => by
    rw [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Matrix.mul_assoc, v, ← Matrix.mul_assoc, u, Matrix.mul_assoc]⟩, by simp⟩
    (isClosed_eq (c.matrix_mul continuous_const) (continuous_const.matrix_mul c')) h q
end
theorem partialCoeff_mul_rename_inl {σ τ R : Type} [Finite σ] [CommRing R] (J : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) (h : MvPowerSeries σ R) :
    partialCoeff J (f * MvPowerSeries.rename Sum.inl h) = partialCoeff J f * h := by
  classical
  refine MvPowerSeries.ext fun I => ?_
  rw [MvPowerSeries.coeff_mul]
  change MvPowerSeries.coeff (Finsupp.sumElim I J) (f * _) = _
  rw [MvPowerSeries.coeff_mul]
  have e : ∀ x : σ →₀ ℕ, MvPowerSeries.coeff (x.mapDomain (.inl : _ → σ ⊕ τ)) (MvPowerSeries.rename Sum.inl h) = MvPowerSeries.coeff x h := fun x => by
    rw [← MvPowerSeries.coeff_embDomain_rename (.inl (β := τ)) h x, Finsupp.embDomain_eq_mapDomain]; rfl
  have i := (Finsupp.sumFinsuppEquivProdFinsupp (α := σ) (β := τ) (γ := ℕ)).symm.injective
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (Finsupp.sumElim x.1 J, x.2.mapDomain .inl)) (fun x u _ => ?_) (fun x _ _ y _ _ u => ?_) (fun y u o => ?_)
    fun x _ _ => congrArg _ (e _).symm
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at u ⊢
    rw [mapDomain_inl_eq_sumElim, ← Finsupp.sumElim_add, u, add_zero]
  · exact Prod.ext (Prod.ext_iff.1 (i (a₁ := (_, J)) (a₂ := (_, J)) (congrArg Prod.fst u))).1 (Finsupp.mapDomain_injective Sum.inl_injective (congrArg Prod.snd u))
  obtain ⟨x, y⟩ := y
  obtain ⟨B, rfl⟩ := not_not.1 fun u => right_ne_zero_of_mul o (MvPowerSeries.coeff_rename_eq_zero _ h u)
  obtain ⟨a, c, rfl⟩ : ∃ a c, x = Finsupp.sumElim a c := ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain x).symm⟩
  rw [Finset.HasAntidiagonal.mem_antidiagonal, mapDomain_inl_eq_sumElim, ← Finsupp.sumElim_add, add_zero] at u
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (i (a₁ := (a + B, c)) (a₂ := (I, J)) u)
  exact ⟨(a, B), by simp, fun u => o ((congrArg _ (e _)).trans u), rfl⟩
end ProPGrothendieck.SurfaceGroupOuterActions.B
