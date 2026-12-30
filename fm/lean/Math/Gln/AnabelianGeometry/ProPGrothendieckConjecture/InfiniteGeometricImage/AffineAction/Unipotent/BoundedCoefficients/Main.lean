import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.PlaneShiftStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem oneRootConstantMoments_of_finite_rank (kt : ForallSurfaceGroups fun p _ Y => ∀ G (s t : MulAut Y.Q) U α β x a, IsOpenCharacteristicSubgroup U → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t → Tq G s U t α β x a → (∀ ψ : U →* ℂ_[p], Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCocycles (.zpowers t) ψ) →
    ∃ x a, (∀ y, x y ∈ (zC p).range) ∧ Tq G s U t α β x a ∧ A.ShiftsPlane U x a t ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCoset x ψ t)
    (fp : RationalLineTwoLeafPoints) (rg : P.ForallWeightPlanes fun p _ _ _ _ _ θ d α β U x a => (∀ y, x y ∈ (zC p).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ u γ, d = .single u γ → IsUnipotentOnCoset x t u → A.ShiftsPlane U x a u → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B →
  IsNilpotent (B.map constantCoeff) ∧ ∀ (S : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) (T : Set (U →₀ ℤ)), (∀ c, c ∈ S ↔ c ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) →
    (∀ v ∈ S.comap (Fintype.linearCombination _ b), de α β μ B 0 v ∈ S.comap (Fintype.linearCombination _ b)) → HasFiniteRankStableSet α β μ B (S.comap (Fintype.linearCombination _ b))) : OneRootConstantMoments := by
  classical
  intro p hp Y G s q U mo ju sm ss hm sn fl cr t κ ρ x₀ a₀ κ0 ρ0 tq un cm
  have st : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t := by obtain ⟨-, -, -, τ, -, -, -, -, -, -, rfl, -⟩ := tq; exact (sm _ (τ _).2).1
  obtain ⟨x, A, xz, tq, sh, uc⟩ := kt p Y G s t U _ _ _ _ cr ss st tq un
  have r0 : (ρ : ℂ_[p]) ≠ 0 := Rat.cast_ne_zero.2 ρ0.ne'
  have a0 := mul_ne_zero r0 κ0
  have β0 : ρ * κ + κ ≠ 0 := by rw [← add_one_mul]; exact mul_ne_zero (by exact_mod_cast (add_pos ρ0 one_pos).ne') κ0
  have ps : OnPositiveRationalLine (ρ * κ) (ρ * κ + κ) := by
    have d : (ρ.den : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 ρ.den_nz
    have n : (ρ.num.toNat : ℂ_[p]) = ρ * ρ.den := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 ρ0.le), Rat.cast_def, div_mul_cancel₀ _ d]
    exact ⟨ρ.num.toNat, ρ.num.toNat + ρ.den, κ / ρ.den, by have := Rat.num_pos.2 ρ0; omega, by have := ρ.den_pos; omega, by rw [n]; field_simp, by push_cast; rw [n]; field_simp⟩
  generalize ρ * κ + κ = β at *
  generalize ρ * κ = α at *
  obtain ⟨G', K, ag, c1, c2, -, -, kf⟩ := exists_normalized_subgroup_fixing_Kf p Y G s q U mo ju sm ss hm sn fl cr t α β x A tq
  have al : ∀ {T}, P.ForallWeightPlanes T → T p Y.Q G' (.single s 1) (.single t 1) α β U x A := fun h => by
    unfold P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at h
    exact ag _ h _ _ U (by simp [c1, c2]) cr.1 α β x A a0 tq.1
  have ab : ∀ {T}, ForallSecondOperatorData T → T p Y.Q K (.single s 1) (.single t 1) α β U x A := fun h => by
    unfold ForallSecondOperatorData at h
    exact al h K kf
  obtain ⟨g, z, χ, uv⟩ := universalStatement_holds p _ _ _ _ _ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) U cr.1
  obtain ⟨_, -, gp⟩ := ab exists_character_Go g z χ uv
  obtain ⟨ψ, ht, t1, xt, -, -, go⟩ := gp 1 (by simp)
  obtain ⟨σ, hs, o, xs⟩ := exists_inverse_mem_Ch ht
  replace xs := fun y m => xs y (xt y m)
  have ts : ψ * σ ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ht hs
  have ba := ba_holds₂
  unfold P.GradedBasesMoments at ba
  obtain ⟨r, B⟩ := al ba
  obtain ⟨N, W⟩ := ab Fg_comap_Fk
  have R := al rg xz
  obtain ⟨e, μ, M, w, n, b1, b2, b3, b4⟩ := B ψ ht
  obtain ⟨e', μ', M', w', n', c1, c2, c3, c4⟩ := B _ ts
  obtain ⟨Ω, _, _, j, j', u, j0, j1, iw, f⟩ := ab map_mulVecLin_eq_span_Fk_mul ψ ht σ hs xs r e e' μ μ' M M' b1 c1
  obtain ⟨r1, r2⟩ := R ψ ht t 1 rfl (uc ψ ht xt) sh r e μ M b1
  obtain ⟨-, r3⟩ := R _ ts t 1 rfl (uc _ ts fun _ _ => by rw [o]; rfl) sh r e' μ' M' c1
  have F1 := W ψ ht xt r e μ M b1
  have F2 := W _ ts (fun _ _ => by rw [o]; rfl) r e' μ' M' c1
  obtain ⟨k, v1, v2⟩ := fp _ α β r a0 Ω j j' μ μ' M M' u N 0 _ _ ps j0 j1 F1 F2 (by simp [HigherCoeffsConstant]) r1 (fun n => (exists_relations_Fk kf.1 n).elim fun T h => ⟨r2 _ T (h _) (F1.2.2.2.2 n).2.1, r3 _ T (h _) (F2.2.2.2.2 n).2.1⟩) iw f fun n => by
    obtain ⟨S, s1, s2⟩ := go n
    have R := (Fintype.range_linearCombination _ e).trans (b1.2.1.trans s2.symm)
    refine ⟨S.comap (Fintype.linearCombination _ e), disjoint_iff.2 (by rw [← Submodule.comap_inf, s1]; exact LinearMap.ker_eq_bot.2 b1.1.fintypeLinearCombination_injective), codisjoint_iff.2 (top_unique fun x _ => ?_)⟩
    obtain ⟨y, y1, z, z1, y2⟩ := Submodule.mem_sup.1 (R.le ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := R.ge (Submodule.mem_sup_left y1)
    exact Submodule.mem_sup.2 ⟨y, y1, x - y, by rwa [Submodule.mem_comap, map_sub, ← y2, add_sub_cancel_left], add_sub_cancel ..⟩
  obtain rfl := b2.2 t1
  rw [o] at c2 c3 c4
  have k1 := cm 1 ψ ht
  have k2 := cm 2 ψ ht
  simp only [tj, if_neg t1, if_true, pow_one] at k1 k2 b3 b4 c3 c4
  obtain rfl : F.lm p (zC p q) = w' := by linear_combination k1 + c3 - b3 - v1
  have : 2 * α * β * ((k + n' : ℕ) : ℂ_[p]) = 0 := by push_cast at b4 ⊢; linear_combination c4 + v2 - b4 + k2
  exact c2.1 (by have := Nat.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero a0) β0)); omega) rfl
end ProPGrothendieck.SO.A.U
