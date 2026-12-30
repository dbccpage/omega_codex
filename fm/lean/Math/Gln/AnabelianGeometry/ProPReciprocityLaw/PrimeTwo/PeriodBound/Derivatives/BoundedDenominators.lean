import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Derivatives.IntegralThetaJets
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open MumfordTateTateForms.LG Filter Matrix

namespace Derivatives

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {R S : Subring (BaseFunction Φ)}
  (h : MumfordTateTateForms.LG.Std Φ K l) (an : S ≤ AnalyticFunctionRing h.fam) (large : RegK Φ K ≤ saturation S)
  (stable : ∀ᶠ c in atTop, IsStable S c)
include h an large stable

theorem frame_mem : ∀ᶠ c : ℕ in atTop, ∀ (β : Fin n →₀ ℕ) i j, 2 ^ (c * β.degree) * (fun τ : Φ.T =>
    (∏ i, (β i).factorial : ℕ) * (Φ.ser τ fun y => (Φ.per y * (Φ.per τ)⁻¹) i j).coeff β : BaseFunction Φ) ∈ S := by
  choose C conn using h.fam.conn
  filter_upwards [stable, eventually_all.2 fun ν => eventually_all.2 fun i => eventually_all.2 fun s =>
    eventually_mem (large (reg_mem h (C ν i s)))] with c stable hc β i j
  let F (i j) : BaseFunction Φ := fun τ => Φ.per τ i j
  have analytic (i j) : F i j ∈ AnalyticFunctionRing h.fam := isAnalytic_restrict h.fam (h.fam.an.2.1 i j)
  have system (ν i) : (fun j => 2 ^ c * dy Φ (.single ν 1) (F i j)) ∈ Submodule.span S (Set.range F) := by
    refine (Submodule.mem_span_range_iff_exists_fun S).2 ⟨fun s => ⟨_, hc ν i s⟩, funext₂ fun j τ => ?_⟩
    simp [F, coordDeriv_single_restrict h.fam ν (Φ.per · i j), conn ν τ τ.2, Subring.smul_def, Finset.mul_sum, mul_assoc]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun S).1
    (stable.baseDeriv_mem_span h.fam an analytic system i β)
  convert (x j).2 using 1
  funext τ
  have row : (fun t => 2 ^ (c * β.degree) * dy Φ β (F i t) τ) = (fun s => (x s).1 τ) ᵥ* Φ.per τ :=
    funext fun t => by simpa [vecMul, dotProduct, Subring.smul_def] using (congrFun₂ hx t τ).symm
  have expand : (fun y : Φ.T => (Φ.per y * (Φ.per τ)⁻¹) i j) = ∑ t, cst Φ ((Φ.per τ)⁻¹ t j) * F i t :=
    funext fun y => by simp [mul_apply, F, cst, mul_comm]
  have solve := congrFun (congrArg (· ᵥ* (Φ.per τ)⁻¹) row) j
  simp only [vecMul_vecMul, mul_nonsing_inv _ (per_det h.fam τ.2).isUnit, vecMul_one] at solve
  rw [← solve, Pi.mul_apply, ← ser_res h.fam _ τ.2, ← coordDeriv_eq_factorial_mul_coeff, expand,
    coordDeriv_sum h.fam _ _ _ fun t _ => mul_mem (const_mem_analyticSubring h.fam _) (analytic i t), Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coordDeriv_const_mul h.fam, mul_comm (cst Φ _)]
  exact (mul_assoc ..).symm

theorem baseDeriv_torsionThetaJet_mem_span (e : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ N i (α : Fin g →₀ ℕ) (β : Fin n →₀ ℕ),
    (fun m => 2 ^ (c * β.degree) * dy Φ β (2 ^ (e * (1 + α.degree)) * dz Φ N m i α)) ∈
      Submodule.span S (Set.range fun (α : Fin g →₀ ℕ) m => 2 ^ (e * (1 + α.degree)) * dz Φ N m i α) := by
  obtain ⟨c₀, c₁, c₂, c₃, h₀, h₁, h₂, h₃, heat⟩ := exists_thetaJet_heat_equation h
  obtain ⟨k, hk⟩ := (eventually_all.2 fun ν => eventually_all.2 fun i =>
    (eventually_mem (large (h₀ ν i))).and <| eventually_all.2 fun s =>
      (eventually_mem (large (h₁ ν i s))).and <|
        (eventually_mem (large (h₂ ν s))).and (eventually_mem (large (h₃ ν s)))).exists
  filter_upwards [stable, eventually_ge_atTop (k + 2 * e)] with c stable le N i
  refine stable.baseDeriv_mem_span h.fam an (F := fun (α : Fin g →₀ ℕ) m => 2 ^ (e * (1 + α.degree)) * dz Φ N m i α)
    (fun α m => mul_mem (pow_mem (ofNat_mem _ 2) _) (thetaJet_mem_analytic h.fam m i α)) fun ν α => ?_
  set M := Submodule.span S (Set.range fun (α : Fin g →₀ ℕ) m => 2 ^ (e * (1 + α.degree)) * dz Φ N m i α)
  have term {q} (mem : 2 ^ k * q ∈ S) {γ : Fin g →₀ ℕ} (degree : γ.degree ≤ α.degree + 2) :
      (fun m => 2 ^ (c + e * (1 + α.degree)) * (q * dz Φ N m i γ)) ∈ M := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le
      (show k + e * (1 + γ.degree) ≤ c + e * (1 + α.degree) by nlinarith)
    convert M.smul_mem ⟨_, two_pow_mul_mem mem (k.le_add_right j)⟩ (Submodule.subset_span ⟨γ, rfl⟩) using 1
    funext m
    simp only [hj, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    ring
  have multiple {q : BaseFunction Φ} (mem : 2 ^ k * q ∈ S) (r : ℕ) : 2 ^ k * (q * r) ∈ S :=
    mul_assoc _ q _ ▸ mul_mem mem (natCast_mem S r)
  have less (γ δ : Fin g →₀ ℕ) : (γ - δ).degree ≤ γ.degree := Finsupp.degree_mono tsub_le_self
  simp only [baseDeriv_two_pow_mul h.fam, ← mul_assoc (2 ^ c : BaseFunction Φ), ← pow_add, heat N ν,
    mul_add (R := BaseFunction Φ), Finset.mul_sum]
  refine M.add_mem (term (hk ν i).1 (by omega)) ?_
  rw [← Finset.sum_fn]
  refine M.sum_mem fun s _ => ?_
  obtain ⟨m₁, m₂, m₃⟩ := (hk ν i).2 s
  exact M.add_mem (M.add_mem (term m₁ (by simp))
    (term (multiple m₂ _) (by simpa using (less _ _).trans (Nat.le_succ _))))
    (term (multiple m₃ _) (((less _ _).trans (less _ _)).trans (by omega)))

end Derivatives

open Derivatives

theorem derivativesAreBounded : DerivativesAreBounded := by
  intro K₀ n g l Φ h R le
  obtain ⟨S, small, large, stable⟩ := exists_isStable (R := R) h le
  obtain ⟨e, integral⟩ := exists_isIntegral_two_pow_mul_torsionThetaJet (R := R) h le
  have an : S ≤ AnalyticFunctionRing h.fam := fun _ hf => regularSubring_le_analyticSubring h.fam (small hf).2
  obtain ⟨c, stable, frame, span, ge⟩ := (stable.and <| (frame_mem h an large stable).and <|
    (baseDeriv_torsionThetaJet_mem_span h an large stable e).and (eventually_ge_atTop e)).exists
  refine ⟨c, fun f hf => ?_, fun β i j => (small (frame β i j)).1, fun N odd unit m i α β => ?_⟩
  · obtain ⟨k, hk⟩ := large hf
    refine ⟨k, fun β => (small ?_).1⟩
    rw [add_comm, pow_add, mul_assoc, ← baseDeriv_two_pow_mul h.fam]
    exact stable.two_pow_mul_baseDeriv_mem h.fam an hk β
  · refine isIntegral_two_pow_mul (k := c * β.degree + e * (1 + α.degree)) ?_ (by nlinarith)
    rw [pow_add, mul_assoc, ← baseDeriv_two_pow_mul h.fam]
    obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span N i α β)
    rw [← congrFun hx m, Finsupp.sum, Finset.sum_apply]
    exact IsIntegral.sum _ fun γ _ => (isIntegral_algebraMap (x := (⟨x γ, (small (x γ).2).1⟩ : R))).mul
      (integral N odd.pos.ne' unit m i γ)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
