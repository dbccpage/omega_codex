import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueLemmas
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.NonintegralJLocalFactor
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)

theorem shape_of {x : Pt} {φ : Par x} (dim : parameterDim φ = 2) (sm : SymmetricPowerDeduction.Loc.Small φ) {g : G} (hg : g ∈ x.W) {d : ℕ} (d0 : 0 < d)
    (hd : deg x.k x.P g = d) {a : ℂ} (tr : ∀ n : ℤ, chP x φ (g ^ n) = a ^ n + a⁻¹ ^ n)
    (hy : a ^ 2 = (x.q : ℂ) ^ d ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ d) :
    ∃ (b : BoundedIrreducibleWeilCharacter x.k x.P) (t : ℝ), φ = {((b, 1), t)} ∧ b.1 1 = 1 := by
  have W := LocalCoefficients.wlf.weil
  by_cases hj : ∃ c ∈ φ, c.1.2 ≠ 0
  · obtain ⟨c, hc, j⟩ := hj
    obtain ⟨e1, e2, e3⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.shape dim hc j
    obtain ⟨⟨b, j0⟩, t0⟩ := c
    obtain rfl : j0 = 1 := e2
    exact ⟨b, t0, e1, e3⟩
  exfalso
  have hj' : ∀ c ∈ φ, c.1.2 = 0 := fun c hc => by_contra fun j => hj ⟨c, hc, j⟩
  have hq := (W.phi x).2.2.1
  have Q1 : (1 : ℝ) < x.q := by exact_mod_cast hq
  have D1 : (1 : ℝ) < (x.q : ℝ) ^ d := one_lt_pow₀ Q1 d0.ne'
  have hdeg : ∀ n : ℕ, deg x.k x.P (g ^ n) = n * d := fun n => by
    induction n with
    | zero => simpa using ((W.ker x 1 (one_mem _)).1).2 (one_mem _)
    | succ n ih =>
      rw [pow_succ, W.mul x _ (pow_mem hg n) _ hg, ih, hd]
      push_cast; ring
  obtain ⟨C, s, C0, s1, s2, hb⟩ := ModularityOverCMFields.ExponentGrowthBound.sum_bd hq d0 hdeg φ sm hj'
  have tn : ∀ n : ℕ, chP x φ (g ^ n) = a ^ n + a⁻¹ ^ n := fun n => by
    simpa using tr n
  have nE : ‖((x.q : ℂ) ^ d)‖ = (x.q : ℝ) ^ d := by simp
  rcases hy with h | h
  · exact ModularityOverCMFields.ExponentGrowthBound.no_big D1 (ModularityOverCMFields.ExponentGrowthBound.sq_norm nE (by positivity) one_pos (by simpa using h)) C0 s1 s2
      fun n => by rw [← tn]; exact hb n
  · refine ModularityOverCMFields.ExponentGrowthBound.no_big (b := a⁻¹) D1 (ModularityOverCMFields.ExponentGrowthBound.sq_norm nE (by positivity) one_pos (by simpa using h)) C0 s1 s2
      fun n => ?_
    rw [inv_inv, add_comm, ← tn]; exact hb n

theorem norm_b {x : Pt} (b : BoundedIrreducibleWeilCharacter x.k x.P) (b1 : b.1 1 = 1) {g : G} (hg : g ∈ x.W) : ‖b.1 g‖ = 1 := by
  obtain ⟨B, -, hB⟩ := ModularityOverCMFields.ExponentGrowthBound.irr_bdd b
  have hm := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1
  have le : ∀ h ∈ x.W, ‖b.1 h‖ ≤ 1 := fun h hh => by
    by_contra c
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (not_le.1 c)
    have pw : b.1 (h ^ n) = b.1 h ^ n := by
      clear hn
      induction n with
      | zero => simpa using b1
      | succ m ih => rw [pow_succ, hm _ (pow_mem hh m) _ hh, ih, pow_succ]
    have := hB (h ^ n)
    rw [pw, norm_pow] at this
    linarith
  have e := hm _ hg _ (inv_mem hg)
  rw [mul_inv_cancel, b1] at e
  have e' := congrArg Norm.norm e
  rw [norm_mul, norm_one] at e'
  have l1 := le _ hg
  have l2 := le _ (inv_mem hg)
  have n1 := norm_nonneg (b.1 g)
  have n2 := norm_nonneg (b.1 g⁻¹)
  nlinarith

theorem st_val {x : Pt} (b : BoundedIrreducibleWeilCharacter x.k x.P) {t : ℝ} {g : G} (hd : deg x.k x.P g = 1) {ε : ℂ} (hq : 1 < x.q)
    (tr : ((b.1 : G → ℂ) * seg x 1 (t : ℂ)) g = ε * ((√(x.q : ℝ) : ℝ) + ((√(x.q : ℝ) : ℝ) : ℂ)⁻¹)) :
    b.1 g * (x.q : ℂ) ^ (t : ℂ) = ε := by
  have Q0 : (0 : ℝ) < x.q := by exact_mod_cast (by omega : 0 < x.q)
  have hQ : ((x.q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : x.q ≠ 0)
  set r : ℝ := √(x.q : ℝ) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 Q0
  have hC : ((r : ℝ) : ℂ) = (x.q : ℂ) ^ (1 / 2 : ℂ) := by
    have := Complex.ofReal_cpow Q0.le (1 / 2 : ℝ)
    rw [hr, Real.sqrt_eq_rpow, this]
    push_cast; rfl
  have hs : seg x 1 (t : ℂ) g = (x.q : ℂ) ^ (t : ℂ) * ((r : ℂ) + (r : ℂ)⁻¹) := by
    have e1 : nrm x.k x.P ((t : ℂ) + 1 / 2) g = (x.q : ℂ) ^ (t : ℂ) * (r : ℂ) := by
      show ((x.q : ℕ) : ℂ) ^ ((deg x.k x.P g : ℂ) * _) = _
      rw [hd, hC, ← Complex.cpow_add _ _ hQ]
      simp
    have e2 : nrm x.k x.P ((t : ℂ) - 1 / 2) g = (x.q : ℂ) ^ (t : ℂ) * (r : ℂ)⁻¹ := by
      show ((x.q : ℕ) : ℂ) ^ ((deg x.k x.P g : ℂ) * _) = _
      rw [hd, hC, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hQ]
      simp [sub_eq_add_neg]
    simp only [seg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_apply]
    rw [show (t : ℂ) + ((1 : ℕ) : ℂ) / 2 - ((0 : ℕ) : ℂ) = (t : ℂ) + 1 / 2 by simp,
      show (t : ℂ) + ((1 : ℕ) : ℂ) / 2 - ((1 : ℕ) : ℂ) = (t : ℂ) - 1 / 2 by push_cast; ring, e1, e2]
    ring
  have ne : ((r : ℂ) + (r : ℂ)⁻¹) ≠ 0 := by
    have : (0 : ℝ) < r + r⁻¹ := by positivity
    exact_mod_cast this.ne'
  rw [Pi.mul_apply, hs] at tr
  exact mul_right_cancel₀ ne (by rw [← tr]; ring)

theorem diag_eq_of_two_triangular_forms {l : ℕ} [Fact l.Prime] (X Y r : GL (Fin 2) ℤ_[l]) {e : ℤ_[l]} {u v : ℤˣ} {q : ℕ}
    (h0 : (X * r * X⁻¹).val 0 0 = (u : ℤ_[l]) * e) (h1 : (X * r * X⁻¹).val 1 1 = (u : ℤ_[l]))
    (k0 : (Y * r * Y⁻¹).val 0 0 = (v : ℤ_[l]) * e) (k1 : (Y * r * Y⁻¹).val 1 1 = (v : ℤ_[l]))
    (he : e = q) : u = v := by
  have tr : ∀ Z : GL (Fin 2) ℤ_[l], (Z * r * Z⁻¹).val.trace = r.val.trace := fun Z => by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul]
    simp
  have a := (tr X).trans (tr Y).symm
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, h0, h1, k0, k1, he] at a
  have ne : ((q : ℤ_[l]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have c : (u : ℤ_[l]) = v := mul_right_cancel₀ ne (by linear_combination a)
  exact Units.ext (by exact_mod_cast c)
end ModularityOverCMFields.NonintegralJLocalFactor
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.NonintegralJLocalFactor
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)
open TotallyRealModularity (pl)

theorem eig_val {ε r a : ℂ} (e2 : ε ^ 2 = 1) (h : a = ε * r ∨ a = ε / r) :
    a + a⁻¹ = ε * (r + r⁻¹) ∧ (a ^ 2 = r ^ 2 ∨ a⁻¹ ^ 2 = r ^ 2) := by
  have ε0 : ε ≠ 0 := fun z => by simp [z] at e2
  have ei : ε⁻¹ = ε := by
    field_simp
    linear_combination -e2
  rcases h with rfl | rfl
  · refine ⟨?_, .inl ?_⟩
    · rw [mul_inv, ei]; ring
    · rw [mul_pow, e2, one_mul]
  · refine ⟨?_, .inr ?_⟩
    · rw [div_eq_mul_inv, mul_inv, inv_inv, ei]; ring
    · rw [div_eq_mul_inv, mul_inv, inv_inv, ei, mul_pow, e2, one_mul]

theorem unit_sq (u : ℤˣ) : (((u : ℤ) : ℂ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem t_zero {q : ℕ} (hq : 1 < q) {t : ℝ} {u ε : ℂ} (hu : ‖u‖ = 1) (he : ‖ε‖ = 1) (h : u * (q : ℂ) ^ (t : ℂ) = ε) : t = 0 := by
  have := congrArg Norm.norm h
  rw [norm_mul, hu, he, one_mul, Complex.norm_natCast_cpow_of_pos (by omega)] at this
  simp only [Complex.ofReal_re] at this
  have Q : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have l := congrArg Real.log this
  rw [Real.log_rpow Q, Real.log_one] at l
  have : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  exact (mul_eq_zero.1 l).resolve_right this.ne'
end ModularityOverCMFields.NonintegralJLocalFactor
namespace ModularityOverCMFields.Zz
open ModularityOverCMFields.NonintegralJLocalFactor WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)
theorem finMOf (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) : FinMOf := by
  intro hA mz K _ _ W _ _ π w0 P hP δ hj tri hz s
  have Wl := LocalCoefficients.wlf.weil
  set x := PolarisedDeformation.pt K P hP with hx
  have tE : ModularityOverCMFields.Z.tr π P hP = WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.Cusp.par x π) := by
    show WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI _ _) = _
    rw [show LocalLanglandsCorrespondence.parI x {AutomorphicTensorProduct.cf π two_pos} = AutomorphicRepresentationsGL.Cusp.par x π from Multiset.singleton_bind _ _]
  obtain ⟨hE, -, hD, -⟩ := (hA K π w0.2.2).1 P hP
  have hq : 1 < x.q := (Wl.phi x).2.2.1
  have Q0 : (0 : ℝ) < x.q := by exact_mod_cast (by omega : 0 < x.q)
  have r0 : ((√(x.q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Q0).ne'
  have rq : ((√(x.q : ℝ) : ℝ) : ℂ) ^ 2 = (x.q : ℂ) := by
    exact_mod_cast Real.sq_sqrt Q0.le
  have fr : ∀ φ, IsFrob K P φ → φ ∈ x.W ∧ deg x.k x.P φ = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧
      (∀ n : ℤ, chP x (Cusp.par x π) (φ ^ n) = a ^ n + a⁻¹ ^ n) ∧
      a + a⁻¹ = ((δ φ : ℤ) : ℂ) * (((√(x.q : ℝ) : ℝ) : ℂ) + ((√(x.q : ℝ) : ℝ) : ℂ)⁻¹) ∧
      (a ^ 2 = (x.q : ℂ) ^ 1 ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ 1) := fun φ hφ => by
    have m : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
    have d1 : deg x.k x.P φ = 1 := ((Wl.ker x φ m).2).2 hφ
    have h1 : ModularityOverCMFields.Z.ActsAsFrobeniusPow₂ K P φ 1 := by simpa using ModularityOverCMFields.PositiveDegreeEigenvalues.frobeniusDegree_pow hφ 1
    obtain ⟨a, he⟩ := hE φ (hD _ _ h1)
    have ha := hz φ 1 a h1 one_pos he
    simp only [pow_one] at ha
    obtain ⟨v1, v2⟩ := eig_val (r := ((√(x.q : ℝ) : ℝ) : ℂ)) (unit_sq (δ φ)) ha
    rw [rq] at v2
    exact ⟨m, d1, a, he.1, fun n => by rw [← tE]; exact he.2 n, v1, by simpa using v2⟩
  obtain ⟨φ₀, hφ₀⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob x
  obtain ⟨m₀, d₀, a₀, -, t₀, -, y₀⟩ := fr φ₀ hφ₀
  have dim := (LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1
  obtain ⟨b, t, φ1, b1⟩ := shape_of dim (ModularityOverCMFields.ExponentGrowthBound.small_x S hs x π w0.1) m₀ one_pos (by simpa using d₀) t₀ y₀
  have val : ∀ φ, IsFrob K P φ → b.1 φ * (x.q : ℂ) ^ (t : ℂ) = ((δ φ : ℤ) : ℂ) := fun φ hφ => by
    obtain ⟨-, d1, a, -, e, v, -⟩ := fr φ hφ
    refine st_val b d1 hq ?_
    have e1 := e 1
    simp only [zpow_one] at e1
    rw [← v, ← e1, φ1]
    exact (congrFun (TotallyRealModularity.FrobeniusRootsBaseChange.chP_singleton_eq_mul_seg x b 1 t) _).symm
  have t0 : t = 0 := t_zero hq (norm_b b b1 m₀) (by
    rcases Int.units_eq_one_or (δ φ₀) with h | h <;> simp [h]) (val φ₀ hφ₀)
  subst t0
  obtain ⟨δ', hh, hN, hsp, hmu, hmain⟩ := mz K W P hP hj
  obtain ⟨l, lp, lP⟩ : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
    by_cases h : ((2 : ℕ) : Zb) ∈ P
    · refine ⟨3, Nat.prime_three, fun h' => ?_⟩
      have := CharactersWithLocalConditions.prime_unique hP.ne_top Nat.prime_two Nat.prime_three h h'
      omega
    · exact ⟨2, Nat.prime_two, h⟩
  have : Fact l.Prime := ⟨lp⟩
  have o : EllipticTateModule.IsEllipticCurveOver K (W.map (algebraMap K Qb)) := ⟨inferInstance, (W.a₁).2, (W.a₂).2, (W.a₃).2, (W.a₄).2, (W.a₆).2, by
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero⟩
  obtain ⟨⟨e, ρ, tt⟩, -⟩ := (EllipticTateModule.L.existenceProperty K _ o).2.2.2.2 l
  obtain ⟨X, hX⟩ := tri l e ρ lP tt
  obtain ⟨⟨Y, hY⟩, -⟩ := hmain l e ρ lP tt
  have same : ∀ φ, IsFrob K P φ → δ φ = δ' φ := fun φ hφ => by
    have gl : φ ∈ loc K P := (Wl.le x).2 (mem_weilGroup_of_isFrob hφ)
    obtain ⟨-, x0, x1⟩ := hX φ gl
    obtain ⟨-, y0, y1⟩ := hY φ gl
    exact diag_eq_of_two_triangular_forms X Y (ρ φ) x0 x1 y0 y1 (TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP lP hφ)
  have hm := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1
  have inD : ∀ u ∈ x.W, u ∈ loc K P := fun u hu => (Wl.le x).2 hu
  have one : δ' 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have axδ : ∀ g ∈ x.W, b.1 g = ((δ' g : ℤ) : ℂ) := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem φ hφ =>
      have := val φ hφ
      rw [Complex.ofReal_zero, Complex.cpow_zero, mul_one, same φ hφ] at this
      exact this
    | one => simp [one, b1]
    | mul u w hu hw iu iw => rw [hm _ hu _ hw, iu, iw, hh _ (inD _ hu) _ (inD _ hw)]; simp
    | inv u hu iu =>
      have h1 := hh _ (inD _ hu) _ (inv_mem (inD _ hu))
      have h2 := hm _ hu _ (inv_mem hu)
      rw [mul_inv_cancel, one] at h1
      rw [mul_inv_cancel, b1, iu] at h2
      have h3 : δ' u⁻¹ = δ' u := by
        rcases Int.units_eq_one_or (δ' u) with h | h <;> rcases Int.units_eq_one_or (δ' u⁻¹) with h' | h' <;>
          rw [h, h'] at h1 ⊢ <;> simp at h1
      have h4 : ((δ' u : ℤ) : ℂ) * ((δ' u : ℤ) : ℂ) = 1 := by
        have := unit_sq (δ' u)
        rwa [sq] at this
      have c0 : ((δ' u : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one h4
      rw [h3]
      exact mul_left_cancel₀ c0 (by rw [h4]; exact h2.symm)
  have e1 := TotallyRealModularity.FrobeniusRootsBaseChange.linv (x := x) φ1 s
  have e2 := TotallyRealModularity.FrobeniusRootsBaseChange.fin_calc (x := x) b hh hN axδ hsp hmu ((x.q : ℂ) ^ (-(s + 1 / 2)))
  have qe : x.q = TotallyRealModularity.q (TotallyRealModularity.pl K P hP) := (Wl.phi x).2.2.2
  rw [qe] at e1 e2
  exact e1.trans e2
end ModularityOverCMFields.Zz
end
end
