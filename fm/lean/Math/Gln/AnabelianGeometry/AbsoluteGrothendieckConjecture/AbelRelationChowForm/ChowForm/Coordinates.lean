import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Duality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AlgebraicIndependence

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_eq_one_of_isCompatibleRootsOfUnity {ε : ℕ → ℂ_[p]} (h : isCompatibleRootsOfUnity p ε) (n : ℕ) : ε n ^ p ^ n = 1 := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => rw [pow_succ', pow_mul, h.2.2, ih]

theorem sum_multiplicity_mul_eta_coordinates (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hFM : AbelRelationFormalPart p) (hDT : EigensectionDeterminantLimit p) {X : Ctx p} {M : Mod X} (z : Pt M)
    {act : OpenInertiaAction p M.h} {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} {H : Subgroup (padicInertiaSubgroup p)} {N : ℕ}
    {x : Fin N → M.B} {φ : Fin N → ℂ_[p] → ℂ_[p]} {hh : ℤ_[p]} (hp3 : 3 ≤ p)
    (hB : Bare p M.d M.e M.R act c up U M.T) (hc : ∀ j a, c j (toV p a) = form (z.c j) a)
    (hCD : CuspClassDecomposition p act U M.T H x φ) (hφ : ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
      ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹)
    {XX : Finset z.G.CC} (hXX : z.Reps XX) (i : Fin M.h) (k : Fin (M.d + 1)) :
    ∑ y ∈ XX, (z.m y : z.G.CC) * z.eta y i k =
      ∑ e, z.G.io (GaussFieldAbelConverse.zc p (hh * x e i)) * (z.G.io (form (z.c k) (x e)) / z.β (x e)) := by
  have hβ : z.β = beta p z.G.io z.G.θ c := funext fun a => by simp only [Pt.β, beta, hc]
  obtain ⟨-, ⟨c0, hc0, hlow⟩, hlin, -⟩ := hC.cl1 X M z
  have hinj : ∀ a, z.β a = 0 → a = 0 := fun a ha => by
    have := hlow a
    rw [ha, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc0)
  have hFF := hC.fn z.G.CC z.G.io M.h z.β z.G.io_norm hlin
  obtain ⟨gg, hG0, hSh⟩ := hFM hp3 M.d M.e M.R act c up U M.T hB H N x φ hCD z.G z.β hβ
  have htr : z.T.trace = onS z.G.io z.β M.T.trace := by
    obtain ⟨j, hj, -⟩ := (hC.ons M.d M.e c up z.G.CC z.G.io z.G.θ).1
    rw [← hβ] at hj
    rw [← hj, Matrix.trace, Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun r _ => (hj _).symm
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := hB
  have haa := hFF.2.2.2.2.2.2.2.2.2 M.T.trace fun r hr => Subring.sum_mem _ fun a _ => hSen.2.2.1 r hr a a
  obtain ⟨hN, hx0, hm, hφ1, -, -, -, w, -, -, -, -, -, -, hval⟩ := hCD
  let φ' : Fin N → z.G.CC → z.G.CC := fun e y => z.G.io (φ e (Function.invFun z.G.io y))
  have hφ' : ∀ e a, φ' e (z.G.io a) = z.G.io (φ e a) := fun e a => by
    simp only [φ', Function.leftInverse_invFun z.G.io.injective a]
  have hHV := Hv.holomorphicValues_of_discFunctionProperties hC.fn _ _ N z.G z.β x _ _ gg φ' (w : z.G.CC) hlin hinj hN hm hx0
    (fun e => by rw [← map_one z.G.io, hφ', hφ1, map_zero]) haa.1 (fun ψ hψ => by
      obtain ⟨n, hn⟩ := hψ.1
      choose ξ hξ using fun i => exists_preimage_of_pow_eq_one₂ z.G.io (pow_pos (Fact.out : p.Prime).pos n) (hn (Pi.single i 1))
      have hξn : ∀ i, ξ i ^ p ^ n = 1 := fun i => z.G.io.injective (by rw [map_pow, hξ, hn, map_one])
      rw [haa.2 ψ ξ hψ (fun i => (hξ i).symm), hval ξ ⟨n, hξn⟩, map_add, map_intCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← hφ', ((hG.ev M.h).2.2 n ξ hξn).2.1, addChar_eq_prod_pow_toZModPow ψ hn (x e), map_prod]
      simp only [map_pow, hξ]) hG0.2.1 hSh
  choose en h1 h2 h3 using fun ν : ℕ => Hv.exists_addChar_padicInt_of_pow_eq_one (p := p) (ζ := z.G.io (eps p ν)) (n := ν)
    (by rw [← map_pow, pow_eq_one_of_isCompatibleRootsOfUnity hC.ex.1, map_one])
  have t1 := hDT X M z gg (htr ▸ hG0) (fun k => (hHV k).1) XX hXX (Pi.single i 1)
    (fun ν => Hv.addCharCompDotProduct (en ν) (Pi.single i 1)) (fun ν a => h2 ν _) k
  have t2 : Tendsto (fun ν : ℕ => -((p : z.G.CC) ^ ν * val z.β (Hv.addCharCompDotProduct (en ν) (Pi.single i 1)) (gg k))) atTop
      (𝓝 (∑ e, z.G.io (GaussFieldAbelConverse.zc p (hh * x e i)) * (z.G.θ k * z.G.io (c k (toV p (x e))) / z.β (x e)))) := by
    have e1 : ∀ ν : ℕ, -((p : z.G.CC) ^ ν * val z.β (Hv.addCharCompDotProduct (en ν) (Pi.single i 1)) (gg k)) =
        ∑ e, z.G.io (-((p : ℂ_[p]) ^ ν * φ e (eps p ν ^ (PadicInt.toZModPow ν (x e i)).val))) *
          (z.G.θ k * z.G.io (c k (toV p (x e))) / z.β (x e)) := fun ν => by
      rw [(hHV k).2 _ ⟨⟨ν, fun a => h1 ν _⟩, fun a ha => by rw [hinj a ha, AddChar.map_zero_eq_one]⟩,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have : Hv.addCharCompDotProduct (en ν) (Pi.single i 1) (x e) = z.G.io (eps p ν ^ (PadicInt.toZModPow ν (x e i)).val) := by
        change en ν (Pi.single i 1 ⬝ᵥ x e) = _
        rw [h2, single_one_dotProduct, map_pow]
      rw [this, hφ', map_neg, map_mul, map_pow, map_natCast]
      ring
    simp only [e1]
    refine tendsto_finsetSum _ fun e _ => Tendsto.mul_const _ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ν => ?_) (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)))
    rw [← map_sub, z.G.io_norm, ← neg_add', norm_neg]
    exact hφ e ν (x e i)
  have e2 := tendsto_nhds_unique t1 t2
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same, map_one,
    one_mul] at e2
  refine mul_left_cancel₀ ((Lv.gaussField_theta_algebraicIndependent z.G).linearIndependent.ne_zero k) ?_
  rw [e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [hc]; ring

theorem abel_relation_at_point (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hDB : GenusZeroDataExistence p) (hFM : AbelRelationFormalPart p) (hDT : EigensectionDeterminantLimit p) (X : Ctx p)
    (hg : X.g = 0) (hn : 3 ≤ X.n) (hNS : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.NoStableNoncuspidalClass p X.ρ X.x) (M : Mod X) (z : Pt M) (hF : M.IsFull) : AbP z := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne (Fact.out : p.Prime).two_le X.hyp.1.1.symm
  obtain ⟨act, c, up, U, H, N, x, φ, hh, hB, hc, hCD, h0, hφ⟩ := hDB X hg hn hNS M z hF
  have hE := fun (XX : Finset z.G.CC) (hXX : z.Reps XX) => sum_multiplicity_mul_eta_coordinates hC hG hFM hDT z hp3 hB hc hCD hφ hXX
  obtain ⟨hN, -, ⟨m, hm⟩, -, hH, hHG, hx, -⟩ := hCD
  have hp0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : ∀ i j : Fin N, ∃ l : M.B, ∀ e, l ⬝ᵥ x e = (p : ℤ_[p]) ^ m *
      (Pi.single i 1 - Pi.single j 1 : Fin N → ℤ_[p]) e := fun i j => hm _ (by simp [Finset.sum_sub_distrib])
  have hx0 : ∀ e, x e ≠ 0 := fun e he => by
    obtain ⟨j, -, hj, -⟩ := Hv.exists_two_other_indices_of_three_le hN e
    obtain ⟨l, hl⟩ := hl e j
    have := hl e
    simp [he, hj] at this
    exact hp0 this.symm
  refine ⟨N, hh, x, H, hH, h0, hx0, fun u hu j e => ?_, fun XX hXX => ?_⟩
  · rw [← hc]; exact smul_form_toV_eq_of_weight_one hB.1 (hHG hu) (hx u hu e) j
  have key : ∀ j k, ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k =
      ∑ e, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (x e) * form (z.c k) (x e)) / z.β (x e) := fun j k => by
    have e1 : ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k =
        ∑ i, z.G.io (z.c j i) * ∑ y ∈ XX, (z.m y : z.G.CC) * z.eta y i k := by
      simp only [Pt.E, GaussField₂.frm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [e1, hE XX hXX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_mul, show form (z.c j) (x e) = ∑ i, GaussFieldAbelConverse.zc p (x e i) * z.c j i from rfl, map_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring
  refine ⟨?_, key⟩
  by_contra hz
  push Not at hz
  obtain ⟨i1, i2, h1, h2, h12⟩ := Hv.exists_two_other_indices_of_three_le hN ⟨0, by omega⟩
  obtain ⟨l1, hl1⟩ := hl ⟨0, by omega⟩ i1
  obtain ⟨l2, hl2⟩ := hl ⟨0, by omega⟩ i2
  obtain ⟨a1, ha1⟩ := exists_combination_forms_eq_dotProduct hB.1 l1
  obtain ⟨a2, ha2⟩ := exists_combination_forms_eq_dotProduct hB.1 l2
  have hu : ∀ e k, up k (toV p (x e)) = 0 := fun e k => up_toV_eq_zero_of_weight_one hp3 hB.1 hH hHG (fun σ hσ => hx σ hσ e) k
  have e3 : ∑ e, z.G.io (GaussFieldAbelConverse.zc p (hh * (l1 ⬝ᵥ x e) * (l2 ⬝ᵥ x e))) / z.β (x e) = 0 := by
    have e4 : ∑ j, ∑ k, z.G.io (a1 j * a2 k) * ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k = 0 := by simp [hz]
    rw [← e4]
    simp only [key, Finset.mul_sum]
    conv_rhs => enter [2, k]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul (GaussFieldAbelConverse.zc p), map_mul (GaussFieldAbelConverse.zc p), ← ha1 _ (hu e), ← ha2 _ (hu e), mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc, map_mul]
    ring
  obtain ⟨-, ⟨c0, hc0, hlow⟩, -⟩ := hC.cl1 X M z
  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun e _ he => ?_) (by simp), hl1, hl2, div_eq_zero_iff, map_eq_zero,
    map_eq_zero_iff _ (by exact (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.coe_injective)] at e3
  · rcases e3 with e3 | e3
    · simp [h0, h1, h2, (Fact.out : p.Prime).ne_zero] at e3
    · have := hlow (x ⟨0, by omega⟩)
      rw [e3, norm_zero] at this
      exact hx0 _ (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc0))
  · rw [hl1, hl2]
    by_cases h3 : e = i1
    · simp [h3, h12, h1.symm]
    · simp [h3, he]
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
