import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.TraceZeroFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.ProPCriterion

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
noncomputable section

def hc_P (p : ℕ) [Fact p.Prime] (Q : Type) : Type := (Q → ℤ_[p]) × Q

variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommGroup Q]

instance : Mul (hc_P p Q) := ⟨fun u v => ((fun q => u.1 q + v.1 (q * u.2), u.2 * v.2) : (Q → ℤ_[p]) × Q)⟩
instance : One (hc_P p Q) := ⟨((0, 1) : (Q → ℤ_[p]) × Q)⟩
instance : Inv (hc_P p Q) := ⟨fun u => ((fun q => -u.1 (q * u.2⁻¹), u.2⁻¹) : (Q → ℤ_[p]) × Q)⟩
theorem hc_m1 (u v : hc_P p Q) (q : Q) : (u * v).1 q = u.1 q + v.1 (q * u.2) := rfl
theorem hc_m2 (u v : hc_P p Q) : (u * v).2 = u.2 * v.2 := rfl
theorem hc_o1 (q : Q) : (1 : hc_P p Q).1 q = 0 := rfl
theorem hc_o2 : (1 : hc_P p Q).2 = 1 := rfl
theorem hc_i1 (u : hc_P p Q) (q : Q) : u⁻¹.1 q = -u.1 (q * u.2⁻¹) := rfl
theorem hc_i2 (u : hc_P p Q) : u⁻¹.2 = u.2⁻¹ := rfl
theorem hc_eq {u v : hc_P p Q} (h1 : ∀ q, u.1 q = v.1 q) (h2 : u.2 = v.2) : u = v := Prod.ext (funext h1) h2

instance instGroupHc_P : Group (hc_P p Q) := Group.ofLeftAxioms
  (fun x y z => hc_eq (fun q => by simp only [hc_m1, hc_m2, add_assoc, mul_assoc]) (mul_assoc x.2 y.2 z.2))
  (fun x => hc_eq (fun q => by simp only [hc_m1, hc_o1, hc_o2, mul_one, zero_add]) (one_mul x.2))
  (fun x => hc_eq (fun q => by simp only [hc_m1, hc_i1, hc_i2, hc_o1, neg_add_cancel]) (inv_mul_cancel x.2))

def hc_snd : hc_P p Q →* Q := MonoidHom.mk' (fun u => u.2) fun _ _ => rfl

theorem hc_list : ∀ (n : ℕ) (u : Fin n → hc_P p Q), (∀ i, (u i).2 = 1) →
    (List.ofFn u).prod.2 = 1 ∧ ∀ q, (List.ofFn u).prod.1 q = ∑ i, (u i).1 q
  | 0, _, _ => ⟨rfl, fun q => by simp [hc_o1]⟩
  | n + 1, u, h => by
    obtain ⟨h1, h2⟩ := hc_list n (fun i => u i.succ) fun i => h _
    rw [List.ofFn_succ, List.prod_cons]
    exact ⟨by rw [hc_m2, h1, h, mul_one], fun q => by rw [hc_m1, h, mul_one, h2, Fin.sum_univ_succ]⟩

theorem hc_npow (u : hc_P p Q) (h : u.2 = 1) (n : ℕ) : u ^ n = ((fun q => n * u.1 q, 1) : (Q → ℤ_[p]) × Q) := by
  induction n with
  | zero => exact hc_eq (fun q => by simp [hc_o1]) rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine hc_eq (fun q => ?_) ?_
    · show n * u.1 q + u.1 (q * 1) = ((n + 1 : ℕ) : ℤ_[p]) * u.1 q
      rw [mul_one]; push_cast; ring
    · show 1 * u.2 = 1
      rw [h, mul_one]

variable [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
instance instTopologicalSpaceHc_P : TopologicalSpace (hc_P p Q) := inferInstanceAs (TopologicalSpace ((Q → ℤ_[p]) × Q))
instance instCompactSpaceHc_P : CompactSpace (hc_P p Q) := inferInstanceAs (CompactSpace ((Q → ℤ_[p]) × Q))
instance instT2SpaceHc_P : T2Space (hc_P p Q) := inferInstanceAs (T2Space ((Q → ℤ_[p]) × Q))
instance instTotallyDisconnectedSpaceHc_P : TotallyDisconnectedSpace (hc_P p Q) := inferInstanceAs (TotallyDisconnectedSpace ((Q → ℤ_[p]) × Q))

theorem continuous_semidirect_fst₂ : Continuous fun u : hc_P p Q => u.1 := continuous_fst (X := Q → ℤ_[p]) (Y := Q)
theorem hc_cs : Continuous fun u : hc_P p Q => u.2 := continuous_snd (X := Q → ℤ_[p]) (Y := Q)
theorem hc_ev : Continuous fun z : (Q → ℤ_[p]) × Q => z.1 z.2 :=
  continuous_prod_of_discrete_right.2 fun q => continuous_apply q

instance : IsTopologicalGroup (hc_P p Q) where
  continuous_mul := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) ?_
    · exact ((continuous_apply q).comp (continuous_semidirect_fst₂.comp continuous_fst)).add (hc_ev.comp ((continuous_semidirect_fst₂.comp continuous_snd).prodMk
        ((continuous_of_discreteTopology (f := fun x : Q => q * x)).comp (hc_cs.comp continuous_fst))))
    · exact (continuous_of_discreteTopology (f := fun z : Q × Q => z.1 * z.2)).comp
        ((hc_cs.comp continuous_fst).prodMk (hc_cs.comp continuous_snd))
  continuous_inv := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) ?_
    · exact (hc_ev.comp (continuous_semidirect_fst₂.prodMk
        ((continuous_of_discreteTopology (f := fun x : Q => q * x⁻¹)).comp hc_cs))).neg
    · exact (continuous_of_discreteTopology (f := fun x : Q => x⁻¹)).comp hc_cs

theorem hc_prop (k : ℕ) (hk : ∀ q : Q, q ^ p ^ k = 1) : ProP p (hc_P p Q) := by
  refine AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.index_eq_prime_pow_of_pow_tendsto_one fun x W hW => ?_
  have h2 : (x ^ p ^ k).2 = 1 := (map_pow hc_snd x _).trans (hk _)
  have t0 : Tendsto (fun j : ℕ => (p : ℤ_[p]) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_p (p := p) ▸
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have t1 : Tendsto (fun j : ℕ => (x ^ p ^ k) ^ p ^ j) atTop (𝓝 (1 : hc_P p Q)) := by
    simp only [hc_npow _ h2]
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun q => ?_) tendsto_const_nhds
    simpa using t0.mul_const ((x ^ p ^ k).1 q)
  obtain ⟨j, hj⟩ := (t1.eventually hW).exists
  exact ⟨k + j, by rwa [pow_add, pow_mul]⟩
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
