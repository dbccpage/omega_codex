import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.SymmetricForms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorTraceBound (dif)
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas HasBilinearPart om)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {g : ℕ} {α β : Fin g → V}
  {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} {κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p])}

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem nilpotentPart_eq_zero_of_additive {e : F → ℂ_[p]} (he : e ∈ quotientFunctionsDegreeLT p V 2) (ha : ∀ u ∈ V, ∀ z, e (u * z) = e u + e z) :
    ∀ z ∈ V, (T - SemisimplePart T) e z = 0 := by
  intro z hz
  have h := correctedDerivation_eq_zero_of_degree_lt_three cx (of_mono cx.op (by omega) he) z hz
  rwa [of_E_app, cx.y2.1 _ fun v hv => by rw [ha v hv, ha z hz]; ring, add_zero] at h

theorem form_eq_zero_of_bidegree_two_zero {m : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ BidegreeSpan p ρ V {(2, 0)}) (h1 : m 1 = 0) : y m = 0 := by
  have h := cx.yq m (Submodule.span_mono (by rintro m ⟨d, rfl, hm⟩; exact ⟨_, by simp [TotalDegreeBelow], hm⟩) hm)
  rw [of_span cx.hl.1 (S := {h | ∃ d ∈ ({(2, 0)} : Set (ℕ × ℕ)), h ∈ Mon p ρ V d})
    (fun m' ⟨d, hd, h'⟩ => cx.hl.2 d (by rw [hd]; simp) m' h') hm] at h
  simpa [h1] using h

theorem of_h0 (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r)) :
    ∀ a ∈ of_U ρ α β 0, ∀ b ∈ of_U ρ α β 0, ∀ c ∈ of_U ρ α β 0, n (pureTripleTensor a b c) = 0 := by
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨χ, hχ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  have a1 := ew_le_homSubmodule 0 hφ
  obtain ⟨G, ⟨g1, g2, g3⟩, g4, -⟩ := cx.gen.surface₃.int 1 ![ψ] ![χ]
    (fun i => by simpa using ⟨ew_le_homSubmodule 0 hψ, ew_le_homSubmodule 0 hχ⟩)
    (by simpa using (cx.gen.surface₃.iso 0 (Or.inl rfl)).1 ψ hψ χ hχ)
  have g5 : ∀ u v : V, G (u * v) = G u + G v + ψ u * χ v := fun u v => by
    have := g3 u v
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one] at this
    linear_combination this
  obtain ⟨e, p1, q1, r1⟩ := of_lift cx.op a1
  have hG : G ∈ quotientFunctionsDegreeLT p V 3 := ⟨g1, g4⟩
  have h1 := hn _ (of_mul cx.op p1 r1 3 G hG)
  have h2 : cubicLeadingForm α β (e * G) = pureTripleTensor (of_res α β φ) (of_res α β ψ) (of_res α β χ) +
      pureTripleTensor (of_res α β ψ) (of_res α β φ) (of_res α β χ) + pureTripleTensor (of_res α β ψ) (of_res α β χ) (of_res α β φ) := by
    have key : ∀ u v w : V, dif [(u : F), v, w] (e * G) = φ u * ψ v * χ w + ψ u * φ v * χ w + ψ u * χ v * φ w := by
      intro u v w
      have k := g5 u (v * w)
      simp only [Subgroup.coe_mul] at k
      simp only [dif, mul_one, Pi.mul_apply, r1 _ u.2, r1 _ v.2, q1, k, g5, g2, (ew_le_homSubmodule 0 hχ).1.2]
      ring
    funext r s t
    exact key ⟨_, surfaceGenerator_mem_subgroup α β r⟩ ⟨_, surfaceGenerator_mem_subgroup α β s⟩ ⟨_, surfaceGenerator_mem_subgroup α β t⟩
  have h3 : ∀ z : V, of_E T y (e * G) z = 0 := by
    intro z
    have k1 := correctedDerivation_eq_zero_of_degree_lt_three cx hG z z.2
    have k2 : y ((fun w => (e * G) (w * z) - (e * G) (z * w)) - φ z • fun w => G (w * z) - G (z * w)) = 0 := by
      refine form_eq_zero_of_bidegree_two_zero cx ?_ (by simp)
      convert Submodule.sub_mem _ (Submodule.smul_mem _ (χ z) (mul_mem_QQ_two_zero hφ hψ))
        (Submodule.smul_mem _ (ψ z) (mul_mem_QQ_two_zero hφ hχ)) using 1
      funext v
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, r1 _ v.2, r1 _ z.2, q1, g5]
      ring
    rw [map_sub, map_smul, smul_eq_mul] at k2
    rw [of_E_app] at k1 ⊢
    rw [(cx.der _ _ p1.1 p1.2).2.2.2.2 _ _ g1 g4, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, nilpotentPart_eq_zero_of_additive cx p1 r1 z z.2, q1]
    linear_combination φ z * k1 + k2
  rw [h2, map_add, of_sym cx hn hφ hψ hχ, zero_add] at h1
  exact h1.trans (funext fun r => h3 ⟨_, surfaceGenerator_mem_subgroup α β r⟩)

theorem of_hS (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r))
    (a b : Fin g × Bool → ℂ_[p]) : n (pureTripleTensor a a b + pureTripleTensor a b a + pureTripleTensor b a a) = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := of_onto cx a
  obtain ⟨ψ, hψ, rfl⟩ := of_onto cx b
  obtain ⟨e1, p1, q1, r1⟩ := of_lift cx.op hφ
  obtain ⟨e2, p2, q2, r2⟩ := of_lift cx.op hψ
  have hG := of_mul cx.op p1 r1 2 e2 p2
  have h1 := hn _ (of_mul cx.op p1 r1 3 _ hG)
  have h2 : cubicLeadingForm α β (e1 * (e1 * e2)) = (2 : ℂ_[p]) • (pureTripleTensor (of_res α β φ) (of_res α β φ) (of_res α β ψ) +
      pureTripleTensor (of_res α β φ) (of_res α β ψ) (of_res α β φ) + pureTripleTensor (of_res α β ψ) (of_res α β φ) (of_res α β φ)) := by
    have key : ∀ u v w : V, dif [(u : F), v, w] (e1 * (e1 * e2)) =
        2 * (φ u * φ v * ψ w + φ u * ψ v * φ w + ψ u * φ v * φ w) := by
      intro u v w
      have z1 : e1 1 = 0 := (q1 1).trans (padicHom_map_one₂ p hφ)
      simp only [dif, mul_one, Pi.mul_apply, r1 _ u.2, r1 _ v.2, r2 _ u.2, r2 _ v.2, q1, q2, z1]
      ring
    funext r s t
    exact key ⟨_, surfaceGenerator_mem_subgroup α β r⟩ ⟨_, surfaceGenerator_mem_subgroup α β s⟩ ⟨_, surfaceGenerator_mem_subgroup α β t⟩
  have h3 : ∀ z ∈ V, of_E T y (e1 * (e1 * e2)) z = 0 := by
    intro z hz
    rw [of_E_app, cx.y2.1 _ fun v hv => by simp only [Pi.mul_apply, r1 v hv, r2 v hv, r1 z hz, r2 z hz]; ring,
      (cx.der _ _ p1.1 p1.2).2.2.2.2 _ _ hG.1 hG.2, (cx.der _ _ p1.1 p1.2).2.2.2.2 _ _ p2.1 p2.2]
    simp only [Pi.add_apply, Pi.mul_apply, nilpotentPart_eq_zero_of_additive cx p1 r1 z hz, nilpotentPart_eq_zero_of_additive cx p2 r2 z hz]
    ring
  rw [h2, map_smul, show (fun r => of_E T y (e1 * (e1 * e2)) (gn α β r)) = 0 from
    funext fun r => h3 _ (surfaceGenerator_mem_subgroup α β r)] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

theorem of_perp (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r))
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 2)) (hk : f ∈ T.maxGenEigenspace 1) :
    ∀ a ∈ of_U ρ α β 0, intersectionFormOnCoords (fun r => of_E T y f (gn α β r)) a = 0 := by
  obtain ⟨R, x, w, κ, fr⟩ := of_fr cx.tl.toTlA
  rw [← hn f (mem_boundedDegree_succ_of_mem_filtration cx hf)]
  refine intersectionFormOnCoords_eq_zero_of_weight_one (of_iso cx (Or.inl rfl)) (of_key cx hn) (of_h0 cx hn) (of_hS cx hn) ?_
    (contraction_cubicLeadingForm_eq_zero cx (mem_boundedDegree_succ_of_mem_filtration cx hf)).1 (contraction_cubicLeadingForm_eq_zero cx (mem_boundedDegree_succ_of_mem_filtration cx hf)).2
  rw [cubicLeadingForm_eq_sum_pureTensor cx fr hf]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h := leftAction_leftAction_mem_weightSpace cx fr hf hk i j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fr.le i) with hi | hi <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fr.le j) with hj | hj
  · exact Submodule.mem_sup_right (pureTripleTensor_mem (restrict_frame_mem_weightSpace fr i hi) (restrict_frame_mem_weightSpace fr j hj) trivial)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (pureTripleTensor_mem (restrict_frame_mem_weightSpace fr i hi) trivial ⟨_, h.1 (by simp [hi, hj]), rfl⟩))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (pureTripleTensor_mem trivial (restrict_frame_mem_weightSpace fr j hj) ⟨_, h.1 (by simp [hi, hj]), rfl⟩))
  · rw [h.2.2 (by simp [hi, hj]) (by simp [hi, hj]; norm_num), pureTripleTensor_restrict_zero]
    exact Submodule.zero_mem _

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
