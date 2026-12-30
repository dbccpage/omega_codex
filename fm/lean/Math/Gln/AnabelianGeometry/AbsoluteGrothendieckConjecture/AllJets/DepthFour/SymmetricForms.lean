import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.Weights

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

def of_U (ρ : H0 →* MulAut F) (α β : Fin g → V) (k : ℤ) : Submodule ℂ_[p] (Fin g × Bool → ℂ_[p]) :=
  (WeightHomSpan p ρ V k).map (of_res α β)

theorem restrict_frame_mem_weightSpace (fr : of_Fr ρ V x w κ) (i : Fin R) {k : ℕ} (h : w i = k) : of_res α β (x i) ∈ of_U ρ α β k :=
  ⟨_, Submodule.subset_span (h ▸ fr.hw i), rfl⟩

theorem pureTripleTensor_restrict_zero (a b : Fin g × Bool → ℂ_[p]) : pureTripleTensor a b (of_res α β 0) = 0 := by
  funext r s t; simp [pureTripleTensor]

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem of_iso {k : ℤ} (hk : k = 0 ∨ k = 1) : ∀ a ∈ of_U ρ α β k, ∀ b ∈ of_U ρ α β k, intersectionFormOnCoords a b = 0 := by
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
  exact (cx.gen.surface₃.iso k hk).1 φ hφ ψ hψ

theorem of_onto (a : Fin g × Bool → ℂ_[p]) : ∃ φ ∈ HomsKillingCusps p V, of_res α β φ = a := by
  obtain ⟨φ, h1, h2⟩ := cx.gen.surface₃.exC (fun i => a (i, false)) fun i => a (i, true)
  refine ⟨φ, h1, funext fun ⟨i, e⟩ => ?_⟩
  cases e
  exacts [(h2 i).1, (h2 i).2]

theorem of_dec (a : Fin g × Bool → ℂ_[p]) : ∃ b ∈ of_U ρ α β 0, ∃ c ∈ of_U ρ α β 1, a = b + c := by
  obtain ⟨φ, h1, rfl⟩ := of_onto cx a
  obtain ⟨b, hb, c, hc, rfl⟩ := cx.bas.dec φ h1
  exact ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, map_add _ _ _⟩

theorem of_split (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r))
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 3)) :
    cubicLeadingForm α β f ∈ (pureTripleTensorSpan (of_U ρ α β 0) (of_U ρ α β 0) (of_U ρ α β 0) ⊓ LinearMap.ker n) ⊔
      (pureTripleTensorSpan (of_U ρ α β 1) ⊤ ⊤ ⊔ pureTripleTensorSpan ⊤ (of_U ρ α β 1) ⊤ ⊔ pureTripleTensorSpan ⊤ ⊤ (of_U ρ α β 1)) := by
  obtain ⟨R, x, w, κ, fr⟩ := of_fr cx.tl.toTlA
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap (cubicLeadingForm α β) _) (cx.tl.memSpanWeights 3 3 f hf))
  rintro e ⟨he, k, -, -, hk⟩
  refine Submodule.mem_comap.2 ?_
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have h1 := cx.tl.low 3 0 e (dg_self_eq_dj 3 ▸ he) hk
    refine Submodule.mem_sup_left ⟨?_, ?_⟩
    · rw [cubicLeadingForm_eq_sum_pureTensor cx fr he]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      by_cases hw : w i + w j = 0
      · exact pureTripleTensor_mem (restrict_frame_mem_weightSpace fr i (k := 0) (by omega)) (restrict_frame_mem_weightSpace fr j (k := 0) (by omega))
          ⟨_, (leftAction_leftAction_mem_weightSpace cx fr he hk i j).1 (by simp [show w i = 0 by omega, show w j = 0 by omega]), rfl⟩
      · rw [quotientBidegreeFunctionals_eq_zero_of_bound_eq_zero (Or.inr (by omega)) (of_C cx.tl.toTlA fr (of_C cx.tl.toTlA fr h1 i) j)]
        exact (pureTripleTensor_restrict_zero (p := p) (α := α) (β := β) _ _).symm.subst (motive := fun σ => σ ∈ _) (Submodule.zero_mem _)
    · show n _ = 0
      rw [hn e (mem_boundedDegree_succ_of_mem_filtration cx he)]
      funext r
      rw [of_Esk cx (dg_self_eq_dj 3 ▸ he), cx.y31.2 e h1 _ (surfaceGenerator_mem_subgroup α β r), sub_self, Pi.zero_apply]
  · rw [cubicLeadingForm_eq_sum_pureTensor cx fr he]
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
    have hi := fr.le i
    have hj := fr.le j
    by_cases h1 : w i = 1
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (pureTripleTensor_mem (restrict_frame_mem_weightSpace fr i h1) trivial trivial))
    by_cases h2 : w j = 1
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (pureTripleTensor_mem trivial (restrict_frame_mem_weightSpace fr j h2) trivial))
    exact Submodule.mem_sup_right (pureTripleTensor_mem trivial trivial ⟨_, (leftAction_leftAction_mem_weightSpace cx fr he hk i j).2.1
      (by simpa [show w i = 0 by omega, show w j = 0 by omega] using h0.ne'), rfl⟩)

theorem cubicLeadingForm_congr {f e : F → ℂ_[p]} (h : ∀ v ∈ V, e v = f v) : cubicLeadingForm α β e = cubicLeadingForm α β f := by
  funext r s t
  have hr := surfaceGenerator_mem_subgroup α β r
  have hs := surfaceGenerator_mem_subgroup α β s
  have ht := surfaceGenerator_mem_subgroup α β t
  simp only [cubicLeadingForm_apply, dif, mul_one, h _ (V.mul_mem hr (V.mul_mem hs ht)), h _ (V.mul_mem hr hs), h _ (V.mul_mem hr ht),
    h _ (V.mul_mem hs ht), h _ hr, h _ hs, h _ ht, h _ V.one_mem]

theorem of_sym (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r))
    {φ ψ χ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hψ : ψ ∈ WeightHomSpan p ρ V 0) (hχ : χ ∈ WeightHomSpan p ρ V 0) :
    n (pureTripleTensor (of_res α β φ) (of_res α β ψ) (of_res α β χ) + pureTripleTensor (of_res α β ψ) (of_res α β φ) (of_res α β χ)) = 0 := by
  have hτ : pureTripleTensor (of_res α β φ) (of_res α β ψ) (of_res α β χ) + pureTripleTensor (of_res α β ψ) (of_res α β φ) (of_res α β χ) ∈
      pureTripleTensorSpan (of_U ρ α β 0) (of_U ρ α β 0) (of_U ρ α β 0) :=
    Submodule.add_mem _ (pureTripleTensor_mem ⟨_, hφ, rfl⟩ ⟨_, hψ, rfl⟩ ⟨_, hχ, rfl⟩) (pureTripleTensor_mem ⟨_, hψ, rfl⟩ ⟨_, hφ, rfl⟩ ⟨_, hχ, rfl⟩)
  have hU := of_iso cx (k := 0) (Or.inl rfl)
  obtain ⟨f, hf, f1, f2⟩ := exists_cubicLeadingForm_eq_of_contraction_eq_zero cx _ (contraction_fst_snd_eq_zero_of_pureTripleTensorSpan hU hτ) (contraction_snd_thd_eq_zero_of_pureTripleTensorSpan hU hτ)
  have a1 := ew_le_homSubmodule 0 hφ
  have a2 := ew_le_homSubmodule 0 hψ
  have a3 := ew_le_homSubmodule 0 hχ
  have f3 := of_form cx hf (fun u v w => φ u * ψ v * χ w + ψ u * φ v * χ w) (fun u v => ⟨?_, ?_, ?_⟩)
    fun r s t => by rw [f2]; rfl
  rotate_left
  · show _ ∈ homsKillingCuspsSubmodule p V
    convert Submodule.add_mem _ (Submodule.smul_mem _ (ψ u * χ v) a1) (Submodule.smul_mem _ (φ u * χ v) a2) using 1
    funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · show _ ∈ homsKillingCuspsSubmodule p V
    convert Submodule.add_mem _ (Submodule.smul_mem _ (ψ u * χ v) a1) (Submodule.smul_mem _ (φ u * χ v) a2) using 1
    funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · show _ ∈ homsKillingCuspsSubmodule p V
    convert Submodule.smul_mem _ (φ u * ψ v + ψ u * φ v) a3 using 1
    funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨e1, p1, q1, r1⟩ := of_lift cx.op a1
  obtain ⟨e2, p2, q2, r2⟩ := of_lift cx.op a2
  obtain ⟨e, he, e3⟩ := of_toResidueSubringTrunc (ρ := ρ) (D := TotalDegreeBelow 3) cx.op hf f1 fun u hu => by
    have k1 := Submodule.sub_mem _ (rightDifference_mem_quotientFunctionsDegreeLT cx.op hf hu) (Submodule.smul_mem _ (χ ⟨u, hu⟩) (of_mul cx.op p1 r1 2 e2 p2))
    have k2 := mem_monomialSpan_of_sub_const_mem_homs cx.bas (j := 3) (by omega) (of_two k1.1.1 k1.2 fun a ha b hb => by
      have := f3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨u, hu⟩
      have z1 : e1 1 = 0 := (q1 1).trans (padicHom_map_one₂ p a1)
      have z2 : e2 1 = 0 := (q2 1).trans (padicHom_map_one₂ p a2)
      simp only [dif, mul_one, one_mul, mul_assoc, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, r1 a ha,
        r2 a ha, ← q1, ← q2, z1, z2] at this ⊢
      linear_combination this)
    have k3 : φ * ψ ∈ BidegreeSpan p ρ V (TotalDegreeBelow 3) := Submodule.span_mono (by
      rintro m ⟨d, rfl, hm⟩; exact ⟨_, by simp [TotalDegreeBelow], hm⟩) (mul_mem_QQ_two_zero hφ hψ)
    convert Submodule.add_mem _ k2 (Submodule.smul_mem _ (χ ⟨u, hu⟩) k3) using 1
    funext v
    simp [q1, q2]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (of_split cx hn (dg_self_eq_dj 3 ▸ he))
  rw [cubicLeadingForm_congr cx e3, f2] at hab
  have hb0 : b = 0 := of_disj _ _ hU (of_iso cx (Or.inr rfl)) (of_dec cx)
    (by rw [eq_sub_of_add_eq' hab]; exact Submodule.sub_mem _ hτ ha.1) hb
  rw [← hab, hb0, add_zero]
  exact ha.2

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
