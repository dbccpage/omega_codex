import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.BigCellComplex
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL RankinSelbergTheory.WhittakerModels
open AutomorphicRepresentationsGL.Loc (arch_core maps_comp isCompact_adelicMaximalCompact₄)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
variable {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜}
theorem exists_arch_unitary_hom_ne_bot_and_maps (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π) (h : D.s.re = 0) {M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (gk : IsGK M)
    (m : Maps ((MonoidHom.inl _ _).comp j0) M π.1) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      Maps (MonoidHom.id _) M (LinearMap.range (cf A 1 a)) := by
  obtain ⟨e, he⟩ := P.he
  obtain ⟨A, χ, a, hA, e1, hχ, a0, hs⟩ := UnitaryTraceComparison.Arc.arch' D tp j0 p P.cj P.cp P.pj P.cm P.k1 P.k2 he
  have cj : Continuous ((MonoidHom.inl _ (GF K n)).comp j0) := (Continuous.prodMk_left 1).comp P.cj
  obtain rfl : χ = ((cS D.s h).comp _ cj).c := funext e1
  refine ⟨twU A ((cS D.s h).comp _ cj), a, a0, hom_tw cj (cS D.s h) hA, ?_⟩
  rw [range_cf_twU _ _ hχ.K]
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π _ cj (StandardMaximalCompactAdelic K n ⊓ (p.comp (MonoidHom.fst (ArchimedeanGL₃ K n) (GF K n))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_singleton.preimage (P.cp.comp continuous_fst))) inf_le_left (fun g k hk => Prod.ext (P.cm g k.1 hk.2) (by simp))
    (fun k hk => ⟨p k.1, P.k2 _ (mem_KA'.1 hk).1, (StandardMaximalCompactAdelic K n).mul_mem hk ((StandardMaximalCompactAdelic K n).inv_mem (mem_KA'.2 ⟨P.k1 _ (P.k2 _ (mem_KA'.1 hk).1),
      one_mem _⟩)), by simp [P.pj]⟩) ⟨φ.1, h1, fun e => h0 (Subtype.ext e)⟩ (irrGK_range_coefficient A hχ a0) hs gk).1 m
theorem exists_decomposition_commuting_complexPlace (w : CP K) (g : G K n) : ∃ c g₀, g = c * jC w g₀ ∧ ∀ a, c * jC w a = jC w a * c := by
  have P := plC (K := K) (n := n) w
  set j0 := (MonoidHom.inr (RP K → GL (Fin n) ℝ) (CP K → GL (Fin n) ℂ)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)
  have hj : ∀ a, jC w a = ((j0 a, 1) : G K n) := fun a => rfl
  refine ⟨g * (jC w (g.1.2 w))⁻¹, g.1.2 w, by rw [inv_mul_cancel_right], fun a => ?_⟩
  have hp : ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (g * (jC w (g.1.2 w))⁻¹).1 = 1 := by
    rw [hj, Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, P.pj]
    simp
  rw [hj]
  exact Prod.ext (P.cm a _ hp).symm (by simp [hj])
theorem continuous_complexPlaceInclusion_general (w : CP K) : Continuous (jC (ι := Fin n) (K := K) w) := continuous_complexPlaceEmbedding w
theorem sphW {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) (hM : MaassInf π e u₁ u₂) (D : Dat π)
    (h : D.s.re = 0) (w : CP K) : ∃ A : URep (GL (Fin 2) ℂ), HasSphericalVector A (ωs u₁ u₂) ∧ BoundedIntertwiners A (ur (tE D h)) (jC w) ≠ ⊥ := by
  obtain ⟨P, le, gk, m⟩ := hM.2 w
  obtain ⟨A, a, a0, hA, T, hT, h0⟩ := exists_arch_unitary_hom_ne_bot_and_maps (plC w) D h gk m
  refine ⟨A, spherical_complexPlace hu A a0 (le.trans ?_) gk hT h0, hA⟩
  exact (Submodule.span_le.2 fun f hf => hf)
theorem mvF {π : Cusp K (Fin 2)} (D : Dat π) (h : D.s.re = 0) (w : CP K) {A : URep (GL (Fin 2) ℂ)} {ω : GL (Fin 2) ℂ → ℂ}
    (S : HasSphericalVector A ω) (hA : BoundedIntertwiners A (ur (tE D h)) (jC w) ≠ ⊥) {φ : G K 2 → ℂ} (hφ : φ ∈ π.1)
    (hK : ∀ k ∈ MaximalCompactGL ℂ 2, ∀ g, φ (g * jC w k) = φ g) (g : G K 2) (h' : GL (Fin 2) ℂ) :
    ∫ k : MaximalCompactGL ℂ 2, φ (g * jC w (k.1 * h')) ∂hm _ = ω h' * φ g := by
  have := maximalCompact_prob
  set E := tE D h
  have mv := (mvE E (jC w) (continuous_complexPlaceEmbedding w) (exists_decomposition_commuting_complexPlace w) S hA).1
  have eq : ∀ x (ψ : π.1), D.i ⟨rt x ψ.1, π.rinv x _ ψ.2⟩ = E.ρ x (D.i ψ) := fun x ψ => D.eqv x ψ
  have fix : ∀ k ∈ MaximalCompactGL ℂ 2, E.ρ (jC w k) (D.i ⟨φ, hφ⟩) = D.i ⟨φ, hφ⟩ := fun k hk => by
    rw [← eq]; congr 2; funext x; exact hK k hk x
  have pc : Continuous fun k : MaximalCompactGL ℂ 2 => (jC w (k.1 * h') : G K 2) := (continuous_complexPlaceEmbedding w).comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨ψ, e1, e2⟩ := D.conv (MaximalCompactGL ℂ 2) (hm _) (fun k => jC w (k.1 * h')) pc (fun _ => 1) continuous_const ⟨φ, hφ⟩
  have e3 : D.i ψ = D.i (ω h' • ⟨φ, hφ⟩) := by
    rw [e2, map_smul, ← mv _ fix h', eKj_ap]
    refine integral_congr_ae (.of_forall fun k => ?_)
    show (1 * Complex.exp (D.s * ↑(tG (jC w (k.1 * h'))))) • D.E.ρ (jC w (k.1 * h')) (D.i ⟨φ, hφ⟩) =
      E.ρ (jC w k.1) (E.ρ (jC w h') (D.i ⟨φ, hφ⟩))
    rw [← rep_mul_apply_complex E, ← map_mul, one_mul]; rfl
  have := congrFun (congrArg Subtype.val (D.inj e3)) g
  rw [e1] at this
  simpa using this
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def complexPlaceEmbedding₂ (w : CP K) : GL (Fin n) ℂ →* ArchimedeanGL₃ K n :=
  (MonoidHom.inr (RP K → GL (Fin n) ℝ) (CP K → GL (Fin n) ℂ)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)
theorem complexPlaceInclusion_eq_arch (w : CP K) (a : GL (Fin n) ℂ) : (jC w a : G K n) = (complexPlaceEmbedding₂ w a, 1) := rfl
theorem continuous_archComplexPlaceInclusion (w : CP K) : Continuous (complexPlaceEmbedding₂ (K := K) (n := n) w) := continuous_fst.comp (continuous_complexPlaceEmbedding w)
def maximalCompactAverage (w : CP K) : Op K n := fun F g => ∫ k : MaximalCompactGL ℂ n, F (g * complexPlaceEmbedding₂ w k.1) ∂hm _
theorem lift_maximalCompactAverage (w : CP K) (φ : G K n → ℂ) : lift (maximalCompactAverage w) φ = fun g => ∫ k : MaximalCompactGL ℂ n, φ (g * jC w k.1) ∂hm _ := by
  funext g; simp only [lift, maximalCompactAverage]; congr 1; funext k; congr 1; ext <;> simp [complexPlaceInclusion_eq_arch]
theorem isProbabilityMeasure_haar_unitaryGroup : IsProbabilityMeasure (hm (MaximalCompactGL ℂ n)) := LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm _
theorem family_rightTranslate_maximalCompact (w : CP K) {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : Fam (hm (MaximalCompactGL ℂ n)) fun k : MaximalCompactGL ℂ n => SymplecticTransfer.rt (jC w k.1) φ := by
  have := isProbabilityMeasure_haar_unitaryGroup (n := n)
  have jc : Continuous fun k : MaximalCompactGL ℂ n => (jC w k.1 : G K n) := (continuous_complexPlaceEmbedding w).comp continuous_subtype_val
  obtain ⟨U, hU, hf⟩ := h.lev
  refine ⟨?_, fun k => ?_, fun k => smoothFunction_rightTranslate h.sm _, ⟨U, hU, fun k => ?_⟩, fun k => ?_⟩
  · exact h.cont.comp (continuous_snd.mul (jc.comp continuous_fst))
  · rw [rightTranslate_eq_one_mul]; exact isBoundedCuspidal_rightTranslate h.toCu 1 _
  · rw [rightTranslate_eq_one_mul]; exact fix_archimedean_rightTranslate hf 1 (complexPlaceEmbedding₂ w k.1)
  · obtain ⟨B, hB⟩ := h.bd k
    have c : Continuous fun y : MaximalCompactGL ℂ n => ‖rI (complexPlaceEmbedding₂ (K := K) w y.1)⁻¹‖ * ‖rI (complexPlaceEmbedding₂ (K := K) w y.1)‖ := by
      have r : Continuous (rI (K := K) (n := n)) := isEmbedding_rI.continuous
      exact ((r.comp ((continuous_archComplexPlaceInclusion w).comp continuous_subtype_val).inv).norm).mul ((r.comp ((continuous_archComplexPlaceInclusion w).comp continuous_subtype_val)).norm)
    obtain ⟨C₀, hC₀⟩ := (isCompact_univ (X := MaximalCompactGL ℂ n)).exists_bound_of_continuousOn c.continuousOn
    refine ⟨fun _ => B * (max 1 C₀) ^ k, integrable_const _, fun y => ?_⟩
    refine RightDerivativesBounded.mono (rightDerivativesBounded_rightTranslate h.sm hB (complexPlaceEmbedding₂ w y.1)) le_rfl ?_
    have := RightDerivativesBounded.nn hB
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl ?_) k) this
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC₀ y (mem_univ _))
theorem goodOp_maximalCompactAverage (w : CP K) : GoodOp (maximalCompactAverage (K := K) (n := n) w) where
  hom c F := by funext g; simp only [maximalCompactAverage, Pi.smul_apply, smul_eq_mul]; exact integral_const_mul _ _
  sc φ h := by rw [lift_maximalCompactAverage]; exact (family_rightTranslate_maximalCompact w h).sc
  mem π hu φ hφ h := by rw [lift_maximalCompactAverage]; exact (family_rightTranslate_maximalCompact w h).mem π fun k => π.rinv _ _ hφ
  wk χ k φ hχ h := by
    rw [lift_maximalCompactAverage, lift_maximalCompactAverage]; funext g
    have e := (family_rightTranslate_maximalCompact w h).wk hχ k g
    simp only [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂] at e
    exact e
theorem fac_op {b : Bool} {π : Cusp K (Fin n)} (hu : π.Unitary) {w : ArchimedeanGL₃ K n → ℂ} {T : Op K n} (h : Fac b π w)
    (g : GoodOp T) : Fac b π (T w) := fun W a => by
  obtain ⟨φ, m, s, e⟩ := h W a
  refine ⟨lift T φ, g.mem π hu φ m s, g.sc φ s, ?_⟩
  rw [g.wk _ _ _ (RankinSelbergTheory.WhittakerModels.additiveCharacter_property b) s, e]
  funext x
  simp only [lift, pW]
  have : (fun y => w y * ∏ᶠ v, W v (Loc.cp v x.2)) = (∏ᶠ v, W v (Loc.cp v x.2)) • w := by
    funext y; simp [mul_comm]
  rw [this, g.hom]; simp [mul_comm]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem comm_of {n : ℕ} {w : CP K} {c : G K n} (hc : c.1.2 w = 1) (a : GL (Fin n) ℂ) : c * jC w a = jC w a * c :=
  Prod.ext ((plC w).cm a c.1 hc).symm (by simp [complexPlaceInclusion_eq_arch])
theorem complexPlaceInclusion_comm_of_ne {n : ℕ} {w w' : CP K} (h : w ≠ w') (a b : GL (Fin n) ℂ) : jC w a * jC w' b = jC w' b * jC w a := by
  refine comm_of ?_ b
  simp [complexPlaceInclusion_eq_arch, complexPlaceEmbedding₂, h]
def spS {n : ℕ} (S : Finset (CP K)) (g : G K n) : G K n := ((1, fun v => if v ∈ S then g.1.2 v else 1), 1)
def reS {n : ℕ} (S : Finset (CP K)) (g : G K n) : G K n := ((g.1.1, fun v => if v ∈ S then 1 else g.1.2 v), g.2)
theorem eq_supportedPart_mul_remainingPart {n : ℕ} (S : Finset (CP K)) (g : G K n) : g = spS S g * reS S g := by
  refine Prod.ext (Prod.ext (by simp [spS, reS]) (funext fun v => ?_)) (by simp [spS, reS])
  by_cases hv : v ∈ S <;> simp [spS, reS, hv]
def avL (l : List (CP K)) : Op K 2 := l.foldr (fun w T F => maximalCompactAverage w (T F)) id
theorem iteratedAverage_cons (w : CP K) (l : List (CP K)) (F) : avL (w :: l) F = maximalCompactAverage w (avL l F) := rfl
theorem goodOp_iteratedAverage (l : List (CP K)) : GoodOp (avL (K := K) l) := by
  induction l with
  | nil => exact ⟨fun c w => rfl, fun φ h => h, fun π hu φ hφ h => hφ, fun χ k φ hχ h => rfl⟩
  | cons w l ih => show GoodOp fun F => maximalCompactAverage w (avL l F); exact RankinSelbergTheory.S1.GoodOp.comp (goodOp_maximalCompactAverage w) ih
section E
variable {π : Cusp K (Fin 2)} (D : Dat π) (h : D.s.re = 0)
def IteratedCompactAverage (l : List (CP K)) : (tE D h).E →L[ℂ] (tE D h).E :=
  l.foldr (fun w Q => eKj (tE D h) (jC w) (continuous_complexPlaceEmbedding w) ∘L Q) (ContinuousLinearMap.id ℂ _)
theorem iteratedCompactAverage_cons (w : CP K) (l : List (CP K)) : IteratedCompactAverage D h (w :: l) = eKj (tE D h) (jC w) (continuous_complexPlaceEmbedding w) ∘L IteratedCompactAverage D h l := rfl
theorem iteratedCompactAverage_comm (l : List (CP K)) {c : G K 2} (hc : ∀ w ∈ l, c.1.2 w = 1) (z) :
    IteratedCompactAverage D h l ((tE D h).ρ c z) = (tE D h).ρ c (IteratedCompactAverage D h l z) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [iteratedCompactAverage_cons, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ih fun w' m => hc w' (List.mem_cons_of_mem _ m), eKj_comm _ _ _ (comm_of (hc w (List.mem_cons_self ..)))]
theorem embed_lift_maximalCompactAverage (w : CP K) {ψ : G K 2 → ℂ} (hψ : ψ ∈ π.1) (hmem : lift (maximalCompactAverage w) ψ ∈ π.1) :
    D.i ⟨lift (maximalCompactAverage w) ψ, hmem⟩ = eKj (tE D h) (jC w) (continuous_complexPlaceEmbedding w) (D.i ⟨ψ, hψ⟩) := by
  have := isProbabilityMeasure_haar_unitaryGroup (n := 2)
  have pc : Continuous fun k : MaximalCompactGL ℂ 2 => (jC w k.1 : G K 2) := (continuous_complexPlaceEmbedding w).comp continuous_subtype_val
  obtain ⟨χ, e1, e2⟩ := D.conv (MaximalCompactGL ℂ 2) (hm _) (fun k => jC w k.1) pc (fun _ => 1) continuous_const ⟨ψ, hψ⟩
  have : (⟨lift (maximalCompactAverage w) ψ, hmem⟩ : π.1) = χ := Subtype.ext (by show lift (maximalCompactAverage w) ψ = _; rw [e1, lift_maximalCompactAverage]; simp)
  rw [this, e2, eKj_ap]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [one_mul]; rfl
end E
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K] {π : Cusp K (Fin 2)} (D : Dat π) (h : D.s.re = 0)
theorem embed_lift_iteratedAverage (hu : π.Unitary) (l : List (CP K)) {ψ : G K 2 → ℂ} (hψ : ψ ∈ π.1) (hs : IsSmoothBoundedCuspidal ψ) :
    D.i ⟨lift (avL l) ψ, (goodOp_iteratedAverage l).mem π hu ψ hψ hs⟩ = IteratedCompactAverage D h l (D.i ⟨ψ, hψ⟩) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have m := (goodOp_iteratedAverage l).mem π hu ψ hψ hs
    have e : lift (avL (w :: l)) ψ = lift (maximalCompactAverage w) (lift (avL l) ψ) := rfl
    have : (⟨lift (avL (w :: l)) ψ, (goodOp_iteratedAverage (w :: l)).mem π hu ψ hψ hs⟩ : π.1) =
        ⟨lift (maximalCompactAverage w) (lift (avL l) ψ), e ▸ (goodOp_iteratedAverage (w :: l)).mem π hu ψ hψ hs⟩ := Subtype.ext e
    rw [this, embed_lift_maximalCompactAverage D h w m, ih, iteratedCompactAverage_cons]; rfl
theorem exists_QL_ne_zero (hne : ∀ w : CP K, ∃ y, eKj (tE D h) (jC w) (continuous_complexPlaceEmbedding w) y ≠ 0) (l : List (CP K)) (hl : l.Nodup) :
    ∃ z, IteratedCompactAverage D h l z ≠ 0 := by
  set E := tE D h
  induction l with
  | nil =>
    have := E.nontriv
    obtain ⟨z, hz⟩ := exists_ne (0 : E.E)
    exact ⟨z, hz⟩
  | cons w l ih =>
    obtain ⟨z, hz⟩ := ih (List.nodup_cons.1 hl).2
    have wl : w ∉ l := (List.nodup_cons.1 hl).1
    by_contra! hc
    obtain ⟨y, hy⟩ := hne w
    set ew := eKj E (jC w) (continuous_complexPlaceEmbedding w)
    set W : Submodule ℂ E.E := { carrier := {x | ∀ g, ew (E.ρ g x) = 0}
                                 add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
                                 zero_mem' := fun g => by rw [map_zero, map_zero]
                                 smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set E.E) := by
      have : (W : Set E.E) = ⋂ g, {x | ew (E.ρ g x) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq (ew.continuous.comp (E.ρ g).continuous) continuous_const
    have mem : IteratedCompactAverage D h l z ∈ W := fun g => by
      set S := l.toFinset
      rw [eq_supportedPart_mul_remainingPart S g, rep_mul_apply_complex, ← iteratedCompactAverage_comm D h l (c := reS S g) (fun w' m => by have : w' ∈ S := List.mem_toFinset.2 m; simp [reS, this])]
      have c2 : ∀ a, spS S g * jC w a = jC w a * spS S g := comm_of (by have : w ∉ S := fun m => wl (List.mem_toFinset.1 m); simp [spS, this])
      rw [show ew = eKj E (jC w) (continuous_complexPlaceEmbedding w) from rfl, eKj_comm E _ _ c2]
      have := hc ((E.ρ (reS S g)) z)
      rw [iteratedCompactAverage_cons, ContinuousLinearMap.comp_apply] at this
      rw [this, map_zero]
    rcases E.irr W cl (fun g x hx g' => by show ew (E.ρ g' (E.ρ g x)) = 0; rw [← rep_mul_apply_complex]; exact hx _) with e | e
    · have : IteratedCompactAverage D h l z ∈ W := mem; rw [e] at this; exact hz this
    · have := (e ▸ Submodule.mem_top : y ∈ W) 1
      rw [map_one] at this; exact hy this
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K]
theorem jI_mul_comm_of_ne {n : ℕ} {v w : CP K} (h : v ≠ w) (a b : GL (Fin n) ℂ) : complexPlaceEmbedding₂ v a * complexPlaceEmbedding₂ w b = complexPlaceEmbedding₂ w b * complexPlaceEmbedding₂ v a := by
  have := complexPlaceInclusion_comm_of_ne (K := K) (n := n) h a b
  simpa [complexPlaceInclusion_eq_arch] using congrArg Prod.fst this
theorem iteratedAverage_left_equivariant (l : List (CP K)) (F : ArchimedeanGL₃ K 2 → ℂ) (u g : ArchimedeanGL₃ K 2) (c : ℂ) (hF : ∀ y, F (u * y) = c * F y) :
    avL l F (u * g) = c * avL l F g := by
  induction l generalizing g with
  | nil => exact hF g
  | cons w l ih =>
    simp only [iteratedAverage_cons, maximalCompactAverage, mul_assoc]
    simp_rw [ih, integral_const_mul]
theorem rightTranslateOperator_left_equivariant (x : ArchimedeanGL₃ K 2) (F : ArchimedeanGL₃ K 2 → ℂ) (u : ArchimedeanGL₃ K 2) (c : ℂ) (hF : ∀ y, F (u * y) = c * F y) (g : ArchimedeanGL₃ K 2) :
    rtO x F (u * g) = c * rtO x F g := by simp only [rtO, mul_assoc, hF]
theorem iteratedAverage_mul_maximalCompact (l : List (CP K)) (F : ArchimedeanGL₃ K 2 → ℂ) {v : CP K} (hv : v ∈ l) {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) (x : ArchimedeanGL₃ K 2) :
    avL l F (x * complexPlaceEmbedding₂ v k) = avL l F x := by
  have := LocalHarmonicAnalysis.Lr.hm_isHaarMeasure (MaximalCompactGL ℂ 2)
  induction l generalizing x with
  | nil => simp at hv
  | cons w l ih =>
    simp only [iteratedAverage_cons, maximalCompactAverage]
    by_cases e : v = w
    · subst e
      have : ∀ k' : MaximalCompactGL ℂ 2, avL l F (x * complexPlaceEmbedding₂ v k * complexPlaceEmbedding₂ v k'.1) = avL l F (x * complexPlaceEmbedding₂ v (⟨k, hk⟩ * k' : MaximalCompactGL ℂ 2).1) := fun k' => by
        rw [Subgroup.coe_mul, map_mul, mul_assoc]
      simp_rw [this]
      exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℂ 2 => avL l F (x * complexPlaceEmbedding₂ v k'.1)) (⟨k, hk⟩ : MaximalCompactGL ℂ 2)
    · have hl : v ∈ l := (List.mem_cons.1 hv).resolve_left e
      have : ∀ k' : MaximalCompactGL ℂ 2, avL l F (x * complexPlaceEmbedding₂ v k * complexPlaceEmbedding₂ w k'.1) = avL l F (x * complexPlaceEmbedding₂ w k'.1) := fun k' => by
        rw [mul_assoc, jI_mul_comm_of_ne e, ← mul_assoc, ih hl]
      simp_rw [this]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K]
theorem lift_pureWhittaker {n : ℕ} {T : Op K n} (g : GoodOp T) (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ) :
    lift T (pW w W) = pW (T w) W := by
  funext x
  simp only [lift, pW]
  have : (fun y => w y * ∏ᶠ v, W v (Loc.cp v x.2)) = (∏ᶠ v, W v (Loc.cp v x.2)) • w := by
    funext y; simp [mul_comm]
  rw [this, g.hom]; simp [mul_comm]
theorem pW_inl_of_apply_one {n : ℕ} (w : ArchimedeanGL₃ K n → ℂ) {W : ∀ v : Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ} (W1 : ∀ v, W v 1 = 1) (x : ArchimedeanGL₃ K n) :
    pW w W (x, 1) = w x := by
  simp [pW, map_one, W1]
theorem partialWhittakerCoefficient_const_mul {n : ℕ} (χ : AddChar (FlathNumberField.AdeleRingProduct K) ℂ) (c : ℂ) (φ : G K n → ℂ) (g : G K n) :
    PartialWhittakerCoefficient χ 1 (fun g => c * φ g) g = c * PartialWhittakerCoefficient χ 1 φ g := by
  simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]
structure SphericalWhittakerFunction (π : Cusp K (Fin 2)) (ω : GL (Fin 2) ℂ → ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop where
  ne : w ≠ 0
  fac : Fac false π w
  cont : Continuous w
  eqv : ∀ u, IsArchimedeanUnitriangular u → ∀ g, w (u * g) = cb false u * w g
  fix : ∀ v : CP K, ∀ k ∈ MaximalCompactGL ℂ 2, ∀ x, w (x * complexPlaceEmbedding₂ v k) = w x
  mv : ∀ (v : CP K) h x, ∫ k : MaximalCompactGL ℂ 2, w (x * complexPlaceEmbedding₂ v (k.1 * h)) ∂hm _ = ω h * w x
  wk : ∃ φ, IsSmoothBoundedCuspidal φ ∧ ∀ x, w x = PartialWhittakerCoefficient (χb K false) 1 φ (x, 1)
theorem exW (F : FacEx) {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} (hu : π.Unitary) (hM : MaassInf π e u₁ u₂)
    (hμ : |(u₁ - u₂).re| < 1) (hW : ∃ W₀, Adm false π W₀ ∧ ∀ v, W₀ v 1 = 1) : ∃ w, SphericalWhittakerFunction π (ωs u₁ u₂) w := by
  obtain ⟨-, -, w₀, w₀c, w₀1, w₀N, hw₀⟩ := F K 2 π false two_pos hu
  have F₀ := hw₀ π hu (same_self π)
  obtain ⟨W₀, hW₀, W1⟩ := hW
  obtain ⟨φ₀, m₀, s₀, e₀⟩ := F₀ W₀ hW₀
  obtain ⟨D, h, -, -⟩ := exists_archimedeanWhittakerModel two_pos hu false (Measure.haar)
  set E := tE D h
  have hne : ∀ v : CP K, ∃ y, eKj E (jC v) (continuous_complexPlaceEmbedding v) y ≠ 0 := fun v => by
    obtain ⟨A, S, hA⟩ := sphW hμ hM D h v
    obtain ⟨y, y0, hy⟩ := (mvE E (jC v) (continuous_complexPlaceEmbedding v) (exists_decomposition_commuting_complexPlace v) S hA).2
    exact ⟨y, by rwa [eKj_of_fix E _ _ hy]⟩
  set l := (Finset.univ : Finset (CP K)).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have ml : ∀ v, v ∈ l := fun v => Finset.mem_toList.2 (Finset.mem_univ v)
  set T : ArchimedeanGL₃ K 2 → Op K 2 := fun x F => avL l (rtO x F)
  have gT : ∀ x, GoodOp (T x) := fun x => RankinSelbergTheory.S1.GoodOp.comp (goodOp_iteratedAverage l) (goodOp_rightTranslate x)
  have eqi : ∀ x (ψ : π.1), D.i ⟨rt x ψ.1, π.rinv x _ ψ.2⟩ = E.ρ x (D.i ψ) := fun x ψ => D.eqv x ψ
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x w₀ ≠ 0 := by
    by_contra! hc
    obtain ⟨z, hz⟩ := exists_QL_ne_zero D h hne l nd
    have key : ∀ g : G K 2, IteratedCompactAverage D h l (E.ρ g (D.i ⟨φ₀, m₀⟩)) = 0 := fun g => by
      set ψ := SymplecticTransfer.rt ((1, g.2) : G K 2) φ₀
      have mψ : ψ ∈ π.1 := π.rinv _ _ m₀
      have sψ : IsSmoothBoundedCuspidal ψ := (RankinSelbergTheory.L2.inv K 2 φ₀ s₀).2.2.1 _
      have mψ' := (goodOp_rightTranslate (K := K) g.1).mem π hu ψ mψ sψ
      have sψ' := (goodOp_rightTranslate (K := K) g.1).sc ψ sψ
      have z0 : lift (T g.1) ψ = 0 := by
        refine eq_zero_of_WK_eq_zero two_pos (additiveCharacter_property false) ((gT g.1).mem π hu ψ mψ sψ) fun g' => ?_
        rw [(gT g.1).wk _ _ _ (additiveCharacter_property false) sψ]
        have : PartialWhittakerCoefficient (χb K false) 1 ψ = fun g'' => pW w₀ W₀ (g'' * (1, g.2)) := by
          funext g''; rw [show ψ = SymplecticTransfer.rt ((1, g.2) : G K 2) φ₀ from rfl, partialWhittakerCoefficient_rightTranslate₂, e₀]
        rw [this]
        have e3 : (fun g'' : G K 2 => pW w₀ W₀ (g'' * (1, g.2))) = SymplecticTransfer.rt ((1, g.2) : G K 2) (pW w₀ W₀) := rfl
        have e4 : lift (T g.1) (pW w₀ W₀) = 0 := by rw [lift_pureWhittaker (gT g.1), hc g.1]; funext y; simp [pW]
        have e5 : lift (T g.1) (SymplecticTransfer.rt ((1, g.2) : G K 2) (pW w₀ W₀)) = SymplecticTransfer.rt ((1, g.2) : G K 2) (lift (T g.1) (pW w₀ W₀)) := by
          funext y; simp only [lift, SymplecticTransfer.rt, Prod.fst_mul, Prod.snd_mul, mul_one]; congr 1; funext y'; congr 1; ext <;> simp
        rw [e3, e5, e4]; rfl
      have i1 := embed_lift_iteratedAverage D h hu l mψ' sψ'
      have i2 : D.i ⟨lift (rtO g.1) ψ, mψ'⟩ = E.ρ (g.1, 1) (D.i ⟨ψ, mψ⟩) := by
        rw [← eqi]; congr 2; exact lift_rightTranslate g.1 ψ
      have i3 : D.i ⟨ψ, mψ⟩ = E.ρ (1, g.2) (D.i ⟨φ₀, m₀⟩) := eqi _ ⟨φ₀, m₀⟩
      have i4 : (⟨lift (avL l) (lift (rtO g.1) ψ), (goodOp_iteratedAverage l).mem π hu _ mψ' sψ'⟩ : π.1) = 0 :=
        Subtype.ext (show lift (T g.1) ψ = 0 from z0)
      rw [i4, map_zero, i2, i3, ← rep_mul_apply_complex] at i1
      rw [show g = (g.1, 1) * (1, g.2) by ext <;> simp]
      exact i1.symm
    set W : Submodule ℂ E.E := { carrier := {x | ∀ g, IteratedCompactAverage D h l (E.ρ g x) = 0}
                                 add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
                                 zero_mem' := fun g => by rw [map_zero, map_zero]
                                 smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set E.E) := by
      have : (W : Set E.E) = ⋂ g, {x | IteratedCompactAverage D h l (E.ρ g x) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq ((IteratedCompactAverage D h l).continuous.comp (E.ρ g).continuous) continuous_const
    have φ0 : D.i ⟨φ₀, m₀⟩ ≠ 0 := fun e => by
      have : (⟨φ₀, m₀⟩ : π.1) = 0 := D.inj (by rw [e, map_zero])
      have c1 := congrFun e₀ 1
      rw [show φ₀ = 0 from congrArg Subtype.val this] at c1
      have : PartialWhittakerCoefficient (χb K false) 1 (0 : G K 2 → ℂ) 1 = 0 := by simp [PartialWhittakerCoefficient]
      rw [this, show (1 : G K 2) = ((1 : ArchimedeanGL₃ K 2), (1 : GF K 2)) from rfl, pW_inl_of_apply_one w₀ W1, w₀1] at c1
      exact one_ne_zero c1.symm
    rcases E.irr W cl (fun g x hx g' => by show IteratedCompactAverage D h l (E.ρ g' (E.ρ g x)) = 0; rw [← rep_mul_apply_complex]; exact hx _) with e | e
    · have : D.i ⟨φ₀, m₀⟩ ∈ W := key; rw [e] at this; exact φ0 this
    · have := (e ▸ Submodule.mem_top : z ∈ W) 1
      rw [map_one] at this; exact hz this
  set w := T x₀ w₀
  set φ₁ := lift (T x₀) φ₀
  have m₁ : φ₁ ∈ π.1 := (gT x₀).mem π hu φ₀ m₀ s₀
  have s₁ : IsSmoothBoundedCuspidal φ₁ := (gT x₀).sc φ₀ s₀
  have e₁ : PartialWhittakerCoefficient (χb K false) 1 φ₁ = pW w W₀ := by rw [(gT x₀).wk _ _ _ (additiveCharacter_property false) s₀, e₀, lift_pureWhittaker (gT x₀)]
  have ww : ∀ x, w x = PartialWhittakerCoefficient (χb K false) 1 φ₁ (x, 1) := fun x => by rw [e₁, pW_inl_of_apply_one w W1]
  have fix₁ : ∀ v : CP K, ∀ k ∈ MaximalCompactGL ℂ 2, ∀ g, φ₁ (g * jC v k) = φ₁ g := fun v k hk g => by
    simp only [φ₁, lift, T, Prod.fst_mul, Prod.snd_mul, complexPlaceInclusion_eq_arch, mul_one]
    exact iteratedAverage_mul_maximalCompact l _ (ml v) hk g.1
  refine ⟨w, ⟨hx₀, fac_op (T := T x₀) hu F₀ (gT x₀), ?_, fun u hu' g => ?_, fun v k hk x => iteratedAverage_mul_maximalCompact l _ (ml v) hk x, fun v h' x => ?_,
    φ₁, s₁, ww⟩⟩
  · have c := (continuous_partialWhittakerCoefficient (additiveCharacter_property false) s₁.cont 1).comp (continuous_id.prodMk (continuous_const (y := (1 : GF K 2))))
    exact c.congr fun x => (ww x).symm
  · exact iteratedAverage_left_equivariant l _ u g _ (rightTranslateOperator_left_equivariant x₀ w₀ u _ (w₀N u hu'))
  ·
    set T' : Op K 2 := fun F => maximalCompactAverage v (rtO (complexPlaceEmbedding₂ v h') F)
    have gT' : GoodOp T' := RankinSelbergTheory.S1.GoodOp.comp (goodOp_maximalCompactAverage v) (goodOp_rightTranslate _)
    have l1 : lift T' φ₁ = fun g => ωs u₁ u₂ h' * φ₁ g := by
      funext g
      obtain ⟨A, S, hA⟩ := sphW hμ hM D h v
      rw [← mvF D h v S hA m₁ (fix₁ v) g h']
      simp only [T', lift, maximalCompactAverage, rtO]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only
      congr 1; ext <;> simp [complexPlaceInclusion_eq_arch, mul_assoc]
    have l2 := congrFun (gT'.wk (χb K false) 1 φ₁ (additiveCharacter_property false) s₁) ((x, 1) : G K 2)
    rw [l1, partialWhittakerCoefficient_const_mul, e₁] at l2
    rw [pW_inl_of_apply_one w W1] at l2
    rw [l2]
    simp only [lift, T', maximalCompactAverage, rtO, pW_inl_of_apply_one w W1]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [map_mul, mul_assoc]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem comm_archComplexPlaceInclusion {v : CP K} {x : ArchimedeanGL₃ K 2} (hx : x.2 v = 1) (a : GL (Fin 2) ℂ) : x * complexPlaceEmbedding₂ v a = complexPlaceEmbedding₂ v a * x :=
  ((plC (K := K) (n := 2) v).cm a x hx).symm
theorem cB_ch2_dd_self (u₁ u₂ : ℂ) {s : ℝ} (hs : 0 < s) :
    AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (ch2 u₁ u₂) (dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne')) = (s : ℂ) ^ (2 * (u₁ + u₂)) := by
  have tr : (dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne')).val.BlockTriangular id := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [dd]
  rw [borelCharacter_unramified_complex _ _ tr]
  simp only [dd, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hs.ne')]; congr 1; ring
theorem whittaker_mul_posScalar_complexPlace {π : Cusp K (Fin 2)} {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : SphericalWhittakerFunction π (ωs u₁ u₂) w) (v : CP K) (x : ArchimedeanGL₃ K 2)
    {s : ℝ} (hs : 0 < s) :
    w (x * complexPlaceEmbedding₂ v (dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne'))) = (s : ℂ) ^ (2 * (u₁ + u₂)) * w x := by
  have := maximalCompact_prob
  set D := dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne')
  have cm : ∀ k : GL (Fin 2) ℂ, k * D = D * k := fun k => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have h1 := W.mv v D x
  have e : ∀ k : MaximalCompactGL ℂ 2, w (x * complexPlaceEmbedding₂ v (k.1 * D)) = w (x * complexPlaceEmbedding₂ v D) := fun k => by
    rw [cm, map_mul, ← mul_assoc, W.fix v k.1 k.2]
  simp_rw [e] at h1
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [h1]
  congr 1
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_one u₁ u₂
  rw [ωs, UnitaryAverage]
  have e2 : ∀ k : MaximalCompactGL ℂ 2, vs u₁ u₂ (k.1 * D) = (s : ℂ) ^ (2 * (u₁ + u₂)) := fun k => by
    rw [cm, hv _ _ (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [D, dd]), v1 _ k.2, mul_one, cB_ch2_dd_self u₁ u₂ hs]
  simp_rw [e2]; simp
theorem superdiagonalSum_one_fin_two {A : Type} [CommRing A] : supA (1 : Matrix (Fin 2) (Fin 2) A) = 0 := by
  simp [supA, Fin.sum_univ_two, Matrix.one_apply]
theorem supA_upperUnipotent (η : ℂ) : supA (upperUnipotentComplex η).val = η := by
  simp [supA, upperUnipotentComplex, Fin.sum_univ_two]
theorem upperUnipotent_complexPlace_mem_unipotent (v : CP K) (η : ℂ) : IsArchimedeanUnitriangular (complexPlaceEmbedding₂ (K := K) v (upperUnipotentComplex η)) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simp [complexPlaceEmbedding₂]; exact UniT.one
  · by_cases e : w = v
    · subst e; simp [complexPlaceEmbedding₂]
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [upperUnipotentComplex]
    · simp [complexPlaceEmbedding₂, e]; exact UniT.one
theorem cb_false_jI (v : CP K) (η : ℂ) : cb false (complexPlaceEmbedding₂ (K := K) v (upperUnipotentComplex η)) = Complex.exp (-(4 * Real.pi * η.re * Complex.I)) := by
  have s1 : ∑ w : AutomorphicRepresentationsGL.RP K, supA (((complexPlaceEmbedding₂ (K := K) v (upperUnipotentComplex η)).1 w).val) = 0 := by
    simp [complexPlaceEmbedding₂, superdiagonalSum_one_fin_two]
  have s2 : ∑ w : CP K, 2 * (supA (((complexPlaceEmbedding₂ (K := K) v (upperUnipotentComplex η)).2 w).val)).re = 2 * η.re := by
    rw [Finset.sum_eq_single v (fun w _ e => by simp [complexPlaceEmbedding₂, e, superdiagonalSum_one_fin_two]) (by simp)]
    simp [complexPlaceEmbedding₂, supA_upperUnipotent]
  simp only [cb, if_false, genericUnipotentCharacter, s1, s2, zero_add, Circle.coe_exp, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]; ring
theorem normSq_det_K {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) : ‖k.val.det‖ = 1 := by
  have := LocalHarmonicAnalysis.Lr.A.det_K ⟨k, hk⟩
  rw [← coe_nnnorm, this]; rfl
theorem whittaker_apply_diagonal_mul {π : Cusp K (Fin 2)} {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : SphericalWhittakerFunction π (ωs u₁ u₂) w) (v : CP K) {x₀ : ArchimedeanGL₃ K 2}
    (hx : x₀.2 v = 1) {ρ : ℝ} (hρ : 0 < ρ) (g : GL (Fin 2) ℂ) (hg : ‖g.val.det‖ = 1) :
    w (x₀ * complexPlaceEmbedding₂ v (dd ρ 1 (Complex.ofReal_ne_zero.2 hρ.ne') one_ne_zero * g)) =
      Complex.exp (-(4 * Real.pi * (ρ * (NN g / RR g)).re * Complex.I)) * ((RR g : ℝ) : ℂ) ^ (u₁ + u₂) *
        w (x₀ * complexPlaceEmbedding₂ v (dd (ρ / RR g : ℝ) 1 (Complex.ofReal_ne_zero.2 (div_pos hρ (iwasawaRadius_pos_complex g)).ne') one_ne_zero)) := by
  set r : ℝ := Real.sqrt (RR g)
  have r0 : 0 < r := Real.sqrt_pos.2 (iwasawaRadius_pos_complex g)
  set D := g.val.det
  have D0 : D ≠ 0 := g.det_ne_zero
  have hD : (dd D 1 D0 one_ne_zero) ∈ MaximalCompactGL ℂ 2 := by
    rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
    have : conj D * D = 1 := by rw [Complex.conj_mul', hg]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, this]
  have hR : (RR g : ℂ) = (r : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (iwasawaRadius_pos_complex g).le]
  have rc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
  have key : dd ρ 1 (Complex.ofReal_ne_zero.2 hρ.ne') one_ne_zero * bI g =
      upperUnipotentComplex (ρ * (NN g / RR g)) * dd (ρ / RR g : ℝ) 1 (Complex.ofReal_ne_zero.2 (div_pos hρ (iwasawaRadius_pos_complex g)).ne') one_ne_zero *
        dd r r rc rc * dd D 1 D0 one_ne_zero := by
    have e1 : ((Real.sqrt (RR g) : ℝ) : ℂ) = (r : ℂ) := rfl
    have e2 : g.val.det = D := rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [bI, upperUnipotentComplex, dd, Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;>
      first | rfl | (rw [hR]; field_simp; ring) | (rw [hR]; field_simp) | (field_simp; ring) | field_simp
  have kI := borelPart_inv_mul_mem_unitary g
  have eg : g = bI g * ((bI g)⁻¹ * g) := by group
  conv_lhs => rw [eg, ← mul_assoc, map_mul, ← mul_assoc, W.fix v _ kI, key, map_mul, map_mul, map_mul, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, comm_archComplexPlaceInclusion hx, W.fix v _ hD, mul_assoc, mul_assoc, W.eqv _ (upperUnipotent_complexPlace_mem_unipotent v _), ← mul_assoc,
    whittaker_mul_posScalar_complexPlace W v _ r0, cb_false_jI]
  rw [show ((r : ℝ) : ℂ) ^ (2 * (u₁ + u₂)) = ((RR g : ℝ) : ℂ) ^ (u₁ + u₂) from sqrt_cpow (iwasawaRadius_pos_complex g) _]
  ring
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem ex_ne (s : ℝ) : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
def WhittakerAlongDiagonal (w : ArchimedeanGL₃ K 2 → ℂ) (v : CP K) (x₀ : ArchimedeanGL₃ K 2) (s : ℝ) : ℂ := w (x₀ * complexPlaceEmbedding₂ v (dd (Real.exp s : ℂ) 1 (ex_ne s) one_ne_zero))
theorem rI_jI_eq (v : CP K) (a : GL (Fin 2) ℂ) :
    rI (complexPlaceEmbedding₂ (K := K) v a) = ((fun _ => 1), fun w => if w = v then a.val else 1) := by
  ext w <;> simp [rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, complexPlaceEmbedding₂, Pi.mulSingle_apply]
  split_ifs <;> simp
theorem contDiff_two_Gw {π : Cusp K (Fin 2)} {om : GL (Fin 2) ℂ → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : SphericalWhittakerFunction π om w) (v : CP K) (x₀ : ArchimedeanGL₃ K 2) :
    ContDiff ℝ 2 (WhittakerAlongDiagonal w v x₀) := by
  obtain ⟨φ, sc, hw⟩ := W.wk
  have hS : Sm (PartialWhittakerCoefficient (χb K false) 1 φ) := (sm_WK_and_sem_WK (additiveCharacter_property false) sc.cont sc.sm sc.bd 1).1
  set γ : ℝ → ArchimedeanMatrixAlgebra₂ K 2 := fun s => rI (complexPlaceEmbedding₂ v (dd (Real.exp s : ℂ) 1 (ex_ne s) one_ne_zero))
  have hγ : ContDiff ℝ ∞ γ := by
    have e : γ = fun s => ((fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)), fun w => if w = v then
        (Matrix.of ![![(Real.exp s : ℂ), 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ) else 1) := by
      funext s; rw [show γ s = rI (complexPlaceEmbedding₂ v (dd (Real.exp s : ℂ) 1 (ex_ne s) one_ne_zero)) from rfl, rI_jI_eq]; rfl
    rw [e]
    refine contDiff_const.prodMk (contDiff_pi.2 fun w => ?_)
    by_cases h : w = v
    · simp only [h, if_true]
      have e2 : (fun s : ℝ => (Matrix.of ![![(Real.exp s : ℂ), 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ)) =
          fun s => (Matrix.of ![![(0 : ℂ), 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ) +
            Real.exp s • (Matrix.of ![![(1 : ℂ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) := by
        funext s; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
      rw [e2]
      exact contDiff_const.add (Real.contDiff_exp.smul contDiff_const)
    · simp only [h, if_false]; exact contDiff_const
  have := (hS (x₀, 1)).comp_contDiff hγ (fun s => ⟨_, rfl⟩)
  have e : WhittakerAlongDiagonal w v x₀ = lc (PartialWhittakerCoefficient (χb K false) 1 φ) (x₀, 1) ∘ γ := by
    funext s; simp only [Function.comp, γ, localChart_matrixRealisation, WhittakerAlongDiagonal, hw]; congr 1; ext <;> simp
  rw [e]; exact this.of_le (RankinSelbergTheory.A1.le_inf 2)
theorem cpow_exp {R : ℝ} (hR : 0 < R) (z : ℂ) : ((R : ℝ) : ℂ) ^ z = Complex.exp (z * Real.log R) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hR.ne'), ← Complex.ofReal_log hR.le, mul_comm]
theorem norm_det_compact_mul_torus_eq_one {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) (t : ℝ) : ‖(k * hH t).val.det‖ = 1 := by
  rw [Units.val_mul, Matrix.det_mul, norm_mul, normSq_det_K hk]
  simp [hH, dd, Matrix.det_fin_two, Complex.norm_exp, ← Real.exp_add]
theorem vs_eq_exp_log_RR {u₁ u₂ : ℂ} (g : GL (Fin 2) ℂ) (hg : ‖g.val.det‖ = 1) :
    vs u₁ u₂ g = Complex.exp (-(1 + (u₁ - u₂)) * Real.log (RR g)) := by
  obtain ⟨-, hv, v1⟩ := sphericalVector_continuous_equivariant_one u₁ u₂
  have e : g = bI g * ((bI g)⁻¹ * g) := by group
  conv_lhs => rw [e, hv _ _ (bI_tri g), v1 _ (borelPart_inv_mul_mem_unitary g), mul_one, borelCharacter_unramified_complex _ _ (bI_tri g), bI_00, bI_11]
  have r0 : 0 < Real.sqrt (RR g) := Real.sqrt_pos.2 (iwasawaRadius_pos_complex g)
  rw [norm_div, hg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0, one_div, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg r0.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 r0.ne'),
    show -(2 * u₁ + 1) + (2 * u₂ - 1) = 2 * (-(1 + (u₁ - u₂))) by ring, sqrt_cpow (iwasawaRadius_pos_complex g), cpow_exp (iwasawaRadius_pos_complex g)]
theorem mvΓ {π : Cusp K (Fin 2)} {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : SphericalWhittakerFunction π (ωs u₁ u₂) w) (v : CP K) {x₀ : ArchimedeanGL₃ K 2}
    (hx : x₀.2 v = 1) (s₀ t : ℝ) :
    ∫ k : MaximalCompactGL ℂ 2, Γf (u₁ + u₂) (Real.exp s₀) s₀ (WhittakerAlongDiagonal w v x₀) (cc k.1 t) ∂hm _ =
      (∫ k : MaximalCompactGL ℂ 2, Γf (-(1 + (u₁ - u₂))) 0 0 (fun _ => 1) (cc k.1 t) ∂hm _) * WhittakerAlongDiagonal w v x₀ s₀ := by
  have hρ := Real.exp_pos s₀
  have h := W.mv v (hH t) (x₀ * complexPlaceEmbedding₂ v (dd (Real.exp s₀ : ℂ) 1 (ex_ne s₀) one_ne_zero))
  have e1 : ∀ k : MaximalCompactGL ℂ 2, w (x₀ * complexPlaceEmbedding₂ v (dd (Real.exp s₀ : ℂ) 1 (ex_ne s₀) one_ne_zero) * complexPlaceEmbedding₂ v (k.1 * hH t)) =
      Γf (u₁ + u₂) (Real.exp s₀) s₀ (WhittakerAlongDiagonal w v x₀) (cc k.1 t) := fun k => by
    rw [mul_assoc, ← map_mul, whittaker_apply_diagonal_mul W v hx hρ _ (norm_det_compact_mul_torus_eq_one k.2 t)]
    simp only [RR_mul_hH, unipotentCoordinate_mul_hyperbolicTorus]
    have R0 := Rk_pos k.1 t
    simp only [Γf, cc, WhittakerAlongDiagonal]
    rw [cpow_exp R0, ← Complex.exp_add]
    have e2 : Real.exp (s₀ - Real.log (ScaledBottomRowNormSq k.1 t)) = Real.exp s₀ / ScaledBottomRowNormSq k.1 t := by
      rw [Real.exp_sub, Real.exp_log R0]
    congr 1
    · congr 1
      rw [show ((Real.exp s₀ : ℝ) : ℂ) * (RowHermitianProductExp k.1 t / (ScaledBottomRowNormSq k.1 t : ℂ)) = ((Real.exp s₀ : ℝ) : ℂ) * (RowHermitianProductExp k.1 t / (ScaledBottomRowNormSq k.1 t : ℂ)) from rfl,
        Complex.re_ofReal_mul]
      push_cast; ring
    · congr 3; ext i j; fin_cases i <;> fin_cases j <;> simp [dd, e2, cc]
  simp_rw [e1] at h
  rw [h, ωs, UnitaryAverage]
  congr 1
  · refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [Γf, cc]
    rw [vs_eq_exp_log_RR _ (norm_det_compact_mul_torus_eq_one k.2 t), RR_mul_hH]
    simp
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
