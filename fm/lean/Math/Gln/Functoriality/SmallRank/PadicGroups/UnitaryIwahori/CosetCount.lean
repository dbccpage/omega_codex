import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.IwahoriSubgroup
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.IwasawaDecomposition
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
section
open NumberField Matrix MeasureTheory
open scoped Pointwise
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter doubleCosetVolume)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
theorem card_vol {H C : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (m : Measure H) [m.IsMulLeftInvariant] (A B : Subgroup H) (hB : MeasurableSet (B : Set H)) (hBA : B ≤ A)
    (D : Set C) (hD : D.Finite) (f : H → C) (s2 : ∀ c ∈ D, ∃ a ∈ A, f a = c) (s1 : ∀ a ∈ A, f a ∈ D)
    (s3 : ∀ a ∈ A, ∀ a' ∈ A, (f a = f a' ↔ a⁻¹ * a' ∈ B)) :
    (D.ncard : ENNReal) * m B = m A := by
  classical
  choose! r r1 r2 using s2
  have cov : (A : Set H) = ⋃ c ∈ hD.toFinset, r c • (B : Set H) := by
    ext a; constructor
    · intro ha
      refine Set.mem_iUnion₂.2 ⟨f a, by simpa using s1 a ha, Set.mem_smul_set.2 ⟨(r (f a))⁻¹ * a, ?_, by simp⟩⟩
      exact (s3 _ (r1 _ (s1 a ha)) _ ha).1 (r2 _ (s1 a ha))
    · intro h
      obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 h
      exact mul_mem (r1 c (by simpa using hc)) (hBA hb)
  have fb : ∀ c ∈ D, ∀ b ∈ B, f (r c * b) = c := fun c hc b hb => by
    exact ((s3 _ (r1 c hc) _ (mul_mem (r1 c hc) (hBA hb))).2 (by simpa using hb)).symm.trans (r2 c hc)
  rw [cov, measure_biUnion_finset]
  · simp only [measure_smul]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hD]
  · intro c hc c' hc' e
    refine Set.disjoint_left.2 fun x h h' => e ?_
    obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 h
    obtain ⟨b', hb', e'⟩ := Set.mem_smul_set.1 h'
    have := fb c (by simpa using hc) b hb
    have k := fb c' (by simpa using hc') b' hb'
    rw [smul_eq_mul] at e'
    rw [e'] at k
    exact this ▸ k ▸ rfl
  · intro c _; exact hB.const_smul _
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable (hs : ¬ Split v) {s : LocalOddUnitary n v} {σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val)
  (hl : ∀ a b, ixE n a < ixE n b → ‖(σ a).val‖ < ‖(σ b).val‖)
include hs hm hl
theorem exists_iwahori_doubleCoset_rep {c : LocalOddUnitary n v ⧸ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v} (hc : c ∈ UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s) :
    ∃ a ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v), a ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v ∧ c = ((a * s : LocalOddUnitary n v) : LocalOddUnitary n v ⧸ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) := by
  obtain ⟨j, hj, rfl⟩ := hc
  obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := exists_unipotent_mul_lower_of_mem_iwahori hs hj
  refine ⟨u, u1, u2, QuotientGroup.eq.2 ?_⟩
  have := inv_mem (conj_low hs hm hl l1 l2)
  simpa [mul_assoc] using this
theorem ncard_doubleCoset_mul_modulus_sq {μ : LocalCocharacter n v} {k : LocalOddUnitary n v} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) (e : s = mG (tA μ) * k) {ψ : UnitaryLift.Psi v} (h : UnitaryLift.IsUnramifiedAdditiveDatum ψ) :
    ((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s).ncard : ℝ) * UnitaryLift.δG μ ^ 2 = 1 := by
  have cl : IsClosed ((UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) := UnitaryLift.isClosed_unitaryUnipotentRadical _
  have hK := UnitaryLift.normalizedHaar_isHaarMeasure_and_eq_one cl UnitaryLift.isOpen_oddIntegralSubgroup UnitaryLift.isCompact_oddIntegralSubgroup
  have := hK.1
  have fin := InertHeckeOperators.doubleCoset_cosets_finite (t := s) (isOpen_iwahori_of_not_split hs) (isCompact_iwahori_of_not_split hs)
  let N := UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)
  let A : Subgroup N := (UnitaryLift.OddUnitaryIntegralPoints n v).comap N.subtype
  let B : Subgroup N := ((UnitaryLift.OddUnitaryIntegralPoints n v).comap ((MulAut.conj s⁻¹).toMonoidHom.comp N.subtype))
  have Be : ∀ x : N, x ∈ B ↔ s⁻¹ * x.1 * s ∈ UnitaryLift.OddUnitaryIntegralPoints n v := fun x => by
    show (MulAut.conj s⁻¹) x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v ↔ _
    simp [MulAut.conj_apply]
  have hB : IsOpen (B : Set N) := by
    have c : Continuous fun x : N => s⁻¹ * x.1 * s := (continuous_const.mul continuous_subtype_val).mul continuous_const
    have := (UnitaryLift.isOpen_oddIntegralSubgroup (n := n) (v := v)).preimage c
    convert this using 1
    ext x; exact Be x
  have key := card_vol (SymplecticTransfer.normalizedHaar N {x | x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v}) A B hB.measurableSet
    (fun x hx => (N_I hs hm hl x.2 ((Be x).1 hx) |> (mem_unitaryIwahori_iff hs).1).1) (UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s) fin
    (fun x => ((x.1 * s : LocalOddUnitary n v) : LocalOddUnitary n v ⧸ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)) (fun c hc => by
      obtain ⟨a, a1, a2, rfl⟩ := exists_iwahori_doubleCoset_rep hs hm hl hc
      exact ⟨⟨a, a1⟩, ((mem_unitaryIwahori_iff hs).1 a2).1, rfl⟩) (fun a ha => ⟨a.1, N_K_I hs a.2 ha, rfl⟩) (fun a ha a' ha' => by
      rw [QuotientGroup.eq, Be]
      have e1 : (a.1 * s)⁻¹ * (a'.1 * s) = s⁻¹ * (a⁻¹ * a').1 * s := by
        simp [mul_assoc]
      rw [e1]
      constructor
      · intro h; exact ((mem_unitaryIwahori_iff hs).1 h).1
      · intro h
        refine N_K_I hs (diagonal_conj_mem_unitaryUnipotent hm (a⁻¹ * a').2) h)
  have vB : SymplecticTransfer.normalizedHaar N {x | x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v} (B : Set N) = ENNReal.ofReal (UnitaryLift.δG μ ^ 2) := by
    have v1 := UnitaryLift.conjugateVolume_oddBorelRadical_torus h μ (1 : unitary (SemilocalCompletion v))
    rw [UnitaryLift.UnipotentQuotientIntegral₂.zG_apply_one, mul_one] at v1
    rw [← v1, doubleCosetVolume]
    congr 1
    ext x
    show x ∈ B ↔ _
    rw [Be, e]
    show _ ↔ (mG (tA μ))⁻¹ * x.1 * mG (tA μ) ∈ UnitaryLift.OddUnitaryIntegralPoints n v
    have : (mG (tA μ) * k)⁻¹ * x.1 * (mG (tA μ) * k) = k⁻¹ * ((mG (tA μ))⁻¹ * x.1 * mG (tA μ)) * k := by group
    rw [this]
    exact ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem hk h) (inv_mem hk),
      fun h => mul_mem (mul_mem (inv_mem hk) h) hk⟩
  have vA : SymplecticTransfer.normalizedHaar N {x | x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v} (A : Set N) = 1 := hK.2
  rw [vB, vA] at key
  have p : 0 ≤ UnitaryLift.δG μ ^ 2 := sq_nonneg _
  have := congrArg ENNReal.toReal key
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal p] using this
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem exists_norm_units_eq_zpow (hs : ¬ Split v) (x : (SemilocalCompletion v)ˣ) : ∃ m : ℤ, ‖x.val‖ = UnitaryLift.residueCardAbove v ^ (-m) := by
  have h0 : evO (chosenPlaceAbove₂ v) x.val ≠ 0 := (x.isUnit.map (evO (chosenPlaceAbove₂ v))).ne_zero
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow h0
  exact ⟨-k, by rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v), hk, neg_neg]; rfl⟩
variable {t : LocalInvolutionMatrixUnits n v} {τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ}
theorem norm_eq_zpow_diagonalValuation (hs : ¬ Split v) (ht : t.val.m = diagonal fun a => (τ a).val) (a) :
    ‖(τ a).val‖ = UnitaryLift.residueCardAbove v ^ (-(vl t (ixE n a))) := by
  obtain ⟨m, hm⟩ := exists_norm_units_eq_zpow hs (τ a)
  have h2 : ‖t.val.m ((ixE n).symm (ixE n a)) ((ixE n).symm (ixE n a))‖ = UnitaryLift.residueCardAbove v ^ (-m) := by
    simp only [Equiv.symm_apply_apply, ht, diagonal_apply_eq, hm]
  have := Classical.epsilon_spec (p := fun m : ℤ =>
    ‖t.val.m ((ixE n).symm (ixE n a)) ((ixE n).symm (ixE n a))‖ = UnitaryLift.residueCardAbove v ^ (-m)) ⟨m, h2⟩
  calc ‖(τ a).val‖ = ‖t.val.m ((ixE n).symm (ixE n a)) ((ixE n).symm (ixE n a))‖ := by
        simp only [Equiv.symm_apply_apply, ht, diagonal_apply_eq]
    _ = _ := this
theorem diagonalValuation_eq_of_norm (hs : ¬ Split v) (ht : t.val.m = diagonal fun a => (τ a).val) {a} {m : ℤ}
    (h : ‖(τ a).val‖ = UnitaryLift.residueCardAbove v ^ (-m)) : vl t (ixE n a) = m := by
  have := (norm_eq_zpow_diagonalValuation hs ht a).symm.trans h
  exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans q_gt) q_gt.ne' this)
theorem torusCharacter_unitaryEigenvalues (hs : ¬ Split v) (z : Fin n → ℂˣ) (t : LocalInvolutionMatrixUnits n v) (μ : LocalCocharacter n v)
    (hμ : ∀ i, μ (chosenPlaceAbove₂ v) i = vl t (ixE n (.inl (.inl i))) - vl t (ixE n (.inl (.inr i)))) :
    chT (UnitaryLift.uEig z) t = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * ((UnitaryLift.δG μ : ℝ) : ℂ)⁻¹ := by
  have hQ : ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (q_gt (v := v))).ne'
  have m1 : (UnitaryLift.uEig z (ixE n (.inr ())) * ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ^ ((n : ℤ) - ((ixE n (.inr ()) : Fin _) : ℕ))) = 1 := by
    have : ((ixE n (.inr ()) : Fin _) : ℕ) = n := rfl
    rw [this]; simp [UnitaryLift.uEig]
  rw [chT, ← Equiv.prod_comp (ixE n), Fintype.prod_sum_type, Fintype.prod_sum_type, UnitaryLift.UnitaryCasselmanShalika₂.T.modulus_of_not_split hs, UnitaryLift.UnitaryCasselmanShalika₂.δU]
  simp only [Fintype.prod_unique, PUnit.default_eq_unit, m1, _root_.one_zpow, mul_one]
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e1 : UnitaryLift.uEig z (ixE n (.inl (.inl i))) = z i := by simp [UnitaryLift.uEig, UnitaryLift.symplecticEigenvalues]
  have e2 : UnitaryLift.uEig z (ixE n (.inl (.inr i))) = (z i : ℂ)⁻¹ := by simp [UnitaryLift.uEig, UnitaryLift.symplecticEigenvalues]
  have p1 : ((ixE n (.inl (.inl i)) : Fin _) : ℕ) = i := rfl
  have p2 : ((ixE n (.inl (.inr i)) : Fin _) : ℕ) = 2 * n - i := rfl
  have hi := i.2
  have w2 : (n : ℤ) - ((2 * n - (i : ℕ) : ℕ) : ℤ) = -((n : ℤ) - i) := by omega
  have hz : (z i : ℂ) ≠ 0 := (z i).ne_zero
  rw [e1, e2, p1, p2, w2, hμ]
  change _ = _ * (((SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) ^ _)⁻¹
  change (_ * ((SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) ^ _) ^ _ * (_ * ((SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) ^ _) ^ _ = _
  have hQ' : ((SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) ≠ 0 := hQ
  generalize ((SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) = Q at hQ' ⊢
  generalize vl t (ixE n (.inl (.inl i))) = a
  generalize vl t (ixE n (.inl (.inr i))) = b
  generalize ((n : ℤ) - (i : ℕ)) = w
  rw [mul_zpow, mul_zpow, _root_.inv_zpow, zpow_sub₀ hz, ← _root_.zpow_mul, ← _root_.zpow_mul, div_eq_mul_inv,
    ← _root_.zpow_neg Q, show -(-w * (a - b)) = w * a + -w * b by ring, zpow_add₀ hQ']
  ring
theorem ev_core (hU : UnitaryLift.Unr E) (hs : ¬ Split v) (hn : 1 ≤ n) {t : LocalInvolutionMatrixUnits n v} (ht : t ∈ ΛI n v) :
    (UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)).Finite ∧ ∀ σ : Rp (LocalOddUnitary n v), ∀ y ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v),
    hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t) y ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) ∧
    ∀ z L, SphericalIntertwinerFunctionals.IsUnramifiedEigenfunctional σ z L → L (hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t) y) = chT (UnitaryLift.uEig z) t * L y := by
  obtain ⟨τ, h1, h2⟩ := exists_diagonal_norm_strictMono hs hn ht
  have hm := matrix_unitaryNorm_eq_diagonal h1
  have hl : ∀ a b, ixE n a < ixE n b → ‖(sg τ a).val‖ < ‖(sg τ b).val‖ := fun a b l => norm_normEntry_lt hs h2 l
  let μ : LocalCocharacter n v := fun _ i => vl t (ixE n (.inl (.inl i))) - vl t (ixE n (.inl (.inr i)))
  obtain ⟨k, k1, k2, k3⟩ := exists_nG_eq_mG_mul_isDiag hs h1 (e := fun a => vl t (ixE n a)) (norm_eq_zpow_diagonalValuation hs h1) (μ := μ) fun _ => rfl
  have fin := InertHeckeOperators.doubleCoset_cosets_finite (t := nG t) (isOpen_iwahori_of_not_split hs) (isCompact_iwahori_of_not_split hs)
  refine ⟨fin, fun σ y hy => ⟨InertHeckeOperators.hecke_mem_fx σ hy fin, fun z L hL => ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_ok_psi_of_unramified_of_not_split hU hs
  have cd := ncard_doubleCoset_mul_modulus_sq hs hm hl k1 k3 hψ
  have term : ∀ c ∈ UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t), L (σ.π c.out y) =
      ((∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * ((UnitaryLift.δG μ : ℝ) : ℂ)) * L y := fun c hc => by
    obtain ⟨a, a1, a2, rfl⟩ := exists_iwahori_doubleCoset_rep hs hm hl hc
    rw [InertHeckeOperators.act_mk σ hy]
    have := hL ((nG t)⁻¹ * a * nG t) (diagonal_conj_mem_unitaryUnipotent hm a1) μ k k1 k2 y
    rwa [show mG (tA μ) * k * ((nG t)⁻¹ * a * nG t) = a * nG t by rw [← k3]; group] at this
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum,
    Finset.sum_congr rfl (fun c hc => term c (by simpa using hc)), Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ fin, torusCharacter_unitaryEigenvalues hs z t μ fun _ => rfl]
  have hd : ((UnitaryLift.δG μ : ℝ) : ℂ) ≠ 0 := by
    intro e
    have : UnitaryLift.δG μ = 0 := by exact_mod_cast e
    rw [this] at cd; simp at cd
  have cd' : (((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)).ncard : ℕ) : ℂ) * ((UnitaryLift.δG μ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast cd
  field_simp
  linear_combination ((∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * L y) * cd'
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def pw (v : V E) (m : ℤ) : (SemilocalCompletion v)ˣ :=
  (MulEquiv.piUnits (M := fun w : Ov v => Fv E w.1)).symm fun w => SymplecticTransfer.unif w.1 ^ m
theorem norm_uniformizerPow₃ (hs : ¬ Split v) (m : ℤ) : ‖(pw v m).val‖ = UnitaryLift.residueCardAbove v ^ (-m) := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]
  exact SymplecticTransfer.norm_unif_zpow _ m
theorem dg1 (d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : ((diagonal fun a => (d a).val) * (diagonal fun a => ((d a)⁻¹).val) :
    Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by rw [diagonal_mul_diagonal]; simp
theorem dg2 (d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : ((diagonal fun a => ((d a)⁻¹).val) * (diagonal fun a => (d a).val) :
    Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by rw [diagonal_mul_diagonal]; simp
def dT (f : Fin (2 * n + 1) → ℤ) : LocalInvolutionMatrixUnits n v :=
  ⟨diagonal fun a => (pw v (f (ixE n a))).val, diagonal fun a => ((pw v (f (ixE n a)))⁻¹).val,
    dg1 fun a => pw v (f (ixE n a)), dg2 fun a => pw v (f (ixE n a))⟩
theorem dT_matrix (f : Fin (2 * n + 1) → ℤ) : (dT (v := v) f).val.m = diagonal fun a => (pw v (f (ixE n a))).val := rfl
theorem vl_dT_of_not_split (hs : ¬ Split v) (f : Fin (2 * n + 1) → ℤ) (i) : vl (dT (v := v) f) i = f i := by
  obtain ⟨a, rfl⟩ := (ixE n).surjective i
  exact diagonalValuation_eq_of_norm hs (dT_matrix f) (norm_uniformizerPow₃ hs _)
theorem diagonalTorus_mem_of_strictAnti (hs : ¬ Split v) {f : Fin (2 * n + 1) → ℤ} (h : StrictAnti f) : dT (v := v) f ∈ ΛI n v :=
  .inr ⟨_, dT_matrix f, .inl ⟨rfl, fun a b l => by
    rw [norm_uniformizerPow₃ hs, norm_uniformizerPow₃ hs]
    exact zpow_lt_zpow_right₀ q_gt (neg_lt_neg (h l))⟩⟩
theorem kind_mul {t t' : LocalInvolutionMatrixUnits n v} {τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val)
    (ht' : t'.val.m = diagonal fun a => (τ' a).val) : (t * t').val.m = diagonal fun a => (τ a * τ' a).val := by
  show t.val.m * t'.val.m = _
  rw [ht, ht', diagonal_mul_diagonal]; rfl
theorem diagonalValuation_mul (hs : ¬ Split v) {t t' : LocalInvolutionMatrixUnits n v} {τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val)
    (ht' : t'.val.m = diagonal fun a => (τ' a).val) (i) : vl (t * t') i = vl t i + vl t' i := by
  obtain ⟨a, rfl⟩ := (ixE n).surjective i
  refine diagonalValuation_eq_of_norm hs (kind_mul ht ht') ?_
  rw [Units.val_mul, UnitaryLift.norm_mul_of_not_split hs, norm_eq_zpow_diagonalValuation hs ht, norm_eq_zpow_diagonalValuation hs ht', neg_add,
    zpow_add₀ (zero_lt_one.trans q_gt).ne']
theorem torusCharacter_mul {t t' : LocalInvolutionMatrixUnits n v} (h : ∀ i, vl (t * t') i = vl t i + vl t' i) {α : Fin (2 * n + 1) → ℂ}
    (hα : ∀ i, α i ≠ 0) (hq : ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ≠ 0) : chT α (t * t') = chT α t * chT α t' := by
  simp only [chT, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact zpow_add₀ (mul_ne_zero (hα i) (zpow_ne_zero _ hq)) _ _
theorem q_ne : ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (q_gt (v := v))).ne'
theorem comm_diag {t t' : LocalInvolutionMatrixUnits n v} {τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val)
    (ht' : t'.val.m = diagonal fun a => (τ' a).val) : t * t' = t' * t := by
  refine Units.ext ?_
  show t.val.m * t'.val.m = t'.val.m * t.val.m
  rw [ht, ht', diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext a; exact mul_comm _ _
theorem mul_mem_Λ (hs : ¬ Split v) (hn : 1 ≤ n) {t t' : LocalInvolutionMatrixUnits n v} (h : t ∈ ΛI n v) (h' : t' ∈ ΛI n v) : t * t' ∈ ΛI n v := by
  obtain ⟨τ, a1, a2⟩ := exists_diagonal_norm_strictMono hs hn h
  obtain ⟨τ', b1, b2⟩ := exists_diagonal_norm_strictMono hs hn h'
  refine .inr ⟨_, kind_mul a1 b1, .inl ⟨rfl, fun a b l => ?_⟩⟩
  rw [Units.val_mul, Units.val_mul, UnitaryLift.norm_mul_of_not_split hs, UnitaryLift.norm_mul_of_not_split hs]
  exact mul_lt_mul'' (a2 _ _ l) (b2 _ _ l) (norm_units_pos_of_not_split hs _).le (norm_units_pos_of_not_split hs _).le
theorem torusCharacter_mul_and_exists_coordinate (hs : ¬ Split v) (hn : 1 ≤ n) :
    (∀ t ∈ ΛI n v, ∀ t' ∈ ΛI n v, t * t' ∈ ΛI n v ∧ t * t' = t' * t ∧ ∀ α, (∀ i, α i ≠ 0) → chT α (t * t') = chT α t * chT α t') ∧
    ∃ t₀ ∈ ΛI n v, ∀ i : Fin (2 * n + 1), ∃ t ∈ ΛI n v, ∃ c : ℂ, c ≠ 0 ∧ ∀ α, (∀ i, α i ≠ 0) →
      chT α t = c * α i * chT α t₀ := by
  refine ⟨fun t h t' h' => ?_, ?_⟩
  · obtain ⟨τ, a1, -⟩ := exists_diagonal_norm_strictMono hs hn h
    obtain ⟨τ', b1, -⟩ := exists_diagonal_norm_strictMono hs hn h'
    exact ⟨mul_mem_Λ hs hn h h', comm_diag a1 b1, fun α hα => torusCharacter_mul (diagonalValuation_mul hs a1 b1) hα q_ne⟩
  · let f₀ : Fin (2 * n + 1) → ℤ := fun i => -2 * (i : ℕ)
    refine ⟨dT f₀, diagonalTorus_mem_of_strictAnti hs fun a b l => ?_, fun i => ?_⟩
    · have := Fin.lt_def.1 l; simp only [f₀]; omega
    let f : Fin (2 * n + 1) → ℤ := fun j => f₀ j + if j = i then 1 else 0
    refine ⟨dT f, diagonalTorus_mem_of_strictAnti hs fun a b l => ?_, ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ^ ((n : ℤ) - (i : ℕ)), zpow_ne_zero _ q_ne, fun α hα => ?_⟩
    · have := Fin.lt_def.1 l
      simp only [f, f₀]; split_ifs <;> omega
    · simp only [chT, vl_dT_of_not_split hs, f]
      have ne : ∀ j, α j * ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ^ ((n : ℤ) - (j : ℕ)) ≠ 0 := fun j =>
        mul_ne_zero (hα j) (zpow_ne_zero _ q_ne)
      simp only [zpow_add₀ (ne _), Finset.prod_mul_distrib]
      have e : ∏ j, (α j * ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ^ ((n : ℤ) - (j : ℕ))) ^ (if j = i then (1 : ℤ) else 0) =
          α i * ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ^ ((n : ℤ) - (i : ℕ)) := by
        rw [Fintype.prod_eq_single i (fun j e => by rw [if_neg e, zpow_zero]), if_pos rfl, zpow_one]
      rw [e]; ring
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem comm_of_diag {g h : LocalOddUnitary n v} (a : (mat g).IsDiag) (b : (mat h).IsDiag) : g * h = h * g := by
  refine UnitaryLift.unitaryGroup_ext_mat ?_
  show mat g * mat h = mat h * mat g
  rw [← a.diagonal_diag, ← b.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _
section st
variable (hs : ¬ Split v) [StarRing (Fv E (chosenPlaceAbove₂ v).1)] [NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1)]
  (hc : ∀ x, star x = UnitaryLift.cL ((UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs) x)
include hc
theorem exists_isDiag_inv_mul_lowerUnipotent {l : LocalOddUnitary n v} (h1 : l ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (h2 : ∀ a b, ixE n a < ixE n b → mat l a b = 0) :
    ∃ z ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (mat z).IsDiag ∧ ∀ a b, ixE n a ≤ ixE n b → mat (z⁻¹ * l) a b = (1 : Matrix _ _ (SemilocalCompletion v)) a b := by
  obtain ⟨z, z1, z2, z3⟩ := UnitaryLift.UnitaryCasselmanShalika₂.low _ ((Ph_mem_Iw_iff_mem_iwahori hs hc).2 h1) (fun i j e => by
    rw [UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv, Matrix.map_apply, h2 i j (by
      rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE] at e; exact Fin.lt_def.2 (by omega)), map_zero])
  let z' := (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc).symm z
  have e' : UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc z' = z := by simp [z']
  have mz : ∀ i j, evO (chosenPlaceAbove₂ v) (mat z' i j) = mat z i j := fun i j => by
    rw [← e', UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv]; rfl
  refine ⟨z', UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_symm_mem_oddIntegralSubgroup hs hc z1, fun i j e => UnitaryLift.semilocalEval_injective_of_not_split hs (chosenPlaceAbove₂ v) ?_, fun a b l' => UnitaryLift.semilocalEval_injective_of_not_split hs (chosenPlaceAbove₂ v) ?_⟩
  · rw [mz, z2 i j e, map_zero]
  · have r := SymplecticTransfer.mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 z3) a b (by
      show -UnitaryLift.UnitaryCasselmanShalika₂.pp a ≤ -UnitaryLift.UnitaryCasselmanShalika₂.pp b
      rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE]; have := Fin.le_def.1 l'; omega)
    have e2 : mat (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc (z'⁻¹ * l)) a b = evO (chosenPlaceAbove₂ v) (mat (z'⁻¹ * l) a b) := by
      rw [UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv]; rfl
    rw [← e2, map_mul, map_inv, e']
    refine r.trans ?_
    by_cases e : a = b
    · subst e; simp
    · simp [one_apply_ne e]
end st
theorem exists_isDiag_inv_mul_lowerUnipotent_of_lower (hs : ¬ Split v) {l : LocalOddUnitary n v} (h1 : l ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (h2 : ∀ a b, ixE n a < ixE n b → mat l a b = 0) :
    ∃ z ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (mat z).IsDiag ∧ ∀ a b, ixE n a ≤ ixE n b → mat (z⁻¹ * l) a b = (1 : Matrix _ _ (SemilocalCompletion v)) a b :=
  with_star hs fun _ _ hc => exists_isDiag_inv_mul_lowerUnipotent hs hc h1 h2
theorem mem_iwahori_of_isDiag (hs : ¬ Split v) {k : LocalOddUnitary n v} (h1 : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) (h2 : (mat k).IsDiag) : k ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v :=
  (mem_unitaryIwahori_iff hs).2 ⟨h1, fun a b l => by
    rw [h2 (fun e => l.ne (by rw [e])), norm_zero]; exact zero_lt_one⟩
variable (hs : ¬ Split v) (σ : Rp (LocalOddUnitary n v)) (hm : SymplecticTransfer.Smooth σ.π)
def eI : σ.Y →ₗ[ℂ] σ.Y := LocalHarmonicAnalysis.Jac.ej hm (isCompact_iwahori_of_not_split hs)
def IsFixedByLowerUnipotent (x : σ.Y) : Prop := ∀ c ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, (∀ a b, ixE n a ≤ ixE n b → mat c a b = (1 : Matrix _ _ (SemilocalCompletion v)) a b) → σ.π c x = x
variable {σ}
theorem eI_mem_iwahoriFixed (x) : eI hs σ hm x ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) :=
  (InertHeckeOperators.mem_fixedVectors_iff₄ σ).2 fun j hj => LocalHarmonicAnalysis.Jac.ej_mem_fx hm (isCompact_iwahori_of_not_split hs) x j hj
theorem eI_eq_self_of_mem_fx {x} (h : x ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)) : eI hs σ hm x = x :=
  LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx hm (isCompact_iwahori_of_not_split hs) fun j hj => (InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 h j hj
theorem eI_action_of_mem_iwahori {j} (hj : j ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (x) : eI hs σ hm (σ.π j x) = eI hs σ hm x := LocalHarmonicAnalysis.Jac.ej_apply_translate hm (isCompact_iwahori_of_not_split hs) hj x
variable {s : LocalOddUnitary n v} {d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hd : mat s = diagonal fun a => (d a).val)
  (hl : ∀ a b, ixE n a < ixE n b → ‖(d a).val‖ < ‖(d b).val‖)
include hs hd hl
theorem up_conj {u : LocalOddUnitary n v} (h1 : u ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) (h2 : u ∈ UnitaryLift.OddUnitaryIntegralPoints n v) : s * u * s⁻¹ ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := by
  have e : (s⁻¹)⁻¹ * u * s⁻¹ = s * u * s⁻¹ := by group
  have : s * u * s⁻¹ ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) := e ▸ diagonal_conj_mem_unitaryUnipotent (mat_inv hd) h1
  exact N_I hs hd hl this (by simpa [mul_assoc] using h2)
theorem eI_action_eI_of_fixL {x : σ.Y} (hx : IsFixedByLowerUnipotent σ x) : eI hs σ hm (σ.π s (eI hs σ hm x)) = eI hs σ hm (σ.π s x) := by
  let B : Subgroup (LocalOddUnitary n v) := SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v ⊓ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v).comap (MulAut.conj s).toMonoidHom
  have key := LocalHarmonicAnalysis.Jac.ej_sub_mem_cv_of_orbit_subset hm (isCompact_iwahori_of_not_split hs) (B := B) inf_le_left x fun j hj => by
    obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := exists_unipotent_mul_lower_of_mem_iwahori hs hj
    obtain ⟨z, z1, z2, z3⟩ := exists_isDiag_inv_mul_lowerUnipotent_of_lower hs l1 l2
    have zI := mem_iwahori_of_isDiag hs z1 z2
    have hsd : (mat s).IsDiag := by rw [hd]; exact isDiag_diagonal _
    refine ⟨u * z, ⟨mul_mem u2 zI, ?_⟩, ?_⟩
    · show s * (u * z) * s⁻¹ ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v
      have e : s * (u * z) * s⁻¹ = (s * u * s⁻¹) * z := by
        rw [show s * (u * z) * s⁻¹ = (s * u * s⁻¹) * (s * z * s⁻¹) by group, comm_of_diag hsd z2]; group
      rw [e]
      exact mul_mem (up_conj hs hd hl u1 ((mem_unitaryIwahori_iff hs).1 u2).1) zI
    · have : σ.π (z⁻¹ * l) x = x := hx _ (mul_mem (inv_mem zI) l1) z3
      calc σ.π (u * l) x = σ.π (u * z) (σ.π (z⁻¹ * l) x) := by
            rw [← Module.End.mul_apply, ← map_mul]; congr 2; group
        _ = _ := by rw [this]
  have : ∀ w ∈ SymplecticTransfer.LB.cv σ.π B, eI hs σ hm (σ.π s w) = 0 := fun w hw => by
    refine (SymplecticTransfer.LB.coinvariantsKer_le₂ (S := LinearMap.ker (eI hs σ hm ∘ₗ σ.π s)) (fun a ha ξ => ?_) hw)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero]
    have e : σ.π s (σ.π a ξ) = σ.π (s * a * s⁻¹) (σ.π s ξ) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    rw [e]
    exact eI_action_of_mem_iwahori hs hm ha.2 _
  have := this _ key
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this
omit hl in
theorem hecke_eq_ncard_smul_eI (fin : (UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s).Finite)
    (rep : ∀ c ∈ UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s, ∃ a ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, c = ((a * s : LocalOddUnitary n v) : LocalOddUnitary n v ⧸ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v))
    {w : σ.Y} (hw : w ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)) :
    hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s w = ((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s).ncard : ℂ) • eI hs σ hm (σ.π s w) := by
  rw [← eI_eq_self_of_mem_fx hs hm (InertHeckeOperators.hecke_mem_fx σ hw fin), hk, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum,
    Finset.sum_congr rfl (g := fun _ => eI hs σ hm (σ.π s w)) fun c hc => ?_, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ fin, Nat.cast_smul_eq_nsmul]
  obtain ⟨a, a1, rfl⟩ := rep c (by simpa using hc)
  rw [InertHeckeOperators.act_mk σ hw, map_mul, Module.End.mul_apply, eI_action_of_mem_iwahori hs hm a1]
theorem isFixedByLowerUnipotent_apply {w : σ.Y} (hw : w ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)) : IsFixedByLowerUnipotent σ (σ.π s w) := fun c h1 h2 => by
  have h3 : s⁻¹ * c * s ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := conj_low hs hd hl h1 fun a b l => by
    rw [h2 a b l.le, one_apply_ne (fun e => l.ne (by rw [e]))]
  have e : σ.π c (σ.π s w) = σ.π s (σ.π (s⁻¹ * c * s) w) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  rw [e, (InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 hw _ h3]
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def IsDominantDiagonal₃ (g : ℕ) (s : LocalOddUnitary n v) : Prop := ∃ d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ, (mat s = diagonal fun a => (d a).val) ∧
  ∀ a b, ixE n a < ixE n b → ‖(d a).val‖ < ‖(d b).val‖ ∧ ‖(d a).val‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ g * ‖(d b).val‖
theorem residueCard_inv_nonneg : 0 ≤ (UnitaryLift.residueCardAbove v)⁻¹ := (inv_pos.2 (zero_lt_one.trans (q_gt (v := v)))).le
theorem IsDominantDiagonal₃.mul (hs : ¬ Split v) {g g' : ℕ} {s s' : LocalOddUnitary n v} (h : IsDominantDiagonal₃ g s) (h' : IsDominantDiagonal₃ g' s') : IsDominantDiagonal₃ (g + g') (s * s') := by
  obtain ⟨d, a1, a2⟩ := h
  obtain ⟨d', b1, b2⟩ := h'
  refine ⟨fun a => d a * d' a, by rw [mat_mul, a1, b1, diagonal_mul_diagonal]; rfl, fun a b l => ?_⟩
  simp only [Units.val_mul, UnitaryLift.norm_mul_of_not_split hs]
  refine ⟨mul_lt_mul'' (a2 _ _ l).1 (b2 _ _ l).1 (norm_units_pos_of_not_split hs _).le (norm_units_pos_of_not_split hs _).le, ?_⟩
  calc _ ≤ ((UnitaryLift.residueCardAbove v)⁻¹ ^ g * ‖(d b).val‖) * ((UnitaryLift.residueCardAbove v)⁻¹ ^ g' * ‖(d' b).val‖) :=
        mul_le_mul (a2 _ _ l).2 (b2 _ _ l).2 (norm_units_pos_of_not_split hs _).le (mul_nonneg (pow_nonneg residueCard_inv_nonneg _) (norm_units_pos_of_not_split hs _).le)
    _ = _ := by rw [pow_add]; ring
theorem torusAuxMap_mul (τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) (a) : sg (fun a => τ a * τ' a) a = sg τ a * sg τ' a := by
  simp only [sg, star_mul', mul_inv]
  exact mul_mul_mul_comm _ _ _ _
theorem unitaryNorm_mul_of_diagonal {t t' : LocalInvolutionMatrixUnits n v} {τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val)
    (ht' : t'.val.m = diagonal fun a => (τ' a).val) : nG (t * t') = nG t * nG t' := by
  refine UnitaryLift.unitaryGroup_ext_mat ?_
  rw [matrix_unitaryNorm_eq_diagonal (kind_mul ht ht'), mat_mul, matrix_unitaryNorm_eq_diagonal ht, matrix_unitaryNorm_eq_diagonal ht', diagonal_mul_diagonal]
  congr 1; ext a
  rw [torusAuxMap_mul]; rfl
theorem Dp_of (hs : ¬ Split v) (hn : 1 ≤ n) {t : LocalInvolutionMatrixUnits n v} (h : t ∈ ΛI n v) : IsDominantDiagonal₃ 0 (nG t) := by
  obtain ⟨τ, a1, a2⟩ := exists_diagonal_norm_strictMono hs hn h
  refine ⟨_, matrix_unitaryNorm_eq_diagonal a1, fun a b l => ?_⟩
  have := norm_normEntry_lt hs a2 l
  exact ⟨this, by simpa using this.le⟩
def fg (n g : ℕ) (i : Fin (2 * n + 1)) : ℤ := -((g : ℤ) + 1) * (i : ℕ)
theorem fg_anti (n g : ℕ) : StrictAnti (fg n g) := fun a b l => by
  have := Fin.lt_def.1 l
  simp only [fg]; nlinarith
theorem Dp_fg (hs : ¬ Split v) (g : ℕ) : IsDominantDiagonal₃ g (nG (dT (v := v) (fg n g))) := by
  have q0 : UnitaryLift.residueCardAbove v ≠ 0 := (zero_lt_one.trans (q_gt (v := v))).ne'
  refine ⟨_, matrix_unitaryNorm_eq_diagonal (dT_matrix _), fun a b l => ?_⟩
  have key : ∀ a, ‖(sg (fun a => pw v (fg n g (ixE n a))) a).val‖ = UnitaryLift.residueCardAbove v ^ (-(fg n g (ixE n a)) + fg n g (ixE n (UnitaryLift.UnitaryCasselmanShalika₂.sw a))) := fun a => by
    rw [norm_normEntry hs, norm_uniformizerPow₃ hs, norm_uniformizerPow₃ hs, ← zpow_sub₀ q0]; congr 1; ring
  have l2 : ixE n (UnitaryLift.UnitaryCasselmanShalika₂.sw b) < ixE n (UnitaryLift.UnitaryCasselmanShalika₂.sw a) := by
    rw [UnitaryLift.UnitaryCasselmanShalika₂.indexEquiv_swap, UnitaryLift.UnitaryCasselmanShalika₂.indexEquiv_swap]; exact Fin.rev_lt_rev.2 l
  have h1 := fg_anti n g l
  have h2 := fg_anti n g l2
  simp only [key]
  refine ⟨zpow_lt_zpow_right₀ q_gt (by omega), ?_⟩
  rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ q0]
  refine zpow_le_zpow_right₀ q_gt.le ?_
  have i1 := Fin.lt_def.1 l
  have i2 := Fin.lt_def.1 l2
  simp only [fg] at h1 h2 ⊢
  nlinarith
theorem cong_ex (hs : ¬ Split v) {S : Set (LocalOddUnitary n v)} (hS : S ∈ 𝓝 (1 : LocalOddUnitary n v)) :
    ∃ m : ℕ, ∀ g : LocalOddUnitary n v, (∀ a b, ‖(mat g - 1) a b‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ (m + 1)) → g ∈ S := with_star hs fun _ _ hc => by
  have h1 : (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace (n := n) hs hc).symm ⁻¹' S ∈ 𝓝 (1 : UnitaryLift.UnitaryCasselmanShalika₂.OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1) :=
    (UnitaryLift.UnitaryCasselmanShalika₂.T.continuous_Ph_symm hs hc).continuousAt.preimage_mem_nhds (by simpa using hS)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at h1
  obtain ⟨U, hU, hsub⟩ := h1
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hU
  refine ⟨m, fun g hg => ?_⟩
  have k1 : (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g).1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (UnitaryLift.OddUnitaryIndex n) (m + 1) := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).2 fun a b => by
    have := hg a b
    rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)] at this
    have e : (((UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g).1.val) - 1) a b = evO (chosenPlaceAbove₂ v) ((mat g - 1) a b) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
      show (mat (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g)) a b - _ = _
      rw [UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv, Matrix.map_apply, Matrix.one_apply]
      simp [apply_ite (evO (chosenPlaceAbove₂ v))]
    rw [e]; exact this
  have k2 : (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g).1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (UnitaryLift.OddUnitaryIndex n) m :=
    ⟨k1.1.mono (Nat.le_succ m), k1.2.mono (Nat.le_succ m)⟩
  have : UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g ∈ (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace (n := n) hs hc).symm ⁻¹' S := hsub (hm _ k2)
  simpa using this
variable {σ : Rp (LocalOddUnitary n v)}
theorem deep (hs : ¬ Split v) (hsm : SymplecticTransfer.Smooth σ.π) (y : σ.Y) : ∃ g : ℕ, ∀ s : LocalOddUnitary n v, IsDominantDiagonal₃ g s → IsFixedByLowerUnipotent σ (σ.π s y) := by
  obtain ⟨m, hm⟩ := cong_ex hs (n := n) ((hsm y).mem_nhds (show (1 : LocalOddUnitary n v) ∈ {h | σ.π h y = y} by simp))
  refine ⟨m + 1, fun s hd c h1 h2 => ?_⟩
  obtain ⟨d, d1, d2⟩ := hd
  have b := UnitaryLift.mem_oddUnitaryIntegralPoints_iff.1 ((mem_unitaryIwahori_iff hs).1 h1).1
  have h3 : σ.π (s⁻¹ * c * s) y = y := hm _ fun a b' => by
    rw [Matrix.sub_apply, conj_m d1]
    have q := (pow_nonneg (residueCard_inv_nonneg (v := v)) (m + 1))
    rcases le_or_gt (ixE n a) (ixE n b') with e | e
    · rw [h2 a b' e]
      by_cases e' : a = b'
      · subst e'
        have : ((d a)⁻¹).val * (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) a a * (d a).val - (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) a a = 0 := by simp
        rw [this, norm_zero]; exact q
      · rw [one_apply_ne e']; simpa using q
    · have ne : a ≠ b' := fun x => e.ne (by rw [x])
      rw [one_apply_ne ne, sub_zero, norm_inv_mul_mul_units hs]
      have p := norm_units_pos_of_not_split hs (d a)
      have : ‖(d b').val‖ / ‖(d a).val‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ (m + 1) := by
        rw [div_le_iff₀ p]; exact (d2 _ _ e).2
      exact (mul_le_of_le_one_right (div_pos (norm_units_pos_of_not_split hs _) p).le (b _ _)).trans this
  have e : σ.π c (σ.π s y) = σ.π s (σ.π (s⁻¹ * c * s) y) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  rw [e, h3]
theorem up_deep (hs : ¬ Split v) (u : LocalOddUnitary n v) (hu : u ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) : ∃ g : ℕ, ∀ s : LocalOddUnitary n v, IsDominantDiagonal₃ g s → s * u * s⁻¹ ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := by
  obtain ⟨g, hg⟩ := pow_unbounded_of_one_lt (∑ a, ∑ b, ‖mat u a b‖) (q_gt (v := v))
  refine ⟨g, fun s hd => ?_⟩
  obtain ⟨d, d1, d2⟩ := hd
  have hb : ∀ a b, ‖mat u a b‖ ≤ UnitaryLift.residueCardAbove v ^ g := fun a b => by
    refine le_trans ?_ hg.le
    exact (Finset.single_le_sum (f := fun b => ‖mat u a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖mat u a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ a))
  have e0 : (s⁻¹)⁻¹ * u * s⁻¹ = s * u * s⁻¹ := by group
  have hN : s * u * s⁻¹ ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) := e0 ▸ diagonal_conj_mem_unitaryUnipotent (mat_inv d1) hu
  have ent : ∀ a b, mat (s * u * s⁻¹) a b = ((d a)).val * mat u a b * ((d b)⁻¹).val := fun a b => by
    rw [← e0, conj_m (mat_inv d1)]; simp
  refine N_K_I hs hN (UnitaryLift.mem_oddUnitaryIntegralPoints_iff.2 fun a b => ?_)
  rcases le_or_gt (ixE n b) (ixE n a) with e | e
  · rw [mem_unitaryUnipotent_iff.1 hN a b e, one_apply]; split_ifs
    · exact (nm1 hs).le
    · simp
  · rw [ent, UnitaryLift.norm_mul_of_not_split hs, UnitaryLift.norm_mul_of_not_split hs, norm_units_inv_of_not_split hs]
    have p := norm_units_pos_of_not_split hs (d b)
    have h2 := (d2 _ _ e).2
    have q : 0 < UnitaryLift.residueCardAbove v := zero_lt_one.trans q_gt
    have : ‖(d a).val‖ * ‖mat u a b‖ ≤ ‖(d b).val‖ := by
      calc _ ≤ ((UnitaryLift.residueCardAbove v)⁻¹ ^ g * ‖(d b).val‖) * UnitaryLift.residueCardAbove v ^ g := mul_le_mul h2 (hb a b) (norm_nonneg _) (by positivity)
        _ = _ := by rw [inv_pow]; field_simp
    rw [← div_eq_mul_inv, div_le_one p]; exact this
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def torusPartExponent (t : LocalInvolutionMatrixUnits n v) : LocalCocharacter n v := fun _ i => vl t (ixE n (.inl (.inl i))) - vl t (ixE n (.inl (.inr i)))
def lam (z : Fin n → ℂˣ) (μ : LocalCocharacter n v) : ℂ := (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * ((UnitaryLift.δG μ : ℝ) : ℂ)
theorem δG_add (μ ν : LocalCocharacter n v) : UnitaryLift.δG (μ + ν) = UnitaryLift.δG μ * UnitaryLift.δG ν := by
  simp only [UnitaryLift.δG, Pi.add_apply, mul_add, zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ _), Finset.prod_mul_distrib]
theorem lam_add (z : Fin n → ℂˣ) (μ ν : LocalCocharacter n v) : lam z (μ + ν) = lam z μ * lam z ν := by
  simp only [lam, δG_add, Pi.add_apply, zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
  push_cast; ring
theorem lam_ne (z : Fin n → ℂˣ) (μ : LocalCocharacter n v) : lam z μ ≠ 0 := mul_ne_zero
  (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (Units.ne_zero _)) (by exact_mod_cast (UnitaryLift.δG_pos' μ).ne')
theorem diagonalCocharacter_mul (hs : ¬ Split v) {t t' : LocalInvolutionMatrixUnits n v} {τ τ' : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val)
    (ht' : t'.val.m = diagonal fun a => (τ' a).val) : torusPartExponent (t * t') = torusPartExponent t + torusPartExponent t' := by
  funext w i
  simp only [torusPartExponent, Pi.add_apply, diagonalValuation_mul hs ht ht']; ring
theorem chi_eq (hU : UnitaryLift.Unr E) (hs : ¬ Split v) (hn : 1 ≤ n) {t : LocalInvolutionMatrixUnits n v} (ht : t ∈ ΛI n v) (z : Fin n → ℂˣ) :
    chT (UnitaryLift.uEig z) t = lam z (torusPartExponent t) * ((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)).ncard : ℂ) ∧
      ((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)).ncard : ℂ) ≠ 0 := by
  obtain ⟨τ, h1, h2⟩ := exists_diagonal_norm_strictMono hs hn ht
  obtain ⟨k, k1, k2, k3⟩ := exists_nG_eq_mG_mul_isDiag hs h1 (e := fun a => vl t (ixE n a)) (norm_eq_zpow_diagonalValuation hs h1) (μ := torusPartExponent t) fun _ => rfl
  obtain ⟨ψ, hψ⟩ := exists_ok_psi_of_unramified_of_not_split hU hs
  have cd := ncard_doubleCoset_mul_modulus_sq hs (matrix_unitaryNorm_eq_diagonal h1) (fun a b l => norm_normEntry_lt hs h2 l) k1 k3 hψ
  have cd' : (((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)).ncard : ℕ) : ℂ) * ((UnitaryLift.δG (torusPartExponent t) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast cd
  have hd : ((UnitaryLift.δG (torusPartExponent t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (UnitaryLift.δG_pos' (torusPartExponent t)).ne'
  refine ⟨?_, fun e => by rw [e, zero_mul] at cd'; exact zero_ne_one cd'⟩
  rw [torusCharacter_unitaryEigenvalues hs z t (torusPartExponent t) fun _ => rfl, lam]
  field_simp
  linear_combination (-(∏ i, (z i : ℂ) ^ torusPartExponent t (chosenPlaceAbove₂ v) i)) * cd'
theorem rep_of (hs : ¬ Split v) (hn : 1 ≤ n) {t : LocalInvolutionMatrixUnits n v} (ht : t ∈ ΛI n v) {c} (hc : c ∈ UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t)) :
    ∃ a ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, c = ((a * nG t : LocalOddUnitary n v) : LocalOddUnitary n v ⧸ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) := by
  obtain ⟨τ, h1, h2⟩ := exists_diagonal_norm_strictMono hs hn ht
  obtain ⟨a, -, a2, e⟩ := exists_iwahori_doubleCoset_rep hs (matrix_unitaryNorm_eq_diagonal h1) (fun a b l => norm_normEntry_lt hs h2 l) hc
  exact ⟨a, a2, e⟩
theorem shift (hs : ¬ Split v) (μ : LocalCocharacter n v) : ∃ t₁ ∈ ΛI n v, ∃ t₂ ∈ ΛI n v, torusPartExponent t₁ = torusPartExponent t₂ + μ := by
  let C : ℤ := ∑ i, |μ (chosenPlaceAbove₂ v) i|
  have hC : ∀ i, |μ (chosenPlaceAbove₂ v) i| ≤ C := fun i =>
    Finset.single_le_sum (f := fun i => |μ (chosenPlaceAbove₂ v) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have C0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let f₂ : Fin (2 * n + 1) → ℤ := fun i => -(2 * C + 1) * (i : ℕ)
  let x : Fin (2 * n + 1) → ℤ := fun i => if h : (i : ℕ) < n then μ (chosenPlaceAbove₂ v) ⟨i, h⟩ else 0
  have hx : ∀ i, |x i| ≤ C := fun i => by
    simp only [x]; split_ifs
    · exact hC _
    · simpa using C0
  let f₁ : Fin (2 * n + 1) → ℤ := fun i => f₂ i + x i
  have a₂ : ∀ a b : Fin (2 * n + 1), a < b → f₂ b + (2 * C + 1) ≤ f₂ a := fun a b l => by
    have := Fin.lt_def.1 l
    simp only [f₂]; nlinarith
  refine ⟨dT f₁, diagonalTorus_mem_of_strictAnti hs fun a b l => ?_, dT f₂, diagonalTorus_mem_of_strictAnti hs fun a b l => ?_, ?_⟩
  · have := a₂ a b l
    have h1 := abs_le.1 (hx a); have h2 := abs_le.1 (hx b)
    simp only [f₁]; omega
  · have := a₂ a b l; omega
  · funext w i
    obtain rfl := UnitaryLift.placeOver_eq_of_not_split hs (chosenPlaceAbove₂ v) w
    have hi := i.2
    have p1 : ((ixE n (.inl (.inl i)) : Fin _) : ℕ) = i := rfl
    have p2 : ((ixE n (.inl (.inr i)) : Fin _) : ℕ) = 2 * n - i := rfl
    have e1 : x (ixE n (.inl (.inl i))) = μ (chosenPlaceAbove₂ v) i := by
      simp only [x]; rw [dif_pos (by rw [p1]; exact hi)]; congr 1
    have e2 : x (ixE n (.inl (.inr i))) = 0 := by
      simp only [x]; rw [dif_neg (by rw [p2]; omega)]
    simp only [torusPartExponent, vl_dT_of_not_split hs, Pi.add_apply, f₁, e1, e2]; ring
theorem inv_isDiag {k : LocalOddUnitary n v} (h : (mat k).IsDiag) : (mat k⁻¹).IsDiag := fun a b ne => by
  have e1 : (mat k * mat k⁻¹) a b = 0 := by
    rw [← mat_mul, mul_inv_cancel]; exact one_apply_ne ne
  have e2 : (mat k⁻¹ * mat k) a a = 1 := by
    rw [← mat_mul, inv_mul_cancel]; exact one_apply_eq a
  rw [← h.diagonal_diag, diagonal_mul] at e1
  rw [← h.diagonal_diag, mul_diagonal] at e2
  have : mat k⁻¹ a b = (mat k⁻¹ a a * diag (mat k) a) * mat k⁻¹ a b := by rw [e2, one_mul]
  show mat k⁻¹ a b = 0
  rw [this, mul_assoc, e1, mul_zero]
theorem isDiag_unitaryNorm {t : LocalInvolutionMatrixUnits n v} {τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (ht : t.val.m = diagonal fun a => (τ a).val) : (mat (nG t)).IsDiag := by
  rw [matrix_unitaryNorm_eq_diagonal ht]; exact isDiag_diagonal _
theorem isDiag_m (μ : LocalCocharacter n v) : (mat (mG (tA μ))).IsDiag := by
  rw [mat_mGt]; exact isDiag_diagonal _
theorem shift_eq (hs : ¬ Split v) (hn : 1 ≤ n) {t₁ t₂ : LocalInvolutionMatrixUnits n v} (h₁ : t₁ ∈ ΛI n v) (h₂ : t₂ ∈ ΛI n v) {μ : LocalCocharacter n v}
    (e : torusPartExponent t₁ = torusPartExponent t₂ + μ) : ∃ κ ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, (mat κ).IsDiag ∧ nG t₂ * mG (tA μ) = κ * nG t₁ := by
  obtain ⟨τ₁, a1, -⟩ := exists_diagonal_norm_strictMono hs hn h₁
  obtain ⟨τ₂, b1, -⟩ := exists_diagonal_norm_strictMono hs hn h₂
  obtain ⟨k₁, k1, k2, k3⟩ := exists_nG_eq_mG_mul_isDiag hs a1 (e := fun a => vl t₁ (ixE n a)) (norm_eq_zpow_diagonalValuation hs a1) (μ := torusPartExponent t₁) fun _ => rfl
  obtain ⟨k₂, l1, l2, l3⟩ := exists_nG_eq_mG_mul_isDiag hs b1 (e := fun a => vl t₂ (ixE n a)) (norm_eq_zpow_diagonalValuation hs b1) (μ := torusPartExponent t₂) fun _ => rfl
  have hκ : (mat (k₁⁻¹ * k₂)).IsDiag := by
    rw [mat_mul, ← (inv_isDiag k2).diagonal_diag, ← l2.diagonal_diag, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  refine ⟨k₁⁻¹ * k₂, mul_mem (inv_mem (mem_iwahori_of_isDiag hs k1 k2)) (mem_iwahori_of_isDiag hs l1 l2), hκ, ?_⟩
  have m1 : mG (tA (torusPartExponent t₁)) = mG (tA (torusPartExponent t₂)) * mG (tA μ) := by rw [e, UnitaryLift.cocharacterTorusElement_add, UnitaryLift.oddLevi_mul]
  rw [comm_of_diag hκ (isDiag_unitaryNorm a1), k3, l3, m1, mul_assoc, comm_of_diag l2 (isDiag_m μ)]
  group
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem exists_Phi (hU : UnitaryLift.Unr E) (hs : ¬ Split v) (hn : 1 ≤ n) (σ : Rp (LocalOddUnitary n v)) (hsm : SymplecticTransfer.Smooth σ.π)
    (had : SymplecticTransfer.Admis σ.π) (z : Fin n → ℂˣ) (hG : gen σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (ΛI n v) nG (chT (UnitaryLift.uEig z)) ≠ ⊥) :
    ∃ Φ : σ.Y →ₗ[ℂ] ℂ, (∀ c ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, ∀ x, Φ (σ.π c x) = Φ x) ∧
      (∀ t ∈ ΛI n v, ∀ x, IsFixedByLowerUnipotent σ x → Φ (σ.π (nG t) x) = lam z (torusPartExponent t) * Φ x) ∧
      ∃ w ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v), Φ w ≠ 0 := by
  classical
  let W := fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)
  have fd : FiniteDimensional ℂ W := by
    obtain ⟨W', f', h⟩ := had.2 _ (isOpen_iwahori_of_not_split (n := n) hs)
    exact Submodule.finiteDimensional_of_le (S₁ := W) (S₂ := W') fun x hx => h x ((InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 hx)
  let ι := {t : LocalInvolutionMatrixUnits n v // t ∈ ΛI n v}
  let E' : σ.Y →ₗ[ℂ] W := (eI hs σ hsm).codRestrict W (eI_mem_iwahoriFixed hs hsm)
  let Hr : ι → Module.End ℂ W := fun t => E' ∘ₗ σ.π (nG t.1) ∘ₗ W.subtype
  let cnt : ι → ℂ := fun t => ((UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t.1)).ncard : ℂ)
  let A : ι → Module.End ℂ W := fun t => cnt t • Hr t
  have fin : ∀ s : LocalOddUnitary n v, (UnitaryTraceComparison.dc (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) s).Finite := fun s => InertHeckeOperators.doubleCoset_cosets_finite (isOpen_iwahori_of_not_split hs) (isCompact_iwahori_of_not_split hs) s
  have Aval : ∀ t (w : W), ((A t w : W) : σ.Y) = hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t.1) w := fun t w => by
    obtain ⟨τ, a1, a2⟩ := exists_diagonal_norm_strictMono hs hn t.2
    rw [hecke_eq_ncard_smul_eI hs hsm (matrix_unitaryNorm_eq_diagonal a1) (fin _) (fun c hc => rep_of hs hn t.2 hc) w.2]
    rfl
  have key : ∀ i j (w : W), Hr i (Hr j w) = E' (σ.π (nG i.1 * nG j.1) w) := fun i j w => by
    obtain ⟨τ, a1, a2⟩ := exists_diagonal_norm_strictMono hs hn i.2
    obtain ⟨τ', b1, b2⟩ := exists_diagonal_norm_strictMono hs hn j.2
    refine Subtype.ext ?_
    show eI hs σ hsm (σ.π (nG i.1) (eI hs σ hsm (σ.π (nG j.1) w))) = eI hs σ hsm (σ.π (nG i.1 * nG j.1) w)
    rw [eI_action_eI_of_fixL hs hsm (matrix_unitaryNorm_eq_diagonal a1) (fun a b l => norm_normEntry_lt hs a2 l)
      (isFixedByLowerUnipotent_apply hs (matrix_unitaryNorm_eq_diagonal b1) (fun a b l => norm_normEntry_lt hs b2 l) w.2), map_mul]
    rfl
  have comm : ∀ i j, Commute (A i) (A j) := fun i j => by
    obtain ⟨τ, a1, -⟩ := exists_diagonal_norm_strictMono hs hn i.2
    obtain ⟨τ', b1, -⟩ := exists_diagonal_norm_strictMono hs hn j.2
    have c : Commute (Hr i) (Hr j) := LinearMap.ext fun w => by
      show Hr i (Hr j w) = Hr j (Hr i w)
      rw [key, key, comm_of_diag (isDiag_unitaryNorm a1) (isDiag_unitaryNorm b1)]
    exact (c.smul_left _).smul_right _
  obtain ⟨y₀, ⟨h1, h2⟩, h0⟩ : ∃ y₀ ∈ {y | y ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) ∧ ∀ x ∈ ΛI n v, ∃ m : ℕ,
      (fun y => hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG x) y - chT (UnitaryLift.uEig z) x • y)^[m] y = 0}, y₀ ≠ 0 := by
    by_contra c; push Not at c
    exact hG (Submodule.span_eq_bot.2 c)
  let c : ι → ℂ := fun t => chT (UnitaryLift.uEig z) t.1
  have iter : ∀ (t : ι) (m : ℕ) (w : W), ((((A t - algebraMap ℂ _ (c t)) ^ m) w : W) : σ.Y) =
      (fun y => hk σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (nG t.1) y - c t • y)^[m] w := fun t m => by
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply]
      congr 1
      show ((A t w : W) : σ.Y) - (((algebraMap ℂ (Module.End ℂ W) (c t)) w : W) : σ.Y) = _
      rw [Aval]; rfl
  obtain ⟨ℓ, l0, l1⟩ := exists_eig A c comm (y := ⟨y₀, h1⟩) (fun e => h0 (congrArg Subtype.val e)) fun t => by
    obtain ⟨m, hm⟩ := h2 t.1 t.2
    exact ⟨m, Subtype.ext (by rw [iter]; exact hm)⟩
  refine ⟨ℓ ∘ₗ E', fun c' hc x => ?_, fun t ht x hx => ?_, ?_⟩
  · show ℓ (E' _) = ℓ (E' _)
    congr 1
    exact Subtype.ext (eI_action_of_mem_iwahori hs hsm hc x)
  · obtain ⟨τ, a1, a2⟩ := exists_diagonal_norm_strictMono hs hn ht
    obtain ⟨e1, e2⟩ := chi_eq hU hs hn ht z
    let t' : ι := ⟨t, ht⟩
    have e3 : E' (σ.π (nG t) x) = Hr t' (E' x) := Subtype.ext
      (eI_action_eI_of_fixL hs hsm (matrix_unitaryNorm_eq_diagonal a1) (fun a b l => norm_normEntry_lt hs a2 l) hx).symm
    have e4 := l1 t' (E' x)
    have e5 : ℓ (A t' (E' x)) = cnt t' * ℓ (Hr t' (E' x)) := by
      show ℓ (cnt t' • Hr t' (E' x)) = _
      rw [map_smul, smul_eq_mul]
    rw [e5] at e4
    show ℓ (E' _) = _ * ℓ (E' _)
    rw [e3]
    refine mul_left_cancel₀ e2 ?_
    show cnt t' * _ = _
    rw [e4]
    show chT (UnitaryLift.uEig z) t * _ = _
    rw [e1]; ring
  · obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
      by_contra c; push Not at c; exact l0 (LinearMap.ext c)
    refine ⟨w.1, w.2, ?_⟩
    have : E' w.1 = w := Subtype.ext (eI_eq_self_of_mem_fx hs hsm w.2)
    show ℓ (E' w.1) ≠ 0
    rwa [this]
theorem pi_sh {G : Type} [Group G] (σ : Rp G) {a b c : G} (h : a * b = c * a) (y : σ.Y) :
    σ.π a (σ.π b y) = σ.π c (σ.π a y) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, h]
theorem L_of_Phi (hs : ¬ Split v) (hn : 1 ≤ n) {σ : Rp (LocalOddUnitary n v)} (hsm : SymplecticTransfer.Smooth σ.π) (z : Fin n → ℂˣ)
    (Φ : σ.Y →ₗ[ℂ] ℂ) (p1 : ∀ c ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, ∀ x, Φ (σ.π c x) = Φ x)
    (p2 : ∀ t ∈ ΛI n v, ∀ x, IsFixedByLowerUnipotent σ x → Φ (σ.π (nG t) x) = lam z (torusPartExponent t) * Φ x)
    {w₀ : σ.Y} (hw : w₀ ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v)) (h0 : Φ w₀ ≠ 0) :
    ∃ L, SphericalIntertwinerFunctionals.IsUnramifiedEigenfunctional σ z L ∧ ∃ y ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v), L y ≠ 0 := by
  have hb₀ : dT (v := v) (fg n 0) ∈ ΛI n v := diagonalTorus_mem_of_strictAnti hs (fg_anti n 0)
  have mulΛ : ∀ {a b : LocalInvolutionMatrixUnits n v}, a ∈ ΛI n v → b ∈ ΛI n v → a * b ∈ ΛI n v := fun h h' => mul_mem_Λ hs hn h h'
  have nGm : ∀ {a b : LocalInvolutionMatrixUnits n v}, a ∈ ΛI n v → b ∈ ΛI n v → nG (a * b) = nG a * nG b := fun h h' => by
    obtain ⟨τ, a1, -⟩ := exists_diagonal_norm_strictMono hs hn h
    obtain ⟨τ', b1, -⟩ := exists_diagonal_norm_strictMono hs hn h'
    exact unitaryNorm_mul_of_diagonal a1 b1
  have comΛ : ∀ {a b : LocalInvolutionMatrixUnits n v}, a ∈ ΛI n v → b ∈ ΛI n v → a * b = b * a := fun h h' => by
    obtain ⟨τ, a1, -⟩ := exists_diagonal_norm_strictMono hs hn h
    obtain ⟨τ', b1, -⟩ := exists_diagonal_norm_strictMono hs hn h'
    exact comm_diag a1 b1
  have dg : ∀ {a : LocalInvolutionMatrixUnits n v}, a ∈ ΛI n v → (mat (nG a)).IsDiag := fun h => by
    obtain ⟨τ, a1, -⟩ := exists_diagonal_norm_strictMono hs hn h
    exact isDiag_unitaryNorm a1
  let Z : Submodule ℂ σ.Y :=
    { carrier := {x | ∃ b ∈ ΛI n v, ∀ a ∈ ΛI n v, Φ (σ.π (nG (a * b)) x) = 0}
      add_mem' := by
        rintro x y ⟨b, hb, h⟩ ⟨b', hb', h'⟩
        refine ⟨b * b', mulΛ hb hb', fun a ha => ?_⟩
        have e1 : a * (b * b') = (a * b') * b := by rw [mul_assoc, comΛ hb hb']
        have e2 : a * (b * b') = (a * b) * b' := (mul_assoc _ _ _).symm
        have k1 := h (a * b') (mulΛ ha hb')
        have k2 := h' (a * b) (mulΛ ha hb)
        rw [← e1] at k1
        rw [← e2] at k2
        rw [map_add, map_add, k1, k2, add_zero]
      zero_mem' := ⟨_, hb₀, fun a _ => by simp⟩
      smul_mem' := by
        rintro r x ⟨b, hb, h⟩
        exact ⟨b, hb, fun a ha => by rw [map_smul, map_smul, h a ha, smul_zero]⟩ }
  have Z1 : ∀ u ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ y, σ.π u y - y ∈ Z := fun u hu y => by
    obtain ⟨g, hg⟩ := up_deep hs u hu
    refine ⟨dT (fg n g), diagonalTorus_mem_of_strictAnti hs (fg_anti n g), fun a ha => ?_⟩
    have D : IsDominantDiagonal₃ g (nG (a * dT (fg n g))) := by
      rw [nGm ha (diagonalTorus_mem_of_strictAnti hs (fg_anti n g))]
      simpa using (Dp_of hs hn ha).mul hs (Dp_fg (n := n) hs g)
    have hI := hg _ D
    rw [map_sub, map_sub, pi_sh σ (c := nG (a * dT (fg n g)) * u * (nG (a * dT (fg n g)))⁻¹) (by group),
      p1 _ hI, sub_self]
  have Z2 : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (mat k).IsDiag → ∀ y, σ.π k y - y ∈ Z := fun k hk hd y => by
    refine ⟨_, hb₀, fun a ha => ?_⟩
    rw [map_sub, map_sub, pi_sh σ (comm_of_diag (dg (mulΛ ha hb₀)) hd), p1 _ (mem_iwahori_of_isDiag hs hk hd), sub_self]
  have Z3 : ∀ (μ : LocalCocharacter n v) y, σ.π (mG (tA μ)) y - lam z μ • y ∈ Z := fun μ y => by
    obtain ⟨t₁, h₁, t₂, h₂, e⟩ := shift hs μ
    obtain ⟨g, hg⟩ := deep (n := n) hs hsm y
    have hb : dT (v := v) (fg n g) ∈ ΛI n v := diagonalTorus_mem_of_strictAnti hs (fg_anti n g)
    have fx' := hg _ (Dp_fg hs g)
    refine ⟨t₂ * dT (fg n g), mulΛ h₂ hb, fun a ha => ?_⟩
    have ea := mulΛ ha h₂
    have eb := mulΛ ha h₁
    obtain ⟨τa, c1, -⟩ := exists_diagonal_norm_strictMono hs hn ha
    obtain ⟨τ₁, c2, -⟩ := exists_diagonal_norm_strictMono hs hn h₁
    obtain ⟨τ₂, c3, -⟩ := exists_diagonal_norm_strictMono hs hn h₂
    have d12 : torusPartExponent (a * t₁) = torusPartExponent (a * t₂) + μ := by
      rw [diagonalCocharacter_mul hs c1 c2, diagonalCocharacter_mul hs c1 c3, e, add_assoc]
    obtain ⟨κ, k1, k2, k3⟩ := shift_eq hs hn eb ea d12
    have S : nG (a * (t₂ * dT (fg n g))) = nG (a * t₂) * nG (dT (fg n g)) := by
      rw [← mul_assoc, nGm ea hb]
    have G1 : nG (a * t₂) * nG (dT (fg n g)) * mG (tA μ) = κ * (nG (a * t₁) * nG (dT (fg n g))) := by
      rw [mul_assoc, comm_of_diag (dg hb) (isDiag_m μ), ← mul_assoc, k3, mul_assoc]
    have q1 : Φ (σ.π (nG (a * t₂) * nG (dT (fg n g))) (σ.π (mG (tA μ)) y)) =
        lam z (torusPartExponent (a * t₁)) * Φ (σ.π (nG (dT (fg n g))) y) := by
      rw [← Module.End.mul_apply, ← map_mul, G1, map_mul, Module.End.mul_apply, p1 _ k1, map_mul, Module.End.mul_apply,
        p2 _ eb _ fx']
    have q2 : Φ (σ.π (nG (a * t₂) * nG (dT (fg n g))) y) =
        lam z (torusPartExponent (a * t₂)) * Φ (σ.π (nG (dT (fg n g))) y) := by
      rw [map_mul, Module.End.mul_apply, p2 _ ea _ fx']
    rw [S, map_sub, map_sub, q1, map_smul, map_smul, q2, d12, lam_add, smul_eq_mul]
    ring
  have nz : w₀ ∉ Z := by
    rintro ⟨b, hb, h⟩
    have fixw : IsFixedByLowerUnipotent σ w₀ := fun c hc _ => (InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 hw c hc
    have := h _ hb₀
    rw [p2 _ (mulΛ hb₀ hb) _ fixw] at this
    exact (mul_ne_zero (lam_ne z _) h0) this
  obtain ⟨L, L1, L2⟩ := Submodule.exists_le_ker_of_notMem nz
  refine ⟨L, fun u hu μ k hk hd y => ?_, w₀, hw, L1⟩
  have a1 : L (σ.π u y) = L y := by
    have := L2 (Z1 u hu y)
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  have a2 : L (σ.π k (σ.π u y)) = L (σ.π u y) := by
    have := L2 (Z2 k hk hd (σ.π u y))
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  have a3 : L (σ.π (mG (tA μ)) (σ.π k (σ.π u y))) = lam z μ * L (σ.π k (σ.π u y)) := by
    have := L2 (Z3 μ (σ.π k (σ.π u y)))
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero, map_smul, smul_eq_mul] at this
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, a3, a2, a1]
  rfl
theorem fr_core (hU : UnitaryLift.Unr E) (hs : ¬ Split v) (hn : 1 ≤ n) (σ : Rp (LocalOddUnitary n v)) (hsm : SymplecticTransfer.Smooth σ.π)
    (had : SymplecticTransfer.Admis σ.π) (z : Fin n → ℂˣ) (hG : gen σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (ΛI n v) nG (chT (UnitaryLift.uEig z)) ≠ ⊥) :
    ∃ L, SphericalIntertwinerFunctionals.IsUnramifiedEigenfunctional σ z L ∧ ∃ y ∈ fx σ (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v), L y ≠ 0 := by
  obtain ⟨Φ, p1, p2, w, hw, h0⟩ := exists_Phi hU hs hn σ hsm had z hG
  exact L_of_Phi hs hn hsm z Φ p1 p2 hw h0
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
theorem iwahoriOperatorEigenvalues_holds : SphericalIntertwinerFunctionals.IwahoriOperatorEigenvalues := fun E _ _ n v hU hs hn => ⟨fun _ => mem_unitaryIwahori_iff hs, fun _ ht => ev_core hU hs hn ht⟩
theorem iwahoriSemigroupProperties_holds : SphericalIntertwinerFunctionals.IwahoriSemigroupProperties := fun E _ _ n v hU hs hn => torusCharacter_mul_and_exists_coordinate hs hn
theorem intertwinerFunctionals_thirdCondition_holds : SphericalIntertwinerFunctionals.FrobeniusEigenfunctional := fun E _ _ n v hU hs hn σ hsm had z hG => fr_core hU hs hn σ hsm had z hG
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals
section gen
variable {H : Type} [Group H]
def fr (P : Submodule ℂ (H → ℂ)) (hP : IsRightInvariantSpace P) : Rp H := ⟨P, hP.rep⟩
def qr (ρ : Rp H) (N : Submodule ℂ ρ.Y) (hN : LocalHarmonicAnalysis.Jac.Inv ρ.π N) : Rp H := ⟨ρ.Y ⧸ N, LocalHarmonicAnalysis.Jac.quo ρ.π N hN⟩
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
abbrev UnramifiedPrincipalSeriesSpan (v : V E) (z : Fin n → ℂˣ) : Submodule ℂ (LocalOddUnitary n v → ℂ) := Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)
theorem rightTranslate_mem_unramifiedPrincipalSeries {z : Fin n → ℂˣ} (h : LocalOddUnitary n v) {f : LocalOddUnitary n v → ℂ} (hf : f ∈ UnitaryLift.unramifiedPrincipalSeriesInert v z) : rt h f ∈ UnitaryLift.unramifiedPrincipalSeriesInert v z := by
  refine ⟨?_, fun u hu μ k hk hd g => ?_⟩
  · obtain ⟨J, hJ, hJf⟩ := SymplecticTransfer.smooth_iff_exists_open_subgroup.1 hf.1
    have hJ' : IsOpen ((J.map (MulAut.conj h).toMonoidHom : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) := by
      have : ((J.map (MulAut.conj h).toMonoidHom : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) = (fun x => h⁻¹ * x * h) ⁻¹' (J : Set _) := by
        ext x; simp only [Subgroup.coe_map, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
        · intro hx; exact ⟨_, hx, by simp [mul_assoc]⟩
      rw [this]; exact hJ.preimage (by fun_prop)
    refine SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨_, hJ', ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    funext g
    have := congrFun (hJf j hj) (g * (h * j * h⁻¹) * h * j⁻¹ * j⁻¹ * j)
    simp only [rt, MulAut.conj_apply, MonoidHom.coe_coe, MulEquiv.coe_toMonoidHom] at this ⊢
    have e := congrFun (hJf j hj) (g * h)
    simp only [rt] at e
    rw [show g * (h * j * h⁻¹) * h = g * h * j by group, e]
  · show f (mG (tA μ) * k * u * g * h) = _ * f (g * h)
    rw [mul_assoc _ g h]; exact hf.2 u hu μ k hk hd (g * h)
theorem principalSeriesSpan_rightInvariant (z : Fin n → ℂˣ) : IsRightInvariantSpace (UnramifiedPrincipalSeriesSpan v z) := SymplecticTransfer.isRightInvariantSpace_span fun h f hf => Submodule.subset_span (rightTranslate_mem_unramifiedPrincipalSeries h hf)
theorem fr_smooth {z : Fin n → ℂˣ} {P : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hP : IsRightInvariantSpace P) (hle : P ≤ UnramifiedPrincipalSeriesSpan v z) : SymplecticTransfer.Smooth (fr P hP).π :=
  LocalHarmonicAnalysis.Jac.rep_smooth hP fun f hf => (EquivariantSpanVanishing.span_eqv (hle hf)).1
theorem K_cover (J : Subgroup (LocalOddUnitary n v)) (hJ : IsOpen (J : Set (LocalOddUnitary n v))) :
    ∃ t : Finset (LocalOddUnitary n v), ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∃ s ∈ t, s⁻¹ * k ∈ J := by
  obtain ⟨t, -, ht⟩ := (UnitaryLift.isCompact_oddIntegralSubgroup (n := n) (v := v)).elim_nhds_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' (J : Set _))
    (fun x _ => by
      refine (hJ.preimage (by fun_prop)).mem_nhds ?_
      simp [J.one_mem])
  refine ⟨t, fun k hk => ?_⟩
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (ht hk)
  exact ⟨s, hs, h⟩
theorem finiteDimensional_fixed_of_le_principalSeries (hU : UnitaryLift.Unr E) (hs : ¬ Split v) {z : Fin n → ℂˣ} (J : Subgroup (LocalOddUnitary n v)) (hJ : IsOpen (J : Set (LocalOddUnitary n v)))
    (P : Submodule ℂ (LocalOddUnitary n v → ℂ)) (hP : IsRightInvariantSpace P) (hle : P ≤ UnramifiedPrincipalSeriesSpan v z) : FiniteDimensional ℂ (fx (fr P hP) J) := by
  obtain ⟨t, ht⟩ := K_cover J hJ
  let e : fx (fr P hP) J →ₗ[ℂ] (t → ℂ) :=
    { toFun := fun f s => f.1.1 s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective e ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨f, hfP⟩, hfx⟩ h0
  have hf : ∀ j ∈ J, rt j f = f := fun j hj => congrArg Subtype.val (hfx ⟨j, hj⟩)
  have heq := (EquivariantSpanVanishing.span_eqv (hle hfP)).2
  apply Subtype.ext; apply Subtype.ext
  funext g
  obtain ⟨x, hx, μ, ε, k, hk, rfl⟩ := InertIwasawaDecomposition.exists_iwasawa_borel_inert hU hs g
  obtain ⟨s, hst, hsk⟩ := ht k hk
  have hε : anisotropicDiagonalElement ε ∈ UnitaryLift.OddUnitaryIntegralPoints n v := UnitaryLift.zG_mem_oddIntegralSubgroup.2 (EquivariantSpanVanishing.norm_unitary hs ε)
  have hdz : (mat (anisotropicDiagonalElement (n := n) ε)).IsDiag := by
    rw [UnitaryLift.mat_oddUnitaryCorner]; exact Matrix.IsDiag.fromBlocks Matrix.isDiag_one (Matrix.isDiag_diagonal _)
  have hd : (mat (mG (tA μ) * anisotropicDiagonalElement (n := n) ε)).IsDiag := by rw [UnitaryLift.mat_oddLevi_mul_corner_eq_diagonal]; exact Matrix.isDiag_diagonal _
  have hu := EquivariantSpanVanishing.isDiag_conj_mem_unipotent hd hx
  have e1 : f (x * mG (tA μ) * anisotropicDiagonalElement ε * k) = f (x * mG (tA μ) * anisotropicDiagonalElement ε * s) := by
    have := congrFun (hf _ hsk) (x * mG (tA μ) * anisotropicDiagonalElement ε * s)
    simpa [rt, mul_assoc] using this
  have e2 : x * mG (tA μ) * anisotropicDiagonalElement ε * s = mG (tA μ) * anisotropicDiagonalElement ε * ((mG (tA μ) * anisotropicDiagonalElement ε)⁻¹ * x * (mG (tA μ) * anisotropicDiagonalElement ε)) * s := by group
  have hs0 : f s = 0 := congrFun h0 ⟨s, hst⟩
  show f _ = 0
  rw [e1, e2, heq _ hu μ _ hε hdz s, hs0, mul_zero]
theorem mem_fx_iff_forall_fixed {G : Type} [Group G] (σ : Rp G) (J : Subgroup G) {y : σ.Y} : y ∈ fx σ J ↔ ∀ j ∈ J, σ.π j y = y :=
  ⟨fun h j hj => (Representation.mem_invariants _ _).1 h ⟨j, hj⟩, fun h => (Representation.mem_invariants _ _).2 fun k => h k.1 k.2⟩
theorem localOrderFrame_admis (hU : UnitaryLift.Unr E) (hs : ¬ Split v) {z : Fin n → ℂˣ} {P : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hP : IsRightInvariantSpace P)
    (hle : P ≤ UnramifiedPrincipalSeriesSpan v z) : SymplecticTransfer.Admis (fr P hP).π :=
  ⟨fr_smooth hP hle, fun J hJ => ⟨fx (fr P hP) J, finiteDimensional_fixed_of_le_principalSeries hU hs J hJ P hP hle, fun ξ h => (mem_fx_iff_forall_fixed _ _).2 h⟩⟩
theorem inf_K_cpt (J : Subgroup (LocalOddUnitary n v)) (hJ : IsOpen (J : Set (LocalOddUnitary n v))) :
    IsOpen ((J ⊓ UnitaryLift.OddUnitaryIntegralPoints n v : Subgroup _) : Set (LocalOddUnitary n v)) ∧ IsCompact ((J ⊓ UnitaryLift.OddUnitaryIntegralPoints n v : Subgroup _) : Set (LocalOddUnitary n v)) := by
  have ho : IsOpen ((J ⊓ UnitaryLift.OddUnitaryIntegralPoints n v : Subgroup _) : Set (LocalOddUnitary n v)) := by
    rw [Subgroup.coe_inf]; exact hJ.inter UnitaryLift.isOpen_oddIntegralSubgroup
  exact ⟨ho, UnitaryLift.isCompact_oddIntegralSubgroup.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (by rw [Subgroup.coe_inf]; exact Set.inter_subset_right)⟩
theorem qr_admis {ρ : Rp (LocalOddUnitary n v)} (h : SymplecticTransfer.Admis ρ.π) (N : Submodule ℂ ρ.Y) (hN : LocalHarmonicAnalysis.Jac.Inv ρ.π N) :
    SymplecticTransfer.Admis (qr ρ N hN).π := by
  have hs' : SymplecticTransfer.Smooth (qr ρ N hN).π := LocalHarmonicAnalysis.Jac.smooth_quo h.1 hN
  refine ⟨hs', fun J hJ => ?_⟩
  obtain ⟨ho, hc⟩ := inf_K_cpt J hJ
  obtain ⟨W, hW, hW'⟩ := h.2 _ ho
  refine ⟨W.map N.mkQ, Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hW).map _), fun ξ hξ => ?_⟩
  obtain ⟨x, -, hx, rfl⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := J ⊓ UnitaryLift.OddUnitaryIntegralPoints n v) h.1 hc (LocalHarmonicAnalysis.Jac.eqOn_mkQ hN) LocalHarmonicAnalysis.Jac.inv_top hs'
    (y := ξ) (fun j hj => hξ j hj.1) (by rw [Submodule.map_top, Submodule.range_mkQ]; trivial)
  exact ⟨x, hW' x hx, rfl⟩
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
structure InertPlaceHeckeProperties (n : ℕ) (v : V E) : Prop where
  hU : UnitaryLift.Unr E
  hs : ¬ Split v
  fin : ∀ t ∈ ΛI n v, (UnitaryTraceComparison.dc (UnitaryIwahoriSubgroup₂ n v) (nG t)).Finite
  mem : ∀ t ∈ ΛI n v, ∀ σ : Rp (LocalOddUnitary n v), ∀ y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v), hk σ (UnitaryIwahoriSubgroup₂ n v) (nG t) y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v)
  mul : ∀ t ∈ ΛI n v, ∀ t' ∈ ΛI n v, t * t' ∈ ΛI n v ∧ t * t' = t' * t ∧ ∀ α : Fin (2 * n + 1) → ℂ, (∀ i, α i ≠ 0) → chT α (t * t') = chT α t * chT α t'
  hkm : ∀ t ∈ ΛI n v, ∀ t' ∈ ΛI n v, ∀ σ : Rp (LocalOddUnitary n v), ∀ y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v),
    hk σ (UnitaryIwahoriSubgroup₂ n v) (nG t) (hk σ (UnitaryIwahoriSubgroup₂ n v) (nG t') y) = hk σ (UnitaryIwahoriSubgroup₂ n v) (nG (t * t')) y
  sep : ∃ t₀ ∈ ΛI n v, ∀ i : Fin (2 * n + 1), ∃ t ∈ ΛI n v, ∃ c : ℂ, c ≠ 0 ∧ ∀ α : Fin (2 * n + 1) → ℂ, (∀ i, α i ≠ 0) →
    chT α t = c * α i * chT α t₀
  fr : ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Admis σ.π → ∀ z : Fin n → ℂˣ, gen σ (UnitaryIwahoriSubgroup₂ n v) (ΛI n v) nG (chT (uEig z)) ≠ ⊥ →
    ∃ L, IsUnramifiedEigenfunctional σ z L ∧ ∃ y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v), L y ≠ 0
  c1 : ∀ z : Fin n → ℂˣ, FiniteDimensional ℂ (UnramifiedSeriesIwahoriFixed v z) ∧
    ∀ t ∈ ΛI n v, ∀ U : Module.End ℂ (UnramifiedSeriesIwahoriFixed v z), (∀ f, (U f).1 = hk (RR n v) (UnitaryIwahoriSubgroup₂ n v) (nG t) f.1) →
      LinearMap.trace ℂ _ U = ∑ w : UnitaryWeylGroup n, chT (uEig z ∘ w.1) t
  c2 : ∀ z : Fin n → ℂˣ, Neg z → ∀ A ≤ UnramifiedPrincipalSeriesSpan v z, IsRightInvariantSpace A → ∀ f ∈ A, f ∈ UnramifiedSeriesIwahoriFixed v z → f 1 ≠ 0 →
    ∃ e ∈ A, e 1 ≠ 0 ∧ ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k e = e
variable (h : InertPlaceHeckeProperties n v)
include h
def Sg : Subsemigroup (LocalInvolutionMatrixUnits n v) := ⟨ΛI n v, fun {a b} ha hb => (h.mul a ha b hb).1⟩
def IwahoriHeckeOperator₄ (ρ : Rp (LocalOddUnitary n v)) (k : Sg h) (y : ρ.Y) : ρ.Y := hk ρ (UnitaryIwahoriSubgroup₂ n v) (nG k.1) y
theorem iwahoriHeckeOperator_eq_sum (ρ : Rp (LocalOddUnitary n v)) (k : Sg h) (y : ρ.Y) :
    IwahoriHeckeOperator₄ h ρ k y = ∑ c ∈ (h.fin k.1 k.2).toFinset, ρ.π c.out y := by
  rw [IwahoriHeckeOperator₄, hk, finsum_mem_eq_finite_toFinset_sum _ (h.fin k.1 k.2)]
theorem fam (ρ : Rp (LocalOddUnitary n v)) : Fam (fx ρ (UnitaryIwahoriSubgroup₂ n v)) (IwahoriHeckeOperator₄ h ρ) where
  mem k y hy := h.mem k.1 k.2 ρ y hy
  add k y _ z _ := by simp only [iwahoriHeckeOperator_eq_sum, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  smul k c y _ := by simp only [iwahoriHeckeOperator_eq_sum, map_smul, Finset.smul_sum]
  mul k l y hy := h.hkm k.1 k.2 l.1 l.2 ρ y hy
  comm k l := Subtype.ext (h.mul k.1 k.2 l.1 l.2).2.1
theorem familyEndomorphism_commute {V' : Type} [AddCommGroup V'] [Module ℂ V'] {X : Submodule ℂ V'} {Tg : Sg h → V' → V'} (hf : Fam X Tg) (i j) :
    Commute (FamilyEndomorphism hf i) (FamilyEndomorphism hf j) := by
  refine LinearMap.ext fun y => Subtype.ext ?_
  show Tg i (Tg j y) = Tg j (Tg i y)
  rw [hf.mul _ _ _ y.2, hf.mul _ _ _ y.2, hf.comm]
abbrev ExponentEigenspace (ρ : Rp (LocalOddUnitary n v)) (ψ : LocalInvolutionMatrixUnits n v → ℂ) : Submodule ℂ ρ.Y := gen ρ (UnitaryIwahoriSubgroup₂ n v) (ΛI n v) nG ψ
theorem ge_eq (ρ : Rp (LocalOddUnitary n v)) (ψ : LocalInvolutionMatrixUnits n v → ℂ) :
    ExponentEigenspace ρ ψ = (SimultaneousGenEigenspace (FamilyEndomorphism (fam h ρ)) fun k => ψ k.1).map (fx ρ (UnitaryIwahoriSubgroup₂ n v)).subtype := by
  rw [← genEigenvectorSpan_eq_map]
  show Submodule.span ℂ _ = Submodule.span ℂ _
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Subtype.forall]
  rfl
theorem mem_ge (ρ : Rp (LocalOddUnitary n v)) (ψ : LocalInvolutionMatrixUnits n v → ℂ) {y : ρ.Y} : y ∈ ExponentEigenspace ρ ψ ↔ y ∈ fx ρ (UnitaryIwahoriSubgroup₂ n v) ∧
    ∀ t ∈ ΛI n v, ∃ m : ℕ, (fun y => hk ρ (UnitaryIwahoriSubgroup₂ n v) (nG t) y - ψ t • y)^[m] y = 0 := by
  constructor
  · intro hy
    rw [ge_eq h] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x.2, fun t ht => ?_⟩
    rw [SetLike.mem_coe, SimultaneousGenEigenspace, Module.End.mem_iInf_maxGenEigenspace_iff] at hx
    obtain ⟨m, hm⟩ := hx ⟨t, ht⟩
    refine ⟨m, ?_⟩
    have := iter (fam h ρ) ⟨t, ht⟩ (ψ t) m x
    simp only [Submodule.coe_subtype]
    refine this.trans ?_
    rw [hm]; rfl
  · intro hy; exact Submodule.subset_span hy
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable (h : InertPlaceHeckeProperties n v) {ρ τ : Rp (LocalOddUnitary n v)}
include h
theorem intertwiner_iwahoriHeckeOperator (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) (k : Sg h) (y : ρ.Y) :
    q (IwahoriHeckeOperator₄ h ρ k y) = IwahoriHeckeOperator₄ h τ k (q y) := by
  simp only [iwahoriHeckeOperator_eq_sum, map_sum, hq]
theorem iter_int (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) (k : Sg h) (c : ℂ) (m : ℕ) (y : ρ.Y) :
    q ((fun y => hk ρ (UnitaryIwahoriSubgroup₂ n v) (nG k.1) y - c • y)^[m] y) = (fun y => hk τ (UnitaryIwahoriSubgroup₂ n v) (nG k.1) y - c • y)^[m] (q y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_sub, map_smul]
    congr 2
    exact intertwiner_iwahoriHeckeOperator h q hq k y
omit h in
theorem intertwiner_mem_fixedVectors (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) {J : Subgroup (LocalOddUnitary n v)} {y : ρ.Y} (hy : y ∈ fx ρ J) :
    q y ∈ fx τ J := (mem_fx_iff_forall_fixed _ _).2 fun j hj => by rw [← hq, (mem_fx_iff_forall_fixed _ _).1 hy j hj]
theorem ge_le (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) {ψ : LocalInvolutionMatrixUnits n v → ℂ} {y : ρ.Y} (hy : y ∈ ExponentEigenspace ρ ψ) :
    q y ∈ ExponentEigenspace τ ψ := by
  obtain ⟨h1, h2⟩ := (mem_ge h ρ ψ).1 hy
  refine (mem_ge h τ ψ).2 ⟨intertwiner_mem_fixedVectors q hq h1, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h2 t ht
  exact ⟨m, by rw [← iter_int h q hq ⟨t, ht⟩ (ψ t) m y]; simp only [hm, map_zero]⟩
theorem ge_inj (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) (hi : Function.Injective q) {ψ : LocalInvolutionMatrixUnits n v → ℂ} {y : ρ.Y}
    (hy : y ∈ fx ρ (UnitaryIwahoriSubgroup₂ n v)) (hy' : q y ∈ ExponentEigenspace τ ψ) : y ∈ ExponentEigenspace ρ ψ := by
  refine (mem_ge h ρ ψ).2 ⟨hy, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := ((mem_ge h τ ψ).1 hy').2 t ht
  refine ⟨m, hi ?_⟩
  rw [map_zero, ← hm]
  exact iter_int h q hq ⟨t, ht⟩ (ψ t) m y
theorem ge_surj (q : ρ.Y →ₗ[ℂ] τ.Y) (hq : ∀ g y, q (ρ.π g y) = τ.π g (q y)) (hsu : Function.Surjective q)
    (h1 : SymplecticTransfer.Smooth ρ.π) (h2 : SymplecticTransfer.Smooth τ.π) [FiniteDimensional ℂ (fx ρ (UnitaryIwahoriSubgroup₂ n v))] [FiniteDimensional ℂ (fx τ (UnitaryIwahoriSubgroup₂ n v))]
    {ψ : LocalInvolutionMatrixUnits n v → ℂ} {y : τ.Y} (hy : y ∈ ExponentEigenspace τ ψ) : ∃ x ∈ ExponentEigenspace ρ ψ, q x = y := by
  let qr : fx ρ (UnitaryIwahoriSubgroup₂ n v) →ₗ[ℂ] fx τ (UnitaryIwahoriSubgroup₂ n v) := q.restrict fun y hy => intertwiner_mem_fixedVectors q hq hy
  have hq' : ∀ k y, qr (FamilyEndomorphism (fam h ρ) k y) = FamilyEndomorphism (fam h τ) k (qr y) := fun k y => Subtype.ext (intertwiner_iwahoriHeckeOperator h q hq k y.1)
  have hs' : Function.Surjective qr := by
    rintro ⟨y, hy⟩
    obtain ⟨x, -, hx, rfl⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := UnitaryIwahoriSubgroup₂ n v) h1 (UnitaryIwahoriSubgroup.isCompact_iwahori_of_not_split h.hs) (A := ⊤) (T := q) (τ := τ.π)
      (fun g x _ => hq g x) LocalHarmonicAnalysis.Jac.inv_top h2 (y := y) ((mem_fx_iff_forall_fixed _ _).1 hy)
      (by rw [Submodule.map_top, LinearMap.range_eq_top.2 hsu]; trivial)
    exact ⟨⟨x, (mem_fx_iff_forall_fixed _ _).2 hx⟩, rfl⟩
  have e := map_genEigenspace_of_surjective _ _ (familyEndomorphism_commute h (fam h ρ)) (familyEndomorphism_commute h (fam h τ)) qr hq' hs' fun k => ψ k.1
  rw [ge_eq h] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  rw [SetLike.mem_coe, ← e] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  exact ⟨x.1, by rw [ge_eq h]; exact ⟨x, hx, rfl⟩, rfl⟩
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem torusCharacter_ne_zero₂ (α : Fin (2 * n + 1) → ℂ) (hα : ∀ i, α i ≠ 0) (t : LocalInvolutionMatrixUnits n v) : chT α t ≠ 0 := by
  have hq : ((UnitaryLift.residueCardAbove v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (UnitaryLift.residueCardAbove_pos₂ v).ne'
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (mul_ne_zero (hα i) (zpow_ne_zero _ hq))
variable (h : InertPlaceHeckeProperties n v)
include h
theorem chi_inj {α β : Fin (2 * n + 1) → ℂ} (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (e : ∀ k : Sg h, chT α k.1 = chT β k.1) : α = β := by
  obtain ⟨t₀, h₀, H⟩ := h.sep
  funext i
  obtain ⟨t, ht, c, hc, H'⟩ := H i
  have e1 := e ⟨t, ht⟩
  have e0 := e ⟨t₀, h₀⟩
  simp only at e1 e0
  rw [H' α hα, H' β hβ, e0] at e1
  exact mul_left_cancel₀ hc (mul_right_cancel₀ (torusCharacter_ne_zero₂ β hβ t₀) e1)
theorem heckeFamily_principalSeries_iwahoriFixed (z : Fin n → ℂˣ) : Fam (UnramifiedSeriesIwahoriFixed v z) (IwahoriHeckeOperator₄ h (RR n v)) where
  mem k y hy := by
    refine ⟨?_, h.mem k.1 k.2 (RR n v) y hy.2⟩
    have e : (IwahoriHeckeOperator₄ h (RR n v) k y : LocalOddUnitary n v → ℂ) = ∑ c ∈ (h.fin k.1 k.2).toFinset, SymplecticTransfer.rt c.out y := iwahoriHeckeOperator_eq_sum h (RR n v) k y
    have m : (∑ c ∈ (h.fin k.1 k.2).toFinset, SymplecticTransfer.rt c.out y) ∈ UnramifiedPrincipalSeriesSpan v z :=
      Submodule.sum_mem (UnramifiedPrincipalSeriesSpan v z) fun c _ => principalSeriesSpan_rightInvariant z c.out y hy.1
    rw [← e] at m
    exact m
  add k y hy z' hz := (fam h (RR n v)).add k y hy.2 z' hz.2
  smul k c y hy := (fam h (RR n v)).smul k c y hy.2
  mul k l y hy := (fam h (RR n v)).mul k l y hy.2
  comm := (fam h (RR n v)).comm
omit h in
theorem tr_one {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (X : Submodule ℂ W) :
    trOn X (1 : Module.End ℂ W) = Module.finrank ℂ X := by
  have hh : ∀ y ∈ X, (1 : Module.End ℂ W) y ∈ X := fun y hy => hy
  rw [trOn, dif_pos hh, ← LinearMap.trace_one]
  congr 1
theorem finrank_genEigenspace_principalSeries_eq_card (z z' : Fin n → ℂˣ) [FiniteDimensional ℂ (UnramifiedSeriesIwahoriFixed v z)] :
    Module.finrank ℂ (SimultaneousGenEigenspace (FamilyEndomorphism (heckeFamily_principalSeries_iwahoriFixed h z)) fun k => chT (uEig z') k.1) =
      (Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig z').card := by
  set T := FamilyEndomorphism (heckeFamily_principalSeries_iwahoriFixed h z) with hT
  have hc := familyEndomorphism_commute h (heckeFamily_principalSeries_iwahoriFixed h z)
  let S := (finite_simultaneousGenEigenspace_ne_bot T hc).toFinset
  let χ : UnitaryWeylGroup n → Sg h → ℂ := fun w k => chT (uEig z ∘ w.1) k.1
  let ψ₀ : Sg h → ℂ := fun k => chT (uEig z') k.1
  let s := S ∪ Finset.univ.image χ
  let d : (Sg h → ℂ) → ℂ := fun ψ => Module.finrank ℂ (SimultaneousGenEigenspace T ψ)
  let e : (Sg h → ℂ) → ℂ := fun ψ => ((Finset.univ.filter fun w => χ w = ψ).card : ℂ)
  have hne : ∀ w : UnitaryWeylGroup n, ∀ i, (uEig z ∘ w.1) i ≠ 0 := fun w i => uEig_ne z _
  have hd0 : ∀ ψ, ψ ∉ S → d ψ = 0 := fun ψ hψ => by
    have : SimultaneousGenEigenspace T ψ = ⊥ := by
      by_contra h'
      exact hψ ((finite_simultaneousGenEigenspace_ne_bot T hc).mem_toFinset.2 h')
    simp [d, this]
  have tr1 : ∀ x : Sg h, ∑ ψ ∈ s, d ψ * ψ x = ∑ w, χ w x := by
    intro x
    have a := trace_main T hc id (fun _ => rfl) 1 1 (fun i => by simp) (fun i => by simp) x
    have b := (h.c1 z).2 x.1 x.2 (T x) fun f => rfl
    simp only [one_mul, mul_one] at a
    rw [a] at b
    rw [← Finset.sum_subset (s₁ := S) Finset.subset_union_left (fun ψ _ hψ => by rw [hd0 ψ hψ, zero_mul])]
    rw [← show ∑ w : UnitaryWeylGroup n, chT (uEig z ∘ w.1) x.1 = ∑ w, χ w x from rfl, ← b]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [tr_one, mul_comm]
  have tr2 : ∀ x : Sg h, ∑ ψ ∈ s, e ψ * ψ x = ∑ w, χ w x := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := χ)
      (fun w _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ x) (fun w hw => by rw [(Finset.mem_filter.1 hw).2])]
    simp [e]
  have hm : ∀ ψ ∈ s, ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro ψ hψ x y
    rcases Finset.mem_union.1 hψ with h1 | h1
    · exact character_mul_of_simultaneousGenEigenspace_ne_bot T hc (fun x y => by
        refine LinearMap.ext fun f => Subtype.ext ?_
        exact ((heckeFamily_principalSeries_iwahoriFixed h z).mul x y f.1 f.2).symm) ψ ((finite_simultaneousGenEigenspace_ne_bot T hc).mem_toFinset.1 h1) x y
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h1
      exact (h.mul x.1 x.2 y.1 y.2).2.2 _ (hne w)
  have key := dedekind_independence_magma s hm (fun ψ => d ψ - e ψ) fun x => by
    simp only [sub_mul, Finset.sum_sub_distrib, tr1, tr2, sub_self]
  obtain ⟨t₀, h₀, -⟩ := h.sep
  have hde : d ψ₀ = e ψ₀ := by
    by_cases hψ : ψ₀ ∈ s
    · have := key ψ₀ hψ ⟨t₀, h₀⟩
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (torusCharacter_ne_zero₂ _ (uEig_ne z') _))
    · have h1 : ψ₀ ∉ S := fun h' => hψ (Finset.mem_union_left _ h')
      have h2 : (Finset.univ.filter fun w => χ w = ψ₀) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w _ e' => hψ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, e'⟩
      simp only [e, h2, hd0 _ h1]; simp
  have hfil : (Finset.univ.filter fun w => χ w = ψ₀) = Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig z' := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e'; exact chi_inj h (hne w) (uEig_ne z') fun k => congrFun e' k
    · intro e'; funext k; simp only [χ, ψ₀, e']
  have : Module.finrank ℂ (SimultaneousGenEigenspace T ψ₀) = (Finset.univ.filter fun w => χ w = ψ₀).card := by
    have e' := hde
    simp only [d, e] at e'
    exact_mod_cast e'
  rw [this, hfil]
theorem finiteDimensional_iwahoriFixed_of_admissible {ρ : Rp (LocalOddUnitary n v)} (had : SymplecticTransfer.Admis ρ.π) : FiniteDimensional ℂ (fx ρ (UnitaryIwahoriSubgroup₂ n v)) := by
  obtain ⟨W, hW, hW'⟩ := had.2 _ (UnitaryIwahoriSubgroup.isOpen_iwahori_of_not_split h.hs)
  exact Submodule.finiteDimensional_of_le fun y hy => hW' y ((mem_fx_iff_forall_fixed _ _).1 hy)
theorem mult_fr (z z' : Fin n → ℂˣ) : Module.finrank ℂ (ExponentEigenspace (fr (UnramifiedPrincipalSeriesSpan v z) (principalSeriesSpan_rightInvariant z)) (chT (uEig z'))) =
    (Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig z').card := by
  have := (h.c1 z).1
  set ρ := fr (UnramifiedPrincipalSeriesSpan v z) (principalSeriesSpan_rightInvariant z) with hρ
  have := finiteDimensional_iwahoriFixed_of_admissible h (localOrderFrame_admis (z := z) h.hU h.hs (principalSeriesSpan_rightInvariant z) le_rfl)
  have hι : ∀ g y, (UnramifiedPrincipalSeriesSpan v z).subtype (ρ.π g y) = (RR n v).π g ((UnramifiedPrincipalSeriesSpan v z).subtype y) := fun g y => rfl
  let q : fx ρ (UnitaryIwahoriSubgroup₂ n v) →ₗ[ℂ] UnramifiedSeriesIwahoriFixed v z := (((UnramifiedPrincipalSeriesSpan v z).subtype ∘ₗ (fx ρ (UnitaryIwahoriSubgroup₂ n v)).subtype)).codRestrict (UnramifiedSeriesIwahoriFixed v z) fun y =>
    ⟨y.1.2, intertwiner_mem_fixedVectors (τ := RR n v) (UnramifiedPrincipalSeriesSpan v z).subtype hι y.2⟩
  have hq : ∀ k y, q (FamilyEndomorphism (fam h ρ) k y) = FamilyEndomorphism (heckeFamily_principalSeries_iwahoriFixed h z) k (q y) := fun k y => Subtype.ext (intertwiner_iwahoriHeckeOperator h (τ := RR n v) (UnramifiedPrincipalSeriesSpan v z).subtype hι k y.1)
  have hinj : Function.Injective q := fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : UnramifiedSeriesIwahoriFixed v z => x.1) e))
  have hsur : Function.Surjective q := by
    rintro ⟨f, hf, hf'⟩
    refine ⟨⟨⟨f, hf⟩, (mem_fx_iff_forall_fixed _ _).2 fun j hj => Subtype.ext ((mem_fx_iff_forall_fixed (RR n v) _).1 hf' j hj)⟩, rfl⟩
  have e := map_genEigenspace_of_surjective _ _ (familyEndomorphism_commute h (fam h ρ)) (familyEndomorphism_commute h (heckeFamily_principalSeries_iwahoriFixed h z)) q hq hsur fun k => chT (uEig z') k.1
  rw [ge_eq h, ← finrank_genEigenspace_principalSeries_eq_card h z z', ← e]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _)).symm.trans
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective q hinj _))
omit h in
theorem weylMultiplicity_eq_card_stabilizer (z : Fin n → ℂˣ) : mz z = (Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig z).card := by
  rw [mz, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra BorelEigenfunctional
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem phi_mem {ρ : Rp (LocalOddUnitary n v)} (h1 : SymplecticTransfer.Smooth ρ.π) {z : Fin n → ℂˣ} {L : ρ.Y →ₗ[ℂ] ℂ} (hL : IsUnramifiedEigenfunctional ρ z L) (y : ρ.Y) :
    Φ ρ L y ∈ UnitaryLift.unramifiedPrincipalSeriesInert v z := by
  refine ⟨SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨stab ρ y, h1 y, fun j hj => ?_⟩, fun u hu μ k hk hd g => ?_⟩
  · rw [← matrixCoefficient_rightTranslate, show ρ.π j y = y from hj]
  · simp only [Φ_apply]
    rw [map_mul, Module.End.mul_apply, hL u hu μ k hk hd]
variable (h : InertPlaceHeckeProperties n v)
include h
theorem exists_sphericalVector_of_negative_exponent (ρ : Rp (LocalOddUnitary n v)) (h1 : SymplecticTransfer.Smooth ρ.π) (h2 : SymplecticTransfer.Admis ρ.π) {z : Fin n → ℂˣ} (hz : Neg z)
    (hg : ExponentEigenspace ρ (chT (uEig z)) ≠ ⊥) : ∃ y : ρ.Y, y ≠ 0 ∧ y ∈ fx ρ (UnitaryLift.OddUnitaryIntegralPoints n v) := by
  obtain ⟨L, hL, y₀, hy₀, hLy⟩ := h.fr ρ h1 h2 z hg
  let A := LinearMap.range (Φ ρ L)
  have hA : A ≤ UnramifiedPrincipalSeriesSpan v z := by
    rintro _ ⟨y, rfl⟩; exact Submodule.subset_span (phi_mem h1 hL y)
  have hR : IsRightInvariantSpace A := by
    rintro g _ ⟨y, rfl⟩; exact ⟨ρ.π g y, matrixCoefficient_rightTranslate ρ L g y⟩
  have hf : Φ ρ L y₀ ∈ UnramifiedSeriesIwahoriFixed v z := ⟨hA ⟨y₀, rfl⟩, (mem_fx_iff_forall_fixed (RR n v) _).2 fun j hj => by
    show rt j (Φ ρ L y₀) = Φ ρ L y₀
    rw [← matrixCoefficient_rightTranslate, (mem_fx_iff_forall_fixed _ _).1 hy₀ j hj]⟩
  have hf1 : Φ ρ L y₀ 1 ≠ 0 := by simpa using hLy
  obtain ⟨e, ⟨y₁, rfl⟩, he1, heK⟩ := h.c2 z hz A hA hR _ ⟨y₀, rfl⟩ hf hf1
  let T : ρ.Y →ₗ[ℂ] A := (Φ ρ L).rangeRestrict
  have hs' : SymplecticTransfer.Smooth hR.rep := LocalHarmonicAnalysis.Jac.rep_smooth hR fun f hf => (EquivariantSpanVanishing.span_eqv (hA hf)).1
  obtain ⟨x, -, hx, hTx⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := UnitaryLift.OddUnitaryIntegralPoints n v) h1 UnitaryLift.isCompact_oddIntegralSubgroup (A := ⊤) (T := T) (τ := hR.rep)
    (fun g x _ => Subtype.ext (matrixCoefficient_rightTranslate ρ L g x)) LocalHarmonicAnalysis.Jac.inv_top hs' (y := T y₁)
    (fun k hk => Subtype.ext (heK k hk)) ⟨y₁, trivial, rfl⟩
  refine ⟨x, fun e0 => he1 ?_, (mem_fx_iff_forall_fixed _ _).2 hx⟩
  have : Φ ρ L y₁ = Φ ρ L x := (congrArg Subtype.val hTx).symm
  rw [this, e0, map_zero]; rfl
theorem spherical_and_subquotient_of_genEigenspace_ne_bot (σ : Rp (LocalOddUnitary n v)) (h1 : SymplecticTransfer.Smooth σ.π) (h2 : SymplecticTransfer.Irred σ.π) (h3 : SymplecticTransfer.Admis σ.π) {z : Fin n → ℂˣ} (hz : Neg z)
    (hg : ExponentEigenspace σ (chT (uEig z)) ≠ ⊥) : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) ∧ AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ := by
  obtain ⟨y, hy, hyK⟩ := exists_sphericalVector_of_negative_exponent h σ h1 h3 hz hg
  refine ⟨⟨y, hy, (mem_fx_iff_forall_fixed _ _).1 hyK⟩, ?_⟩
  obtain ⟨L, hL, y₀, -, hLy⟩ := h.fr σ h1 h3 z hg
  exact emb σ h1 h2 z L hL fun e => hLy (by rw [e]; rfl)
section sq
variable {σ : Rp (LocalOddUnitary n v)} {z : Fin n → ℂˣ} {A : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hA : A ≤ UnramifiedPrincipalSeriesSpan v z) (hR : IsRightInvariantSpace A)
  {T : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] σ.Y} (hT : A.map T = ⊤) (hTe : ∀ g, ∀ f ∈ A, T (rt g f) = σ.π g (T f))
include hA hR hT hTe
theorem sph_a (h1 : SymplecticTransfer.Smooth σ.π) (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) :
    ∃ a ∈ A, (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k a = a) ∧ T a ≠ 0 ∧ a 1 ≠ 0 := by
  obtain ⟨y0, hy0, hy0K⟩ := hK
  have hs' : SymplecticTransfer.Smooth hR.rep := LocalHarmonicAnalysis.Jac.rep_smooth hR fun f hf => (EquivariantSpanVanishing.span_eqv (hA hf)).1
  let T' : A →ₗ[ℂ] σ.Y := T ∘ₗ A.subtype
  have hy' : y0 ∈ (⊤ : Submodule ℂ A).map T' := by
    have : y0 ∈ A.map T := hT ▸ Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := this
    exact ⟨⟨f, hf⟩, trivial, rfl⟩
  obtain ⟨x, -, hx, hTx⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := UnitaryLift.OddUnitaryIntegralPoints n v) hs' UnitaryLift.isCompact_oddIntegralSubgroup (A := ⊤) (T := T') (τ := σ.π)
    (fun g x _ => hTe g x.1 x.2) LocalHarmonicAnalysis.Jac.inv_top h1 hy0K hy'
  have hxK : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k x.1 = x.1 := fun k hk => congrArg Subtype.val (hx k hk)
  have hT0 : T x.1 ≠ 0 := fun e => hy0 (hTx.symm.trans e)
  refine ⟨x.1, x.2, hxK, hT0, fun h0 => hT0 ?_⟩
  rw [EquivariantSpanVanishing.vanish h.hU h.hs (EquivariantSpanVanishing.span_eqv (hA x.2)).2 hxK h0, map_zero]
omit hA hR hT hTe in
theorem sph_all {a f : LocalOddUnitary n v → ℂ} (ha : a ∈ UnramifiedPrincipalSeriesSpan v z) (haK : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k a = a) (ha1 : a 1 ≠ 0)
    (hf : f ∈ UnramifiedPrincipalSeriesSpan v z) (hfK : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k f = f) : f = (f 1 / a 1) • a := by
  have hm : f - (f 1 / a 1) • a ∈ UnramifiedPrincipalSeriesSpan v z := sub_mem hf (Submodule.smul_mem _ _ ha)
  have := EquivariantSpanVanishing.vanish h.hU h.hs (EquivariantSpanVanishing.span_eqv hm).2 (fun k hk => by
    funext g
    have e1 := congrFun (hfK k hk) g; have e2 := congrFun (haK k hk) g
    simp only [rt] at e1 e2 ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, e1, e2]) (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
  exact sub_eq_zero.1 this
end sq
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra BorelEigenfunctional
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (h : InertPlaceHeckeProperties n v)
  {σ : Rp (LocalOddUnitary n v)} {z : Fin n → ℂˣ} {A : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hA : A ≤ UnramifiedPrincipalSeriesSpan v z) (hR : IsRightInvariantSpace A)
  {T : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] σ.Y} (hT : A.map T = ⊤) (hTe : ∀ g, ∀ f ∈ A, T (rt g f) = σ.π g (T f))
include h hA hR hT hTe
theorem step (h1 : SymplecticTransfer.Smooth σ.π) (h3 : SymplecticTransfer.Admis σ.π) (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) {z' : Fin n → ℂˣ} (hz' : Neg z') :
    Module.finrank ℂ (ExponentEigenspace σ (chT (uEig z'))) = Module.finrank ℂ (ExponentEigenspace (fr (UnramifiedPrincipalSeriesSpan v z) (principalSeriesSpan_rightInvariant z)) (chT (uEig z'))) := by
  obtain ⟨a, haA, haK, hTa, ha1⟩ := sph_a h hA hR hT hTe h1 hK
  set ψ : LocalInvolutionMatrixUnits n v → ℂ := chT (uEig z') with hψ
  set ρ := fr (UnramifiedPrincipalSeriesSpan v z) (principalSeriesSpan_rightInvariant z) with hρ
  have ρa : SymplecticTransfer.Admis ρ.π := localOrderFrame_admis (z := z) h.hU h.hs (principalSeriesSpan_rightInvariant z) le_rfl
  let B := A ⊓ LinearMap.ker T
  have hB : B ≤ UnramifiedPrincipalSeriesSpan v z := inf_le_left.trans hA
  have hBR : IsRightInvariantSpace B := fun g f hf => ⟨hR g f hf.1, by
    have e : T f = 0 := hf.2
    show T (rt g f) = 0
    rw [hTe g f hf.1, e, map_zero]⟩
  have gB : ExponentEigenspace (fr B hBR) ψ = ⊥ := by
    by_contra hne
    obtain ⟨y, hy, hyK⟩ := exists_sphericalVector_of_negative_exponent h _ (fr_smooth hBR hB) (localOrderFrame_admis h.hU h.hs hBR hB) hz' hne
    have e := sph_all h (hA haA) haK ha1 (hB y.2) fun k hk => congrArg Subtype.val ((mem_fx_iff_forall_fixed _ _).1 hyK k hk)
    have e0 : T y.1 = 0 := y.2.2
    rw [e, map_smul] at e0
    have c0 := (smul_eq_zero.1 e0).resolve_right hTa
    rw [c0, zero_smul] at e
    exact hy (Subtype.ext e)
  let N : Submodule ℂ ρ.Y := A.comap (UnramifiedPrincipalSeriesSpan v z).subtype
  have hN : LocalHarmonicAnalysis.Jac.Inv ρ.π N := fun g x hx => hR g x.1 hx
  have qa := qr_admis ρa N hN
  have gQ : ExponentEigenspace (qr ρ N hN) ψ = ⊥ := by
    by_contra hne
    obtain ⟨ξ, hξ, hξK⟩ := exists_sphericalVector_of_negative_exponent h _ qa.1 qa hz' hne
    obtain ⟨x, -, hx, rfl⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := UnitaryLift.OddUnitaryIntegralPoints n v) ρa.1 UnitaryLift.isCompact_oddIntegralSubgroup (LocalHarmonicAnalysis.Jac.eqOn_mkQ hN) LocalHarmonicAnalysis.Jac.inv_top qa.1
      (y := ξ) ((mem_fx_iff_forall_fixed _ _).1 hξK) (by rw [Submodule.map_top, Submodule.range_mkQ]; trivial)
    have e := sph_all h (hA haA) haK ha1 x.2 fun k hk => congrArg Subtype.val (hx k hk)
    refine hξ ((Submodule.Quotient.mk_eq_zero N).2 ?_)
    show x.1 ∈ A
    rw [e]; exact A.smul_mem _ haA
  have inA : ∀ y ∈ ExponentEigenspace ρ ψ, y.1 ∈ A := fun y hy => by
    have := ge_le h (τ := qr ρ N hN) N.mkQ (fun g y => rfl) hy
    rw [gQ] at this
    exact (Submodule.Quotient.mk_eq_zero N).1 this
  have fxs : ∀ {P : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hP : IsRightInvariantSpace P) (y : ρ.Y) (hy : y ∈ ExponentEigenspace ρ ψ) (hyP : y.1 ∈ P),
      (⟨y.1, hyP⟩ : (fr P hP).Y) ∈ fx (fr P hP) (UnitaryIwahoriSubgroup₂ n v) := fun hP y hy hyP => (mem_fx_iff_forall_fixed _ _).2 fun j hj =>
    Subtype.ext (congrArg (fun x : UnramifiedPrincipalSeriesSpan v z => x.1) ((mem_fx_iff_forall_fixed _ _).1 ((mem_ge h ρ ψ).1 hy).1 j hj))
  let φ : ExponentEigenspace ρ ψ →ₗ[ℂ] σ.Y := T ∘ₗ (UnramifiedPrincipalSeriesSpan v z).subtype ∘ₗ (ExponentEigenspace ρ ψ).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ h0
    have hyB : y.1 ∈ B := ⟨inA y hy, h0⟩
    have := ge_inj h (ρ := fr B hBR) (τ := ρ) (Submodule.inclusion hB) (fun g y => rfl) (Submodule.inclusion_injective hB)
      (fxs hBR y hy hyB) hy
    rw [gB] at this
    have e0 : (⟨y.1, hyB⟩ : B) = 0 := (Submodule.mem_bot ℂ).1 this
    exact Subtype.ext (Subtype.ext (congrArg (fun x : B => x.1) e0))
  let T' : (fr A hR).Y →ₗ[ℂ] σ.Y := T ∘ₗ A.subtype
  have hT' : ∀ g y, T' ((fr A hR).π g y) = σ.π g (T' y) := fun g y => hTe g y.1 y.2
  have hr : LinearMap.range φ = ExponentEigenspace σ ψ := by
    apply le_antisymm
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      have := ge_inj h (ρ := fr A hR) (τ := ρ) (Submodule.inclusion hA) (fun g y => rfl) (Submodule.inclusion_injective hA)
        (fxs hR y hy (inA y hy)) hy
      exact ge_le h T' hT' this
    · intro s hs
      have := finiteDimensional_iwahoriFixed_of_admissible h h3
      have := finiteDimensional_iwahoriFixed_of_admissible h (localOrderFrame_admis h.hU h.hs hR hA)
      have hsu : Function.Surjective T' := fun y => by
        have : y ∈ A.map T := hT ▸ Submodule.mem_top
        obtain ⟨f, hf, rfl⟩ := this
        exact ⟨⟨f, hf⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := ge_surj h T' hT' hsu (fr_smooth hR hA) h1 hs
      exact ⟨⟨Submodule.inclusion hA x, ge_le h (ρ := fr A hR) (τ := ρ) (Submodule.inclusion hA) (fun g y => rfl) hx⟩, rfl⟩
  rw [← hr, LinearMap.finrank_range_of_inj hinj]
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra BorelEigenfunctional
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (h : InertPlaceHeckeProperties n v)
theorem map_top_of {σ : Rp (LocalOddUnitary n v)} (h2 : SymplecticTransfer.Irred σ.π) {A C : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hC : IsRightInvariantSpace C) (hCA : C ≤ A)
    {T : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] σ.Y} (hTe : ∀ g, ∀ f ∈ A, T (rt g f) = σ.π g (T f)) : C.map T = ⊥ ∨ C.map T = ⊤ :=
  h2.2 _ (by rintro g _ ⟨f, hf, rfl⟩; exact ⟨rt g f, hC g f hf, hTe g f (hCA hf)⟩)
include h
theorem uniq {σ σ' : Rp (LocalOddUnitary n v)} {z : Fin n → ℂˣ} (h1 : SymplecticTransfer.Smooth σ.π) (h2 : SymplecticTransfer.Irred σ.π) (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v))
    (h1' : SymplecticTransfer.Smooth σ'.π) (h2' : SymplecticTransfer.Irred σ'.π) (hK' : AutomorphicRepresentationsGL.Fixes σ' (UnitaryLift.OddUnitaryIntegralPoints n v)) (hs : AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ)
    (hs' : AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ') :
    ∃ Q : σ'.Y →ₗ[ℂ] σ.Y, Function.Surjective Q ∧ ∀ g y, Q (σ'.π g y) = σ.π g (Q y) := by
  obtain ⟨A, hA, hR, T, hT, hTe⟩ := hs
  obtain ⟨A', hA', hR', T', hT', hTe'⟩ := hs'
  obtain ⟨a, haA, haK, hTa, ha1⟩ := sph_a h hA hR hT hTe h1 hK
  obtain ⟨a', haA', haK', hTa', ha1'⟩ := sph_a h hA' hR' hT' hTe' h1' hK'
  have e := sph_all h (hA' haA') haK' ha1' (hA haA) haK
  have haA2 : a ∈ A' := by rw [e]; exact A'.smul_mem _ haA'
  have hTa2 : T' a ≠ 0 := by
    rw [e, map_smul]; exact smul_ne_zero (div_ne_zero ha1 ha1') hTa'
  let C := A ⊓ A'
  have hC : IsRightInvariantSpace C := fun g f hf => ⟨hR g f hf.1, hR' g f hf.2⟩
  have haC : a ∈ C := ⟨haA, haA2⟩
  have c1 : C.map T = ⊤ := (map_top_of h2 hC inf_le_left hTe).resolve_left fun e0 =>
    hTa ((Submodule.mem_bot ℂ).1 (e0 ▸ Submodule.mem_map_of_mem haC))
  have c2 : C.map T' = ⊤ := (map_top_of h2' hC inf_le_right hTe').resolve_left fun e0 =>
    hTa2 ((Submodule.mem_bot ℂ).1 (e0 ▸ Submodule.mem_map_of_mem haC))
  let N := C ⊓ LinearMap.ker T'
  have hN : IsRightInvariantSpace N := fun g f hf => ⟨hC g f hf.1, by
    have e : T' f = 0 := hf.2
    show T' (rt g f) = 0
    rw [hTe' g f hf.1.2, e, map_zero]⟩
  have hNA : N ≤ A := inf_le_left.trans inf_le_left
  have n0 : N.map T = ⊥ := (map_top_of h2 hN hNA hTe).resolve_right fun e0 => by
    obtain ⟨b, hb, hbK, -, hb1⟩ := sph_a h (hNA.trans hA) hN e0 (fun g f hf => hTe g f (hNA hf)) h1 hK
    have e := sph_all h (hA' haA') haK' ha1' (hA (hNA hb)) hbK
    have e0 : T' b = 0 := hb.2
    rw [e, map_smul] at e0
    exact smul_ne_zero (div_ne_zero hb1 ha1') hTa' e0
  have k0 : ∀ f ∈ C, T' f = 0 → T f = 0 := fun f hf h0 =>
    (Submodule.mem_bot ℂ).1 (n0 ▸ Submodule.mem_map_of_mem (show f ∈ N from ⟨hf, h0⟩))
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective (T' ∘ₗ C.subtype) (by
    rw [LinearMap.range_comp, Submodule.range_subtype, c2])
  have hS' : ∀ y, T' (S y).1 = y := fun y => LinearMap.congr_fun hS y
  have hQ : ∀ f ∈ C, T (S (T' f)).1 = T f := fun f hf => by
    have := k0 ((S (T' f)).1 - f) (sub_mem (S _).2 hf) (by rw [map_sub, hS', sub_self])
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨T ∘ₗ C.subtype ∘ₗ S, fun y => ?_, fun g y => ?_⟩
  · obtain ⟨f, hf, rfl⟩ : y ∈ C.map T := c1 ▸ Submodule.mem_top
    exact ⟨T' f, hQ f hf⟩
  · obtain ⟨f, hf, rfl⟩ : y ∈ C.map T' := c2 ▸ Submodule.mem_top
    show T (S (σ'.π g (T' f))).1 = σ.π g (T (S (T' f)).1)
    rw [← hTe' g f hf.2, hQ _ (hC g f hf), hQ f hf, hTe g f hf.1]
theorem ex_sph {z : Fin n → ℂˣ} {b : LocalOddUnitary n v → ℂ} (hb : b ∈ UnramifiedPrincipalSeriesSpan v z) (hbK : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k b = b) (hb0 : b ≠ 0) :
    ∃ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π ∧ SymplecticTransfer.Irred σ.π ∧ SymplecticTransfer.Admis σ.π ∧ AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) ∧ AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ := by
  let A : Submodule ℂ (LocalOddUnitary n v → ℂ) := sInf {W | IsRightInvariantSpace W ∧ b ∈ W}
  have hA : A ≤ UnramifiedPrincipalSeriesSpan v z := sInf_le ⟨principalSeriesSpan_rightInvariant z, hb⟩
  have hR : IsRightInvariantSpace A := fun g f hf => Submodule.mem_sInf.2 fun W hW => hW.1 g f (Submodule.mem_sInf.1 hf W hW)
  have hbA : b ∈ A := Submodule.mem_sInf.2 fun W hW => hW.2
  obtain ⟨N, -, hN, hmax⟩ := zorn_le_nonempty₀ {N : Submodule ℂ (LocalOddUnitary n v → ℂ) | IsRightInvariantSpace N ∧ b ∉ N ∧ N ≤ A} (fun c hc hch y hy => by
    have hd := fun x => Submodule.mem_sSup_of_directed (z := x) ⟨y, hy⟩ hch.directedOn
    refine ⟨sSup c, ⟨fun g f hf => ?_, fun hb' => ?_, sSup_le fun W hW => (hc hW).2.2⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨W, hW, hf⟩ := (hd f).1 hf
      exact (hd _).2 ⟨W, hW, (hc hW).1 g f hf⟩
    · obtain ⟨W, hW, hf⟩ := (hd b).1 hb'
      exact (hc hW).2.1 hf) ⊥ ⟨fun g f hf => by
        rw [(Submodule.mem_bot ℂ).1 hf]; exact (Submodule.mem_bot ℂ).2 rfl, fun e => hb0 ((Submodule.mem_bot ℂ).1 e), bot_le⟩
  let N' : Submodule ℂ (fr A hR).Y := N.comap A.subtype
  have hN' : LocalHarmonicAnalysis.Jac.Inv (fr A hR).π N' := fun g x hx => hN.1 g x.1 hx
  have qa := qr_admis (localOrderFrame_admis h.hU h.hs hR hA) N' hN'
  let b' : (fr A hR).Y := ⟨b, hbA⟩
  have hb' : N'.mkQ b' ≠ 0 := fun e => hN.2.1 ((Submodule.Quotient.mk_eq_zero N').1 e)
  refine ⟨qr (fr A hR) N' hN', qa.1, ⟨⟨⟨_, _, hb'⟩⟩, fun W hW => ?_⟩, qa, ⟨N'.mkQ b', hb', fun k hk => ?_⟩, A, hA, hR, ?_⟩
  · let W' : Submodule ℂ (LocalOddUnitary n v → ℂ) := (W.comap N'.mkQ).map A.subtype
    have hW' : IsRightInvariantSpace W' := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨(fr A hR).π g x, hW g _ hx, rfl⟩
    by_cases hbW : b ∈ W'
    · right
      have hAW : A ≤ W' := sInf_le ⟨hW', hbW⟩
      refine eq_top_iff.2 fun ξ _ => ?_
      obtain ⟨x, rfl⟩ := N'.mkQ_surjective ξ
      obtain ⟨x', hx', e⟩ := hAW x.2
      have : x' = x := Subtype.ext e
      exact this ▸ hx'
    · left
      have hNW : N ≤ W' := fun f hf => ⟨⟨f, hN.2.2 hf⟩, by
        have : N'.mkQ ⟨f, hN.2.2 hf⟩ = 0 := (Submodule.Quotient.mk_eq_zero N').2 hf
        show N'.mkQ ⟨f, hN.2.2 hf⟩ ∈ W
        rw [this]; exact W.zero_mem, rfl⟩
      have hWN : W' ≤ N := hmax ⟨hW', hbW, Submodule.map_subtype_le _ _⟩ hNW
      refine eq_bot_iff.2 fun ξ hξ => ?_
      obtain ⟨x, rfl⟩ := N'.mkQ_surjective ξ
      exact (Submodule.Quotient.mk_eq_zero N').2 (hWN ⟨x, hξ, rfl⟩)
  · have : (fr A hR).π k b' = b' := Subtype.ext (hbK k hk)
    exact congrArg N'.mkQ this
  · let mk : A →ₗ[ℂ] (qr (fr A hR) N' hN').Y := N'.mkQ
    obtain ⟨T, hT⟩ : ∃ T : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] (qr (fr A hR) N' hN').Y, T ∘ₗ A.subtype = mk := LinearMap.exists_extend mk
    have hT' : ∀ x : A, T x.1 = mk x := fun x => LinearMap.congr_fun hT x
    refine ⟨T, eq_top_iff.2 fun ξ _ => ?_, fun g f hf => ?_⟩
    · obtain ⟨x, rfl⟩ := N'.mkQ_surjective ξ
      exact ⟨x.1, x.2, hT' x⟩
    · rw [hT' ⟨f, hf⟩, hT' ⟨rt g f, hR g f hf⟩]; rfl
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open NumberField Matrix Filter Topology
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ uEig mat LocalCocharacter mG tA anisotropicDiagonalElement OddUnitaryBorelRadical SemilocalCompletion)
open AutomorphicComparison (Rp)
open SymplecticTransfer (IsRightInvariantSpace rt FSmooth)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces

open SphericalIntertwinerFunctionals BlockTraceLinearAlgebra BorelEigenfunctional
open scoped Classical
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (h : InertPlaceHeckeProperties n v)
include h
theorem rk_sq {σ : Rp (LocalOddUnitary n v)} (h1 : SymplecticTransfer.Smooth σ.π) (h3 : SymplecticTransfer.Admis σ.π) (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) {z y : Fin n → ℂˣ}
    (hs : AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ) (hy : Neg y) : Module.finrank ℂ (ExponentEigenspace σ (chT (uEig y))) =
      (Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig y).card := by
  obtain ⟨A, hA, hR, T, hT, hTe⟩ := hs
  rw [step h hA hR hT hTe h1 h3 hK hy, mult_fr h]
omit h in
theorem card_ne {z y : Fin n → ℂˣ} (e : AutomorphicRepresentationsGL.ms (uEig z) = AutomorphicRepresentationsGL.ms (uEig y)) :
    (Finset.univ.filter fun w : UnitaryWeylGroup n => uEig z ∘ w.1 = uEig y).card ≠ 0 := by
  obtain ⟨w, hw⟩ := orbit z y e
  exact (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩).ne'
theorem ge_ne {σ : Rp (LocalOddUnitary n v)} (h1 : SymplecticTransfer.Smooth σ.π) (h3 : SymplecticTransfer.Admis σ.π) (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) {z y : Fin n → ℂˣ}
    (hs : AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ) (hy : Neg y) (e : AutomorphicRepresentationsGL.ms (uEig z) = AutomorphicRepresentationsGL.ms (uEig y)) : ExponentEigenspace σ (chT (uEig y)) ≠ ⊥ := fun e0 => by
  have := rk_sq h h1 h3 hK hs hy
  rw [e0, finrank_bot] at this
  exact card_ne e this.symm
theorem subquotient_iff_satake_multiset_eq (hneg : InertSatakeSeparation.SatakeWeylConjugateInNegativeChamber) (σ : Rp (LocalOddUnitary n v)) (h1 : SymplecticTransfer.Smooth σ.π) (h2 : SymplecticTransfer.Irred σ.π) (h3 : SymplecticTransfer.Admis σ.π)
    (hK : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)) (z z' : Fin n → ℂˣ) (hs : AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z) σ) :
    AutomorphicComparison.IsSubquotientRep (UnramifiedPrincipalSeriesSpan v z') σ ↔ AutomorphicRepresentationsGL.ms (uEig z') = AutomorphicRepresentationsGL.ms (uEig z) := by
  constructor
  · intro hs'
    obtain ⟨y, hy, e⟩ := hneg n z'
    have a := rk_sq h h1 h3 hK hs hy
    rw [rk_sq h h1 h3 hK hs' hy] at a
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (a ▸ card_ne e.symm))
    rw [← e, ← (Finset.mem_filter.1 hw).2, NegativeChamberSatake.multiset_comp_perm]
  · intro e'
    obtain ⟨y, hy, e⟩ := hneg n z
    have s1 := (spherical_and_subquotient_of_genEigenspace_ne_bot h σ h1 h2 h3 hy (ge_ne h h1 h3 hK hs hy e.symm)).2
    have g : ExponentEigenspace (fr (UnramifiedPrincipalSeriesSpan v z') (principalSeriesSpan_rightInvariant z')) (chT (uEig y)) ≠ ⊥ := fun e0 => by
      have := mult_fr h z' y
      rw [e0, finrank_bot] at this
      exact card_ne (e'.trans e.symm) this.symm
    obtain ⟨b, hb0, hbK⟩ := exists_sphericalVector_of_negative_exponent h _ (fr_smooth (principalSeriesSpan_rightInvariant z') le_rfl) (localOrderFrame_admis h.hU h.hs (principalSeriesSpan_rightInvariant z') le_rfl) hy g
    obtain ⟨σ', k1, k2, k3, kK, ks⟩ := ex_sph h b.2 (fun k hk => congrArg Subtype.val ((mem_fx_iff_forall_fixed _ _).1 hbK k hk))
      (fun e0 => hb0 (Subtype.ext e0))
    have s2 := (spherical_and_subquotient_of_genEigenspace_ne_bot h σ' k1 k2 k3 hy (ge_ne h k1 k3 kK ks hy (e'.trans e.symm))).2
    obtain ⟨Q, hQ, hQe⟩ := uniq h h1 h2 hK k1 k2 kK s1 s2
    obtain ⟨A, hA, hR, T, hT, hTe⟩ := ks
    refine ⟨A, hA, hR, Q ∘ₗ T, ?_, fun g f hf => ?_⟩
    · rw [Submodule.map_comp, hT, Submodule.map_top, LinearMap.range_eq_top.2 hQ]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hTe g f hf, hQe]
end
theorem inertLocalData_of_unramified (hM : InertHeckeMultiplicativity) (hE : IwahoriOperatorEigenvalues) (hB : IwahoriSemigroupProperties) (hF : FrobeniusEigenfunctional) (h1 : C1) (h2 : C2) (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
    (v : V E) (hU : UnitaryLift.Unr E) (hs : ¬ Split v) (hn : 1 ≤ n) : InertPlaceHeckeProperties n v where
  hU := hU
  hs := hs
  fin t ht := ((hE E n v hU hs hn).2 t ht).1
  mem t ht σ y hy := (((hE E n v hU hs hn).2 t ht).2 σ y hy).1
  mul := (hB E n v hU hs hn).1
  hkm t ht t' ht' := ((hM E n v hU hs hn).2.2.2.2.2 (IwH n v) t t' ht ht').2.2.2.2.2
  sep := (hB E n v hU hs hn).2
  fr := hF E n v hU hs hn
  c1 := h1 E n v hU hs hn
  c2 := h2 E n v hU hs hn
theorem asm : SphericalIntertwinerFunctionals.SatakeConjugacyReduction := fun hM hE hB hF h1 h2 hneg =>
  ⟨fun E _ _ n v hU hs hn σ k1 k2 k3 hK z hz hsq =>
    (rk_sq (inertLocalData_of_unramified hM hE hB hF h1 h2 E n v hU hs hn) k1 k3 hK hsq hz).trans (weylMultiplicity_eq_card_stabilizer z).symm,
  fun E _ _ n v hU hs hn σ k1 k2 k3 z hz hg => spherical_and_subquotient_of_genEigenspace_ne_bot (inertLocalData_of_unramified hM hE hB hF h1 h2 E n v hU hs hn) σ k1 k2 k3 hz hg,
  fun E _ _ n v hU hs hn σ k1 k2 k3 hK z z' hsq => subquotient_iff_satake_multiset_eq (inertLocalData_of_unramified hM hE hB hF h1 h2 E n v hU hs hn) hneg σ k1 k2 k3 hK z z' hsq⟩
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
