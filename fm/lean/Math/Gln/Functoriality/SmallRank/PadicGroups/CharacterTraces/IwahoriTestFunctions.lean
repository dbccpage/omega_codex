import Gln.Functoriality.SmallRank.PadicGroups.CharacterTraces.IndicatorTraces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def a0 (N : ℕ) : Fin N → ℤ := fun i => 3 * ((N : ℤ) - i)
theorem a0_anti : StrictAnti (a0 N) := fun i j h => by
  have : (i : ℤ) < j := by exact_mod_cast h
  simp only [a0]; omega
def ak (N k : ℕ) : Fin N → ℤ := ((k : ℤ) + 1) • a0 N
theorem strictAnti_ak (k : ℕ) : StrictAnti (ak N k) := fun i j h => by
  have := a0_anti h
  simp only [ak, Pi.smul_apply, smul_eq_mul]
  nlinarith
abbrev IwahoriSubgroup₅ (w : Pl E) (N : ℕ) : Subgroup (GLv (Fin N) w) := AutomorphicRepresentationsGL.Iw w N
abbrev iwahoriVolume (w : Pl E) (N : ℕ) : ℝ := (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))).real (IwahoriSubgroup₅ w N)
def fk (w : Pl E) (N k : ℕ) : GLv (Fin N) w → ℂ := ((iwahoriVolume w N : ℂ))⁻¹ • avg (IwahoriSubgroup₅ w N) (doubleCosetIndicator₄ (IwahoriSubgroup₅ w N) (SymplecticTransfer.tμ N w (ak N k)))
theorem biInv_doubleCosetIndicator (K : Subgroup (GLv (Fin N) w)) (t) : BiInv K (doubleCosetIndicator₄ K t) := fun k hk x => by
  constructor
  · refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by
      rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩, fun ⟨a, ha, b, hb, e⟩ => ⟨k * a, mul_mem hk ha, b, hb, by
      rw [e]; group⟩⟩
  · refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
      rw [← mul_assoc, ← e]; group⟩, fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, by
      rw [e]; group⟩⟩
theorem dcf_iwahori_conj_invariant (t) : ∀ j ∈ IwahoriSubgroup₅ w N, ∀ x, doubleCosetIndicator₄ (IwahoriSubgroup₅ w N) t (j⁻¹ * x * j) = doubleCosetIndicator₄ (IwahoriSubgroup₅ w N) t x := fun j hj x => by
  rw [((biInv_doubleCosetIndicator _ t) j hj _).2, ((biInv_doubleCosetIndicator _ t) _ (inv_mem hj) _).1]
theorem conjInvariant_iwahoriTestFunction (hO : LocalOrbitalIntegralBasics) (k : ℕ) : IsCompactConjugationInvariant (fk w N k) := by
  have l := conjInvariant_avg hO (SimpleTraceFormula.Iw.I_open (v := w) (n := N)) (SimpleTraceFormula.Iw.locallyConstantCompactSupport_iwahoriDoubleCoset (SymplecticTransfer.tμ N w (ak N k))) (dcf_iwahori_conj_invariant _)
  refine ⟨?_, fun κ hκ x => ?_⟩
  · have := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin l.1 SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero ((iwahoriVolume w N : ℂ))⁻¹
    rw [add_zero] at this
    exact this
  · simp only [fk, Pi.smul_apply, l.2 κ hκ x]
theorem Km_one_le_iwahori (hO : LocalOrbitalIntegralBasics) : PrincipalCongruenceSubgroup₆ w N 1 ≤ IwahoriSubgroup₅ w N := fun g hg => by
  obtain ⟨-, -, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N 1
  obtain ⟨h1, h2⟩ := (c g).1 hg
  refine SimpleTraceFormula.Iw.mem_I.2 ⟨h1, fun a b h => ?_⟩
  have := h2 a b
  have e : (g.val - 1) a b = g.val a b := by simp [Matrix.sub_apply, Matrix.one_apply, h.ne']
  rw [e, pow_one] at this
  exact this.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
theorem biInv_Km_one_fk (hO : LocalOrbitalIntegralBasics) (k : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N 1) (fk w N k) := by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N 1
  have b : BiInv (PrincipalCongruenceSubgroup₆ w N 1) (doubleCosetIndicator₄ (IwahoriSubgroup₅ w N) (SymplecticTransfer.tμ N w (ak N k))) := fun j hj x => biInv_doubleCosetIndicator _ _ j (Km_one_le_iwahori hO hj) x
  have := avg_bi (J := IwahoriSubgroup₅ w N) d b
  exact fun j hj x => by simp only [fk, Pi.smul_apply, (this j hj x).1, (this j hj x).2, and_self]
theorem exponentSum_smul (c : ℤ) (l : Fin N → ℤ) : LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) (c • l) = c * LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) l := by
  simp only [LocalHarmonicAnalysis.Jac.SS', Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
theorem characterTrace_iwahoriTestFunction (hO : LocalOrbitalIntegralBasics) {V : Rp (GLv (Fin N) w)} (ad : SymplecticTransfer.Admis V.π) : ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (AutomorphicRepresentationsGL.Fixes V (IwahoriSubgroup₅ w N) → Z ≠ 0) ∧
    ∀ k, trK V (fk w N k) = (Z.map (· ^ (k + 1))).sum := by
  have hs := ad.1
  have fd : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V.π (AutomorphicRepresentationsGL.Iw w N)) := SymplecticTransfer.LB.fd_adm ad SimpleTraceFormula.Iw.I_open
  let θ : ℕ → Module.End ℂ (SymplecticTransfer.LB.fx V.π (AutomorphicRepresentationsGL.Iw w N)) := fun k => SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs (ak N k)
  have hsum : ∀ k, θ (k + 1) = θ 0 * θ k := fun k => by
    have e : ak N (k + 1) = ak N 0 + ak N k := by
      funext x; simp only [ak, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    show SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs _ = _
    rw [e]; exact SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs (strictAnti_ak 0).antitone (strictAnti_ak k).antitone
  have comm : ∀ i j, Commute (θ i) (θ j) := fun i j => by
    show SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs _ * SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs _ = SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs _ * SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs _
    rw [← SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs (strictAnti_ak i).antitone (strictAnti_ak j).antitone, ← SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs (strictAnti_ak j).antitone (strictAnti_ak i).antitone, add_comm]
  obtain ⟨M, m1, m2, m3⟩ := SimpleTraceFormula.Iw.mult _ _ θ comm rfl
  have pw : ∀ χ ∈ M, χ 0 ≠ 0 ∧ ∀ k, χ k = χ 0 ^ (k + 1) := fun χ h => by
    obtain ⟨l, l0, hl⟩ := m3 χ h
    obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := not_forall.1 fun e => l0 (LinearMap.ext e)
    refine ⟨fun e => l0 (LinearMap.ext fun x => ?_), fun k => ?_⟩
    · obtain ⟨x', rfl⟩ := LinearMap.surjective_of_injective (SimpleTraceFormula.Iw.UU_injective_of_antitone hs (strictAnti_ak (N := N) 0).antitone) x
      have := hl 0 x'
      rw [e, zero_mul] at this
      exact this
    · induction k with
      | zero => simp
      | succ k ih =>
        refine mul_right_cancel₀ hy ?_
        rw [← hl, hsum, Module.End.mul_apply, hl, hl, ih]
        ring
  set q : ℂ := (SymplecticTransfer.qv w : ℂ) with hq
  have q0 : q ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  set s₀ : ℤ := LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) (a0 N) with hs₀
  refine ⟨M.map fun χ => q ^ s₀ * χ 0, fun h => ?_, fun ⟨y, y0, hy⟩ e => ?_, fun k => ?_⟩
  · obtain ⟨χ, h1, h2⟩ := Multiset.mem_map.1 h
    exact mul_ne_zero (zpow_ne_zero _ q0) (pw χ h1).1 h2
  · have h1 : 0 < Module.finrank ℂ (SymplecticTransfer.LB.fx V.π (AutomorphicRepresentationsGL.Iw w N)) :=
      Module.finrank_pos_iff.2 ⟨⟨⟨y, hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
    rw [Multiset.map_eq_zero] at e
    rw [e, Multiset.card_zero] at m1
    omega
  · have v0 : (iwahoriVolume w N : ℂ) ≠ 0 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt
    have l := SimpleTraceFormula.Iw.locallyConstantCompactSupport_iwahoriDoubleCoset (v := w) (n := N) (SymplecticTransfer.tμ N w (ak N k))
    have e1 := SimpleTraceFormula.Iw.trace_doubleCoset_eq_trace_iwahoriHeckeOperator (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) SimpleTraceFormula.operatorDatum hs (strictAnti_ak (N := N) k).antitone
    have e2 : LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) (ak N k) = ((k : ℤ) + 1) * s₀ := exponentSum_smul _ _
    have e3 : SymplecticTransfer.tμ N w (ak N k) = LocalHarmonicAnalysis.Jac.tG w (ak N k) := Units.ext rfl
    rw [fk, characterTrace_smul ad (lcc_avg_of_isOpen hO SimpleTraceFormula.Iw.I_open l), characterTrace_avg hO SimpleTraceFormula.Iw.I_open l ad, trK, e3, e1, e2]
    have e4 := m2 k
    have e5 : LinearMap.trace ℂ _ (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs (ak N k)) = (M.map (· k)).sum := e4
    rw [e5, Multiset.map_map]
    have e6 : (M.map ((· ^ (k + 1)) ∘ fun χ : ℕ → ℂ => q ^ s₀ * χ 0)) = M.map fun χ => (q ^ s₀) ^ (k + 1) * χ k :=
      Multiset.map_congr rfl fun χ h => by
        simp only [Function.comp, mul_pow]; rw [(pw χ h).2 k]
    rw [e6, Multiset.sum_map_mul_left]
    have e7 : (q ^ s₀) ^ (k + 1) = q ^ (((k : ℤ) + 1) * s₀) := by
      rw [mul_comm, _root_.zpow_mul, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [e7]
    field_simp
    exact mul_comm _ _
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section part
variable {X : Type} [MeasurableSpace X]
theorem int_part (m : Measure X) {ι : Type} (s : Finset ι) (E : ι → Set X) (c : ι → ℂ) (H : X → ℂ) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hf : ∀ i ∈ s, m (E i) ≠ ⊤) (hH : ∀ i ∈ s, ∀ x ∈ E i, H x = c i) (cov : ∀ x, H x ≠ 0 → ∃ i ∈ s, x ∈ E i)
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ x, x ∈ E i → x ∈ E j → i = j) : ∫ x, H x ∂m = ∑ i ∈ s, (m.real (E i) : ℂ) * c i := by
  have e : H = fun x => ∑ i ∈ s, (E i).indicator (fun _ => c i) x := by
    funext x
    by_cases h : H x = 0
    · rw [h]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      by_cases hx : x ∈ E i
      · rw [Set.indicator_of_mem hx, ← hH i hi x hx, h]
      · rw [Set.indicator_of_notMem hx]
    · obtain ⟨i, hi, hx⟩ := cov x h
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => Set.indicator_of_notMem (fun hx' => hne (dis j hj i hi x hx' hx)) _,
        Set.indicator_of_mem hx, hH i hi x hx]
  rw [e, integral_finsetSum _ fun i hi => (integrable_indicator_iff (hE i hi)).2 (integrableOn_const (hf i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_indicator_const _ (hE i hi)]
  simp
end part
section lat
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
theorem add_cos (m : Measure V) [m.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts m] (Λ : AddSubgroup V)
    (hΛ : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (ψ : V → ℂ) (hψ : ∀ l ∈ Λ, ∀ n, ψ (n + l) = ψ n) (C : Set V)
    (hC : IsCompact C) (h0 : ∀ n, ψ n ≠ 0 → n ∈ C) :
    ∃ R : Finset V, (∀ r ∈ R, ∀ r' ∈ R, r - r' ∈ Λ → r = r') ∧ (∀ n, ψ n ≠ 0 → ∃ r ∈ R, n - r ∈ Λ) ∧
      ∫ n, ψ n ∂m = (m.real (Λ : Set V) : ℂ) * ∑ r ∈ R, ψ r := by
  have : DiscreteTopology (V ⧸ Λ) := QuotientAddGroup.discreteTopology hΛ
  have hfin : ((QuotientAddGroup.mk : V → V ⧸ Λ) '' C).Finite :=
    (hC.image (continuous_quotient_mk' (s := QuotientAddGroup.leftRel Λ))).finite_of_discrete
  have eE : ∀ r, {n | n - r ∈ Λ} = (fun n => -r + n) ⁻¹' (Λ : Set V) := fun r => by
    ext n; simp [sub_eq_neg_add]
  have mk_eq : ∀ x y : V, (QuotientAddGroup.mk x : V ⧸ Λ) = QuotientAddGroup.mk y ↔ x - y ∈ Λ := fun x y => by
    rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, sub_eq_add_neg]
  refine ⟨hfin.toFinset.image Quotient.out, ?_, fun n hn => ?_, ?_⟩
  · intro r hr r' hr' h
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hr'
    have := (mk_eq _ _).2 h
    rw [show (QuotientAddGroup.mk (Quotient.out q) : V ⧸ Λ) = q from Quotient.out_eq q,
      show (QuotientAddGroup.mk (Quotient.out q') : V ⧸ Λ) = q' from Quotient.out_eq q'] at this
    rw [this]
  · refine ⟨Quotient.out (QuotientAddGroup.mk n : V ⧸ Λ), Finset.mem_image.2 ⟨_, hfin.mem_toFinset.2 ⟨n, h0 n hn, rfl⟩, rfl⟩, ?_⟩
    exact (mk_eq _ _).1 (Quotient.out_eq (QuotientAddGroup.mk n : V ⧸ Λ)).symm
  · have v : ∀ r, m.real {n | n - r ∈ Λ} = m.real (Λ : Set V) := fun r => by
      rw [eE, Measure.real, Measure.real, measure_preimage_add]
    have d : ∀ i ∈ hfin.toFinset.image Quotient.out, ∀ j ∈ hfin.toFinset.image Quotient.out, ∀ x, x - i ∈ Λ → x - j ∈ Λ → i = j := by
      intro i hi j hj x h h'
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hj
      have := ((mk_eq _ _).2 h).symm.trans ((mk_eq _ _).2 h')
      rw [show (QuotientAddGroup.mk (Quotient.out q) : V ⧸ Λ) = q from Quotient.out_eq q,
        show (QuotientAddGroup.mk (Quotient.out q') : V ⧸ Λ) = q' from Quotient.out_eq q'] at this
      rw [this]
    rw [int_part m _ (fun r => {n | n - r ∈ Λ}) ψ ψ (fun r _ => ?_) (fun r _ => ?_) (fun r _ x hx => ?_) (fun x hx => ?_) d]
    · simp only [v, ← Finset.mul_sum]
    · rw [eE]; exact (hΛ.preimage (continuous_const_add _)).measurableSet
    · rw [eE, measure_preimage_add]; exact hc.measure_lt_top.ne
    · have := hψ _ hx r
      rwa [add_sub_cancel] at this
    · refine ⟨Quotient.out (QuotientAddGroup.mk x : V ⧸ Λ), Finset.mem_image.2 ⟨_, hfin.mem_toFinset.2 ⟨x, h0 x hx, rfl⟩, rfl⟩, ?_⟩
      exact (mk_eq _ _).1 (Quotient.out_eq (QuotientAddGroup.mk x : V ⧸ Λ)).symm
end lat
section lev
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def Lat (w : Pl E) (a b m : ℕ) : AddSubgroup (LocalMatrixSpace₂ w a b) where
  carrier := Metric.closedBall 0 ((SymplecticTransfer.qv w)⁻¹ ^ m)
  zero_mem' := by simp [SymplecticTransfer.residueCard_pos₃ w |>.le]
  add_mem' := fun {x y} hx hy => by
    simp only [Metric.mem_closedBall, dist_zero_right] at *
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by simpa using hx
theorem mem_Lat {m : ℕ} {l : LocalMatrixSpace₂ w a b} : l ∈ Lat w a b m ↔ ∀ i j, ‖l i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  have r0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _
  show l ∈ Metric.closedBall _ _ ↔ _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg r0]
  exact forall_congr' fun i => pi_norm_le_iff_of_nonneg r0
def Lam (c : GLv (Fin a) w) (b m : ℕ) : AddSubgroup (LocalMatrixSpace₂ w a b) where
  carrier := {n | TT c⁻¹ (1 : GLv (Fin b) w) n ∈ Lat w a b m}
  zero_mem' := by simp [(Lat w a b m).zero_mem]
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact add_mem hx hy
  neg_mem' := fun {x} hx => by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact neg_mem hx
variable {m : ℕ}
theorem Lat_open : IsOpen (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) :=
  IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ (inv_ne_zero (SymplecticTransfer.residueCard_ne_zero₄ w)))
theorem Lat_cpt : IsCompact (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) := isCompact_closedBall _ _
theorem Lam_open (c : GLv (Fin a) w) : IsOpen (Lam c b m : Set (LocalMatrixSpace₂ w a b)) :=
  Lat_open.preimage (TT c⁻¹ (1 : GLv (Fin b) w)).continuous
theorem Lam_cpt (c : GLv (Fin a) w) : IsCompact (Lam c b m : Set (LocalMatrixSpace₂ w a b)) :=
  (TT c⁻¹ (1 : GLv (Fin b) w)).toHomeomorph.isCompact_preimage.2 Lat_cpt
theorem nu_eq : nu w a b = LocalHarmonicAnalysis.MirabolicRankinSelberg.mM w a b := by
  show SymplecticTransfer.normalizedAddHaar _ _ = SymplecticTransfer.normalizedAddHaar _ _
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg zero_le_one]
  exact forall_congr' fun i => pi_norm_le_iff_of_nonneg zero_le_one
theorem nu_left (g : GLv (Fin a) w) (f : Matrix (Fin a) (Fin b) (Fv E w) → ℂ) :
    ∫ x, f (g.val * Matrix.of x) ∂nu w a b = ((‖g.val.det‖ ^ b)⁻¹ : ℝ) * ∫ x, f (Matrix.of x) ∂nu w a b := by
  rw [nu_eq]
  have := LocalHarmonicAnalysis.MirabolicRankinSelberg.int_scale (v := w) (j := a) (m := b)
    (fun g => AddMonoidHom.mk' (fun x => Matrix.of.symm (g.val * Matrix.of x : Matrix (Fin a) (Fin b) (Fv E w))) fun x y => Matrix.mul_add _ (Matrix.of x) (Matrix.of y))
    (fun g => by
      show Continuous fun x : Matrix (Fin a) (Fin b) (Fv E w) => g.val * x
      fun_prop) (fun x => by
      show (1 : LocalHarmonicAnalysis.MirabolicRankinSelberg.GG a w).val * Matrix.of x = Matrix.of x
      rw [Units.val_one, Matrix.one_mul])
    (fun g h x => Matrix.mul_assoc _ _ (Matrix.of x))
    (fun κ hκ x hx a b => by
      exact (SymplecticTransfer.norm_mul_entry_le_nonarchimedean (h := Matrix.of x) zero_le_one (zpow_pos (SymplecticTransfer.residueCard_pos₃ w) (0 : ℤ)).le (SymplecticTransfer.mem_integralGLSubgroup.1 hκ).1 hx a b).trans_eq (one_mul _))
    b 1 (by ring) (fun x => by
      show (SymplecticTransfer.tμ a w fun _ => 1).val * Matrix.of x = _
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.t1_val, Matrix.smul_mul, Matrix.one_mul]; rfl) g fun x => f (Matrix.of x)
  exact_mod_cast this
theorem Lam_vol (c : GLv (Fin a) w) : (nu w a b).real (Lam c b m : Set (LocalMatrixSpace₂ w a b)) = ‖c.val.det‖ ^ b * (nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) := by
  have hm := Lat_open (w := w) (a := a) (b := b) (m := m).measurableSet
  have hm' := Lam_open (b := b) (m := m) c |>.measurableSet
  have := nu_left (b := b) c⁻¹ fun n => (Lat w a b m : Set (LocalMatrixSpace₂ w a b)).indicator (fun _ => (1 : ℂ)) (Matrix.of.symm n)
  have e1 : (fun x : LocalMatrixSpace₂ w a b => (Lat w a b m : Set (LocalMatrixSpace₂ w a b)).indicator (fun _ => (1 : ℂ)) (Matrix.of.symm ((c⁻¹).val * Matrix.of x))) =
      (Lam c b m : Set (LocalMatrixSpace₂ w a b)).indicator fun _ => 1 := by
    funext n
    have : n ∈ (Lam c b m : Set (LocalMatrixSpace₂ w a b)) ↔ Matrix.of.symm ((c⁻¹).val * Matrix.of n) ∈ (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) := by
      show TT c⁻¹ (1 : GLv (Fin b) w) n ∈ (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) ↔ _
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.TT_apply, Units.val_one, Matrix.mul_one]; rfl
    simp only [Set.indicator, this]
  simp only [Equiv.symm_apply_apply] at this
  rw [e1, integral_indicator_const _ hm', integral_indicator_const _ hm] at this
  have e2 : ‖(c⁻¹).val.det‖ = ‖c.val.det‖⁻¹ := by
    rw [← norm_inv]; congr 1
    simp
  rw [e2] at this
  simp only [Complex.real_smul, mul_one, inv_pow, inv_inv] at this
  exact_mod_cast this
theorem norm_bm_sub_one_apply_le {x : Matrix (Fin a) (Fin a) (Fv E w)} {y : Matrix (Fin b) (Fin b) (Fv E w)} {n : Matrix (Fin a) (Fin b) (Fv E w)} {r : ℝ}
    (r0 : 0 ≤ r) (hx : ∀ i j, ‖(x - 1) i j‖ ≤ r) (hy : ∀ i j, ‖(y - 1) i j‖ ≤ r) (hn : ∀ i j, ‖n i j‖ ≤ r) (i j) :
    ‖(UnitaryTraceFormula.UltrametricIntegralMatrices.bm x y n - 1) i j‖ ≤ r := by
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_castAdd₄]
      simpa [Matrix.sub_apply, Matrix.one_apply] using hx i j
    | right j =>
      rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_natAdd₂]
      have : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.castAdd b i) (Fin.natAdd a j) = 0 :=
        Matrix.one_apply_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)
      rw [this, sub_zero]; exact hn i j
  | right i => induction j using Fin.addCases with
    | left j =>
      rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_natAdd_castAdd₃]
      have : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.natAdd a i) (Fin.castAdd b j) = 0 :=
        Matrix.one_apply_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)
      rw [this]; simpa using r0
    | right j =>
      rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_natAdd_natAdd₄]
      simpa [Matrix.sub_apply, Matrix.one_apply] using hy i j
theorem block_mem_principalCongruenceSubgroup (hO : LocalOrbitalIntegralBasics) {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n : Matrix (Fin a) (Fin b) (Fv E w)} (hx : x ∈ PrincipalCongruenceSubgroup₆ w a m) (hy : y ∈ PrincipalCongruenceSubgroup₆ w b m)
    (hn : ∀ i j, ‖n i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) : gB x y n ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := by
  obtain ⟨-, -, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  obtain ⟨-, -, ca, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨-, -, cb, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  obtain ⟨x1, x2⟩ := (ca x).1 hx
  obtain ⟨y1, y2⟩ := (cb y).1 hy
  have r1 : (SymplecticTransfer.qv w)⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)
  refine (c _).2 ⟨UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨x1, y1, fun i j => (hn i j).trans r1⟩, fun i j => ?_⟩
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.val_blockTriangularGL₂]
  exact norm_bm_sub_one_apply_le (pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _) x2 y2 hn i j
theorem lattice_norm_le_of_gB_one_one_mem_Km (hO : LocalOrbitalIntegralBasics) {n : Matrix (Fin a) (Fin b) (Fv E w)} (h : gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) n ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) (i j) :
    ‖n i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  obtain ⟨-, -, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have := ((c _).1 h).2 (Fin.castAdd b i) (Fin.natAdd a j)
  rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.val_blockTriangularGL₂, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_natAdd₂] at this
  have e : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.castAdd b i) (Fin.natAdd a j) = 0 :=
    Matrix.one_apply_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)
  rwa [e, sub_zero] at this
end lev
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b m : ℕ}
abbrev CongruenceCosetSpace (w : Pl E) (a m : ℕ) : Type := GLv (Fin a) w ⧸ PrincipalCongruenceSubgroup₆ w a m
def congruenceCosetRepresentative (q : CongruenceCosetSpace w a m) : GLv (Fin a) w := Quotient.out q
abbrev mG (w : Pl E) (N : ℕ) : Measure (GLv (Fin N) w) := SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))
theorem exists_mem_Km_eq_oc_mul (x : GLv (Fin a) w) : ∃ j ∈ PrincipalCongruenceSubgroup₆ w a m, x = congruenceCosetRepresentative (x : CongruenceCosetSpace w a m) * j := by
  have : ((congruenceCosetRepresentative (x : CongruenceCosetSpace w a m) : GLv (Fin a) w) : CongruenceCosetSpace w a m) = x := Quotient.out_eq _
  exact ⟨_, QuotientGroup.eq.1 this, by simp⟩
theorem congruenceCoset_eq_of_inv_mul_mem {q q' : CongruenceCosetSpace w a m} (h : (congruenceCosetRepresentative q)⁻¹ * congruenceCosetRepresentative q' ∈ PrincipalCongruenceSubgroup₆ w a m) : q = q' := by
  have := QuotientGroup.eq.2 h
  rwa [show ((congruenceCosetRepresentative q : GLv (Fin a) w) : CongruenceCosetSpace w a m) = q from Quotient.out_eq _, show ((congruenceCosetRepresentative q' : GLv (Fin a) w) : CongruenceCosetSpace w a m) = q' from Quotient.out_eq _] at this
theorem lat_pos : (nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨Lat_open.measure_ne_zero _ ⟨0, zero_mem _⟩, Lat_cpt.measure_lt_top.ne⟩
theorem gB_add_mul_eq_mul_gB_one_one (c : GLv (Fin a) w) (d : GLv (Fin b) w) (n : Matrix (Fin a) (Fin b) (Fv E w)) (l : Matrix (Fin a) (Fin b) (Fv E w)) :
    gB c d (n + c.val * l) = gB c d n * gB 1 1 l := by
  rw [blockTriangularGL_mul₂, mul_one, mul_one, Units.val_one, Matrix.mul_one]
  exact congrArg _ (add_comm _ _)
theorem val_cancel (c : GLv (Fin a) w) (l : Matrix (Fin a) (Fin b) (Fv E w)) : c.val * ((c⁻¹).val * l) = l := by
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
theorem lam_mem {c : GLv (Fin a) w} {l : LocalMatrixSpace₂ w a b} : l ∈ Lam c b m ↔ ∀ i j, ‖((c⁻¹).val * Matrix.of l) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  show TT c⁻¹ (1 : GLv (Fin b) w) l ∈ Lat w a b m ↔ _
  rw [mem_Lat, UnitaryTraceFormula.UltrametricIntegralMatrices.TT_apply, Units.val_one, Matrix.mul_one]
theorem shift_mem (hO : LocalOrbitalIntegralBasics) {c : GLv (Fin a) w} {l : LocalMatrixSpace₂ w a b} (hl : l ∈ Lam c b m) :
    gB 1 1 ((c⁻¹).val * Matrix.of l) ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := block_mem_principalCongruenceSubgroup hO (one_mem _) (one_mem _) (lam_mem.1 hl)
theorem integral_eq_sum_congruenceCosets (hO : LocalOrbitalIntegralBasics) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hfr : ∀ j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m, ∀ x, f (x * j) = f x)
    (Θ : GLv (Fin (a + b)) w → ℂ) (hΘr : ∀ j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m, ∀ x, Θ (x * j) = Θ x)
    (hΘn : ∀ x y (n : LocalMatrixSpace₂ w a b), Θ (gB x y (Matrix.of n)) = Θ (gB x y 0))
    (hΘ0 : ∀ h, Θ h ≠ 0 → ∃ x y, ∃ n : LocalMatrixSpace₂ w a b, ∃ j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m, h = gB x y (Matrix.of n) * j) :
    ∫ h, f h * Θ h ∂mG w (a + b) = (((mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) /
        (nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) *
      ∑ᶠ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, (((‖(congruenceCosetRepresentative p.1).val.det‖ ^ b)⁻¹ : ℝ) : ℂ) * Θ (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0) * flat f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) := by
  obtain ⟨Jo, Jc, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  obtain ⟨Ao, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨Bo, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  obtain ⟨Cx, Cy, Cn, kx, ky, kn, hC⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.pre_compact (a := a) (b := b) hf.2.isCompact
  have sup : ∀ h, f h ≠ 0 → h ∈ tsupport f := fun h e => subset_tsupport _ e
  have dA : DiscreteTopology (CongruenceCosetSpace w a m) := QuotientGroup.discreteTopology Ao
  have dB : DiscreteTopology (CongruenceCosetSpace w b m) := QuotientGroup.discreteTopology Bo
  have fa : ((QuotientGroup.mk : _ → CongruenceCosetSpace w a m) '' Cx).Finite := (kx.image QuotientGroup.continuous_mk).finite_of_discrete
  have fb : ((QuotientGroup.mk : _ → CongruenceCosetSpace w b m) '' Cy).Finite := (ky.image QuotientGroup.continuous_mk).finite_of_discrete
  set T := fa.toFinset ×ˢ fb.toFinset with hT
  have ex : ∀ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, ∃ R : Finset (LocalMatrixSpace₂ w a b), (∀ r ∈ R, ∀ r' ∈ R, r - r' ∈ Lam (congruenceCosetRepresentative p.1) b m → r = r') ∧
      (∀ n, f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n)) ≠ 0 → ∃ r ∈ R, n - r ∈ Lam (congruenceCosetRepresentative p.1) b m) ∧
      ∫ n, f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n)) ∂nu w a b =
        ((nu w a b).real (Lam (congruenceCosetRepresentative p.1) b m : Set (LocalMatrixSpace₂ w a b)) : ℂ) * ∑ r ∈ R, f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of r)) := fun p => by
    refine add_cos (nu w a b) (Lam (congruenceCosetRepresentative p.1) b m) (Lam_open _) (Lam_cpt _) (fun n => f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n)))
      (fun l hl n => ?_) Cn kn fun n e => (hC _ _ _ (sup _ e)).2.2
    have e : gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of (n + l)) = gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n) * gB 1 1 ((congruenceCosetRepresentative p.1)⁻¹.val * Matrix.of l) := by
      rw [← gB_add_mul_eq_mul_gB_one_one, val_cancel]; rfl
    show f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of (n + l))) = _
    rw [e, hfr _ (shift_mem hO hl)]
  choose R r1 r2 r3 using ex
  set g : (Σ _ : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, LocalMatrixSpace₂ w a b) → GLv (Fin (a + b)) w := fun i => gB (congruenceCosetRepresentative i.1.1) (congruenceCosetRepresentative i.1.2) (Matrix.of i.2) with hg
  have eE : ∀ i, {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} = (fun h => (g i)⁻¹ * h) ⁻¹' (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) := fun i => rfl
  have hv : ∀ i, (mG w (a + b)).real {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} = (mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) := fun i => by
    rw [eE, Measure.real, Measure.real, measure_preimage_mul]
  have hH : ∀ i ∈ T.sigma R, ∀ x ∈ {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m}, f x * Θ x = f (g i) * Θ (g i) := fun i _ x hx => by
    have e1 := hfr _ hx (g i)
    have e2 := hΘr _ hx (g i)
    rw [mul_inv_cancel_left] at e1 e2
    rw [e1, e2]
  have cov : ∀ x, f x * Θ x ≠ 0 → ∃ i ∈ T.sigma R, x ∈ {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} := fun x hx => by
    have f0 := left_ne_zero_of_mul hx
    obtain ⟨X, Y, n, j, hj, rfl⟩ := hΘ0 x (right_ne_zero_of_mul hx)
    have f1 : f (gB X Y (Matrix.of n)) ≠ 0 := by rwa [hfr j hj] at f0
    obtain ⟨hX, hY, -⟩ := hC _ _ _ (sup _ f1)
    obtain ⟨j1, h1, e1⟩ := exists_mem_Km_eq_oc_mul (m := m) X
    obtain ⟨j2, h2, e2⟩ := exists_mem_Km_eq_oc_mul (m := m) Y
    set p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m := ((X : CongruenceCosetSpace w a m), (Y : CongruenceCosetSpace w b m)) with hp
    set n' : LocalMatrixSpace₂ w a b := Matrix.of.symm (Matrix.of n * (j2⁻¹).val) with hn'
    have e3 : gB X Y (Matrix.of n) = gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n') * gB j1 j2 0 := by
      rw [blockTriangularGL_mul₂, Matrix.mul_zero, zero_add, ← e1, ← e2]
      congr 1
      simp only [hn', Equiv.apply_symm_apply, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hJ : gB j1 j2 0 ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := block_mem_principalCongruenceSubgroup hO h1 h2 fun i j => by
      simpa using pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m
    have f2 : f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n')) ≠ 0 := by
      rwa [e3, hfr _ hJ] at f1
    obtain ⟨r, hr, hl⟩ := r2 p n' f2
    refine ⟨⟨p, r⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨fa.mem_toFinset.2 ⟨X, hX, rfl⟩, fb.mem_toFinset.2 ⟨Y, hY, rfl⟩⟩, hr⟩, ?_⟩
    have e4 : gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of n') = g ⟨p, r⟩ * gB 1 1 ((congruenceCosetRepresentative p.1)⁻¹.val * Matrix.of (n' - r)) := by
      rw [hg]
      simp only []
      rw [← gB_add_mul_eq_mul_gB_one_one, val_cancel]
      congr 1
      simp
    show (g ⟨p, r⟩)⁻¹ * (gB X Y (Matrix.of n) * j) ∈ PrincipalCongruenceSubgroup₆ w (a + b) m
    rw [e3, e4, mul_assoc, mul_assoc, inv_mul_cancel_left]
    exact mul_mem (shift_mem hO hl) (mul_mem hJ hj)
  have dis : ∀ i ∈ T.sigma R, ∀ i' ∈ T.sigma R, ∀ x, x ∈ {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} → x ∈ {h | (g i')⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} → i = i' := by
    rintro ⟨p, r⟩ hi ⟨p', r'⟩ hi' x hx hx'
    have h0 : (g ⟨p, r⟩)⁻¹ * g ⟨p', r'⟩ ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := by
      have h1 : (g ⟨p, r⟩)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := hx
      have h2 : (g ⟨p', r'⟩)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := hx'
      have := mul_mem h1 (inv_mem h2)
      simpa [mul_assoc] using this
    simp only [hg, blockTriangularGL_inv₂, blockTriangularGL_mul₂] at h0
    obtain ⟨a1, a2⟩ := mem_Km_of_gB_mem_Km hO h0
    obtain rfl : p = p' := Prod.ext (congruenceCoset_eq_of_inv_mul_mem a1) (congruenceCoset_eq_of_inv_mul_mem a2)
    simp only [inv_mul_cancel] at h0
    have h1 := lattice_norm_le_of_gB_one_one_mem_Km hO h0
    have h2 : r' - r ∈ Lam (congruenceCosetRepresentative p.1) b m := lam_mem.2 fun i j => by
      have e : ((congruenceCosetRepresentative p.1)⁻¹.val * Matrix.of (r' - r)) = (congruenceCosetRepresentative p.1)⁻¹.val * Matrix.of r' + -((congruenceCosetRepresentative p.1)⁻¹.val * Matrix.of r * (congruenceCosetRepresentative p.2)⁻¹.val) * (congruenceCosetRepresentative p.2).val := by
        rw [Matrix.neg_mul, Matrix.mul_assoc _ _ (congruenceCosetRepresentative p.2).val, Units.inv_mul, Matrix.mul_one, ← sub_eq_add_neg, ← Matrix.mul_sub]
        rfl
      rw [e]
      exact h1 i j
    have := r1 p r' (Finset.mem_sigma.1 hi').2 r (Finset.mem_sigma.1 hi).2 h2
    rw [this]
  have hint : ∫ h, f h * Θ h ∂mG w (a + b) = _ := int_part (mG w (a + b)) (T.sigma R) (fun i => {h | (g i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m})
    (fun i => f (g i) * Θ (g i)) (fun h => f h * Θ h) (fun i _ => (Jo.preimage (continuous_const_mul _)).measurableSet)
    (fun i _ => by rw [eE, measure_preimage_mul]; exact Jc.measure_lt_top.ne) hH cov dis
  rw [hint, Finset.sum_sigma]
  have sub : (Function.support fun p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m => (((‖(congruenceCosetRepresentative p.1).val.det‖ ^ b)⁻¹ : ℝ) : ℂ) * Θ (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0) * flat f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2)) ⊆ T := fun p hp => by
    obtain ⟨n, hn⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.flat_supp (right_ne_zero_of_mul hp)
    obtain ⟨hX, hY, -⟩ := hC _ _ _ (sup _ hn)
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨fa.mem_toFinset.2 ⟨_, hX, Quotient.out_eq _⟩, fb.mem_toFinset.2 ⟨_, hY, Quotient.out_eq _⟩⟩)
  rw [finsum_eq_sum_of_support_subset _ sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have c0 : ((‖(congruenceCosetRepresentative p.1).val.det‖ ^ b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 (congruenceCosetRepresentative p.1).det_ne_zero))
  have l0 : (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lat_pos
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.flat_eq, r3 p, Lam_vol]
  have e : ∀ r : LocalMatrixSpace₂ w a b, (((mG w (a + b)).real {h | (g ⟨p, r⟩)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} : ℝ) : ℂ) * (f (g ⟨p, r⟩) * Θ (g ⟨p, r⟩)) =
      ((mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) : ℂ) * Θ (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0) * f (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) (Matrix.of r)) := fun r => by
    rw [hv]
    simp only [hg, hΘn]
    ring
  simp only [Finset.sum_congr rfl fun r _ => e r, ← Finset.mul_sum]
  push_cast at c0 ⊢
  field_simp
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b m : ℕ}
def ch (μ : AutomorphicRepresentationsGL.Hecke E) (x : GLv (Fin a) w) (y : GLv (Fin b) w) : ℂ :=
  ((μ.loc w (Matrix.GeneralLinearGroup.det x ^ b * Matrix.GeneralLinearGroup.det y ^ a))⁻¹ : ℂˣ) *
    ((‖x.val.det‖ ^ ((b : ℝ) / 2) * ‖y.val.det‖ ^ (-(a : ℝ) / 2) : ℝ) : ℂ)
theorem norm_det_pos₅ {n : ℕ} (x : GLv (Fin n) w) : 0 < ‖x.val.det‖ := norm_pos_iff.2 x.det_ne_zero
theorem leviCharacter_mul₂ (μ : AutomorphicRepresentationsGL.Hecke E) (x x' : GLv (Fin a) w) (y y' : GLv (Fin b) w) : ch μ (x * x') (y * y') = ch μ x y * ch μ x' y' := by
  have e : Matrix.GeneralLinearGroup.det (x * x') ^ b * Matrix.GeneralLinearGroup.det (y * y') ^ a =
      (Matrix.GeneralLinearGroup.det x ^ b * Matrix.GeneralLinearGroup.det y ^ a) * (Matrix.GeneralLinearGroup.det x' ^ b * Matrix.GeneralLinearGroup.det y' ^ a) := by
    simp only [map_mul, mul_pow]; exact mul_mul_mul_comm _ _ _ _
  have n1 : ‖(x * x').val.det‖ = ‖x.val.det‖ * ‖x'.val.det‖ := by simp [Matrix.det_mul]
  have n2 : ‖(y * y').val.det‖ = ‖y.val.det‖ * ‖y'.val.det‖ := by simp [Matrix.det_mul]
  unfold ch
  rw [e, map_mul, mul_inv, Units.val_mul, n1, n2, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast
  ring
theorem leviCharacter_one (μ : AutomorphicRepresentationsGL.Hecke E) : ch μ (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) = 1 := by simp [ch]
theorem leviCharacter_ne_zero (μ : AutomorphicRepresentationsGL.Hecke E) (x : GLv (Fin a) w) (y : GLv (Fin b) w) : ch μ x y ≠ 0 := by
  refine mul_ne_zero (Units.ne_zero _) (Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ ?_))
  · exact (Real.rpow_pos_of_pos (norm_det_pos₅ x) _).ne'
  · exact (Real.rpow_pos_of_pos (norm_det_pos₅ y) _).ne'
theorem leviCharacter_eq_one_of_unramified (μ : AutomorphicRepresentationsGL.Hecke E) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {x : GLv (Fin a) w} {y : GLv (Fin b) w} (hx : x ∈ Kw w a) (hy : y ∈ Kw w b) :
    ch μ x y = 1 := by
  have nx : ‖x.val.det‖ = 1 := SymplecticTransfer.norm_det_K hx
  have ny : ‖y.val.det‖ = 1 := SymplecticTransfer.norm_det_K hy
  have : ‖(Matrix.GeneralLinearGroup.det x ^ b * Matrix.GeneralLinearGroup.det y ^ a : (Fv E w)ˣ).val‖ = 1 := by
    simp [nx, ny]
  simp [ch, hμ _ this, nx, ny]
theorem leviTransfer_eq (μ : AutomorphicRepresentationsGL.Hecke E) (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    leviTransfer μ f x y = ch μ x y * (((‖x.val.det‖ ^ b)⁻¹ : ℝ) : ℂ) * flat f x y := by
  have e : ‖x.val.det‖ ^ (-(b : ℝ) / 2) = ‖x.val.det‖ ^ ((b : ℝ) / 2) * (‖x.val.det‖ ^ b)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_det_pos₅ x).le, ← Real.rpow_add (norm_det_pos₅ x)]
    congr 1; ring
  simp only [leviTransfer, ch, e]
  push_cast
  ring
variable (ρ : Rp (GLv (Fin a) w)) (ρ' : Rp (GLv (Fin b) w)) (μ : AutomorphicRepresentationsGL.Hecke E)
def τ (x : GLv (Fin a) w) (y : GLv (Fin b) w) : Module.End ℂ (ρ.Y ⊗[ℂ] ρ'.Y) := ch μ x y • TensorProduct.map (ρ.π x) (ρ'.π y)
theorem τ_mul (x x' : GLv (Fin a) w) (y y' : GLv (Fin b) w) : τ ρ ρ' μ (x * x') (y * y') = τ ρ ρ' μ x y * τ ρ ρ' μ x' y' := by
  simp only [τ, leviCharacter_mul₂, map_mul, TensorProduct.map_mul, smul_mul_smul_comm]
theorem τ_one : τ ρ ρ' μ (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) = 1 := by
  simp [τ, leviCharacter_one, map_one, TensorProduct.map_one]
def ParabolicInductionSpace : Submodule ℂ (GLv (Fin (a + b)) w → ρ.Y ⊗[ℂ] ρ'.Y) where
  carrier := {φ | SymplecticTransfer.FSmooth φ ∧ ∀ x y n g, φ (gB x y n * g) = τ ρ ρ' μ x y (φ g)}
  zero_mem' := ⟨SymplecticTransfer.FSmooth.zero, by simp⟩
  add_mem' := fun p q => ⟨p.1.add q.1, fun x y n g => by simp [p.2 x y n g, q.2 x y n g]⟩
  smul_mem' := fun c _ p => ⟨p.1.smul c, fun x y n g => by simp [p.2 x y n g]⟩
theorem rInv_VS : SymplecticTransfer.IsRightInvariantSpace (ParabolicInductionSpace ρ ρ' μ) := fun h f hf => ⟨hf.1.rt h, fun x y n g => by
  simp only [SymplecticTransfer.rt, mul_assoc]; exact hf.2 x y n _⟩
abbrev ParabolicInductionRep : Rp (GLv (Fin (a + b)) w) := ⟨ParabolicInductionSpace ρ ρ' μ, (rInv_VS ρ ρ' μ).rep⟩
theorem smooth_VR : SymplecticTransfer.Smooth (ParabolicInductionRep ρ ρ' μ).π :=
  LocalHarmonicAnalysis.Jac.smooth_iff.2 fun f => (show ∀ᶠ g in 𝓝 (1 : GLv (Fin (a + b)) w), SymplecticTransfer.rt g f.1 = f.1 from f.2.1.mem_nhds (by ext; simp [SymplecticTransfer.rt])).mono
    fun _ h => Subtype.ext h
@[simp] theorem VR_action_apply (g) (φ : ParabolicInductionSpace ρ ρ' μ) (x) : ((ParabolicInductionRep ρ ρ' μ).π g φ).1 x = φ.1 (x * g) := rfl
theorem iwasawa_decomposition_parabolic (g : GLv (Fin (a + b)) w) : ∃ x y, ∃ n : Matrix (Fin a) (Fin b) (Fv E w), ∃ κ ∈ Kw w (a + b), g = gB x y n * κ := by
  obtain ⟨p, k, hp, hk, e⟩ := LocalHarmonicAnalysis.Jac.iwasawa_parabolicGL (v := w) (fun i : Fin (a + b) => if (i : ℕ) < a then (1 : ℤ) else 0) g
  set A : Matrix (Fin a) (Fin a) (Fv E w) := p.val.submatrix (Fin.castAdd b) (Fin.castAdd b) with hA
  set B : Matrix (Fin a) (Fin b) (Fv E w) := p.val.submatrix (Fin.castAdd b) (Fin.natAdd a) with hB
  set D : Matrix (Fin b) (Fin b) (Fv E w) := p.val.submatrix (Fin.natAdd a) (Fin.natAdd a) with hD
  have e1 : p.val = UnitaryTraceFormula.UltrametricIntegralMatrices.bm A D B := by
    refine Matrix.ext fun i j => ?_
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => rw [UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_castAdd₄]; rfl
      | right j => rw [UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_natAdd₂]; rfl
    | right i => induction j using Fin.addCases with
      | left j =>
        rw [UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_natAdd_castAdd₃]
        exact LocalHarmonicAnalysis.Jac.mem_weightParabolicGL.1 hp (Fin.natAdd a i) (Fin.castAdd b j) (by
          beta_reduce
          rw [if_neg (by simp), if_pos (by simp)]
          exact one_pos)
      | right j => rw [UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_natAdd_natAdd₄]; rfl
  have e2 : p.val.det = A.det * D.det := by
    rw [e1, UnitaryTraceFormula.UltrametricIntegralMatrices.bm, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  have h0 : A.det * D.det ≠ 0 := e2 ▸ p.det_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (left_ne_zero_of_mul h0), Matrix.GeneralLinearGroup.mkOfDetNeZero D (right_ne_zero_of_mul h0), B, k, hk, ?_⟩
  rw [e]
  congr 1
  exact Units.ext e1
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Topology
open SymplecticTransfer.LB (fx cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
open LocalHarmonicAnalysis.Jac (ej ej_mem_fx ej_eq_self_of_mem_fx ej_eq_of_mem_fx_of_sub_mem_cv ej_sub_mem_cv)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section tens
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
  {V₁ V₂ : Type} [AddCommGroup V₁] [AddCommGroup V₂] [Module ℂ V₁] [Module ℂ V₂]
  (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ G₂ V₂)
def tensorLeftRep : Representation ℂ G₁ (V₁ ⊗[ℂ] V₂) where
  toFun g := TensorProduct.map (π₁ g) LinearMap.id
  map_one' := by rw [map_one]; exact TensorProduct.map_id
  map_mul' x y := by
    rw [map_mul]
    show TensorProduct.map ((π₁ x).comp (π₁ y)) (LinearMap.id.comp LinearMap.id) = (TensorProduct.map (π₁ x) LinearMap.id).comp (TensorProduct.map (π₁ y) LinearMap.id)
    rw [TensorProduct.map_comp]
def tensorRightRep : Representation ℂ G₂ (V₁ ⊗[ℂ] V₂) where
  toFun g := TensorProduct.map LinearMap.id (π₂ g)
  map_one' := by rw [map_one]; exact TensorProduct.map_id
  map_mul' x y := by
    rw [map_mul]
    show TensorProduct.map (LinearMap.id.comp LinearMap.id) ((π₂ x).comp (π₂ y)) = (TensorProduct.map LinearMap.id (π₂ x)).comp (TensorProduct.map LinearMap.id (π₂ y))
    rw [TensorProduct.map_comp]
variable {π₁ π₂}
theorem smooth_tensorLeftRep (hs : SymplecticTransfer.Smooth π₁) : SymplecticTransfer.Smooth (tensorLeftRep π₁ (V₂ := V₂)) := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact (LocalHarmonicAnalysis.Jac.smooth_iff.1 hs u).mono fun g h => by simp [tensorLeftRep, h]
  | add x y hx hy => exact (hx.and hy).mono fun g h => by simp [h.1, h.2]
theorem smooth_tensorRightRep (hs : SymplecticTransfer.Smooth π₂) : SymplecticTransfer.Smooth (tensorRightRep π₂ (V₁ := V₁)) := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact (LocalHarmonicAnalysis.Jac.smooth_iff.1 hs v).mono fun g h => by simp [tensorRightRep, h]
  | add x y hx hy => exact (hx.and hy).mono fun g h => by simp [h.1, h.2]
theorem e_left (hs : SymplecticTransfer.Smooth π₁) {J : Subgroup G₁} (c : IsCompact (J : Set G₁)) {y : V₁ ⊗[ℂ] V₂} (hy : y ∈ fx (tensorLeftRep π₁ (V₂ := V₂)) J) :
    TensorProduct.map (ej hs c) LinearMap.id y = y := by
  have a : ∀ y : V₁ ⊗[ℂ] V₂, TensorProduct.map (ej hs c) LinearMap.id y ∈ fx (tensorLeftRep π₁ (V₂ := V₂)) J := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      intro j hj
      simp [tensorLeftRep, ej_mem_fx hs c u j hj]
    | add x y hx hy => simpa using add_mem hx hy
  have b : ∀ y : V₁ ⊗[ℂ] V₂, TensorProduct.map (ej hs c) LinearMap.id y - y ∈ cv (tensorLeftRep π₁ (V₂ := V₂)) J := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have : ej hs c u - u ∈ (cv (tensorLeftRep π₁ (V₂ := V₂)) J).comap ((TensorProduct.mk ℂ V₁ V₂).flip v) :=
        coinvariantsKer_le₂ (fun a ha ξ => by
          have := action_sub_mem_coinvariantsKer (π := tensorLeftRep π₁ (V₂ := V₂)) ha (ξ ⊗ₜ[ℂ] v)
          simpa [tensorLeftRep, TensorProduct.sub_tmul] using this) (ej_sub_mem_cv hs c u)
      simpa [TensorProduct.sub_tmul] using this
    | add x y hx hy =>
      have := add_mem hx hy
      rw [sub_add_sub_comm, ← map_add] at this
      exact this
  rw [← ej_eq_of_mem_fx_of_sub_mem_cv (smooth_tensorLeftRep hs) c (a y) (b y), ej_eq_self_of_mem_fx _ _ hy]
theorem e_right (hs : SymplecticTransfer.Smooth π₂) {J : Subgroup G₂} (c : IsCompact (J : Set G₂)) {y : V₁ ⊗[ℂ] V₂} (hy : y ∈ fx (tensorRightRep π₂ (V₁ := V₁)) J) :
    TensorProduct.map LinearMap.id (ej hs c) y = y := by
  have a : ∀ y : V₁ ⊗[ℂ] V₂, TensorProduct.map LinearMap.id (ej hs c) y ∈ fx (tensorRightRep π₂ (V₁ := V₁)) J := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      intro j hj
      simp [tensorRightRep, ej_mem_fx hs c v j hj]
    | add x y hx hy => simpa using add_mem hx hy
  have b : ∀ y : V₁ ⊗[ℂ] V₂, TensorProduct.map LinearMap.id (ej hs c) y - y ∈ cv (tensorRightRep π₂ (V₁ := V₁)) J := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have : ej hs c v - v ∈ (cv (tensorRightRep π₂ (V₁ := V₁)) J).comap (TensorProduct.mk ℂ V₁ V₂ u) :=
        coinvariantsKer_le₂ (fun a ha ξ => by
          have := action_sub_mem_coinvariantsKer (π := tensorRightRep π₂ (V₁ := V₁)) ha (u ⊗ₜ[ℂ] ξ)
          simpa [tensorRightRep, TensorProduct.tmul_sub] using this) (ej_sub_mem_cv hs c v)
      simpa [TensorProduct.tmul_sub] using this
    | add x y hx hy =>
      have := add_mem hx hy
      rw [sub_add_sub_comm, ← map_add] at this
      exact this
  rw [← ej_eq_of_mem_fx_of_sub_mem_cv (smooth_tensorRightRep hs) c (a y) (b y), ej_eq_self_of_mem_fx _ _ hy]
theorem e_both (hs₁ : SymplecticTransfer.Smooth π₁) (hs₂ : SymplecticTransfer.Smooth π₂) {J₁ : Subgroup G₁} {J₂ : Subgroup G₂} (c₁ : IsCompact (J₁ : Set G₁)) (c₂ : IsCompact (J₂ : Set G₂))
    {y : V₁ ⊗[ℂ] V₂} (h₁ : y ∈ fx (tensorLeftRep π₁ (V₂ := V₂)) J₁) (h₂ : y ∈ fx (tensorRightRep π₂ (V₁ := V₁)) J₂) :
    TensorProduct.map (ej hs₁ c₁) (ej hs₂ c₂) y = y := by
  have : TensorProduct.map (ej hs₁ c₁) (ej hs₂ c₂) = TensorProduct.map (ej hs₁ c₁) LinearMap.id ∘ₗ TensorProduct.map LinearMap.id (ej hs₂ c₂) := by
    rw [← TensorProduct.map_comp]; simp
  rw [this, LinearMap.comp_apply, e_right hs₂ c₂ h₂, e_left hs₁ c₁ h₁]
theorem e_fd (hs₁ : SymplecticTransfer.Smooth π₁) (hs₂ : SymplecticTransfer.Smooth π₂) {J₁ : Subgroup G₁} {J₂ : Subgroup G₂} (c₁ : IsCompact (J₁ : Set G₁)) (c₂ : IsCompact (J₂ : Set G₂))
    [FiniteDimensional ℂ (fx π₁ J₁)] [FiniteDimensional ℂ (fx π₂ J₂)] :
    FiniteDimensional ℂ (LinearMap.range (TensorProduct.map (ej hs₁ c₁) (ej hs₂ c₂))) := by
  have e : TensorProduct.map (ej hs₁ c₁) (ej hs₂ c₂) = TensorProduct.map (fx π₁ J₁).subtype (fx π₂ J₂).subtype ∘ₗ
      TensorProduct.map (SymplecticTransfer.LB.exists_proj hs₁ c₁).choose (SymplecticTransfer.LB.exists_proj hs₂ c₂).choose := by
    rw [← TensorProduct.map_comp]; rfl
  rw [e]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
end tens
section ftrT
variable {V₁ V₂ : Type} [AddCommGroup V₁] [AddCommGroup V₂] [Module ℂ V₁] [Module ℂ V₂]
theorem ftr_tensorProduct_map (A : Module.End ℂ V₁) (B : Module.End ℂ V₂) [FiniteDimensional ℂ (LinearMap.range A)] [FiniteDimensional ℂ (LinearMap.range B)] :
    SimpleTraceFormula.finiteRankTrace₃ (TensorProduct.map A B) = SimpleTraceFormula.finiteRankTrace₃ A * SimpleTraceFormula.finiteRankTrace₃ B := by
  have e1 : A = (LinearMap.range A).subtype ∘ₗ A.rangeRestrict := rfl
  have e2 : B = (LinearMap.range B).subtype ∘ₗ B.rangeRestrict := rfl
  have e3 : TensorProduct.map A B = TensorProduct.map (LinearMap.range A).subtype (LinearMap.range B).subtype ∘ₗ TensorProduct.map A.rangeRestrict B.rangeRestrict := by
    rw [← TensorProduct.map_comp]; rfl
  have f1 : SimpleTraceFormula.finiteRankTrace₃ A = LinearMap.trace ℂ _ (A.rangeRestrict ∘ₗ (LinearMap.range A).subtype) := SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_comp (LinearMap.range A).subtype A.rangeRestrict
  have f2 : SimpleTraceFormula.finiteRankTrace₃ B = LinearMap.trace ℂ _ (B.rangeRestrict ∘ₗ (LinearMap.range B).subtype) := SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_comp (LinearMap.range B).subtype B.rangeRestrict
  rw [e3, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_comp, ← TensorProduct.map_comp, LinearMap.trace_tensorProduct', ← f1, ← f2]
end ftrT
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable (ρ : Rp (GLv (Fin a) w)) (ρ' : Rp (GLv (Fin b) w)) (μ : AutomorphicRepresentationsGL.Hecke E) (m : ℕ)
def TensorFixedVectors : Submodule ℂ (ρ.Y ⊗[ℂ] ρ'.Y) where
  carrier := {y | ∀ j ∈ PrincipalCongruenceSubgroup₆ w a m, ∀ j' ∈ PrincipalCongruenceSubgroup₆ w b m, TensorProduct.map (ρ.π j) (ρ'.π j') y = y}
  zero_mem' := fun j _ j' _ => by simp
  add_mem' := fun h h' j hj j' hj' => by rw [map_add, h j hj j' hj', h' j hj j' hj']
  smul_mem' := fun c _ h j hj j' hj' => by rw [map_smul, h j hj j' hj']
variable {ρ ρ' μ m}
theorem τ_K (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {x : GLv (Fin a) w} {y : GLv (Fin b) w} (hx : x ∈ Kw w a) (hy : y ∈ Kw w b) :
    τ ρ ρ' μ x y = TensorProduct.map (ρ.π x) (ρ'.π y) := by
  simp [τ, leviCharacter_eq_one_of_unramified μ hμ hx hy]
theorem principalCongruenceSubgroup_le (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : PrincipalCongruenceSubgroup₆ w N m ≤ Kw w N := fun g hg => ((principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.2.1 g).1 hg |>.1
theorem finiteDimensional_YF (hO : LocalOrbitalIntegralBasics) (g : ρ.Good) (g' : ρ'.Good) : FiniteDimensional ℂ (TensorFixedVectors ρ ρ' m) := by
  obtain ⟨oa, ca, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨ob, cb, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  have := SymplecticTransfer.LB.fd_adm (SimpleTraceFormula.adm_gl g) oa
  have := SymplecticTransfer.LB.fd_adm (SimpleTraceFormula.adm_gl g') ob
  have := e_fd g.1 g'.1 ca cb
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.map (LocalHarmonicAnalysis.Jac.ej g.1 ca) (LocalHarmonicAnalysis.Jac.ej g'.1 cb))) fun y hy => ?_
  refine ⟨y, e_both g.1 g'.1 ca cb (fun j hj => ?_) (fun j hj => ?_)⟩
  · have := hy j hj 1 (one_mem _)
    rw [map_one] at this
    exact this
  · have := hy 1 (one_mem _) j hj
    rw [map_one] at this
    exact this
theorem fix_app {J : Subgroup (GLv (Fin (a + b)) w)} {φ : ParabolicInductionSpace ρ ρ' μ} (hφ : φ ∈ fx (ParabolicInductionRep ρ ρ' μ).π J) {j} (hj : j ∈ J) (x) : φ.1 (x * j) = φ.1 x :=
  congrArg (fun ψ : ParabolicInductionSpace ρ ρ' μ => ψ.1 x) (hφ j hj)
theorem val_fix (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {φ : ParabolicInductionSpace ρ ρ' μ} (hφ : φ ∈ fx (ParabolicInductionRep ρ ρ' μ).π (PrincipalCongruenceSubgroup₆ w (a + b) m))
    {k : GLv (Fin (a + b)) w} (hk : k ∈ Kw w (a + b)) : φ.1 k ∈ TensorFixedVectors ρ ρ' m := fun j hj j' hj' => by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have hJ : gB j j' 0 ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := block_mem_principalCongruenceSubgroup hO hj hj' fun i l => by
    simpa using pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m
  have h1 := d _ (inv_mem hk) _ hJ
  have h2 := fix_app hφ h1 k
  rw [← τ_K hμ (principalCongruenceSubgroup_le hO a m hj) (principalCongruenceSubgroup_le hO b m hj'), ← φ.2.2 j j' 0 k, ← h2]
  congr 1
  group
theorem principalCongruenceSubgroupGL_eq (hO : LocalOrbitalIntegralBasics) (N : ℕ) {m : ℕ} : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m = PrincipalCongruenceSubgroup₆ w N m := by
  ext g
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff, (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.2.1 g]
  rfl
theorem admissible_VR (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (g : ρ.Good) (g' : ρ'.Good) : SymplecticTransfer.Admis (ParabolicInductionRep ρ ρ' μ).π :=
  (LocalHarmonicAnalysis.Jac.glD w _).adm_iff.2 ⟨smooth_VR ρ ρ' μ, fun m hm => by
    show FiniteDimensional ℂ (fx (ParabolicInductionRep ρ ρ' μ).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w _ m))
    rw [principalCongruenceSubgroupGL_eq hO]
    obtain ⟨o, c, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
    obtain ⟨-, -, hK, -⟩ := hO E w (a + b)
    obtain ⟨T, hT, h⟩ := SymplecticTransfer.cover_cosets o hK
    have := finiteDimensional_YF (m := m) hO g g'
    let Ev : fx (ParabolicInductionRep ρ ρ' μ).π (PrincipalCongruenceSubgroup₆ w (a + b) m) →ₗ[ℂ] (T → TensorFixedVectors ρ ρ' m) := LinearMap.pi fun t =>
      (LinearMap.proj t.1 ∘ₗ (ParabolicInductionSpace ρ ρ' μ).subtype ∘ₗ Submodule.subtype _).codRestrict _ fun φ => val_fix hO hμ φ.2 (hT _ t.2)
    refine FiniteDimensional.of_injective Ev ((injective_iff_map_eq_zero _).2 fun φ e => Subtype.ext (Subtype.ext (funext fun x => ?_)))
    obtain ⟨X, Y, n, κ, hκ, rfl⟩ := iwasawa_decomposition_parabolic (a := a) (b := b) x
    obtain ⟨t, ht, hj⟩ := h κ hκ
    have e1 : φ.1.1 t = 0 := congrArg Subtype.val (congrFun e ⟨t, ht⟩)
    have e2 := fix_app φ.2 hj t
    rw [mul_inv_cancel_left] at e2
    rw [φ.1.2.2, e2, e1]
    simp⟩
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
def InParabolicCongruenceProduct (a b m : ℕ) (g : GLv (Fin (a + b)) w) : Prop := ∃ x y, ∃ n : Matrix (Fin a) (Fin b) (Fv E w), ∃ j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m, g = gB x y n * j
theorem Wp_r {g j : GLv (Fin (a + b)) w} (hj : j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) : InParabolicCongruenceProduct a b m (g * j) ↔ InParabolicCongruenceProduct a b m g :=
  ⟨fun ⟨x, y, n, j', h, e⟩ => ⟨x, y, n, j' * j⁻¹, mul_mem h (inv_mem hj), by rw [← mul_assoc, ← e]; group⟩,
   fun ⟨x, y, n, j', h, e⟩ => ⟨x, y, n, j' * j, mul_mem h hj, by rw [e]; group⟩⟩
theorem Wp_l (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Matrix (Fin a) (Fin b) (Fv E w)) {g : GLv (Fin (a + b)) w} :
    InParabolicCongruenceProduct a b m (gB x y n * g) ↔ InParabolicCongruenceProduct a b m g := by
  have key : ∀ (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Matrix (Fin a) (Fin b) (Fv E w)) {g : GLv (Fin (a + b)) w}, InParabolicCongruenceProduct a b m g → InParabolicCongruenceProduct a b m (gB x y n * g) := by
    rintro x y n g ⟨x', y', n', j, h, rfl⟩
    exact ⟨_, _, _, j, h, by rw [← mul_assoc, blockTriangularGL_mul₂]⟩
  refine ⟨fun h => ?_, key x y n⟩
  have := key x⁻¹ y⁻¹ (-((x⁻¹).val * n * (y⁻¹).val)) h
  rwa [← blockTriangularGL_inv₂, inv_mul_cancel_left] at this
theorem Wp_inv (hO : LocalOrbitalIntegralBasics) {k : GLv (Fin (a + b)) w} (hk : k ∈ Kw w (a + b)) (h : InParabolicCongruenceProduct a b m k) : InParabolicCongruenceProduct a b m k⁻¹ := by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  obtain ⟨x, y, n, j, hj, rfl⟩ := h
  have hp : gB x y n ∈ Kw w (a + b) := by
    have := mul_mem hk (inv_mem (principalCongruenceSubgroup_le hO _ _ hj))
    simpa using this
  refine ⟨x⁻¹, y⁻¹, -((x⁻¹).val * n * (y⁻¹).val), _, d _ hp _ (inv_mem hj), ?_⟩
  rw [← blockTriangularGL_inv₂]
  group
variable (ρ ρ' μ m) in
def ex (y : ρ.Y ⊗[ℂ] ρ'.Y) (g : GLv (Fin (a + b)) w) : ρ.Y ⊗[ℂ] ρ'.Y :=
  if h : InParabolicCongruenceProduct a b m g then τ ρ ρ' μ h.choose h.choose_spec.choose y else 0
theorem ex_wd (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ TensorFixedVectors ρ ρ' m) {x₁ x₂ : GLv (Fin a) w} {y₁ y₂ : GLv (Fin b) w}
    {n₁ n₂ : Matrix (Fin a) (Fin b) (Fv E w)} {j₁ j₂ : GLv (Fin (a + b)) w} (h₁ : j₁ ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) (h₂ : j₂ ∈ PrincipalCongruenceSubgroup₆ w (a + b) m)
    (e : gB x₁ y₁ n₁ * j₁ = gB x₂ y₂ n₂ * j₂) : τ ρ ρ' μ x₁ y₁ y₀ = τ ρ ρ' μ x₂ y₂ y₀ := by
  have h : (gB x₂ y₂ n₂)⁻¹ * gB x₁ y₁ n₁ ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := by
    have : (gB x₂ y₂ n₂)⁻¹ * gB x₁ y₁ n₁ = j₂ * j₁⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; group
    rw [this]; exact mul_mem h₂ (inv_mem h₁)
  rw [blockTriangularGL_inv₂, blockTriangularGL_mul₂] at h
  obtain ⟨u, v⟩ := mem_Km_of_gB_mem_Km hO h
  have e1 : τ ρ ρ' μ x₁ y₁ = τ ρ ρ' μ x₂ y₂ * τ ρ ρ' μ (x₂⁻¹ * x₁) (y₂⁻¹ * y₁) := by
    rw [← τ_mul, mul_inv_cancel_left, mul_inv_cancel_left]
  rw [e1, Module.End.mul_apply, τ_K hμ (principalCongruenceSubgroup_le hO a m u) (principalCongruenceSubgroup_le hO b m v), hy _ u _ v]
theorem ex_eq (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ TensorFixedVectors ρ ρ' m) (x y n) {j : GLv (Fin (a + b)) w}
    (hj : j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) : ex ρ ρ' μ m y₀ (gB x y n * j) = τ ρ ρ' μ x y y₀ := by
  have h : InParabolicCongruenceProduct a b m (gB x y n * j) := ⟨x, y, n, j, hj, rfl⟩
  rw [ex, dif_pos h]
  obtain ⟨n', j', hj', e⟩ := h.choose_spec.choose_spec
  exact ex_wd hO hμ hy hj' hj e.symm
theorem ex_off {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} {g : GLv (Fin (a + b)) w} (h : ¬ InParabolicCongruenceProduct a b m g) : ex ρ ρ' μ m y₀ g = 0 := dif_neg h
theorem ex_r (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ TensorFixedVectors ρ ρ' m) {j : GLv (Fin (a + b)) w}
    (hj : j ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) (g) : ex ρ ρ' μ m y₀ (g * j) = ex ρ ρ' μ m y₀ g := by
  by_cases h : InParabolicCongruenceProduct a b m g
  · obtain ⟨x, y, n, j', h', rfl⟩ := h
    rw [mul_assoc, ex_eq hO hμ hy _ _ _ (mul_mem h' hj), ex_eq hO hμ hy _ _ _ h']
  · rw [ex_off h, ex_off fun e => h ((Wp_r hj).1 e)]
theorem ex_mem (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ TensorFixedVectors ρ ρ' m) : ex ρ ρ' μ m y₀ ∈ ParabolicInductionSpace ρ ρ' μ := by
  obtain ⟨o, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  refine ⟨SymplecticTransfer.smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset (o.mem_nhds (one_mem _)) fun j hj => funext fun g => ex_r hO hμ hy hj g), fun x y n g => ?_⟩
  by_cases h : InParabolicCongruenceProduct a b m g
  · obtain ⟨x', y', n', j, h', rfl⟩ := h
    rw [← mul_assoc, blockTriangularGL_mul₂, ex_eq hO hμ hy _ _ _ h', ex_eq hO hμ hy _ _ _ h', τ_mul]
    rfl
  · rw [ex_off h, ex_off fun e => h ((Wp_l x y n).1 e), map_zero]
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (ρ ρ' μ m) in
abbrev WW : Submodule ℂ (ParabolicInductionSpace ρ ρ' μ) := fx (ParabolicInductionRep ρ ρ' μ).π (PrincipalCongruenceSubgroup₆ w (a + b) m)
variable (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1)
include hO hμ
def exL : TensorFixedVectors ρ ρ' m →ₗ[ℂ] WW ρ ρ' μ m where
  toFun y := ⟨⟨ex ρ ρ' μ m y.1, ex_mem hO hμ y.2⟩, fun j hj => Subtype.ext (funext fun g => ex_r hO hμ y.2 hj g)⟩
  map_add' y z := Subtype.ext (Subtype.ext (funext fun g => by
    by_cases h : InParabolicCongruenceProduct a b m g
    · obtain ⟨x, x', n, j, hj, rfl⟩ := h
      show ex ρ ρ' μ m (y.1 + z.1) _ = ex ρ ρ' μ m y.1 _ + ex ρ ρ' μ m z.1 _
      rw [ex_eq hO hμ (add_mem y.2 z.2) _ _ _ hj, ex_eq hO hμ y.2 _ _ _ hj, ex_eq hO hμ z.2 _ _ _ hj, map_add]
    · show ex ρ ρ' μ m (y.1 + z.1) _ = ex ρ ρ' μ m y.1 _ + ex ρ ρ' μ m z.1 _
      rw [ex_off h, ex_off h, ex_off h, add_zero]))
  map_smul' c y := Subtype.ext (Subtype.ext (funext fun g => by
    by_cases h : InParabolicCongruenceProduct a b m g
    · obtain ⟨x, x', n, j, hj, rfl⟩ := h
      show ex ρ ρ' μ m (c • y.1) _ = c • ex ρ ρ' μ m y.1 _
      rw [ex_eq hO hμ (Submodule.smul_mem _ c y.2) _ _ _ hj, ex_eq hO hμ y.2 _ _ _ hj, map_smul]
    · show ex ρ ρ' μ m (c • y.1) _ = c • ex ρ ρ' μ m y.1 _
      rw [ex_off h, ex_off h, smul_zero]))
def ev1 : WW ρ ρ' μ m →ₗ[ℂ] TensorFixedVectors ρ ρ' m where
  toFun φ := ⟨φ.1.1 1, val_fix hO hμ φ.2 (one_mem _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit hμ in
theorem apply_mem_inducedFixedVectors (k : Kw w (a + b)) (φ : ParabolicInductionSpace ρ ρ' μ) (hφ : φ ∈ WW ρ ρ' μ m) : (ParabolicInductionRep ρ ρ' μ).π k.1 φ ∈ WW ρ ρ' μ m := fun j hj => by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have h := d _ (inv_mem k.2) _ hj
  rw [inv_inv] at h
  refine Subtype.ext (funext fun x => ?_)
  show φ.1 (x * j * k.1) = φ.1 (x * k.1)
  have := fix_app hφ h (x * k.1)
  rw [← this]
  congr 1
  group
omit hμ in
variable (ρ ρ' μ m) in
def InducedFixedVectorsAction (k : Kw w (a + b)) : Module.End ℂ (WW ρ ρ' μ m) := ((ParabolicInductionRep ρ ρ' μ).π k.1).restrict fun φ hφ => apply_mem_inducedFixedVectors hO k φ hφ
def oK (q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)) : Kw w (a + b) := Quotient.out q
theorem term (φ : WW ρ ρ' μ m) (k κ : Kw w (a + b)) : ex ρ ρ' μ m (φ.1.1 k.1) (κ.1 * k.1⁻¹) = if InParabolicCongruenceProduct a b m (κ.1 * k.1⁻¹) then φ.1.1 κ.1 else 0 := by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  split_ifs with h
  · obtain ⟨x, y, n, j, hj, e⟩ := h
    have hy := val_fix hO hμ φ.2 k.2
    rw [e, ex_eq hO hμ hy _ _ _ hj]
    have e2 : κ.1 = gB x y n * (j * k.1) := by rw [← mul_assoc, ← e]; group
    rw [e2, φ.1.2.2]
    congr 1
    have h2 := d _ (inv_mem k.2) _ hj
    have := fix_app φ.2 h2 k.1
    rw [← this]
    congr 1
    group
  · exact ex_off h
variable [Fintype (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m))]
omit hO hμ in
variable (w a b m) in
def parabolicCongruenceCosetCount : ℕ := (Finset.univ.filter fun q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) => InParabolicCongruenceProduct a b m (oK q).1).card
theorem sum_id (φ : WW ρ ρ' μ m) : ∑ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹ (exL hO hμ (ev1 hO hμ (InducedFixedVectorsAction ρ ρ' μ m hO (oK q) φ))) = (parabolicCongruenceCosetCount w a b m : ℂ) • φ := by
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have key : ∀ κ : Kw w (a + b), (∑ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹ (exL hO hμ (ev1 hO hμ (InducedFixedVectorsAction ρ ρ' μ m hO (oK q) φ)))).1.1 κ.1 = (parabolicCongruenceCosetCount w a b m : ℂ) • φ.1.1 κ.1 := fun κ => by
    let evk : WW ρ ρ' μ m →ₗ[ℂ] ρ.Y ⊗[ℂ] ρ'.Y := LinearMap.proj κ.1 ∘ₗ (ParabolicInductionSpace ρ ρ' μ).subtype ∘ₗ Submodule.subtype _
    show evk _ = _
    rw [map_sum]
    have t : ∀ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), evk (InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹ (exL hO hμ (ev1 hO hμ (InducedFixedVectorsAction ρ ρ' μ m hO (oK q) φ)))) = if InParabolicCongruenceProduct a b m (κ.1 * (oK q).1⁻¹) then φ.1.1 κ.1 else 0 := fun q => by
      have := term hO hμ φ (oK q) κ
      rw [← this]
      show ex ρ ρ' μ m (φ.1.1 (1 * (oK q).1)) (κ.1 * (oK q).1⁻¹) = _
      rw [one_mul]
    simp only [t]
    have sym : ∀ k : Kw w (a + b), InParabolicCongruenceProduct a b m (κ.1 * k.1⁻¹) ↔ InParabolicCongruenceProduct a b m (k.1 * κ.1⁻¹) := fun k =>
      ⟨fun h => by simpa using Wp_inv hO (mul_mem κ.2 (inv_mem k.2)) h, fun h => by simpa using Wp_inv hO (mul_mem k.2 (inv_mem κ.2)) h⟩
    have hN : ((PrincipalCongruenceSubgroup₆ w (a + b) m).subgroupOf (Kw w (a + b))).Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2 (d _ g.2 _ (Subgroup.mem_subgroupOf.1 hn))⟩
    let e : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) ≃ CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) := Equiv.mulRight (((κ⁻¹ : Kw w (a + b))) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m))
    have hE : ∀ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), InParabolicCongruenceProduct a b m (oK (e q)).1 ↔ InParabolicCongruenceProduct a b m ((oK q).1 * κ.1⁻¹) := fun q => by
      obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul ((PrincipalCongruenceSubgroup₆ w (a + b) m).subgroupOf (Kw w (a + b))) (oK q * κ⁻¹)
      have e1 : e q = ((oK q * κ⁻¹ : Kw w (a + b)) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)) := by
        show q * _ = _
        rw [QuotientGroup.mk_mul]
        congr 1
        exact (Quotient.out_eq q).symm
      have e2 : oK (e q) = oK q * κ⁻¹ * h := by rw [e1]; exact he
      rw [e2]
      exact Wp_r h.2
    have s1 : ∀ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), (if InParabolicCongruenceProduct a b m (κ.1 * (oK q).1⁻¹) then φ.1.1 κ.1 else 0) = if InParabolicCongruenceProduct a b m (oK (e q)).1 then φ.1.1 κ.1 else 0 := fun q =>
      if_congr ((sym _).trans (hE q).symm) rfl rfl
    simp only [s1]
    rw [Equiv.sum_comp e fun q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) => if InParabolicCongruenceProduct a b m (oK q).1 then φ.1.1 κ.1 else 0, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, parabolicCongruenceCosetCount,
      Nat.cast_smul_eq_nsmul]
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  obtain ⟨X, Y, n, κ, hκ, rfl⟩ := iwasawa_decomposition_parabolic (a := a) (b := b) x
  have e1 := (∑ q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m), InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹ (exL hO hμ (ev1 hO hμ (InducedFixedVectorsAction ρ ρ' μ m hO (oK q) φ)))).1.2.2 X Y n κ
  have e2 := ((parabolicCongruenceCosetCount w a b m : ℂ) • φ).1.2.2 X Y n κ
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [key ⟨κ, hκ⟩]
  rfl
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
theorem tr_abs {W Y Q : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Y] [Fintype Q]
    (A : Module.End ℂ W) (ex : Y →ₗ[ℂ] W) (ev : W →ₗ[ℂ] Y) (R R' : Q → Module.End ℂ W) (c : ℂ)
    (h : ∀ φ, ∑ q, R' q (ex (ev (R q φ))) = c • φ) (hc : ∀ q φ, R q (A (R' q φ)) = A φ) :
    c * LinearMap.trace ℂ W A = (Fintype.card Q : ℂ) * LinearMap.trace ℂ Y (ev ∘ₗ A ∘ₗ ex) := by
  have e : c • A = ∑ q : Q, (A ∘ₗ R' q ∘ₗ ex) ∘ₗ (ev ∘ₗ R q) := by
    refine LinearMap.ext fun φ => ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply, ← map_smul, ← h, map_sum]
    rfl
  have e2 : ∀ q : Q, LinearMap.trace ℂ W ((A ∘ₗ R' q ∘ₗ ex) ∘ₗ (ev ∘ₗ R q)) = LinearMap.trace ℂ Y (ev ∘ₗ A ∘ₗ ex) := fun q => by
    refine (LinearMap.trace_comp_comm' (ev ∘ₗ R q) (A ∘ₗ R' q ∘ₗ ex)).trans ?_
    congr 1
    refine LinearMap.ext fun y => ?_
    show ev (R q (A (R' q (ex y)))) = ev (A (ex y))
    rw [hc]
  have e3 := congrArg (LinearMap.trace ℂ W) e
  rw [map_smul, map_sum, Finset.sum_congr rfl fun q _ => e2 q, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at e3
  exact e3
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f)
  (hb : BiInv (PrincipalCongruenceSubgroup₆ w (a + b) m) f) (hc : ∀ k ∈ Kw w (a + b), ∀ x, f (k * x * k⁻¹) = f x)
variable (ρ ρ' μ) in
abbrev AA (f : GLv (Fin (a + b)) w → ℂ) : Module.End ℂ (ParabolicInductionSpace ρ ρ' μ) := SimpleTraceFormula.opR (mG w (a + b)) (ParabolicInductionRep ρ ρ' μ) f
include hf hb in
theorem A_mem (y) : AA ρ ρ' μ f y ∈ WW ρ ρ' μ m := SimpleTraceFormula.SmoothConvolutionOperator.op_mem (smooth_VR ρ ρ' μ) hf hb y
def FixedVectorRestriction₂ : Module.End ℂ (WW ρ ρ' μ m) := (AA ρ ρ' μ f).restrict fun x _ => A_mem hf hb x
include hf hc in
theorem A_comm (k : Kw w (a + b)) (φ : ParabolicInductionSpace ρ ρ' μ) : (ParabolicInductionRep ρ ρ' μ).π k.1 (AA ρ ρ' μ f φ) = AA ρ ρ' μ f ((ParabolicInductionRep ρ ρ' μ).π k.1 φ) := by
  have hs := smooth_VR ρ ρ' μ
  have e1 := SimpleTraceFormula.SmoothConvolutionOperator.op_left (μ := mG w (a + b)) hs hf k.1
  have e2 := SimpleTraceFormula.SmoothConvolutionOperator.op_right (μ := mG w (a + b)) hs (SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left hf k.1) k.1⁻¹
  have e3 : (fun x => (fun x => f (k.1⁻¹ * x)) (x * k.1⁻¹⁻¹)) = f := by
    funext x
    have := hc _ (inv_mem k.2) x
    simpa [mul_assoc] using this
  rw [e3, e1] at e2
  have e4 : AA ρ ρ' μ f ((ParabolicInductionRep ρ ρ' μ).π k.1 φ) = (ParabolicInductionRep ρ ρ' μ).π k.1 (AA ρ ρ' μ f ((ParabolicInductionRep ρ ρ' μ).π k.1⁻¹ ((ParabolicInductionRep ρ ρ' μ).π k.1 φ))) := LinearMap.congr_fun e2 _
  rw [rep_inv_apply_apply] at e4
  exact e4.symm
def BB : Module.End ℂ (TensorFixedVectors ρ ρ' m) := (ev1 (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ).comp
  ((FixedVectorRestriction₂ (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hf hb).comp (exL (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ))
variable [Fintype (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m))]
include hO hμ hf hb hc in
theorem tr_A [FiniteDimensional ℂ (WW ρ ρ' μ m)] [FiniteDimensional ℂ (TensorFixedVectors ρ ρ' m)] :
    (parabolicCongruenceCosetCount w a b m : ℂ) * SimpleTraceFormula.finiteRankTrace₃ (AA ρ ρ' μ f) = (Fintype.card (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)) : ℂ) *
      LinearMap.trace ℂ _ (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb) := by
  rw [SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ _ (WW ρ ρ' μ m) fun x => A_mem hf hb x]
  have h2 : ∀ (q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)) (φ : WW ρ ρ' μ m), InducedFixedVectorsAction ρ ρ' μ m hO (oK q) (FixedVectorRestriction₂ hf hb (InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹ φ)) = FixedVectorRestriction₂ hf hb φ := fun q φ => Subtype.ext (by
    show (ParabolicInductionRep ρ ρ' μ).π (oK q).1 (AA ρ ρ' μ f ((ParabolicInductionRep ρ ρ' μ).π (oK q)⁻¹.1 φ.1)) = AA ρ ρ' μ f φ.1
    rw [A_comm hf hc, Subgroup.coe_inv, pi_gi])
  exact tr_abs (W := WW ρ ρ' μ m) (Y := TensorFixedVectors ρ ρ' m) (Q := CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)) (FixedVectorRestriction₂ hf hb) (exL hO hμ) (ev1 hO hμ)
    (fun q => InducedFixedVectorsAction ρ ρ' μ m hO (oK q)) (fun q => InducedFixedVectorsAction ρ ρ' μ m hO (oK q)⁻¹) _ (sum_id hO hμ) h2
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section ab
variable {V V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₂] [Module ℂ V₂]
theorem fd_comp (A B : Module.End ℂ V) [FiniteDimensional ℂ (LinearMap.range B)] : FiniteDimensional ℂ (LinearMap.range (A ∘ₗ B)) := by
  rw [LinearMap.range_comp]; infer_instance
theorem fd_tens (A : Module.End ℂ V) (B : Module.End ℂ V₂) [FiniteDimensional ℂ (LinearMap.range A)] [FiniteDimensional ℂ (LinearMap.range B)] :
    FiniteDimensional ℂ (LinearMap.range (TensorProduct.map A B)) := by
  have e3 : TensorProduct.map A B = TensorProduct.map (LinearMap.range A).subtype (LinearMap.range B).subtype ∘ₗ TensorProduct.map A.rangeRestrict B.rangeRestrict := by
    rw [← TensorProduct.map_comp]; rfl
  rw [e3]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
theorem finiteRankTrace_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Module.End ℂ V) (h : ∀ i ∈ s, FiniteDimensional ℂ (LinearMap.range (A i))) :
    FiniteDimensional ℂ (LinearMap.range (∑ i ∈ s, c i • A i)) ∧ SimpleTraceFormula.finiteRankTrace₃ (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i * SimpleTraceFormula.finiteRankTrace₃ (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨Submodule.finiteDimensional_of_le (S₂ := ⊥) ?_, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero⟩
    rintro _ ⟨x, rfl⟩
    simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    have := h i (by simp)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h2]
    refine ⟨?_, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_smul_add _⟩
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (A i) ⊔ LinearMap.range (∑ i ∈ s, c i • A i)) ?_
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨x, rfl⟩)) (Submodule.mem_sup_right ⟨x, rfl⟩)
end ab
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f)
  (hb : BiInv (PrincipalCongruenceSubgroup₆ w (a + b) m) f)
variable (w a b m) in
def C0 : ℝ := (mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) / (nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b))
include hO hμ hf hb in
theorem linearForm_apply_BB (L : ρ.Y ⊗[ℂ] ρ'.Y →ₗ[ℂ] ℂ) (y : TensorFixedVectors ρ ρ' m) : L (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb y).1 = (C0 w a b m : ℂ) *
    ∑ᶠ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * L (TensorProduct.map (ρ.π (congruenceCosetRepresentative p.1)) (ρ'.π (congruenceCosetRepresentative p.2)) y.1) := by
  set φ : ParabolicInductionSpace ρ ρ' μ := (exL (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ y).1 with hφ
  let l : ParabolicInductionSpace ρ ρ' μ →ₗ[ℂ] ℂ := L ∘ₗ LinearMap.proj 1 ∘ₗ (ParabolicInductionSpace ρ ρ' μ).subtype
  have e1 := SimpleTraceFormula.SmoothConvolutionOperator.isOp (μ := mG w (a + b)) (smooth_VR ρ ρ' μ) hf l φ
  have e2 : L (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb y).1 = l (AA ρ ρ' μ f φ) := rfl
  have e3 : ∀ g, l ((ParabolicInductionRep ρ ρ' μ).π g φ) = L (ex ρ ρ' μ m y.1 g) := fun g => by
    show L (φ.1 (1 * g)) = _
    rw [one_mul]; rfl
  rw [e2, e1]
  simp only [e3]
  have := integral_eq_sum_congruenceCosets hO hf (fun j hj x => (hb j hj x).2) (fun h => L (ex ρ ρ' μ m y.1 h)) (fun j hj x => by
      rw [ex_r hO hμ y.2 hj]) (fun x x' n => by
      have e1 := ex_eq hO hμ y.2 x x' (Matrix.of n) (one_mem _)
      have e2 := ex_eq hO hμ y.2 x x' 0 (one_mem _)
      rw [mul_one] at e1 e2
      rw [e1, e2]) (fun h e => by
      by_contra hc
      refine e ?_
      have : ¬ InParabolicCongruenceProduct a b m h := fun ⟨x, x', n, j, hj, e⟩ => hc ⟨x, x', Matrix.of.symm n, j, hj, e⟩
      rw [ex_off this, map_zero])
  rw [this]
  congr 1
  refine finsum_congr fun p => ?_
  have e4 := ex_eq hO hμ y.2 (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0 (one_mem _)
  rw [mul_one] at e4
  rw [e4, leviTransfer_eq, τ, LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring
omit hμ in
theorem exT (hO : LocalOrbitalIntegralBasics) (hf : IsLocallyConstantCompactSupport₂ f) : ∃ T : Finset (CongruenceCosetSpace w a m × CongruenceCosetSpace w b m), ∀ x y, flat f x y ≠ 0 → (((x : CongruenceCosetSpace w a m)), (y : CongruenceCosetSpace w b m)) ∈ T := by
  obtain ⟨Ao, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨Bo, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  obtain ⟨Cx, Cy, Cn, kx, ky, kn, hC⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.pre_compact (a := a) (b := b) hf.2.isCompact
  have dA : DiscreteTopology (CongruenceCosetSpace w a m) := QuotientGroup.discreteTopology Ao
  have dB : DiscreteTopology (CongruenceCosetSpace w b m) := QuotientGroup.discreteTopology Bo
  have fa : ((QuotientGroup.mk : _ → CongruenceCosetSpace w a m) '' Cx).Finite := (kx.image QuotientGroup.continuous_mk).finite_of_discrete
  have fb : ((QuotientGroup.mk : _ → CongruenceCosetSpace w b m) '' Cy).Finite := (ky.image QuotientGroup.continuous_mk).finite_of_discrete
  refine ⟨fa.toFinset ×ˢ fb.toFinset, fun x y h => ?_⟩
  obtain ⟨n, hn⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.flat_supp h
  obtain ⟨h1, h2, -⟩ := hC _ _ _ (subset_tsupport _ hn)
  exact Finset.mem_product.2 ⟨fa.mem_toFinset.2 ⟨x, h1, rfl⟩, fb.mem_toFinset.2 ⟨y, h2, rfl⟩⟩
include hO hμ hf hb in
theorem tensorFixedOperator_apply_eq (T : Finset (CongruenceCosetSpace w a m × CongruenceCosetSpace w b m)) (hT : ∀ x y, flat f x y ≠ 0 → (((x : CongruenceCosetSpace w a m)), (y : CongruenceCosetSpace w b m)) ∈ T) (y : TensorFixedVectors ρ ρ' m) :
    (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb y).1 = (C0 w a b m : ℂ) • ∑ p ∈ T, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) • TensorProduct.map (ρ.π (congruenceCosetRepresentative p.1)) (ρ'.π (congruenceCosetRepresentative p.2)) y.1 := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_)
  have sub : (Function.support fun p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m => leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * L (TensorProduct.map (ρ.π (congruenceCosetRepresentative p.1)) (ρ'.π (congruenceCosetRepresentative p.2)) y.1)) ⊆ T := fun p hp => by
    have h1 := left_ne_zero_of_mul hp
    rw [leviTransfer_eq] at h1
    have := hT _ _ (right_ne_zero_of_mul h1)
    rwa [show ((congruenceCosetRepresentative p.1 : GLv (Fin a) w) : CongruenceCosetSpace w a m) = p.1 from Quotient.out_eq _, show ((congruenceCosetRepresentative p.2 : GLv (Fin b) w) : CongruenceCosetSpace w b m) = p.2 from Quotient.out_eq _] at this
  rw [map_sub, linearForm_apply_BB hO hμ hf hb L y, finsum_eq_sum_of_support_subset _ sub, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, sub_self]
variable (g : ρ.Good) (g' : ρ'.Good)
def eY (m : ℕ) : Module.End ℂ (ρ.Y ⊗[ℂ] ρ'.Y) := TensorProduct.map (LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m).2.1) (LocalHarmonicAnalysis.Jac.ej g'.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m).2.1)
include hO g g' in
theorem e_mem (y) : eY hO g g' m y ∈ TensorFixedVectors ρ ρ' m := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    intro j hj j' hj'
    simp [eY, LocalHarmonicAnalysis.Jac.ej_mem_fx g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m).2.1 u j hj, LocalHarmonicAnalysis.Jac.ej_mem_fx g'.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m).2.1 v j' hj']
  | add x y hx hy => simpa using add_mem hx hy
include hO g g' in
theorem projector_apply_of_mem_tensorFixedVectors {y} (hy : y ∈ TensorFixedVectors ρ ρ' m) : eY hO g g' m y = y := by
  refine e_both g.1 g'.1 _ _ (fun j hj => ?_) (fun j hj => ?_)
  · have := hy j hj 1 (one_mem _)
    rw [map_one] at this
    exact this
  · have := hy 1 (one_mem _) j hj
    rw [map_one] at this
    exact this
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (hO : LocalOrbitalIntegralBasics)
def ProjectedCharacterTrace {N : ℕ} {σ : Rp (GLv (Fin N) w)} (g : σ.Good) (m : ℕ) (c : GLv (Fin N) w) : ℂ :=
  SimpleTraceFormula.finiteRankTrace₃ (σ.π c ∘ₗ LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.1)
include hO in
theorem fd_e {σ : Rp (GLv (Fin N) w)} (g : σ.Good) (c : GLv (Fin N) w) :
    FiniteDimensional ℂ (LinearMap.range (σ.π c ∘ₗ LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.1)) := by
  have := SymplecticTransfer.LB.fd_adm (SimpleTraceFormula.adm_gl g) (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).1
  have : FiniteDimensional ℂ (LinearMap.range (LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.1)) :=
    Submodule.finiteDimensional_of_le (S₂ := fx σ.π (PrincipalCongruenceSubgroup₆ w N m)) (by
      rintro _ ⟨y, rfl⟩
      exact LocalHarmonicAnalysis.Jac.ej_mem_fx _ _ y)
  exact fd_comp _ _
variable (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (PrincipalCongruenceSubgroup₆ w (a + b) m) f)
  (g : ρ.Good) (g' : ρ'.Good)
include hO hμ hf hb g g' in
theorem trace_tensorFixedOperator (T : Finset (CongruenceCosetSpace w a m × CongruenceCosetSpace w b m)) (hT : ∀ x y, flat f x y ≠ 0 → (((x : CongruenceCosetSpace w a m)), (y : CongruenceCosetSpace w b m)) ∈ T) [FiniteDimensional ℂ (TensorFixedVectors ρ ρ' m)] :
    LinearMap.trace ℂ _ (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb) =
      ∑ p ∈ T, ((C0 w a b m : ℂ) * leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2)) * (ProjectedCharacterTrace hO g m (congruenceCosetRepresentative p.1) * ProjectedCharacterTrace hO g' m (congruenceCosetRepresentative p.2)) := by
  set eA := LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m).2.1 with heA
  set eB := LocalHarmonicAnalysis.Jac.ej g'.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m).2.1 with heB
  let A : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m → Module.End ℂ (ρ.Y ⊗[ℂ] ρ'.Y) := fun p => TensorProduct.map (ρ.π (congruenceCosetRepresentative p.1) ∘ₗ eA) (ρ'.π (congruenceCosetRepresentative p.2) ∘ₗ eB)
  have fA : ∀ p, FiniteDimensional ℂ (LinearMap.range (A p)) := fun p => by
    have := fd_e (m := m) hO g (congruenceCosetRepresentative p.1)
    have := fd_e (m := m) hO g' (congruenceCosetRepresentative p.2)
    exact fd_tens _ _
  obtain ⟨-, h2⟩ := finiteRankTrace_sum_smul T (fun p => (C0 w a b m : ℂ) * leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2)) A fun p _ => fA p
  set Sg : Module.End ℂ (ρ.Y ⊗[ℂ] ρ'.Y) := ∑ p ∈ T, ((C0 w a b m : ℂ) * leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2)) • A p with hSg
  have hS : ∀ y, Sg y = (BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb ⟨eY hO g g' m y, e_mem hO g g' y⟩).1 := fun y => by
    rw [tensorFixedOperator_apply_eq hO hμ hf hb T hT, hSg, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : A p y = TensorProduct.map (ρ.π (congruenceCosetRepresentative p.1)) (ρ'.π (congruenceCosetRepresentative p.2)) (eY hO g g' m y) := by
      show TensorProduct.map _ _ y = _
      rw [TensorProduct.map_comp]; rfl
    rw [LinearMap.smul_apply, this, mul_smul]
  have hin : ∀ y, Sg y ∈ TensorFixedVectors ρ ρ' m := fun y => by rw [hS]; exact Subtype.property _
  have hr : Sg.restrict (fun x _ => hin x) = BB (ρ := ρ) (ρ' := ρ') (μ := μ) (m := m) hO hμ hf hb := LinearMap.ext fun y => Subtype.ext (by
    show Sg y.1 = _
    rw [hS]
    congr 2
    exact Subtype.ext (projector_apply_of_mem_tensorFixedVectors hO g g' y.2))
  rw [← hr, ← SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ Sg (TensorFixedVectors ρ ρ' m) hin, h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := fd_e (m := m) hO g (congruenceCosetRepresentative p.1)
  have := fd_e (m := m) hO g' (congruenceCosetRepresentative p.2)
  rw [ftr_tensorProduct_map]
  rfl
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (hO : LocalOrbitalIntegralBasics)
def ia (m : ℕ) (c x : GLv (Fin N) w) : ℂ := (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) (c⁻¹ * x)
include hO in
theorem lcc_ia (c : GLv (Fin N) w) : IsLocallyConstantCompactSupport₂ (ia m c) := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left (lcc_indicator_Km hO N m) c
include hO in
theorem op_e {σ : Rp (GLv (Fin N) w)} (g : σ.Good) : SimpleTraceFormula.opR (mG w N) σ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) =
    (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ) • LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.1 := by
  obtain ⟨o, c, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  rw [ind_eq]
  have l := SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact (K := PrincipalCongruenceSubgroup₆ w N m) o c
  have k0 : ∀ z ∈ SymplecticTransfer.LB.cv σ.π (PrincipalCongruenceSubgroup₆ w N m), SimpleTraceFormula.opR (mG w N) σ (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N m) 1) z = 0 := fun z hz => by
    have : SymplecticTransfer.LB.cv σ.π (PrincipalCongruenceSubgroup₆ w N m) ≤ LinearMap.ker (SimpleTraceFormula.opR (mG w N) σ (doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N m) 1)) := SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have e1 := SimpleTraceFormula.SmoothConvolutionOperator.op_right (μ := mG w N) g.1 l a
      have e2 : (fun x => doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N m) 1 (x * a⁻¹)) = doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N m) 1 := funext fun x => (SimpleTraceFormula.SmoothConvolutionOperator.subgroupIndicator_biInvariant (K := PrincipalCongruenceSubgroup₆ w N m) _ (inv_mem ha) x).2
      rw [e2] at e1
      exact (LinearMap.congr_fun e1 ξ).symm
    exact this hz
  refine LinearMap.ext fun y => ?_
  have e1 := SimpleTraceFormula.SmoothConvolutionOperator.opR_dcf_eq_smul_of_fixed (μ := mG w N) g.1 o c (LocalHarmonicAnalysis.Jac.ej_mem_fx g.1 c y)
  have e2 := k0 _ (LocalHarmonicAnalysis.Jac.ej_sub_mem_cv g.1 c y)
  rw [map_sub, sub_eq_zero] at e2
  rw [← e2, e1]
  rfl
include hO in
theorem characterTrace_eq_mul_projectedCharacterTrace {σ : Rp (GLv (Fin N) w)} (g : σ.Good) (c : GLv (Fin N) w) :
    trK σ (ia m c) = (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ) * ProjectedCharacterTrace hO g m c := by
  have := fd_e (m := m) hO g c
  have e1 := SimpleTraceFormula.SmoothConvolutionOperator.op_left (μ := mG w N) g.1 (lcc_indicator_Km (w := w) hO N m) c
  rw [op_e hO g] at e1
  have e2 : trK σ (ia m c) = SimpleTraceFormula.finiteRankTrace₃ (SimpleTraceFormula.opR (mG w N) σ fun x => (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) (c⁻¹ * x)) := rfl
  rw [e2, e1, mul_smul_comm]
  have := (finiteRankTrace_sum_smul ({()} : Finset Unit) (fun _ => (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ))
    (fun _ => σ.π c ∘ₗ LocalHarmonicAnalysis.Jac.ej g.1 (principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m).2.1) fun _ _ => fd_e hO g c).2
  simp only [Finset.sum_singleton] at this
  exact this
variable (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (PrincipalCongruenceSubgroup₆ w (a + b) m) f)
include hO hμ hb in
theorem leviTransfer_mul_congruence {j : GLv (Fin a) w} {j' : GLv (Fin b) w} (hj : j ∈ PrincipalCongruenceSubgroup₆ w a m) (hj' : j' ∈ PrincipalCongruenceSubgroup₆ w b m) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    leviTransfer μ f (x * j) (y * j') = leviTransfer μ f x y := by
  have jk := principalCongruenceSubgroup_le hO a m hj
  have jk' := principalCongruenceSubgroup_le hO b m hj'
  have e1 : ch μ (x * j) (y * j') = ch μ x y := by rw [leviCharacter_mul₂, leviCharacter_eq_one_of_unramified μ hμ jk jk', mul_one]
  have e2 : ‖(x * j).val.det‖ = ‖x.val.det‖ := by
    have : ‖j.val.det‖ = 1 := SymplecticTransfer.norm_det_K jk
    simp [Matrix.det_mul, this]
  have e3 : flat f (x * j) (y * j') = flat f x y := by
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.flat_eq, UnitaryTraceFormula.UltrametricIntegralMatrices.flat_eq, ← UnitaryTraceFormula.UltrametricIntegralMatrices.int_TT (one_mem _) (inv_mem jk') fun n => f (gB x y (Matrix.of n))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    have hJ : gB j j' 0 ∈ PrincipalCongruenceSubgroup₆ w (a + b) m := block_mem_principalCongruenceSubgroup hO hj hj' fun i l => by
      simpa using pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m
    have e : gB (x * j) (y * j') (Matrix.of n) = gB x y (Matrix.of (TT 1 j'⁻¹ n)) * gB j j' 0 := by
      rw [blockTriangularGL_mul₂, Matrix.mul_zero, zero_add]
      congr 1
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.TT_apply, Units.val_one, Matrix.one_mul]
      show Matrix.of n = Matrix.of n * (j'⁻¹).val * j'.val
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    simp only [e]
    exact (hb _ hJ _).2
  rw [leviTransfer_eq, leviTransfer_eq, e1, e2, e3]
omit hO in
theorem ia_oc_eq_ite (q : CongruenceCosetSpace w N m) (x : GLv (Fin N) w) : ia m (congruenceCosetRepresentative q) x = if q = (x : CongruenceCosetSpace w N m) then 1 else 0 := by
  have : (congruenceCosetRepresentative q)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w N m ↔ q = (x : CongruenceCosetSpace w N m) := by
    rw [← QuotientGroup.eq]
    rw [show ((congruenceCosetRepresentative q : GLv (Fin N) w) : CongruenceCosetSpace w N m) = q from Quotient.out_eq _]
  exact if_congr this rfl rfl
include hO hμ hb in
theorem trf_eq_sum_ia_mul_ia (T : Finset (CongruenceCosetSpace w a m × CongruenceCosetSpace w b m)) (hT : ∀ x y, flat f x y ≠ 0 → (((x : CongruenceCosetSpace w a m)), (y : CongruenceCosetSpace w b m)) ∈ T) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    leviTransfer μ f x y = ∑ p ∈ T, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * (ia m (congruenceCosetRepresentative p.1) x * ia m (congruenceCosetRepresentative p.2) y) := by
  have e : ∀ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * (ia m (congruenceCosetRepresentative p.1) x * ia m (congruenceCosetRepresentative p.2) y) =
      if p = ((x : CongruenceCosetSpace w a m), (y : CongruenceCosetSpace w b m)) then leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) else 0 := fun p => by
    rw [ia_oc_eq_ite, ia_oc_eq_ite]
    by_cases h1 : p.1 = (x : CongruenceCosetSpace w a m) <;> by_cases h2 : p.2 = (y : CongruenceCosetSpace w b m) <;> simp [h1, h2, Prod.ext_iff]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite_eq']
  split_ifs with h
  · obtain ⟨j, hj, e1⟩ := exists_mem_Km_eq_oc_mul (m := m) x
    obtain ⟨j', hj', e2⟩ := exists_mem_Km_eq_oc_mul (m := m) y
    have := leviTransfer_mul_congruence hO hμ hb hj hj' (congruenceCosetRepresentative (x : CongruenceCosetSpace w a m)) (congruenceCosetRepresentative (y : CongruenceCosetSpace w b m))
    rw [← e1, ← e2] at this
    exact this
  · have : flat f x y = 0 := by
      by_contra hc
      exact h (hT x y hc)
    rw [leviTransfer_eq, this, mul_zero]
include hO hμ hb in
theorem D_eq (g : ρ.Good) (g' : ρ'.Good) (T : Finset (CongruenceCosetSpace w a m × CongruenceCosetSpace w b m)) (hT : ∀ x y, flat f x y ≠ 0 → (((x : CongruenceCosetSpace w a m)), (y : CongruenceCosetSpace w b m)) ∈ T) :
    trK ρ (fun x => trK ρ' fun y => leviTransfer μ f x y) = (((mG w a).real (PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) : ℝ) : ℂ) *
      (((mG w b).real (PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) : ℝ) : ℂ) * ∑ p ∈ T, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * (ProjectedCharacterTrace hO g m (congruenceCosetRepresentative p.1) * ProjectedCharacterTrace hO g' m (congruenceCosetRepresentative p.2)) := by
  have ad := SimpleTraceFormula.adm_gl g
  have ad' := SimpleTraceFormula.adm_gl g'
  have lc : ∀ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, IsLocallyConstantCompactSupport₂ (ia (w := w) m (congruenceCosetRepresentative p.1)) := fun p => lcc_ia hO _
  have ld : ∀ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, IsLocallyConstantCompactSupport₂ (ia (w := w) m (congruenceCosetRepresentative p.2)) := fun p => lcc_ia hO _
  have sm : ∀ {n : ℕ} {h : GLv (Fin n) w → ℂ} (s : ℂ), IsLocallyConstantCompactSupport₂ h → IsLocallyConstantCompactSupport₂ (s • h) := fun s h => by
    have := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin h SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero s
    rwa [add_zero] at this
  have e1 : ∀ x, (trK ρ' fun y => leviTransfer μ f x y) = ∑ p ∈ T, (leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * ia m (congruenceCosetRepresentative p.1) x) * trK ρ' (ia m (congruenceCosetRepresentative p.2)) := fun x => by
    have : (fun y => leviTransfer μ f x y) = ∑ p ∈ T, (leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * ia m (congruenceCosetRepresentative p.1) x) • ia m (congruenceCosetRepresentative p.2) := by
      funext y
      rw [trf_eq_sum_ia_mul_ia hO hμ hb T hT, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, characterTrace_sum ad' _ fun p _ => sm _ (ld p)]
    exact Finset.sum_congr rfl fun p _ => characterTrace_smul ad' (ld p) _
  have e2 : (fun x => trK ρ' fun y => leviTransfer μ f x y) = ∑ p ∈ T, (leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * trK ρ' (ia m (congruenceCosetRepresentative p.2))) • ia m (congruenceCosetRepresentative p.1) := by
    funext x
    rw [e1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e2, characterTrace_sum ad _ fun p _ => sm _ (lc p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [characterTrace_smul ad (lc p), characterTrace_eq_mul_projectedCharacterTrace hO g, characterTrace_eq_mul_projectedCharacterTrace hO g']
  ring
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section ultra
variable {L : Type} [NormedField L] [IsUltrametricDist L] {n : ℕ}
theorem perm_lt {σ : Equiv.Perm (Fin n)} (h : σ ≠ 1) : ∃ i, i < σ i := by
  by_contra hc
  push Not at hc
  refine h (Equiv.ext fun i => ?_)
  have e : ∑ i : Fin n, ((σ i : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp σ (fun i : Fin n => (i : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => ((σ i : Fin n) : ℕ)) (g := fun i : Fin n => (i : ℕ))
    (fun i _ => hc i)).1 e i (Finset.mem_univ _)
  exact Fin.ext this
theorem tri_det (Y : Matrix (Fin n) (Fin n) L) (h1 : ∀ a b, ‖Y a b‖ ≤ 1) (h2 : ∀ a, ‖Y a a‖ = 1) (h3 : ∀ a b, b < a → ‖Y a b‖ < 1) :
    ‖Y.det‖ = 1 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  have e1 : ‖(Equiv.Perm.sign (1 : Equiv.Perm (Fin n))) • ∏ i, Y ((1 : Equiv.Perm (Fin n)) i) i‖ = 1 := by
    simp [norm_prod, h2]
  have key : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), ‖(Equiv.Perm.sign σ) • ∏ i, Y (σ i) i‖ < 1 := fun σ hσ => by
    obtain ⟨i, hi⟩ := perm_lt (Finset.ne_of_mem_erase hσ)
    have e : ‖(Equiv.Perm.sign σ) • ∏ i, Y (σ i) i‖ = ∏ i, ‖Y (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simp [s, norm_prod]
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    calc _ ≤ ‖Y (σ i) i‖ * 1 := by
          gcongr
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => h1 _ _
      _ < 1 := by rw [mul_one]; exact h3 _ _ hi
  have e2 : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), (Equiv.Perm.sign σ) • ∏ i, Y (σ i) i‖ < 1 := by
    rcases (Finset.univ.erase (1 : Equiv.Perm (Fin n))).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨σ, hσ, e⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h fun σ => (Equiv.Perm.sign σ) • ∏ i, Y (σ i) i
      exact e.trans_lt (key σ hσ)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e1]; exact e2.ne'), e1]
  exact max_eq_left e2.le
theorem n_one {x u : L} (hx : ‖x‖ = 1) (hu : ‖u‖ < 1) : ‖x - u‖ = 1 := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hx]; exact hu.ne'), norm_neg, hx]
  exact max_eq_left hu.le
theorem n_le {x u : L} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) : ‖x - u‖ ≤ 1 :=
  (sub_eq_add_neg x u ▸ IsUltrametricDist.norm_add_le_max x (-u)).trans (max_le hx (by rwa [norm_neg]))
theorem det_norm (t : Fin n → L) (i : Matrix (Fin n) (Fin n) L) (t0 : ∀ a, t a ≠ 0) (h1 : ∀ a b, ‖i a b‖ ≤ 1) (h2 : ∀ a, ‖i a a‖ = 1)
    (h3 : ∀ a b, b < a → ‖i a b‖ < 1) (z : L) (hz : ∀ a, ‖z‖ ≠ ‖t a‖) :
    ‖(Matrix.scalar _ z - Matrix.diagonal t * i).det‖ = ∏ a, max ‖z‖ ‖t a‖ := by
  set D : Fin n → L := fun a => if ‖t a‖ < ‖z‖ then z else t a with hD
  have D0 : ∀ a, D a ≠ 0 := fun a => by
    simp only [hD]; split_ifs with h
    · exact norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
    · exact t0 a
  have Dn : ∀ a, ‖D a‖ = max ‖z‖ ‖t a‖ := fun a => by
    simp only [hD]; split_ifs with h
    · exact (max_eq_left h.le).symm
    · exact (max_eq_right (not_lt.1 h)).symm
  set Y : Matrix (Fin n) (Fin n) L := Matrix.of fun a b => (D a)⁻¹ * ((if a = b then z else 0) - t a * i a b) with hY
  have e : Matrix.scalar _ z - Matrix.diagonal t * i = Matrix.diagonal D * Y := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, hY, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ (D0 a), one_mul,
      Matrix.scalar_apply, Matrix.diagonal_apply]
  have ya : ∀ a b, Y a b = (D a)⁻¹ * ((if a = b then z else 0) - t a * i a b) := fun a b => rfl
  rw [e, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod, Finset.prod_congr rfl fun a _ => Dn a]
  suffices ‖Y.det‖ = 1 by rw [this, mul_one]
  have z0 : ∀ a, ‖z‖ < ‖t a‖ ∨ ‖t a‖ < ‖z‖ := fun a => lt_or_gt_of_ne (hz a)
  have dd : ∀ a, ‖D a‖ ≠ 0 := fun a => norm_ne_zero_iff.2 (D0 a)
  have cases : ∀ a, ∃ c : L, ‖c‖ < 1 ∧ ((∀ b, Y a b = (if a = b then 1 else 0) - c * i a b) ∨
      (∀ b, Y a b = (if a = b then c else 0) - i a b)) := fun a => by
    rcases z0 a with h | h
    · refine ⟨z * (t a)⁻¹, ?_, Or.inr fun b => ?_⟩
      · rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact (div_lt_one (norm_pos_iff.2 (t0 a))).2 h
      · have e1 : D a = t a := if_neg (not_lt.2 h.le)
        rw [ya, e1, mul_sub, ← mul_assoc, inv_mul_cancel₀ (t0 a), one_mul]
        split_ifs <;> simp [mul_comm]
    · have zz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
      refine ⟨t a * z⁻¹, ?_, Or.inl fun b => ?_⟩
      · rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact (div_lt_one (norm_pos_iff.2 zz)).2 h
      · have e1 : D a = z := if_pos h
        rw [ya, e1, mul_sub, ← mul_assoc]
        split_ifs
        · rw [inv_mul_cancel₀ zz, mul_comm z⁻¹]
        · simp [mul_comm]
  have sm : ∀ {c : L} {x : L}, ‖c‖ < 1 → ‖x‖ ≤ 1 → ‖c * x‖ < 1 := fun hc hx => by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hc hx
  refine tri_det Y (fun a b => ?_) (fun a => ?_) (fun a b hb => ?_)
  · obtain ⟨c, hc, h | h⟩ := cases a
    · rw [h]; refine n_le (by split_ifs <;> simp) (sm hc (h1 _ _)).le
    · rw [h]; refine n_le (by split_ifs; exacts [hc.le, by simp]) (h1 _ _)
  · obtain ⟨c, hc, h | h⟩ := cases a
    · rw [h, if_pos rfl]; exact n_one norm_one (sm hc (h1 _ _))
    · rw [h, if_pos rfl, ← norm_neg, neg_sub]; exact n_one (h2 a) hc
  · obtain ⟨c, hc, h | h⟩ := cases a
    · rw [h, if_neg hb.ne', zero_sub, norm_neg]; exact sm hc (h1 _ _)
    · rw [h, if_neg hb.ne', zero_sub, norm_neg]; exact h3 a b hb
theorem prod_ratio (q ρ : ℝ) (hq : 1 < q) (hρ : 0 < ρ) (S : Multiset ℝ) (h : ∀ t ∈ S, t < ρ / q ∨ ρ < t) :
    (S.map fun t => max ρ t).prod = q ^ (S.countP (· < ρ)) * (S.map fun t => max (ρ / q) t).prod := by
  have q0 : 0 < q := one_pos.trans hq
  have lt : ρ / q < ρ := div_lt_self hρ hq
  induction S using Multiset.induction_on with
  | empty => simp
  | cons t S ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ih fun t ht => h t (Multiset.mem_cons_of_mem ht), Multiset.countP_cons]
    rcases h t (Multiset.mem_cons_self _ _) with e | e
    · have : t < ρ := e.trans lt
      rw [max_eq_left this.le, max_eq_left e.le, if_pos this, pow_add, pow_one]
      field_simp
    · have n : ¬ t < ρ := not_lt.2 e.le
      rw [max_eq_right e.le, max_eq_right (lt.trans e).le, if_neg n, add_zero]
      ring
theorem count_eq (q ρ : ℝ) (hq : 1 < q) (hρ : 0 < ρ) (S T : Multiset ℝ) (hS : ∀ t ∈ S, t < ρ / q ∨ ρ < t) (hT : ∀ t ∈ T, t < ρ / q ∨ ρ < t)
    (p' : ∀ t ∈ T, 0 < t)
    (e1 : (S.map fun t => max ρ t).prod = (T.map fun t => max ρ t).prod)
    (e2 : (S.map fun t => max (ρ / q) t).prod = (T.map fun t => max (ρ / q) t).prod) : S.countP (· < ρ) = T.countP (· < ρ) := by
  have pos : 0 < (T.map fun t => max (ρ / q) t).prod := by
    refine Multiset.prod_pos fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    exact lt_max_of_lt_right (p' t ht)
  rw [prod_ratio q ρ hq hρ S hS, prod_ratio q ρ hq hρ T hT, e2] at e1
  exact pow_right_injective₀ (one_pos.trans hq) hq.ne' (mul_right_cancel₀ pos.ne' e1)
theorem count_split (U : Multiset ℝ) (ρ₁ ρ₂ r : ℝ) (h : ∀ t ∈ U, (t < ρ₂ ↔ t < ρ₁ ∨ t = r)) (h' : ∀ t ∈ U, ¬ (t < ρ₁ ∧ t = r)) :
    U.countP (· < ρ₂) = U.countP (· < ρ₁) + U.countP (· = r) := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons t U ih =>
    have a := h t (Multiset.mem_cons_self _ _)
    have b := h' t (Multiset.mem_cons_self _ _)
    have e := ih (fun s hs => h s (Multiset.mem_cons_of_mem hs)) fun s hs => h' s (Multiset.mem_cons_of_mem hs)
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, e]
    split_ifs <;> first | omega | (exfalso; tauto)
theorem charpoly_diagonal_mul_iwahori_roots_nodup [IsAlgClosed L] (q : ℝ) (hq : 1 < q) (ϖ : L) (hϖ : ‖ϖ‖ = q⁻¹) (A : Fin n → ℤ) (gap : ∀ a b : Fin n, a < b → A b + 3 ≤ A a)
    (t : Fin n → L) (ht : ∀ a, ‖t a‖ = q ^ (-A a)) (i : Matrix (Fin n) (Fin n) L) (h1 : ∀ a b, ‖i a b‖ ≤ 1) (h2 : ∀ a, ‖i a a‖ = 1)
    (h3 : ∀ a b, b < a → ‖i a b‖ < 1) : (Matrix.diagonal t * i).charpoly.roots.Nodup := by
  have q0 : 0 < q := one_pos.trans hq
  set M := Matrix.diagonal t * i with hM
  have hf : M.charpoly.Splits := IsAlgClosed.splits _
  have hm := M.charpoly_monic
  set Λ := M.charpoly.roots with hΛ
  have t0 : ∀ a, t a ≠ 0 := fun a => norm_ne_zero_iff.1 (by rw [ht]; exact (zpow_pos q0 _).ne')
  have evz : ∀ z, (∀ a, ‖z‖ ≠ ‖t a‖) → (Λ.map fun l => ‖z - l‖).prod = ∏ a, max ‖z‖ ‖t a‖ := fun z hz => by
    have e1 : ‖(Matrix.scalar _ z - M).det‖ = _ := det_norm t i t0 h1 h2 h3 z hz
    rw [← Matrix.eval_charpoly, hf.eval_eq_prod_roots_of_monic hm] at e1
    refine Eq.trans ?_ e1
    have := map_multiset_prod (normHom : L →*₀ ℝ) (Λ.map fun l => z - l)
    simp only [Multiset.map_map] at this
    exact this.symm
  have root : ∀ l ∈ Λ, ∃ a, ‖l‖ = ‖t a‖ := fun l hl => by
    by_contra hc
    push Not at hc
    have e := evz l hc
    have e0 : (Λ.map fun l' => ‖l - l'‖).prod = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨l, hl, by simp⟩)
    rw [e0] at e
    refine (Finset.prod_pos fun a _ => ?_).ne e
    exact lt_max_of_lt_right (norm_pos_iff.2 (t0 a))
  set S : Multiset ℝ := Λ.map norm with hS
  set T : Multiset ℝ := Finset.univ.val.map fun a => ‖t a‖ with hT
  have gS : ∀ s ∈ S, ∃ a, s = q ^ (-A a) := fun s hs => by
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hs
    obtain ⟨a, e⟩ := root l hl
    exact ⟨a, e.trans (ht a)⟩
  have gT : ∀ s ∈ T, ∃ a, s = q ^ (-A a) := fun s hs => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hs
    exact ⟨a, ht a⟩
  have E : ∀ c : ℤ, (∀ a, A a ≠ c) → (S.map fun s => max (q ^ (-c)) s).prod = (T.map fun s => max (q ^ (-c)) s).prod := fun c hc => by
    have nz : ‖ϖ ^ c‖ = q ^ (-c) := by rw [norm_zpow, hϖ, _root_.inv_zpow, _root_.zpow_neg]
    have ne : ∀ a, ‖ϖ ^ c‖ ≠ q ^ (-A a) := fun a e => by
      rw [nz] at e
      exact hc a (neg_injective (zpow_right_injective₀ q0 hq.ne' e)).symm
    have e1 := evz (ϖ ^ c) fun a => by rw [ht]; exact ne a
    rw [nz] at e1
    simp only [hS, hT, Multiset.map_map, Function.comp]
    refine Eq.trans ?_ e1
    congr 1
    refine Multiset.map_congr rfl fun l hl => ?_
    obtain ⟨a, e⟩ := root l hl
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, e, ht]; exact ne a), norm_neg, nz]
  have tri : ∀ a b, a = b ∨ A a + 3 ≤ A b ∨ A b + 3 ≤ A a := fun a b => by
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inr (gap a b h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (gap b a h))
  have lt_iff : ∀ m k : ℤ, q ^ m < q ^ k ↔ m < k := fun m k => zpow_lt_zpow_iff_right₀ hq
  have C : ∀ c : ℤ, (∀ a, A a ≠ c) → (∀ a, A a ≠ c + 1) → S.countP (· < q ^ (-c)) = T.countP (· < q ^ (-c)) := fun c c1 c2 => by
    have e : q ^ (-c) / q = q ^ (-(c + 1)) := by rw [neg_add, zpow_add₀ q0.ne', _root_.zpow_neg_one, div_eq_mul_inv]
    have sp : ∀ U : Multiset ℝ, (∀ s ∈ U, ∃ a, s = q ^ (-A a)) → ∀ s ∈ U, s < q ^ (-c) / q ∨ q ^ (-c) < s := fun U g s hs => by
      obtain ⟨a, rfl⟩ := g s hs
      rw [e, lt_iff, lt_iff]
      have := c1 a; have := c2 a; omega
    refine count_eq q _ hq (zpow_pos q0 _) S T (sp S gS) (sp T gT) (fun s hs => ?_) (E c c1) ?_
    · obtain ⟨a, rfl⟩ := gT s hs
      exact zpow_pos q0 _
    · rw [e]
      have := E (c + 1) c2
      exact this
  have key : ∀ b, S.countP (· = q ^ (-A b)) = 1 := fun b => by
    have sp : ∀ U : Multiset ℝ, (∀ s ∈ U, ∃ a, s = q ^ (-A a)) →
        U.countP (· < q ^ (-(A b - 2))) = U.countP (· < q ^ (-(A b + 1))) + U.countP (· = q ^ (-A b)) := fun U g => by
      refine count_split U _ _ _ (fun s hs => ?_) (fun s hs => ?_)
      · obtain ⟨a, rfl⟩ := g s hs
        have e : q ^ (-A a) = q ^ (-A b) ↔ A a = A b := (zpow_right_injective₀ q0 hq.ne').eq_iff.trans neg_inj
        rw [lt_iff, lt_iff, e]
        rcases tri a b with rfl | h | h <;> omega
      · obtain ⟨a, rfl⟩ := g s hs
        have e : q ^ (-A a) = q ^ (-A b) ↔ A a = A b := (zpow_right_injective₀ q0 hq.ne').eq_iff.trans neg_inj
        rw [lt_iff, e]
        omega
    have c1 := C (A b + 1) (fun a => by rcases tri a b with rfl | h | h <;> omega) (fun a => by rcases tri a b with rfl | h | h <;> omega)
    have c2 := C (A b - 2) (fun a => by rcases tri a b with rfl | h | h <;> omega) (fun a => by rcases tri a b with rfl | h | h <;> omega)
    have eS := sp S gS
    have eT := sp T gT
    have e1 : T.countP (· = q ^ (-A b)) = 1 := by
      rw [hT, Multiset.countP_map]
      have : (Finset.univ.val.filter fun a => ‖t a‖ = q ^ (-A b)) = ({b} : Finset (Fin n)).val := by
        rw [← Finset.filter_val]
        congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ht]
        exact ⟨fun e => by
          have : A a = A b := neg_injective (zpow_right_injective₀ q0 hq.ne' e)
          rcases tri a b with h | h | h
          · exact h
          · omega
          · omega, fun e => by rw [e]⟩
      rw [this]; rfl
    omega
  refine Multiset.nodup_iff_count_le_one.2 fun l => ?_
  by_cases hl : l ∈ Λ
  · obtain ⟨a, e⟩ := root l hl
    have := key a
    rw [hS, Multiset.countP_map] at this
    rw [Multiset.count_eq_card_filter_eq, ← this]
    refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun l' h => ?_)
    rw [← h, e, ht]
  · rw [Multiset.count_eq_zero_of_notMem hl]; omega
end ultra
section reg
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem reg_x (A : Fin N → ℤ) (gap : ∀ a b : Fin N, a < b → A b + 3 ≤ A a) : SupportedOnRegularSemisimple (doubleCosetIndicator₄ (IwahoriSubgroup₅ w N) (SymplecticTransfer.tμ N w A)) := fun x h => by
  obtain ⟨a, ha, b, hb, e⟩ : ∃ a ∈ IwahoriSubgroup₅ w N, ∃ b ∈ IwahoriSubgroup₅ w N, x = a * SymplecticTransfer.tμ N w A * b := by
    by_contra hc
    exact h (if_neg hc)
  have e0 : x.val.charpoly = (SymplecticTransfer.tμ N w A * (b * a)).val.charpoly := by
    have := Matrix.charpoly_units_conj a⁻¹ x.val
    rw [← this]
    congr 1
    rw [e]
    simp [Matrix.mul_assoc]
  rw [e0]
  have hi := SimpleTraceFormula.Iw.mem_I.1 (mul_mem hb ha)
  set i : GLv (Fin N) w := b * a with hi'
  let F := Fv E w
  let L := AlgebraicClosure F
  letI : NormedField L := spectralNorm.normedField F L
  haveI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have nm : ∀ c : F, ‖algebraMap F L c‖ = ‖c‖ := fun c => spectralNorm_extends c
  have hM : (SymplecticTransfer.tμ N w A * i).val = Matrix.diagonal (fun a => (SymplecticTransfer.unif w ^ A a).val) * i.val := rfl
  have e1 : ((SymplecticTransfer.tμ N w A * i).val.map (algebraMap F L)) = Matrix.diagonal (fun a => algebraMap F L (SymplecticTransfer.unif w ^ A a).val) * i.val.map (algebraMap F L) := by
    rw [hM, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
  have h0 := charpoly_diagonal_mul_iwahori_roots_nodup (SymplecticTransfer.qv w) (SymplecticTransfer.one_lt_residueCard₇ w) (algebraMap F L (SymplecticTransfer.unif w).val) (by rw [nm, SymplecticTransfer.norm_unif]) A gap _
    (fun a => by rw [nm, SymplecticTransfer.norm_unif_zpow]) (i.val.map (algebraMap F L))
    (fun a b => by rw [Matrix.map_apply, nm]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 hi.1).1 a b)
    (fun a => by rw [Matrix.map_apply, nm]; exact SimpleTraceFormula.Iw.norm_diag_eq_one_of_mem_iwahori₂ (SimpleTraceFormula.Iw.mem_I.2 hi) a)
    (fun a b h => by rw [Matrix.map_apply, nm]; exact hi.2 a b h)
  rw [← e1, Matrix.charpoly_map] at h0
  have hs : ((SymplecticTransfer.tμ N w A * i).val.charpoly.map (algebraMap F L)).Splits := IsAlgClosed.splits _
  exact (Polynomial.separable_map _).1 ((Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero (Matrix.charpoly_monic _).ne_zero) hs).1 h0)
theorem ak_add_three_le_of_lt (k : ℕ) (a b : Fin N) (h : a < b) : ak N k b + 3 ≤ ak N k a := by
  have h' : (a : ℤ) + 1 ≤ b := by exact_mod_cast h
  simp only [ak, a0, Pi.smul_apply, smul_eq_mul]
  have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  nlinarith
theorem regF_fk (hO : LocalOrbitalIntegralBasics) (k : ℕ) : SupportedOnRegularSemisimple (fk w N k) := fun x hx => by
  have h := avg_reg (J := IwahoriSubgroup₅ w N) hO SimpleTraceFormula.Iw.I_open (reg_x (w := w) (ak N k) (ak_add_three_le_of_lt k))
  exact h x (fun e => hx (by simp [fk, e]))
end reg
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
variable (hO : LocalOrbitalIntegralBasics)
include hO in
theorem part_K {ι : Type} (s : Finset ι) (r : ι → GLv (Fin N) w) (H : GLv (Fin N) w → ℂ) (hH : ∀ i ∈ s, ∀ x, (r i)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w N m → H x = 1)
    (cov : ∀ x, H x ≠ 0 → ∃ i ∈ s, (r i)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w N m) (dis : ∀ i ∈ s, ∀ j ∈ s, (r i)⁻¹ * r j ∈ PrincipalCongruenceSubgroup₆ w N m → i = j) :
    ∫ x, H x ∂mG w N = (s.card : ℂ) * (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ) := by
  obtain ⟨o, c, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  have eE : ∀ i, {h | (r i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w N m} = (fun h => (r i)⁻¹ * h) ⁻¹' (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := fun i => rfl
  have hv : ∀ i, (mG w N).real {h | (r i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w N m} = (mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := fun i => by
    rw [eE, Measure.real, Measure.real, measure_preimage_mul]
  rw [int_part (mG w N) s (fun i => {h | (r i)⁻¹ * h ∈ PrincipalCongruenceSubgroup₆ w N m}) (fun _ => 1) H (fun i _ => (o.preimage (continuous_const_mul _)).measurableSet)
    (fun i _ => by rw [eE, measure_preimage_mul]; exact c.measure_lt_top.ne) hH cov (fun i hi j hj x h1 h2 => dis i hi j hj (by
      have h1' : (r i)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w N m := h1
      have h2' : (r j)⁻¹ * x ∈ PrincipalCongruenceSubgroup₆ w N m := h2
      have := mul_mem h1' (inv_mem h2')
      simpa [mul_assoc] using this))]
  simp only [hv, mul_one, Finset.sum_const, nsmul_eq_mul]
include hO in
theorem int_one : ∫ x, one w N x ∂mG w N = 1 := by
  obtain ⟨-, ho, hc, -⟩ := hO E w N
  have e : one w N = (Kw w N : Set (GLv (Fin N) w)).indicator fun _ => 1 := by
    funext x; simp [one, Set.indicator]
  rw [e, integral_indicator_const _ ho.measurableSet, Measure.real, show mG w N (Kw w N : Set (GLv (Fin N) w)) = 1 from SymplecticTransfer.haarGL_K]
  simp
include hO in
theorem exists_finset_card_mul_measure_eq_one (N m : ℕ) : ∃ S : Finset (CongruenceCosetSpace w N m), (∀ q, q ∈ S ↔ congruenceCosetRepresentative q ∈ Kw w N) ∧ (S.card : ℂ) * (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ) = 1 := by
  obtain ⟨o, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  obtain ⟨-, -, hK, -⟩ := hO E w N
  have dA : DiscreteTopology (CongruenceCosetSpace w N m) := QuotientGroup.discreteTopology o
  have fa : ((QuotientGroup.mk : _ → CongruenceCosetSpace w N m) '' (Kw w N : Set (GLv (Fin N) w))).Finite := (hK.image QuotientGroup.continuous_mk).finite_of_discrete
  have mem : ∀ q : CongruenceCosetSpace w N m, q ∈ fa.toFinset.filter (fun q => congruenceCosetRepresentative q ∈ Kw w N) ↔ congruenceCosetRepresentative q ∈ Kw w N := fun q => by
    rw [Finset.mem_filter, fa.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨⟨_, h, Quotient.out_eq _⟩, h⟩⟩
  refine ⟨fa.toFinset.filter fun q => congruenceCosetRepresentative q ∈ Kw w N, mem, ?_⟩
  rw [← part_K hO _ congruenceCosetRepresentative (one w N) (fun q hq x hx => ?_) (fun x hx => ?_) (fun q _ q' _ h => congruenceCoset_eq_of_inv_mul_mem h), int_one hO]
  · have h1 : x = congruenceCosetRepresentative q * ((congruenceCosetRepresentative q)⁻¹ * x) := by group
    have : x ∈ Kw w N := h1 ▸ mul_mem ((mem q).1 hq) (principalCongruenceSubgroup_le hO N m hx)
    simp [one, this]
  · have hx' : x ∈ Kw w N := by
      by_contra hc
      exact hx (by simp [one, hc])
    obtain ⟨j, hj, e⟩ := exists_mem_Km_eq_oc_mul (m := m) x
    have hk : congruenceCosetRepresentative (x : CongruenceCosetSpace w N m) ∈ Kw w N := by
      have h1 : congruenceCosetRepresentative (x : CongruenceCosetSpace w N m) = x * j⁻¹ := eq_mul_inv_of_mul_eq e.symm
      rw [h1]
      exact mul_mem hx' (inv_mem (principalCongruenceSubgroup_le hO N m hj))
    refine ⟨_, (mem _).2 hk, ?_⟩
    have h2 : (congruenceCosetRepresentative (x : CongruenceCosetSpace w N m))⁻¹ * x = j := inv_mul_eq_of_eq_mul e
    rw [h2]; exact hj
theorem one_eq_of_K {x : GLv (Fin N) w} (h : x ∈ Kw w N) : one w N x = 1 := by simp [one, h]
theorem mem_of_one {x : GLv (Fin N) w} (h : one w N x ≠ 0) : x ∈ Kw w N := by
  by_contra hc
  exact h (by simp [one, hc])
theorem KQ_eq_of_out_inv_mul_out_mem_Km {q q' : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)} (h : ((Quotient.out q : Kw w N).1)⁻¹ * (Quotient.out q' : Kw w N).1 ∈ PrincipalCongruenceSubgroup₆ w N m) : q = q' := by
  have := QuotientGroup.eq.2 (show (Quotient.out q : Kw w N)⁻¹ * Quotient.out q' ∈ (PrincipalCongruenceSubgroup₆ w N m).subgroupOf (Kw w N) from Subgroup.mem_subgroupOf.2 h)
  rwa [show (((Quotient.out q : Kw w N)) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)) = q from Quotient.out_eq _, show (((Quotient.out q' : Kw w N)) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)) = q' from Quotient.out_eq _] at this
theorem exists_mem_Km_out_mk_eq_mul (κ : Kw w N) : ∃ j ∈ PrincipalCongruenceSubgroup₆ w N m, (Quotient.out (κ : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)) : Kw w N).1 = κ.1 * j := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((PrincipalCongruenceSubgroup₆ w N m).subgroupOf (Kw w N)) κ
  exact ⟨(h : Kw w N).1, Subgroup.mem_subgroupOf.1 h.2, congrArg Subtype.val e⟩
variable [Fintype (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m))]
include hO in
theorem card_cosetSpace_mul_measure_eq_one : (Fintype.card (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)) : ℂ) * (((mG w N).real (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) : ℝ) : ℂ) = 1 := by
  rw [← Finset.card_univ, ← part_K hO _ (fun q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m) => (Quotient.out q : Kw w N).1) (one w N) (fun q _ x hx => ?_) (fun x hx => ?_)
    (fun q _ q' _ h => KQ_eq_of_out_inv_mul_out_mem_Km h), int_one hO]
  · have h1 : x = (Quotient.out q : Kw w N).1 * (((Quotient.out q : Kw w N).1)⁻¹ * x) := by group
    exact one_eq_of_K (h1 ▸ mul_mem (Quotient.out q : Kw w N).2 (principalCongruenceSubgroup_le hO N m hx))
  · obtain ⟨j, hj, e⟩ := exists_mem_Km_out_mk_eq_mul (m := m) ⟨x, mem_of_one hx⟩
    refine ⟨(((⟨x, mem_of_one hx⟩ : Kw w N)) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w N m)), Finset.mem_univ _, ?_⟩
    rw [e]
    simpa using inv_mem hj
end
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ} {m : ℕ}
theorem flat_one' {c : GLv (Fin a) w} {d : GLv (Fin b) w} : flat (one w (a + b)) c d = if c ∈ Kw w a ∧ d ∈ Kw w b then 1 else 0 := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.flat_eq]
  split_ifs with h
  · have e : (fun n : LocalMatrixSpace₂ w a b => one w (a + b) (gB c d (Matrix.of n))) = {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1}.indicator fun _ => 1 := by
      funext n
      have : gB c d (Matrix.of n) ∈ Kw w (a + b) ↔ ‖n‖ ≤ 1 := by
        rw [UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂, pi_norm_le_iff_of_nonneg zero_le_one]
        exact ⟨fun k i => (pi_norm_le_iff_of_nonneg zero_le_one).2 (k.2.2 i), fun k => ⟨h.1, h.2, fun i j => (pi_norm_le_iff_of_nonneg zero_le_one).1 (k i) j⟩⟩
      simp [one, this, Set.indicator]
    rw [e, integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, Measure.real, UnitaryTraceFormula.UltrametricIntegralMatrices.nu_spec.2]
    simp
  · have e : (fun n : LocalMatrixSpace₂ w a b => one w (a + b) (gB c d (Matrix.of n))) = 0 := by
      funext n
      have : gB c d (Matrix.of n) ∉ Kw w (a + b) := fun k => h ⟨(UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂.1 k).1, (UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂.1 k).2.1⟩
      simp [one, this]
    rw [e]
    simp
variable (hO : LocalOrbitalIntegralBasics) [Fintype (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m))]
include hO in
theorem card_mul_measure_mul_measure_eq_one : (parabolicCongruenceCosetCount w a b m : ℂ) * (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) * (((mG w a).real (PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) : ℝ) : ℂ) *
    (((mG w b).real (PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) : ℝ) : ℂ) = 1 := by
  obtain ⟨o, c, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have v0 : (((mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) : ℝ) : ℂ) ≠ 0 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne o c
  have l0 : (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lat_pos
  have lone : IsLocallyConstantCompactSupport₂ (one w (a + b)) := ((hO E w (a + b)).2.2.2.1).1
  obtain ⟨SA, a1, a2⟩ := exists_finset_card_mul_measure_eq_one (w := w) hO a m
  obtain ⟨SB, b1, b2⟩ := exists_finset_card_mul_measure_eq_one (w := w) hO b m
  set Θ : GLv (Fin (a + b)) w → ℂ := fun h => if InParabolicCongruenceProduct a b m h then 1 else 0 with hΘ
  have wn : ∀ (x : GLv (Fin a) w) (y : GLv (Fin b) w) n, InParabolicCongruenceProduct a b m (gB x y n) := fun x y n => ⟨x, y, n, 1, one_mem _, by simp⟩
  have I := integral_eq_sum_congruenceCosets (m := m) hO lone (fun j hj x => by
      have h := principalCongruenceSubgroup_le hO _ _ hj
      simp [one, Subgroup.mul_mem_cancel_right _ h]) Θ
    (fun j hj x => if_congr (Wp_r hj) rfl rfl) (fun x y n => by simp [hΘ, wn]) (fun h e => by
      have : InParabolicCongruenceProduct a b m h := by
        by_contra hc
        exact e (if_neg hc)
      obtain ⟨x, y, n, j, hj, e'⟩ := this
      exact ⟨x, y, Matrix.of.symm n, j, hj, e'⟩)
  have L := part_K (m := m) hO (Finset.univ.filter fun q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) => InParabolicCongruenceProduct a b m (oK q).1) (fun q => (oK q).1) (fun h => one w (a + b) h * Θ h)
    (fun q hq x hx => by
      have h1 : x = (oK q).1 * ((oK q).1⁻¹ * x) := by group
      have k1 : x ∈ Kw w (a + b) := h1 ▸ mul_mem (oK q).2 (principalCongruenceSubgroup_le hO _ _ hx)
      have k2 : InParabolicCongruenceProduct a b m x := by
        rw [h1]
        exact (Wp_r hx).2 (Finset.mem_filter.1 hq).2
      simp [one, k1, hΘ, k2]) (fun x hx => by
      have k1 := mem_of_one (left_ne_zero_of_mul hx)
      have k2 : InParabolicCongruenceProduct a b m x := by
        by_contra hc
        exact right_ne_zero_of_mul hx (if_neg hc)
      obtain ⟨j, hj, e⟩ := exists_mem_Km_out_mk_eq_mul (m := m) ⟨x, k1⟩
      refine ⟨(((⟨x, k1⟩ : Kw w (a + b))) : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m)), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · show InParabolicCongruenceProduct a b m (Quotient.out _ : Kw w (a + b)).1
        rw [e]
        exact (Wp_r hj).2 k2
      · show (Quotient.out _ : Kw w (a + b)).1⁻¹ * x ∈ _
        rw [e]
        simpa using inv_mem hj) (fun q _ q' _ h => KQ_eq_of_out_inv_mul_out_mem_Km h)
  have R : ∑ᶠ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, (((‖(congruenceCosetRepresentative p.1).val.det‖ ^ b)⁻¹ : ℝ) : ℂ) * Θ (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0) * flat (one w (a + b)) (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) =
      (SA.card : ℂ) * SB.card := by
    have t : ∀ p : CongruenceCosetSpace w a m × CongruenceCosetSpace w b m, (((‖(congruenceCosetRepresentative p.1).val.det‖ ^ b)⁻¹ : ℝ) : ℂ) * Θ (gB (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) 0) * flat (one w (a + b)) (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) =
        if p ∈ SA ×ˢ SB then 1 else 0 := fun p => by
      have e1 : p ∈ SA ×ˢ SB ↔ congruenceCosetRepresentative p.1 ∈ Kw w a ∧ congruenceCosetRepresentative p.2 ∈ Kw w b := by rw [Finset.mem_product, a1, b1]
      rw [flat_one']
      simp only [e1]
      split_ifs with h
      · have : ‖(congruenceCosetRepresentative p.1).val.det‖ = 1 := SymplecticTransfer.norm_det_K h.1
        simp [this, hΘ, wn]
      · simp
    simp only [t]
    rw [finsum_eq_sum_of_support_subset (s := SA ×ˢ SB) _ fun p hp => by
      by_contra hc
      exact hp (if_neg hc), Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Finset.card_product]
    simp
  rw [R, L] at I
  have e : (parabolicCongruenceCosetCount w a b m : ℂ) * (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) = (SA.card : ℂ) * SB.card := by
    have h1 : ((Finset.univ.filter fun q : CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m) => InParabolicCongruenceProduct a b m (oK q).1).card : ℂ) = parabolicCongruenceCosetCount w a b m := rfl
    rw [h1] at I
    push_cast at I
    field_simp at I
    exact I
  rw [e]
  calc _ = ((SA.card : ℂ) * (((mG w a).real (PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) : ℝ) : ℂ)) * ((SB.card : ℂ) * (((mG w b).real (PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) : ℝ) : ℂ)) := by ring
    _ = 1 := by rw [a2, b2, one_mul]
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer.LB (fx)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu LocalMatrixSpace₂ TT blockTriangularGL_mul₂ blockTriangularGL_inv₂)
open scoped Classical TensorProduct
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E} {m : ℕ}
theorem vD (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (g : ρ.Good) (g' : ρ'.Good) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f)
    (hb : BiInv (PrincipalCongruenceSubgroup₆ w (a + b) m) f) (hc : ∀ k ∈ Kw w (a + b), ∀ x, f (k * x * k⁻¹) = f x) :
    trK ρ (fun x => trK ρ' fun y => leviTransfer μ f x y) = trK (ParabolicInductionRep ρ ρ' μ) f := by
  obtain ⟨o, -, -, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have : FiniteDimensional ℂ (WW ρ ρ' μ m) := SymplecticTransfer.LB.fd_adm (admissible_VR hO hμ g g') o
  have : FiniteDimensional ℂ (TensorFixedVectors ρ ρ' m) := finiteDimensional_YF hO g g'
  have := finite_KQ_of_isOpen hO o
  letI := Fintype.ofFinite (CompactCosetSpace (PrincipalCongruenceSubgroup₆ w (a + b) m))
  obtain ⟨T, hT⟩ := exT (m := m) hO hf
  have t1 := tr_A (ρ := ρ) (ρ' := ρ') (μ := μ) hO hμ hf hb hc
  have t2 := trace_tensorFixedOperator hO hμ hf hb g g' T hT
  have t3 := D_eq hO hμ hb g g' T hT
  have c2 := card_cosetSpace_mul_measure_eq_one (w := w) (N := a + b) (m := m) hO
  have c3 := card_mul_measure_mul_measure_eq_one (w := w) (a := a) (b := b) (m := m) hO
  have l0 : (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lat_pos
  rw [t2] at t1
  rw [t3]
  show _ = SimpleTraceFormula.finiteRankTrace₃ (AA ρ ρ' μ f)
  set S := ∑ p ∈ T, leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2) * (ProjectedCharacterTrace hO g m (congruenceCosetRepresentative p.1) * ProjectedCharacterTrace hO g' m (congruenceCosetRepresentative p.2)) with hS
  have e1 : ∑ p ∈ T, ((C0 w a b m : ℂ) * leviTransfer μ f (congruenceCosetRepresentative p.1) (congruenceCosetRepresentative p.2)) * (ProjectedCharacterTrace hO g m (congruenceCosetRepresentative p.1) * ProjectedCharacterTrace hO g' m (congruenceCosetRepresentative p.2)) = (C0 w a b m : ℂ) * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1] at t1
  have e2 : (C0 w a b m : ℂ) = (((mG w (a + b)).real (PrincipalCongruenceSubgroup₆ w (a + b) m : Set (GLv (Fin (a + b)) w)) : ℝ) : ℂ) / (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) := by
    simp [C0]
  have e3 : (parabolicCongruenceCosetCount w a b m : ℂ) * SimpleTraceFormula.finiteRankTrace₃ (AA ρ ρ' μ f) * (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) = S := by
    rw [t1, e2]
    field_simp
    rw [c2, one_mul]
  calc _ = ((parabolicCongruenceCosetCount w a b m : ℂ) * SimpleTraceFormula.finiteRankTrace₃ (AA ρ ρ' μ f) * (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ)) *
        ((((mG w a).real (PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) : ℝ) : ℂ) * (((mG w b).real (PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) : ℝ) : ℂ)) := by
        rw [e3]; ring
    _ = SimpleTraceFormula.finiteRankTrace₃ (AA ρ ρ' μ f) * ((parabolicCongruenceCosetCount w a b m : ℂ) * (((nu w a b).real (Lat w a b m : Set (LocalMatrixSpace₂ w a b)) : ℝ) : ℂ) * (((mG w a).real (PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) : ℝ) : ℂ) *
        (((mG w b).real (PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [c3, mul_one]
theorem tmul_ne {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {u : V} {v : W} (hu : u ≠ 0) (hv : v ≠ 0) : u ⊗ₜ[ℂ] v ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ V, l u ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu ((Module.forall_dual_apply_eq_zero_iff ℂ u).1 hc)
  obtain ⟨l', hl'⟩ : ∃ l : Module.Dual ℂ W, l v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 hc)
  intro e
  have := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map l l') e
  simp at this
  tauto
theorem fixes_VR_iwahori_of_spherical (hO : LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (s : ρ.Sph) (s' : ρ'.Sph) : AutomorphicRepresentationsGL.Fixes (ParabolicInductionRep ρ ρ' μ) (IwahoriSubgroup₅ w (a + b)) := by
  obtain ⟨u, u0, hu⟩ := s
  obtain ⟨v, v0, hv⟩ := s'
  have hy : u ⊗ₜ[ℂ] v ∈ TensorFixedVectors ρ ρ' 0 := fun j hj j' hj' => by
    rw [TensorProduct.map_tmul, hu j (principalCongruenceSubgroup_le hO a 0 hj), hv j' (principalCongruenceSubgroup_le hO b 0 hj')]
  have K0 : PrincipalCongruenceSubgroup₆ w (a + b) 0 = Kw w (a + b) := (hO E w (a + b)).2.2.2.2.1
  refine ⟨⟨ex ρ ρ' μ 0 (u ⊗ₜ[ℂ] v), ex_mem hO hμ hy⟩, fun e => ?_, fun k hk => Subtype.ext (funext fun g => ?_)⟩
  · have e1 := ex_eq (μ := μ) hO hμ hy (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) 0 (one_mem _)
    rw [mul_one, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_one₂, τ_one] at e1
    have e2 : ex ρ ρ' μ 0 (u ⊗ₜ[ℂ] v) 1 = 0 := congrFun (congrArg Subtype.val e) 1
    rw [e2] at e1
    exact tmul_ne u0 v0 e1.symm
  · exact ex_r hO hμ hy (K0 ▸ SimpleTraceFormula.Iw.I_le hk) g
end
end UnitaryTraceFormula.IndicatorTracePositivity
namespace UnitaryTraceFormula
theorem pOS : TransferPositivity := fun hO hT _ => ⟨fun _ _ _ _ _ μ _ _ => IndicatorTracePositivity.pos_tr hO hT μ, fun _ s r Z h h' => IndicatorTracePositivity.exp_pos s r Z h h'⟩
theorem iND : CharacterIndependencePositivity := fun hO _ E _ N _ => ⟨fun S ι _ z σ g h i₀ => IndicatorTracePositivity.many hO S z σ g h i₀, fun u => ⟨IndicatorTracePositivity.fk u N,
  fun k => ⟨IndicatorTracePositivity.conjInvariant_iwahoriTestFunction hO k, IndicatorTracePositivity.regF_fk hO k, IndicatorTracePositivity.biInv_Km_one_fk hO k⟩, fun ρ g => by
    obtain ⟨Z, z0, z1, z2⟩ := IndicatorTracePositivity.characterTrace_iwahoriTestFunction (w := u) hO (SimpleTraceFormula.adm_gl g)
    exact ⟨Z, z0, fun ⟨y, y0, hy⟩ => z1 ⟨y, y0, fun k hk => hy k (SimpleTraceFormula.Iw.I_le hk)⟩, z2⟩, fun a b h μ _ _ hμ ρ ρ' g g' => by
    subst h
    obtain ⟨Z, z0, z1, z2⟩ := IndicatorTracePositivity.characterTrace_iwahoriTestFunction (w := u) hO (IndicatorTracePositivity.admissible_VR (μ := μ) hO hμ g g')
    exact ⟨Z, z0, fun s s' => z1 (IndicatorTracePositivity.fixes_VR_iwahori_of_spherical hO hμ s s'), fun k => by
      rw [← z2 k]
      exact IndicatorTracePositivity.vD hO hμ g g' (IndicatorTracePositivity.conjInvariant_iwahoriTestFunction hO k).1 (IndicatorTracePositivity.biInv_Km_one_fk hO k) (IndicatorTracePositivity.conjInvariant_iwahoriTestFunction hO k).2⟩⟩⟩
end UnitaryTraceFormula
end
end
