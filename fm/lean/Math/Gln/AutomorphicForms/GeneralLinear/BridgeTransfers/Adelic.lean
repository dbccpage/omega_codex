import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.UnipotentFundamentalDomain

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.RamanujanBridge.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicCuspForms

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {n : ℕ}

theorem idem_inj {v w : Pl k} (h : adeleAt v 1 = adeleAt w 1) : v = w := by
  by_contra e
  exact one_ne_zero ((((adele_basic_properties k).ev v 1).2.1.symm.trans (congrArg (pv v) h)).trans (((adele_basic_properties k).ev w 1).2.2 v e))

theorem small_iff_val (v : Pl k) (x : k) : Small (adeleAt v 1 * algebraMap k (Ad k) x) ↔ v.valuation k x < 1 := by
  have B := adele_basic_properties k
  have e : adeleAt v 1 * algebraMap k (Ad k) x = adeleAt v (algebraMap k _ x) := by
    refine B.ext _ _ ?_ fun w => ?_
    · exact ((map_mul pinf _ _).trans ((congrArg (· * _) (B.ev v 1).1).trans (zero_mul _))).trans (B.ev v _).1.symm
    · refine (map_mul (pv w) _ _).trans ?_
      by_cases h : w = v
      · subst h
        exact ((congrArg₂ (· * ·) (B.ev w 1).2.1 ((B.alg x).2.1 w)).trans (one_mul _)).trans (B.ev w _).2.1.symm
      · exact ((congrArg (· * _) ((B.ev v 1).2.2 w h)).trans (zero_mul _)).trans ((B.ev v _).2.2 w h).symm
  have L := (loc_holds₃ k v (adeleAt v (algebraMap k _ x))).1
  rw [e, ← v.valuedAdicCompletion_eq_valuation' x]
  refine ⟨fun h => ?_, fun h => (L.2 ⟨_, h, rfl⟩).2⟩
  obtain ⟨y, a, b⟩ := L.1 ⟨(map_mul (adeleAt v) _ _).symm.trans (congrArg _ (one_mul _)), h⟩
  have : algebraMap k _ x = y := ((B.ev v _).2.1.symm.trans (congrArg (pv v) b)).trans (B.ev v y).2.1
  exact lt_of_eq_of_lt (congrArg Valued.v this) a

theorem under_iff (v : Pl k) (w : Pl K) : (∀ x : k, v.valuation k x < 1 → w.valuation K (algebraMap k K x) < 1) ↔ w.under (𝓞 k) = v := by
  constructor
  · intro h
    refine HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under (𝓞 k)).isPrime.ne_top fun x hx => ?_).symm
    exact (w.valuation_lt_one_iff_mem (K := K) (algebraMap (𝓞 k) (𝓞 K) x)).1 (h x ((v.valuation_lt_one_iff_mem x).2 hx))
  · rintro rfl x h
    have : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩
    rw [← HeightOneSpectrum.valuation_liesOver K (w.under (𝓞 k)) w]
    exact pow_lt_one₀ zero_le h (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal (w.under (𝓞 k)).ne_bot)

theorem one_lt_norm (v : Pl k) : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem norm_pow (w : Pl K) : (w.under (𝓞 k)).asIdeal.absNorm ^ w.asIdeal.inertiaDeg (𝓞 k) = w.asIdeal.absNorm :=
  have : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have := w.isPrime
  Ideal.absNorm_pow_inertiaDeg _ _

theorem deg_pos (w : Pl K) : 0 < w.asIdeal.inertiaDeg (𝓞 k) := Nat.pos_of_ne_zero fun h => by
  have := norm_pow (k := k) w
  rw [h, pow_zero] at this
  exact (one_lt_norm w).ne this

theorem deg_eq {w : Pl K} {m : ℕ} (h : (w.under (𝓞 k)).asIdeal.absNorm ^ m = w.asIdeal.absNorm) : m = w.asIdeal.inertiaDeg (𝓞 k) :=
  Nat.pow_right_injective (one_lt_norm _) (h.trans (norm_pow w).symm)

theorem finite_above (v : Pl k) : {w : Pl K | w.under (𝓞 k) = v}.Finite := by
  have h : v.asIdeal.map (algebraMap (𝓞 k) (𝓞 K)) ≠ 0 := fun h =>
    v.ne_bot ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).1 h)
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  obtain rfl : _ = v := hw
  exact Ideal.dvd_iff_le.2 Ideal.map_comap_le

theorem sat_iff {v : Pl k} {φ : G k n → ℂ} {α : Fin n → ℂ} : HasSatake v φ α ↔ Sat v φ (Finset.univ.val.map α) := by
  have e (ϖ : (v.adicCompletion k)ˣ) (j : ℕ) : (heckeMatrix ϖ j : GL (Fin n) _) = RamanujanSelberg.blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  refine ⟨fun h => ⟨by simp, h.1, fun ϖ hϖ j hj g => ?_⟩, fun h => ⟨h.2.1, fun ϖ hϖ j _ hj g => ?_⟩⟩
  · rcases j.eq_zero_or_pos with rfl | j0
    · have o : (RamanujanSelberg.blockScalarDiagonal 0 ϖ : GL (Fin n) _) = 1 := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
      have p : MulAction.orbit (KO v n) (QuotientGroup.mk 1 : _ ⧸ KO v n) = {QuotientGroup.mk 1} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
        rintro _ ⟨x, rfl⟩
        refine QuotientGroup.eq.2 ?_
        show (x.val * 1)⁻¹ * 1 ∈ _
        simp
      obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (KO v n) 1
      rw [hecke, o, p, finsum_mem_singleton, hx, one_mul]
      exact (h.1 x x.2 g).trans (by simp [Multiset.esymm])
    · rw [← e, Finset.esymm_map_val]
      exact h.2 ϖ hϖ j j0 hj g
  · rw [e, ← Finset.esymm_map_val]
    exact h.2.2 ϖ hϖ j hj g

theorem adelicScalar_mul_val (z : (Ad k)ˣ) (g : G k n) : (RamanujanSelberg.blockScalarDiagonal n z * g).val = mul (RamanujanBridge.diagonalMatrix fun _ => z.val) g.val :=
  (congrArg (fun t => diagonal t * g.val) (funext fun a => if_pos a.2)).trans (mul_eq _ _).symm

theorem cusp_of (av : St_avg) (cu : St_cusp) {φ : Mat n (Ad k) → ℂ} (h : IsCusp (algebraMap k (Ad k)) φ)
    (c : ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g : G k n, φ (RamanujanSelberg.blockScalarDiagonal n z * g).val = c * φ g.val) : RamanujanSelberg.IsCuspForm fun g : G k n => φ g.val := by
  have := s_Ra_adelesLocallyCompact k
  have R := cu_first_holds k n φ h
  refine (cu k n _).2 R.continuous ⟨fun γ g _ => R.left γ g, fun i h0 hn g => ?_⟩ c R.bounded R.ne_zero
  have A := av k (Blk n i)
  have cb : Continuous fun y : Blk n i → Ad k => blk y := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have cuni : Continuous fun y : Blk n i → Ad k => uni y := Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
  have ue (x : Fin n → Fin n → Ad k) : unipotent i x = uni fun p : Blk n i => x p.1.1 p.1.2 := by
    refine Units.ext (congrArg (1 + ·) ?_)
    ext a b
    simp [blk]
  set F : (Blk n i → Ad k) → ℂ := fun x => φ (uni x * g).val
  have Fc : Continuous F := R.continuous.comp (cuni.mul continuous_const)
  have Fp : Per F := fun ξ x => by
    show φ (uni (ra ξ + x) * g).val = _
    rw [uni_add, mul_assoc]
    exact (congrArg (fun t : G k n => φ (t * _).val) (uni_rat ξ)).trans (R.left _ _)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨r, c, u, h1, h2, h3⟩ := h.cusp i h0 hn g.val ((inv_iff _).2 g.isUnit) _ (Metric.closedBall_mem_nhds 0 hε)
  rw [sum_ofFn] at h1
  have e : avg (fun y => ∑ j, c j * F (y + fun p => u j p.1.1 p.1.2)) = avg F := by
    rw [avg, integral_finsetSum _ fun j _ => (A.int (fun y => c j * F (y + fun p : Blk n i => u j p.1.1 p.1.2)) (continuous_const.mul (Fc.comp (continuous_id.add continuous_const)))).integrable]
    simp only [integral_const_mul]
    refine (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (A.shift F _ Fc Fp)).trans ?_
    rw [← Finset.sum_mul, h1, one_mul]
  rw [zero_add, ← e]
  refine A.le _ _ fun y => ?_
  have := h3 _ (CuspFormComparisonForward.uni_uni i (blk y))
  rw [sum_ofFn, mem_closedBall_zero_iff] at this
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (congrArg φ ?_))) this
  have ey : y = fun p : Blk n i => blk y p.1.1 p.1.2 := funext fun p => by simp only [blk, of_apply, dif_pos p.2]
  rw [add_comm, uni_add, ← ue, (congrArg uni ey).trans (ue (blk y)).symm]
  exact (CuspFormComparisonForward.mul_mul_val _ _ _).symm.trans (congrArg (fun z => mul (mul z _) _) (CuspFormComparisonForward.uni_eq (h2 j)))

end GeneralLinearForms.AdelicTransferComparison
