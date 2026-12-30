import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricExponents.Nonnegativity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e23
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.WeakTransferDataEquality
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem prod_sat (f : RamanujanSelberg.Form F) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v f.φ a) : ‖a.prod‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
  have hg' : 0 < ‖f.φ g‖ := norm_pos_iff.2 (by simpa using hg)
  obtain ⟨C, hC⟩ := f.cusp.bdd
  let J := RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal f.n ϖ : GL (Fin f.n) (v.adicCompletion F))
  have he : a.esymm f.n = a.prod := by
    rw [← ha.1, Multiset.esymm, Multiset.powersetCard_self]; simp
  have h1 : ∀ x, f.φ (x * J) = a.prod * f.φ x := by
    intro x
    have h := ha.2.2 ϖ hϖ f.n le_rfl x
    rw [hecke_top ha.2.1, he] at h
    simpa [J] using h
  have hk : ∀ (k : ℕ) x, f.φ (x * J ^ k) = a.prod ^ k * f.φ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [pow_succ J, ← mul_assoc, h1, ih, pow_succ]; ring
  have up : ∀ k : ℕ, ‖a.prod‖ ^ k * ‖f.φ g‖ ≤ C := fun k => by
    rw [← norm_pow, ← norm_mul, ← hk]; exact hC _
  have dn : ∀ k : ℕ, ‖f.φ g‖ ≤ ‖a.prod‖ ^ k * C := fun k => by
    have h := hk k (g * (J ^ k)⁻¹)
    rw [inv_mul_cancel_right] at h
    rw [h, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  rcases lt_trichotomy ‖a.prod‖ 1 with h | h | h
  · exfalso
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const C
    rw [zero_mul] at hl
    exact absurd (ge_of_tendsto' hl dn) (not_le.2 hg')
  · exact h
  · exfalso
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (C / ‖f.φ g‖) h
    rw [div_lt_iff₀ hg'] at hk'
    linarith [up k]

theorem prod_roots {k : ℕ} (hk : 0 < k) (z : ℂ) : ‖(Polynomial.nthRoots k z).prod‖ = ‖z‖ := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hk
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  rw [hζ.nthRoots_eq hα, ← Finset.range_val, Finset.prod_map_val, norm_prod]
  simp only [norm_mul, norm_pow, hζ.norm'_eq_one hk.ne', one_pow, one_mul, Finset.prod_const, Finset.card_range]
  rw [← norm_pow, hα]

theorem prod_bind {k : ℕ} (hk : 0 < k) (b : Multiset ℂ) : ‖(b.bind (Polynomial.nthRoots k)).prod‖ = ‖b.prod‖ := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons z b ih => rw [Multiset.cons_bind, Multiset.prod_add, norm_mul, ih, prod_roots hk, Multiset.prod_cons, norm_mul]

def shiftedSatakeSum (T : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  ∑ i, (sat (T.f i).φ v).map fun z => z * ((RamanujanSelberg.q v ^ (-T.x i) : ℝ) : ℂ)

theorem datS_shiftedSatakeSum (T : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (m : ℕ) : isobaricSumDatum T v m = ps (shiftedSatakeSum T v) m := by
  rw [shiftedSatakeSum, ps_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : RamanujanSelberg.q v ^ (-(T.x i * m)) = (RamanujanSelberg.q v ^ (-T.x i)) ^ m := by
    rw [← neg_mul, Real.rpow_mul (q_pos v).le, Real.rpow_natCast]
  rw [e, Complex.ofReal_pow]
  simp only [cuspFormDatum, ps, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]
  ring

theorem shiftedSatakeSum_zero (T : RamanujanSelberg.RealIsobaricSum F) {v : RamanujanSelberg.Pl F} (h : ∀ i, ∃ b, RamanujanSelberg.Sat v (T.f i).φ b) : (0 : ℂ) ∉ shiftedSatakeSum T v := by
  refine zero_sum _ _ fun i _ h0 => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h0
  rcases mul_eq_zero.1 e with e | e
  · exact sat_zero (T.f i).cusp.ne (sat_spec (h i)) (e ▸ hz)
  · exact (Real.rpow_pos_of_pos (q_pos v) _).ne' (by exact_mod_cast e)

theorem prod_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) : ‖(∑ i ∈ s, a i).prod‖ = ∏ i ∈ s, ‖(a i).prod‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.prod_add, norm_mul, ih]

theorem unitary_of_det (T : RamanujanSelberg.RealIsobaricSum F) (hx : ∀ i, 0 ≤ T.x i) {v : RamanujanSelberg.Pl F}
    (h : ∀ i, ∃ b, RamanujanSelberg.Sat v (T.f i).φ b) (h1 : ‖(shiftedSatakeSum T v).prod‖ = 1) : T.Unitary := by
  have hq : (1 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ v
  have e : ∀ i, ‖((sat (T.f i).φ v).map fun z => z * ((RamanujanSelberg.q v ^ (-T.x i) : ℝ) : ℂ)).prod‖ =
      RamanujanSelberg.q v ^ (-T.x i * ((T.f i).n : ℝ)) := by
    intro i
    rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, (sat_spec (h i)).1,
      norm_mul, prod_sat _ (sat_spec (h i)), one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (q_pos v).le]
  rw [shiftedSatakeSum, prod_sum, Finset.prod_congr rfl fun i _ => e i,
    ← Real.rpow_sum_of_pos (q_pos v)] at h1
  have hs : ∑ i, -T.x i * ((T.f i).n : ℝ) = 0 := by
    have := congrArg Real.log h1
    rw [Real.log_rpow (q_pos v), Real.log_one, mul_eq_zero] at this
    exact this.resolve_right (Real.log_pos hq).ne'
  intro i
  simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hs
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx j) (Nat.cast_nonneg _)).1 hs i (Finset.mem_univ i)
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 (T.f i).pos.ne')

theorem ind_prod (f : RamanujanSelberg.Form K) {v : RamanujanSelberg.Pl F}
    (hg : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → ∃ a, RamanujanSelberg.Sat w f.φ a) :
    (0 : ℂ) ∉ inducedSatakeParameter (sat f.φ) v ∧ ‖(inducedSatakeParameter (sat f.φ) v).prod‖ = 1 := by
  refine ⟨zero_sum _ _ fun w hw => zero_bind (deg_pos w) (sat_zero f.cusp.ne (sat_spec (hg w (under_eq hw)))), ?_⟩
  rw [inducedSatakeParameter, prod_sum]
  exact Finset.prod_eq_one fun w hw => by rw [prod_bind (deg_pos w), prod_sat _ (sat_spec (hg w (under_eq hw)))]

theorem e23 (hA : Adj) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) : ArtinGalois.E.WeakInductionBaseChangeTransfer := by
  intro F K _ _ _ _ _
  refine ⟨fun f T hf hT hAE => ?_, fun f T hf hT hAE => ?_⟩
  · have hx := exps_nonneg hA hO hL T hT _ (((hA F K).2.1 _ 1 (hO K f f hf hf).2.1 one_pos).1) hAE
    obtain ⟨v, hv, hs, hg⟩ := (hAE.and ((sph_all hT).and (good_ae (F := F) f hf))).exists
    obtain ⟨h0, h1⟩ := ind_prod f fun w hw => (hg w hw).2
    refine unitary_of_det T hx hs ?_
    rw [← eq_of_ps h0 (shiftedSatakeSum_zero T hs) fun m hm => by rw [← ArtinGaloisProofs.WeakTransferDataEquality.ind_eq, ← datS_shiftedSatakeSum]; exact hv m hm]
    exact h1
  · have hx := exps_nonneg hA hO hL T hT _ (((hA F K).2.2.1 _ 1 (hO F f f hf hf).2.1 one_pos).1) hAE
    obtain ⟨w, hw, hs, hg⟩ := (hAE.and ((sph_all hT).and (under_ae (K := K) hf))).exists
    refine unitary_of_det T hx hs ?_
    rw [← eq_of_ps (a := (sat f.φ (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) (fun h0 => ?_)
      (shiftedSatakeSum_zero T hs) fun m hm => by rw [← res_eq, ← datS_shiftedSatakeSum]; exact hw m hm]
    · rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, prod_sat _ (sat_spec hg), one_pow]
    · obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h0
      exact sat_zero f.cusp.ne (sat_spec hg) ((pow_eq_zero_iff (deg_pos w).ne').1 h0 ▸ hz)

end ArtinGaloisProofs.e_e23

theorem ArtinGalois.EN.localParameterPropositionReduction_holds : ArtinGalois.EN.LocalParameterPropositionReduction := by
  unfold ArtinGalois.EN.LocalParameterPropositionReduction
  exact fun hM hB => ArtinGaloisProofs.e_e23.e23 hB.adj hM.orth hM.lrs
