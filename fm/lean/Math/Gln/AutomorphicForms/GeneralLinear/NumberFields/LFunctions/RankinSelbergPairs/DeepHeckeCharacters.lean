import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Pairs.Characters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ GeneralLinearForms.Proofs₂.IdeleNormTwist GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K}

theorem exponent {t : kv v} (t0 : t ≠ 0) : ∃ d : ℕ, 0 < d ∧ ∀ x : (kv v)ˣ, ‖x.val‖ = 1 → ‖(x ^ d).val - 1‖ ≤ ‖t‖ := by
  have Bs := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K 1
  refine ⟨(KlS Bs C v t).relIndex (KO v 1), Nat.pos_of_ne_zero (congruenceSubgroup_relIndex_ne_zero Bs C v t0 (s_converseTheoremPreliminaries_St_f1 K v 1).2.1), fun x hx => ?_⟩
  have : ((KlS Bs C v t).subgroupOf (KO v 1)).Normal := ⟨fun n hn g => by
    rwa [show g * n = n * g from Subtype.ext (comm1 _ _), mul_inv_cancel_right]⟩
  have hp : (blockScalarDiagonal 1 x : GL (Fin 1) (kv v)) ^ (KlS Bs C v t).relIndex (KO v 1) ∈ PrincipalCongruenceSubgroup₉ v 1 t :=
    Subgroup.mem_subgroupOf.1 (Subgroup.pow_index_mem ((KlS Bs C v t).subgroupOf (KO v 1)) ⟨_, blockScalar_mem_integralGL Bs C ((val_one Bs _).2 hx)⟩)
  rw [partialScalar_one_pow] at hp
  exact hp.2 0 0

def near {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : Subgroup (kv v)ˣ where
  carrier := {x | ‖x.val - 1‖ ≤ r}
  one_mem' := by simpa using r0
  mul_mem' {x y} (hx : _ ≤ _) (hy : _ ≤ _) := by
    show ‖x.val * y.val - 1‖ ≤ r
    rw [show x.val * y.val - 1 = x.val * (y.val - 1) + (x.val - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)
    rwa [norm_mul, norm_one_of (adelic_analysis_basis_statement K) (hx.trans_lt r1), one_mul]
  inv_mem' {x} (hx : _ ≤ _) := by
    show ‖x⁻¹.val - 1‖ ≤ r
    rwa [show x⁻¹.val - 1 = -(x⁻¹.val * (x.val - 1)) by simp [mul_sub], norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_one_of (adelic_analysis_basis_statement K) (hx.trans_lt r1), inv_one, one_mul]

theorem pow_sub {y : kv v} {M : ℕ} (h : ‖y - 1‖ < ‖(M : kv v)‖) : ‖(M : kv v)‖ * ‖y - 1‖ ≤ ‖y ^ M - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ‖∑ i ∈ Finset.range M, (1 - y ^ i)‖ ≤ ‖y - 1‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
    norm_sub_rev (y ^ i) 1 ▸ pow_near (adelic_analysis_basis_statement K) (h.trans_le (IsUltrametricDist.norm_natCast_le_one _ _)) le_rfl i
  have h2 := IsUltrametricDist.norm_add_le_max (∑ i ∈ Finset.range M, y ^ i) (∑ i ∈ Finset.range M, (1 - y ^ i))
  rw [← Finset.sum_add_distrib] at h2
  simp only [add_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  exact (le_max_iff.1 h2).resolve_right (h1.trans_lt h).not_ge

theorem root (L : Place v) {c e : (kv v)ˣ} (h : L.Scale c e) {M : ℕ} (hM : ‖e.val‖ < ‖(M : kv v)‖) : ∃ (ξ : (kv v)ˣ →* ℂˣ) (N : ℕ) (t : kv v), 0 < N ∧ ξ ^ N = 1 ∧ t ≠ 0 ∧
    (∀ x : (kv v)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) ∧ ∀ x : (kv v)ˣ, ‖x.val - 1‖ ≤ ‖e.val‖ → (ξ x : ℂ) ^ M = L.ψ (c * (x.val - 1)) := by
  have M0 : 0 < ‖(M : kv v)‖ := (norm_nonneg _).trans_lt hM
  have t0 : (M * e.val ^ 2 : kv v) ≠ 0 := mul_ne_zero (norm_pos_iff.1 M0) (pow_ne_zero _ e.ne_zero)
  have t1 : ‖(M * e.val ^ 2 : kv v)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_natCast_le_one _ _) (by positivity) (pow_lt_one₀ (norm_nonneg _) h.1 two_ne_zero)
  let U := near (v := v) (norm_nonneg _) h.1
  let V := Subgroup.zpowers L.ϖ ⊔ near (v := v) (norm_nonneg _) t1
  let l : U →* Circle := MonoidHom.mk' (fun y => ⟨L.ψ (c * (y.1.val - 1)), mem_sphere_zero_iff_norm.2 (L.self.norm _)⟩) fun x y => Circle.ext (by
    show L.ψ (c * (x.1.val * y.1.val - 1)) = L.ψ (c * (x.1.val - 1)) * L.ψ (c * (y.1.val - 1))
    have := h.eq_one (x := (x.1.val - 1) * (y.1.val - 1)) (by rw [norm_mul, sq]; exact mul_le_mul x.2 y.2 (norm_nonneg _) (norm_nonneg _))
    rw [← mul_one (L.ψ _ * _), ← this, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring)
  let p : (kv v)ˣ × U →* (kv v)ˣ := (MonoidHom.id _).coprod (U.subtype ^ M)
  have nϖ (j : ℤ) : ‖(L.ϖ ^ j).val‖ = q v ^ (-j) := by rw [Units.val_zpow_eq_zpow_val, _root_.norm_zpow, norm_unif L.unif, _root_.inv_zpow']
  obtain ⟨g, g1, g2⟩ := converseParameterLists_xt_holds ((kv v)ˣ × U) (MonoidHom.fst _ _).ker (V.comap p) ((l.comp (MonoidHom.snd _ _)).comp (Subgroup.subtype _)) (by
    rintro ⟨⟨a, y⟩, rfl : a = 1⟩ hy
    obtain ⟨_, ⟨j, rfl⟩, z, hz : ‖z.val - 1‖ ≤ _, e'⟩ := Subgroup.mem_sup.1 hy
    replace e' : L.ϖ ^ j * z = y.1 ^ M := e'.trans (one_mul _)
    have n := congrArg (fun x : (kv v)ˣ => ‖x.val‖) e'
    simp only [Units.val_mul, norm_mul, nϖ, Units.val_pow_eq_pow_val, norm_pow, norm_one_of (adelic_analysis_basis_statement K) (hz.trans_lt t1), norm_one_of (adelic_analysis_basis_statement K) (lt_of_le_of_lt y.2 h.1), one_pow, mul_one] at n
    obtain rfl : j = 0 := neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (one_pos.trans one_lt_q).le one_lt_q.ne').1 n)
    rw [zpow_zero, one_mul] at e'
    rw [e', norm_mul, norm_pow, Units.val_pow_eq_pow_val] at hz
    exact Circle.ext (h.eq_one (le_of_mul_le_mul_left ((pow_sub (lt_of_le_of_lt y.2 hM)).trans hz) M0)))
  have gV : ∀ a ∈ V, g (a, 1) = 1 := fun a ha => g2 _ (by simpa [p] using ha)
  obtain ⟨N, N0, hN⟩ := exponent t0
  refine ⟨Circle.toUnits.comp (g.comp (MonoidHom.inl _ _)), N, _, N0, MonoidHom.ext fun x => ?_, t0, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := norm_zpow x
    rw [MonoidHom.pow_apply, ← map_pow]
    refine (congrArg Circle.toUnits (gV _ ?_)).trans (map_one _)
    rw [show x ^ N = ((L.ϖ ^ j)⁻¹) ^ N * (L.ϖ ^ j * x) ^ N by rw [← mul_pow, inv_mul_cancel_left]]
    refine Subgroup.mul_mem_sup (pow_mem (inv_mem (Subgroup.zpow_mem_zpowers _ j)) _) (hN _ ?_)
    rw [Units.val_mul, norm_mul, nϖ, hj, ← zpow_add₀ (one_pos.trans one_lt_q).ne', neg_add_cancel, zpow_zero]
  · exact (congrArg Circle.toUnits (gV _ (Subgroup.mem_sup_right hx))).trans (map_one _)
  · have a := g2 (x ^ M, (⟨x, hx⟩ : U)⁻¹) (by simp [p])
    have b := g1 ⟨(1, ⟨x, hx⟩), rfl⟩
    have : g (x ^ M, 1) = l ⟨x, hx⟩ := by
      rw [show (x ^ M, (1 : U)) = (x ^ M, (⟨x, hx⟩ : U)⁻¹) * (1, ⟨x, hx⟩) by simp, map_mul, a, one_mul]
      exact b
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact congrArg (fun z : Circle => (z : ℂ)) this

theorem extend (ξ : (kv v)ˣ →* ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : ξ ^ N = 1) {t : kv v} (t0 : t ≠ 0) (ht : ∀ x : (kv v)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) {M : ℕ} {T : Finset (Pl K)} (hvT : v ∉ T)
    (hT : ∀ x : K, SU ∅ x → (∀ u ∈ T, u.valuation K (x - 1) < 1) → ∃ z : K, z ^ N = x ^ M) :
    ∃ θ, IsChar θ ∧ IsTrivialAtInfinityAndOn₂ ∅ θ ∧ ∀ x : (kv v)ˣ, Valued.v x.val = 1 → cu θ v x = (ξ x : ℂ) ^ M := by
  have hb := adelic_analysis_basis_statement K
  have hcp : ∀ w : Pl K, Continuous fun a : (Ad K)ˣ => cp w (a : Ad K) := fun w => (hb.cont.2.2 w).1.comp Units.continuous_val
  obtain ⟨g, hg, hgV⟩ := converseParameterLists_xt_holds (Ad K)ˣ (Proofs₂.CharacterExtension₂.U ∅ T) (Units.map (algebraMap K (Ad K)).toMonoidHom).range
    ((((xc ξ N hN hξ).comp (cpu v)) ^ M).comp (Proofs₂.CharacterExtension₂.U ∅ T).subtype) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    obtain ⟨h1, h2⟩ := isSUnit_and_valuation_sub_one_lt_of_mem ∅ T y ha
    obtain ⟨z, hz⟩ := hT y h1 h2
    have z0 : z ≠ 0 := fun e => pow_ne_zero M y.ne_zero (by rw [← hz, e, zero_pow hN.ne'])
    show xc ξ N hN hξ (cpu v (Units.map (algebraMap K (Ad K)).toMonoidHom y)) ^ M = 1
    rw [← map_pow, ← map_pow, ← map_pow, show y ^ M = Units.mk0 z z0 ^ N from Units.ext (by simp [hz]), map_pow, map_pow]
    apply Circle.ext
    rw [coe_xc_apply, map_pow, ← MonoidHom.pow_apply, hξ]; rfl)
  have hgU : ∀ a (_ : a ∈ Proofs₂.CharacterExtension₂.U ∅ T), g a = xc ξ N hN hξ (cpu v a) ^ M := fun a ha => by rw [hg ⟨a, ha⟩]; rfl
  let W : Set (Ad K)ˣ := ({a | ∀ w, ord w a = 0} ∩ {a | ∀ w ∈ T, Valued.v (cp w (a : Ad K) - 1) < 1}) ∩ {a | ‖cp v (a : Ad K) - 1‖ < ‖t‖}
  have hWo : IsOpen W := by
    refine (GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord_open.inter ?_).inter (isOpen_lt (continuous_norm.comp ((hcp v).sub continuous_const)) continuous_const)
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun w _ => (isOpen_near w).preimage (hcp w)
  have hgc : Continuous g := by
    refine continuous_of_continuousAt_one g ((continuousAt_const (y := 1)).congr ?_)
    filter_upwards [hWo.mem_nhds ⟨⟨fun w => ord_one w, fun w _ => by simp⟩, show ‖cp v ((1 : (Ad K)ˣ) : Ad K) - 1‖ < ‖t‖ by simpa using t0⟩] with a ha
    rw [hgU a ⟨fun w _ => ha.1.1 w, ha.1.2⟩, show xc ξ N hN hξ (cpu v a) = 1 from Circle.ext (by rw [coe_xc_apply, ht (cpu v a) (le_of_lt ha.2)]; rfl), one_pow]
  refine ⟨Circle.coeHom.comp g, ⟨continuous_subtype_val.comp hgc, fun z => Circle.norm_coe _, fun y => ?_⟩, fun z hz => ?_, fun x hx => ?_⟩
  · show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl
  · have hz : ∀ u, cp u z.val = 1 := fun u => hz u (by simp)
    show ((g _ : Circle) : ℂ) = 1
    rw [hgU z ⟨fun w _ => ord_eq_zero_of_component_eq_one w _ (hz w), fun w _ => by simp [hz w]⟩, show cpu v z = 1 from Units.ext (hz v), map_one, one_pow]; rfl
  · have hD : D v x ∈ Proofs₂.CharacterExtension₂.U ∅ T := ⟨fun w _ => by
        by_cases hw : w = v
        · subst hw; exact ord_D w x 0 (by simpa using hx)
        · exact ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne v w x hw), fun w hw => by
        rw [cp_D_eq_one_of_ne v w x fun e => hvT (e ▸ hw)]; simp⟩
    show ((g (D v x) : Circle) : ℂ) = _
    rw [hgU _ hD, Circle.coe_pow, coe_xc_apply, show cpu v (D v x) = x from Units.ext (component_localIdele v x)]

end Characters
open Characters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.CuspFormsOnGL1

theorem s_characters (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h11 : St_chevalley K) : St_characters K := fun v L ε ε0 => by
  have hb := adelic_analysis_basis_statement K
  obtain ⟨M, M0, hM⟩ := h11
  obtain ⟨m, m0, hm⟩ := EpsilonFactors₂.DeepTwists.glob v
  have : CharZero (v.adicCompletion K) := algebraRat.charZero _
  have n1 : 0 < ‖(M : v.adicCompletion K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 M0.ne')
  have n2 : 0 < ‖(m : v.adicCompletion K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 m0.ne')
  obtain ⟨c, e, h, he⟩ := L.exists_scale (lt_min ε0 (lt_min (half_pos n1) (half_pos n2)))
  simp only [le_min_iff] at he
  have un (x : (v.adicCompletion K)ˣ) (hx : ‖x.val - 1‖ ≤ ‖e.val‖) : Valued.v x.val = 1 := (val_one hb _).2 (norm_one_of hb (hx.trans_lt h.1))
  refine ⟨c, e, he.1, ?_, ?_⟩
  · obtain ⟨ξ, N, t, N0, hN, t0, ht, hξ⟩ := root L h (he.2.2.trans_lt (half_lt_self n2))
    obtain ⟨θ, h1, h2, h3⟩ := hm ξ N t N0 hN t0 ht
    exact ⟨θ, h1, ⟨h, fun x hx => (h2 x (un x hx)).trans (hξ x hx)⟩, fun u hu => (h3 u hu).imp fun _ h => h.1⟩
  · obtain ⟨ξ, N, t, N0, hN, t0, ht, hξ⟩ := root L h (he.2.1.trans_lt (half_lt_self n1))
    obtain ⟨T, hv, hT⟩ := hM v N N0
    obtain ⟨θ, h1, h2, h3⟩ := extend ξ N0 hN t0 ht hv hT
    exact ⟨θ, h1, ⟨h, fun x hx => (h3 x (un x hx)).trans (hξ x hx)⟩, h2, (s_IwahoriForms_St_chU K θ h1).1.mono fun u hu => hu.imp fun _ h => h.1⟩

end GeneralLinearForms.Pairs
