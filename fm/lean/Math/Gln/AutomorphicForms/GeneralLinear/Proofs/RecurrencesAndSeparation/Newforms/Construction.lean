import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.IntegralRootGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.NewformConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.LocalUnipotentCongruence

variable {k : Type} [Field k] [NumberField k]

theorem act_cont {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] (ν : H →₀ ℂ) {F : H → ℂ} (hF : Continuous F) : Continuous (act ν F) := by
  unfold act Finsupp.sum
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (hF.comp (continuous_id.mul continuous_const))

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.St_dif → ConverseTheoremPreliminaries.St_f1 → EisensteinSums.MirabolicCoefficientProperties → CoefficientTranslationLinearity → WhittakerRays.St_cut → UnipotentWhittakerCutoff := by
  intro hb hc _ _ _ _ _ hmat _ _ dif f1 coC coL cut k _ _ _ _ v n c M hUn hn
  have Bs := hb k
  have C := hc k (n + 1)
  have MA := hmat (Ad k) (n + 1)
  have MK := hmat (v.adicCompletion k) (n + 1)
  obtain ⟨D, hD⟩ := dif k
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨n1, n0⟩ := norm_unif Bs hϖ
  have Mv0 : 0 < ‖pv v M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (lt_min Mv0 one_pos) n1
  obtain ⟨M₀, m1, m2, m3⟩ := idele_full Bs v (ϖ ^ j)
  have nM₀ : ‖pv v M₀.val‖ = ‖ϖ.val‖ ^ j := by rw [m2, Units.val_pow_eq_pow_val, norm_pow]
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  have le1 : ∀ w, ‖pv w M₀.val‖ ≤ 1 := fun w => by
    by_cases e : w = v
    · subst e; rw [nM₀]; exact hj.le.trans (min_le_right _ _)
    · rw [m3 w e]; simp
  have md : IsModulus₂ (({v} : Finset (Pl k)) : Set (Pl k)) M₀ := ⟨m1, le1, fun w hw => by rw [m3 w (by simpa using hw)]; simp⟩
  have t0 : pv v M₀.val ≠ 0 := (M₀.isUnit.map (pv v)).ne_zero
  have LM : ∀ F : G k (n + 1) → ℂ, Lev {v} M F → Lev {v} M₀ F := fun F hF y g hy => hF y g ⟨hy.1, hy.2.1, fun w => ⟨(hy.2.2 w).1, fun a b => by
    by_cases e : w = v
    · subst e; exact ((hy.2.2 w).2 a b).trans (by rw [nM₀]; exact hj.le.trans (min_le_left _ _))
    · rw [hy.2.1 w (by simpa using e)]; simp⟩⟩
  have N1 : ∀ η : G k (n + 1), Near {v} 0 M₀ η → Near {v} 0 1 η := fun η h => ⟨h.1, h.2.1, fun w => ⟨(h.2.2 w).1, fun a b => ((h.2.2 w).2 a b).trans (by simpa using le1 w)⟩⟩
  have nearJ : ∀ {x : GL (Fin (n + 1)) (v.adicCompletion k)}, x ∈ PrincipalCongruenceSubgroup₉ v (n + 1) (pv v M₀.val) → Near {v} 0 M₀ (finitePlaceEmbedding v x : G k (n + 1)) := fun {x} hx =>
    ⟨by rw [(C.jF v x).1]; simp, fun w hw => (C.jF v x).2.2 w (by simpa using hw), fun w => by
      by_cases e : w = v
      · subst e; rw [(C.jF w x).2.1]; exact hx
      · rw [(C.jF v x).2.2 w e]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have ofOn : ∀ {y : G k (n + 1)}, IsTrivialOffPlaces {v} y → y = finitePlaceEmbedding v (gv v y) := fun {y} hy => C.ext _ _ (by rw [hy.1, (C.jF v _).1]) fun w => by
    by_cases e : w = v
    · subst e; rw [(C.jF w _).2.1]
    · rw [(C.jF v _).2.2 w e, hy.2 w (by simpa using e)]
  obtain ⟨ε, εs, ε1, ε2⟩ := exists_mean_of_relIndex_ne_zero (IntegralRootSubgroup Bs v (n + 1)) (KlS Bs C v (pv v M₀.val)) fun h0 =>
    congruenceSubgroup_relIndex_ne_zero Bs C v t0 (f1 k v (n + 1)).2.1 (Subgroup.relIndex_eq_zero_of_le_right (integralRootSubgroup_le_integralGL Bs C) h0)
  have amy : ∀ (F : G k (n + 1) → ℂ) g y, act (ε.mapDomain (finitePlaceEmbedding v)) F (g * finitePlaceEmbedding v y) = act ε (fun x => F (g * finitePlaceEmbedding v x)) y := fun F g y => by
    rw [act_mapDomain_hom_apply]
    unfold act
    exact Finsupp.sum_congr fun x _ => by beta_reduce; rw [map_mul (finitePlaceEmbedding v), mul_assoc]
  have am1 : ∀ (F : G k (n + 1) → ℂ) g, act (ε.mapDomain (finitePlaceEmbedding v)) F g = act ε (fun x => F (g * finitePlaceEmbedding v x)) 1 := fun F g => by
    have := amy F g 1
    rwa [map_one, mul_one] at this
  have P2 : ∀ F : G k (n + 1) → ℂ, Lev {v} M₀ F → ∀ u ∈ IntegralRootSubgroup Bs v (n + 1), ∀ g, act (ε.mapDomain (finitePlaceEmbedding v)) F (g * finitePlaceEmbedding v u) = act (ε.mapDomain (finitePlaceEmbedding v)) F g := fun F hF u hu g => by
    rw [amy, am1]
    have := ε2 (fun x => F (g * finitePlaceEmbedding v x)) (fun z hz _ x => by
      beta_reduce
      rw [map_mul, ← mul_assoc]
      exact hF _ _ (nearJ hz)) u hu 1
    rwa [one_mul] at this
  have P3 : ∀ (F : G k (n + 1) → ℂ) g, (∀ u ∈ IntegralRootSubgroup Bs v (n + 1), F (g * finitePlaceEmbedding v u) = F g) → act (ε.mapDomain (finitePlaceEmbedding v)) F g = F g := fun F g h => by
    rw [am1, ε1 _ 1 fun y hy => by beta_reduce; rw [one_mul, map_one, mul_one]; exact h y hy]
    beta_reduce
    rw [map_one, mul_one]
  have P4 : ∀ F : G k (n + 1) → ℂ, Lev {v} M₀ F → Lev {v} M₀ (act (ε.mapDomain (finitePlaceEmbedding v)) F) := fun F hF κ g hκ => by
    rw [act_mapDomain_hom_apply, act_mapDomain_hom_apply]
    refine Finsupp.sum_congr fun u hu => ?_
    have hκv : gv v κ ∈ PrincipalCongruenceSubgroup₉ v (n + 1) (pv v M₀.val) := hκ.2.2 v
    have := hF _ (g * finitePlaceEmbedding v u) (nearJ (kl_normal Bs C (integralRootSubgroup_le_integralGL Bs C (εs u hu)) hκv))
    rw [← this, ofOn (⟨infinitePart_eq_one_of_near_zero hκ, by rw [ce]; exact hκ.2.1⟩ : IsTrivialOffPlaces {v} κ), (C.jF v _).2.1]
    congr 2
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 2
    group
  obtain ⟨μ, M', U, hM', μs, Us, Ud, hΛ⟩ := cut k (n + 1) c {v} M₀ 1 n hUn.1 hn (Nat.lt_succ_self n) ⟨v, Finset.mem_singleton_self v⟩ md
  rw [ce] at Us Ud hΛ
  have uniM : ∀ y u : G k (n + 1), Uni y → Uni u → Uni (y * u) := fun y u hy hu =>
    (MA.z0 _).2.1.2 ((MA.zs 0).2.1 y u ((MA.z0 _).2.1.1 hy) ((MA.z0 _).2.1.1 hu))
  have q11 : IsUnipotentFromRow 1 (1 : GL (Fin (n + 1)) (v.adicCompletion k)) := (MK.qs 1).1
  have uniU : ∀ ξ : v.adicCompletion k, Uni (uni (FirstRootCoordinate ξ) : GL (Fin (n + 1)) (v.adicCompletion k)) := fun ξ => by
    have := (conj12 MK (by omega) q11 ξ).1
    simpa using this
  refine ⟨groupAlgebraMul μ (ε.mapDomain (finitePlaceEmbedding v)), M', U, fun y hy => ?_, fun η hη => N1 η (Us η hη), fun η h1 h2 => ?_, fun Φ cΦ iΦ lΦ => ?_⟩
  · obtain ⟨a, ha, b, hb', rfl⟩ := cmp_supp _ _ hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb')
    obtain ⟨ξ, -, rfl⟩ := εs u hu
    exact ⟨on_mul (μs a ha).1 (on_jFin C v _), uniM _ _ (μs a ha).2 (unipotent_localEmbedding₂ Bs v (uniU ξ)).1⟩
  · obtain ⟨b, η', h3, h4, h5, h6⟩ := Ud η h1 h2
    exact ⟨b, η', h3, h4, N1 b h5, h6⟩
  · have L0 := LM Φ lΦ
    have rt : ∀ y g, co c 0 Φ (g * y) = co c 0 (fun x => Φ (x * y)) g := fun y g => by
      have := congrFun (coL k (n + 1) c 0 (Finsupp.single y 1) Φ cΦ) g
      rw [act_single, one_mul] at this
      rw [← this]
      congr 1
      funext x
      rw [act_single, one_mul]
    have LW : Lev {v} M₀ (co c 0 Φ) := fun y g hy => by
      rw [rt]
      congr 1
      funext x
      exact L0 y x hy
    have ty : ∀ Ψ : G k (n + 1) → ℂ, Continuous Ψ → IsInvariantRationalUnipotentFromRow n Ψ → IsPartialWhittakerType c {v} 0 (co c 0 Ψ) := fun Ψ cΨ iΨ y g hy _ =>
      (coC k (n + 1) c Ψ n cΨ iΨ 0 (Nat.zero_le _)).2.2.1 y g ((MA.z0 y).2.2.1.1 ((MA.z0 y).2.1.2 hy))
    have eΛ : act (ε.mapDomain (finitePlaceEmbedding v)) (co c 0 Φ) = co c 0 (act (ε.mapDomain (finitePlaceEmbedding v)) Φ) := (coL k (n + 1) c 0 _ Φ cΦ).symm
    have TyW := ty Φ cΦ iΦ
    have TyΛ : IsPartialWhittakerType c {v} 0 (act (ε.mapDomain (finitePlaceEmbedding v)) (co c 0 Φ)) := by
      rw [eΛ]
      refine ty _ (act_cont _ cΦ) fun γ g hγ => ?_
      unfold act
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, iΦ γ _ hγ]
    refine ⟨by rw [act_cmp]; exact (hΛ _ (P4 Φ L0)).1, fun g x hg hQ hx => ?_⟩
    rw [coL k (n + 1) c 0 _ Φ cΦ, act_cmp]
    obtain ⟨hA, hB⟩ := ((hΛ _ (P4 _ LW)).2 g x hg hQ (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hx)).2 TyΛ
    refine ⟨fun b η hη hb' hgb => ?_, hB⟩
    rw [hA b η hη hb' hgb]
    have onb : IsTrivialOffPlaces {v} b := by
      have : b = g * η⁻¹ := by rw [hgb, mul_inv_cancel_right]
      rw [this]
      have hη' := Us η hη
      exact on_mul hg (on_inv ⟨infinitePart_eq_one_of_near_zero hη', by rw [ce]; exact hη'.2.1⟩)
    have qb : IsUnipotentFromRow 1 (gv v b) := ((MA.map _ (pv v)).2.2.2 b).2.2.1 1 hb'
    have T : ∀ W' : G k (n + 1) → ℂ, IsPartialWhittakerType c {v} 0 W' → ∀ ξ : v.adicCompletion k, W' (b * x * finitePlaceEmbedding v (uni (FirstRootCoordinate ξ))) = psi (algebraMap k _ c * ev v ((gv v b).val 0 0 * ξ)) * W' (b * x) := fun W' hW' ξ => by
      obtain ⟨c1, c2⟩ := conj12 MK (by omega) qb ξ
      obtain ⟨d1, d2⟩ := unipotent_localEmbedding₂ Bs v c1
      have e : b * x * finitePlaceEmbedding v (uni (FirstRootCoordinate ξ)) = finitePlaceEmbedding v (gv v b * uni (FirstRootCoordinate ξ) * (gv v b)⁻¹) * (b * x) := by
        rw [mul_assoc b, comm_v C hx, ← mul_assoc]
        conv_lhs => rw [ofOn onb]
        conv_rhs => rw [ofOn onb]
        rw [(C.jF v _).2.1, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
      rw [e, hW' _ _ ((MA.z0 _).2.1.1 d1) (on_jFin C v _), d2, c2]
      rfl
    by_cases hτ : ‖(gv v b).val 0 0‖ ≤ 1
    · rw [if_pos hτ]
      refine P3 _ _ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [T _ TyW, (cond Bs hUn hD _).2 hτ ξ hξ, one_mul]
    · rw [if_neg hτ]
      have : ¬ ∀ ξ : v.adicCompletion k, ‖ξ‖ ≤ 1 → psi (algebraMap k (Ad k) c * ev v ((gv v b).val 0 0 * ξ)) = 1 := fun h => hτ ((cond Bs hUn hD _).1 h)
      push Not at this
      obtain ⟨ξ, hξ, hne⟩ := this
      have e1 := P2 _ LW _ (⟨ξ, hξ, rfl⟩ : uni (FirstRootCoordinate ξ) ∈ IntegralRootSubgroup Bs v (n + 1)) (b * x)
      rw [T _ TyΛ] at e1
      have : (psi (algebraMap k (Ad k) c * ev v ((gv v b).val 0 0 * ξ)) - 1) * act (ε.mapDomain (finitePlaceEmbedding v)) (co c 0 Φ) (b * x) = 0 := by rw [sub_mul, e1, one_mul, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

end GeneralLinearForms.Proofs₂.NewformConstruction
