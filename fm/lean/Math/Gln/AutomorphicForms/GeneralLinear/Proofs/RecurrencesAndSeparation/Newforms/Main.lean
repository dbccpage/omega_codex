import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.DiagonalSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.NewformTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.NewformConstruction GeneralLinearForms.Proofs₂.ClassLocalFactorisation

set_option maxHeartbeats 1600000 in
theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.St_dif → SymmetricFunctions.LocalIwasawaDecomposition₃ → ForcedZeros.ExistsRepresentativeFamily → EisensteinSums.MirabolicCoefficientProperties → CoefficientTranslationLinearity → UnipotentWhittakerCutoff → WhittakerRays.St_nf := by
  intro hb hc _ _ _ _ _ hmat _ _ dif iwa kreps coC coL nfC k _ _ _ _ v n c M ϖ hUn hϖ hn
  have Bs := hb k
  have Cn := hc k n
  have C := hc k (n + 1)
  have MA := hmat (Ad k) (n + 1)
  have MK := hmat (v.adicCompletion k) (n + 1)
  have hq := q_gt v
  obtain ⟨D, hD⟩ := dif k
  obtain ⟨μ₁, M', U, h1, h2, h3, h4⟩ := nfC k v n c M hUn hn
  obtain ⟨J, _, κ, hJ, hκ, hσ⟩ := kreps k v n M'
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  have ofOn : ∀ {y : G k (n + 1)}, IsTrivialOffPlaces {v} y → y = finitePlaceEmbedding v (gv v y) := fun {y} hy => C.ext _ _ (by rw [hy.1, (C.jF v _).1]) fun w => by
    by_cases e : w = v
    · subst e; rw [(C.jF w _).2.1]
    · rw [(C.jF v _).2.2 w e, hy.2 w (by simpa using e)]
  have upQ : ∀ x : GL (Fin n) (v.adicCompletion k), IsTrivialOffPlaces {v} (up n.le_succ (finitePlaceEmbedding v x : G k n)) ∧ IsUnipotentFromRow n (up n.le_succ (finitePlaceEmbedding v x : G k n)) ∧ gv v (up n.le_succ (finitePlaceEmbedding v x : G k n)) = up n.le_succ x := fun x =>
    ⟨by rw [blockEmbedding_localEmbedding hmat Cn C]; exact on_jFin C v _, ((MA.up n n.le_succ _).2.1 n le_rfl).2 ((hmat (Ad k) n).z0 _).2.2.2.2.1, by rw [blockEmbedding_localEmbedding hmat Cn C, (C.jF v _).2.1]⟩
  have nearUp : ∀ z, InPrincipalCongruenceSubgroup₂ v M' z → Near {v} 0 M' (up n.le_succ (finitePlaceEmbedding v z : G k n)) := fun z hz => by
    rw [blockEmbedding_localEmbedding hmat Cn C]
    refine ⟨by rw [(C.jF v _).1]; simp, fun w hw => (C.jF v _).2.2 w (by simpa using hw), fun w => ?_⟩
    by_cases e : w = v
    · subst e
      rw [(C.jF w _).2.1]
      refine ⟨blockEmbedding_integral_subgroup_lemma MK Cn C hz.1, fun a b => ?_⟩
      rw [Matrix.sub_apply, (MK.up n n.le_succ z).2.2.2.2 a b]
      by_cases h : a.val < n ∧ b.val < n
      · rw [dif_pos h]
        have := hz.2 ⟨a, h.1⟩ ⟨b, h.2⟩
        rw [Matrix.sub_apply] at this
        have e1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (w.adicCompletion k)) a b = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) ⟨a, h.1⟩ ⟨b, h.2⟩ := by
          rw [Matrix.one_apply, Matrix.one_apply]
          congr 1
          simp [Fin.ext_iff]
        rw [e1]; exact this
      · rw [dif_neg h, Matrix.one_apply, sub_self]; simp
    · rw [(C.jF v _).2.2 w e]; exact ⟨one_mem _, fun a b => by simp⟩
  obtain ⟨good, hgood⟩ : ∃ good : J → Prop, ∀ j, good j ↔ ∃ b, ∃ η ∈ U, IsUnipotentFromRow 1 b ∧ up n.le_succ (finitePlaceEmbedding v (κ j) : G k n) = b * η := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ = ((Finset.univ.filter good).card : ℂ) := ⟨_, rfl⟩
  have ρ0 : ρ ≠ 0 := by
    obtain ⟨j₀⟩ := hJ
    obtain ⟨σ, hs⟩ := hσ (κ j₀)⁻¹ (inv_mem (hκ j₀))
    have km := hs j₀
    rw [inv_mul_cancel, mul_one] at km
    have km' : InPrincipalCongruenceSubgroup₂ v M' (κ (σ j₀)) := by
      have := (KlS Bs Cn v (pv v M'.val)).inv_mem (show (κ (σ j₀))⁻¹ ∈ KlS Bs Cn v (pv v M'.val) from km)
      rwa [inv_inv] at this
    obtain ⟨b, η', a1, a2, -, a4⟩ := h3 _ (nearUp _ km') (upQ _).2.1
    have : σ j₀ ∈ Finset.univ.filter good := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hgood _).2 ⟨b, η', a1, a2, a4⟩⟩
    rw [hρ]
    exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
  have aμ : ∀ (F : G k (n + 1) → ℂ) g, act (ρ⁻¹ • groupAlgebraMul (∑ j, Finsupp.single (up n.le_succ (finitePlaceEmbedding v (κ j) : G k n)) (1 : ℂ)) μ₁) F g = ρ⁻¹ * ∑ j, act μ₁ F (g * up n.le_succ (finitePlaceEmbedding v (κ j) : G k n)) := fun F g => by
    rw [act_smul_left, act_cmp, act_finset_sum_left]
    show ρ⁻¹ * (∑ j, act _ (act μ₁ F)) g = _
    rw [Finset.sum_apply]
    simp only [act_single, one_mul]
  refine ⟨ρ⁻¹ • groupAlgebraMul (∑ j, Finsupp.single (up n.le_succ (finitePlaceEmbedding v (κ j) : G k n)) (1 : ℂ)) μ₁, fun y hy => ?_, fun Φ α cΦ iΦ lΦ => ?_⟩
  · obtain ⟨a, ha, b, hb', rfl⟩ := cmp_supp _ _ (Finsupp.support_smul hy)
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum ha)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨on_mul (upQ _).1 (h1 b hb').1, (MA.qs n).2.1 _ _ (upQ _).2.1 fun a c _ hac => (h1 b hb').2 a c hac⟩
  obtain ⟨L1, hval⟩ := h4 Φ cΦ iΦ lΦ
  refine ⟨fun κ' hκ' g => ?_, fun y hy hRay l => ?_⟩
  · rw [aμ, aμ]
    congr 1
    obtain ⟨σ, hs⟩ := hσ κ' hκ'
    rw [← Equiv.sum_comp σ fun j => act μ₁ Φ (g * up n.le_succ (finitePlaceEmbedding v (κ j) : G k n))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := L1 _ (g * up n.le_succ (finitePlaceEmbedding v (κ (σ j)) : G k n)) (nearUp _ (hs j))
    rw [← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · have TyW : ∀ Y g, Uni Y → co c 0 Φ (Y * g) = psi (algebraMap k _ c * sup 0 Y) * co c 0 Φ g := fun Y g hY =>
      (coC k (n + 1) c Φ n cΦ iΦ 0 (Nat.zero_le _)).2.2.1 Y g ((MA.z0 Y).2.2.1.1 hY)
    have sq0 : (√(q v) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (lt_trans one_pos hq)
      exact_mod_cast this.ne'
    have gj : ∀ j, y * up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n) * up n.le_succ (finitePlaceEmbedding v (κ j) : G k n) = up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y := fun j => by
      rw [mul_assoc, ← map_mul, ← map_mul, blockEmbedding_localEmbedding hmat Cn C, comm_v C hy]
    have valB : ∀ j b η, η ∈ U → IsUnipotentFromRow 1 b → up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) = b * η →
        ∃ e : ℤ, l = le0 n e ∧ co c 0 (act μ₁ Φ) (up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y) = if 0 ≤ e then (α / (√(q v) : ℂ) ^ n) ^ e * co c 0 Φ y else 0 := fun j b η hη hb' hg => by
      have hη' := h2 η hη
      have onb : IsTrivialOffPlaces {v} b := by
        have : b = up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * η⁻¹ := by rw [hg, mul_inv_cancel_right]
        rw [this]
        exact on_mul (upQ _).1 (on_inv ⟨infinitePart_eq_one_of_near_zero hη', by rw [ce]; exact hη'.2.1⟩)
      have qb : IsUnipotentFromRow 1 (gv v b) := ((MA.map _ (pv v)).2.2.2 b).2.2.1 1 hb'
      have hloc : up n.le_succ ((dg fun i => ϖ ^ l i) * κ j) = gv v b * gv v η := by rw [← map_mul, ← hg, (upQ _).2.2]
      obtain ⟨e, T, u, hT, he, hl, hu, hBu, hint⟩ := diagonal_support_exponent Bs Cn C hmat iwa hϖ hn (hκ j) qb (hη'.2.2 v).1 hloc
      refine ⟨e, hl, ?_⟩
      rw [(hval _ y (upQ _).1 (upQ _).2.1 hy).1 b η hη hb' hg, ← hT, ((Bs.nrm v _).2.1 e).1 he]
      have iff1 : q v ^ (-e) ≤ 1 ↔ 0 ≤ e := by
        rw [← zpow_zero (q v), zpow_le_zpow_iff_right₀ hq]; omega
      simp only [iff1]
      by_cases e0 : 0 ≤ e
      · rw [if_pos e0, if_pos e0]
        obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le e0
        obtain ⟨d1, d2⟩ := unipotent_localEmbedding₂ Bs v hu
        have ps : psi (algebraMap k (Ad k) c * ev v (sup 0 u)) = 1 := by
          have := (cond Bs hUn hD (sup 0 u)).2 (hint e0) 1 (by simp)
          rwa [mul_one] at this
        have ray := hRay T j₀ he
        rw [ofOn onb, hBu, map_mul, mul_assoc, TyW _ _ d1, d2, ps, one_mul, ← comm_v C hy, zpow_natCast, div_pow, ← pow_mul]
        rw [Nat.add_sub_cancel, mul_comm j₀ n] at ray
        field_simp
        linear_combination ray
      · rw [if_neg e0, if_neg e0]
    rw [coL k (n + 1) c 0 _ Φ cΦ, aμ]
    simp only [← coL k (n + 1) c 0 μ₁ Φ cΦ, gj]
    by_cases P : 0 ≤ l ∧ ∀ i, i.val ≠ 0 → l i = 0
    · rw [if_pos P]
      have hl : l = le0 n (l ⟨0, hn⟩) := by
        funext i
        unfold le0
        by_cases h : i.val = 0
        · rw [if_pos h]; congr 1; exact Fin.ext h
        · rw [if_neg h]; exact P.2 i h
      have e0 : 0 ≤ l ⟨0, hn⟩ := P.1 _
      have qa : IsUnipotentFromRow 1 (up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n)) := fun a b ha hab => by
        rw [blockEmbedding_localEmbedding hmat Cn C, localEmbedding_entry₂, up_dg_zpow_eq_dg_lp MK, Matrix.sub_apply]
        have : (dg fun i => ϖ ^ lp l i : GL (Fin (n + 1)) (v.adicCompletion k)).val a b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) a b := by
          show (Matrix.diagonal _ : Matrix (Fin (n + 1)) (Fin (n + 1)) (v.adicCompletion k)) a b = _
          by_cases e : a = b
          · subst e
            rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            have : lp l a = 0 := by
              unfold lp
              split_ifs with h
              · exact P.2 _ (by show a.val ≠ 0; omega)
              · rfl
            beta_reduce
            rw [this]; simp
          · rw [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]
        rw [this, sub_self, ev_zero Bs, add_zero, Matrix.one_apply]
      have term : ∀ j, co c 0 (act μ₁ Φ) (up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y) = if good j then (α / (√(q v) : ℂ) ^ n) ^ (∑ i, l i) * co c 0 Φ y else 0 := fun j => by
        by_cases gjd : good j
        · rw [if_pos gjd]
          obtain ⟨b, η, hη, hb', hu⟩ := (hgood j).1 gjd
          obtain ⟨e, he, hv'⟩ := valB j (up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n) * b) η hη ((MA.qs 1).2.1 _ _ qa hb') (by rw [map_mul, map_mul, hu, mul_assoc])
          have ee : e = l ⟨0, hn⟩ := by
            have := congrFun he ⟨0, hn⟩
            unfold le0 at this
            rw [if_pos rfl] at this
            exact this.symm
          have sl : ∑ i, l i = e := by rw [he]; exact sum_firstCoordinateWeight hn e
          rw [hv', if_pos (by rw [ee]; exact e0), sl]
        · rw [if_neg gjd]
          refine (hval _ y (upQ _).1 (upQ _).2.1 hy).2 fun b η hη hb' hg => gjd ((hgood j).2 ⟨(up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n))⁻¹ * b, η, hη, (MA.qs 1).2.1 _ _ ((MA.qs 1).2.2 _ qa) hb', ?_⟩)
          rw [mul_assoc, ← hg, map_mul, map_mul, inv_mul_cancel_left]
      simp only [term]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hρ, ← mul_assoc, inv_mul_cancel₀ ρ0, one_mul]
    · rw [if_neg P]
      have term : ∀ j, co c 0 (act μ₁ Φ) (up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y) = 0 := fun j => by
        by_cases ex : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 1 b ∧ up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) = b * η
        · obtain ⟨b, η, hη, hb', hg⟩ := ex
          obtain ⟨e, he, hv'⟩ := valB j b η hη hb' hg
          rw [hv', if_neg fun e0 => P ⟨fun i => by rw [he]; unfold le0; show (0 : ℤ) ≤ _; split_ifs <;> omega, fun i hi => by rw [he]; unfold le0; rw [if_neg hi]⟩]
        · exact (hval _ y (upQ _).1 (upQ _).2.1 hy).2 fun b η hη hb' hg => ex ⟨b, η, hη, hb', hg⟩
      simp only [term, Finset.sum_const_zero, mul_zero]

end GeneralLinearForms.Proofs₂.NewformTheorem
