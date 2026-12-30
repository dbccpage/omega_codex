import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.UnipotentDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.NewformConstruction GeneralLinearForms.Proofs₂.ClassLocalFactorisation GeneralLinearForms.Proofs₂.NewformTheorem

set_option maxHeartbeats 1600000 in
theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → WhittakerRays.St_cut → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → LocalLevelBound.St_nf := by
  intro B _ cut coC coL modv _ k _ _ _ v n c M ϖ hUn hϖ
  have hb := B.bas
  have hc := B.cmp
  have hmat := B.mat
  have kreps := GeneralLinearForms.Proofs₂.CompactCosetRepresentatives.main hb hc (GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods.main B)
  have Bs := hb k
  have Cn := hc k n
  have C := hc k (n + 1)
  have MA := hmat (Ad k) (n + 1)
  have MK := hmat (v.adicCompletion k) (n + 1)
  obtain ⟨D, hD⟩ := B.dif k
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  obtain ⟨M₀, mdM, leM⟩ := exM modv v M
  obtain ⟨μ₁, M', U, _, h1, h2, h3, h4⟩ := cut k (n + 1) c {v} M₀ 0 n hUn.1 (Nat.zero_le _) n.lt_succ_self ⟨v, Finset.mem_singleton_self v⟩ (by rw [ce]; exact mdM)
  rw [ce] at h2 h3 h4
  obtain ⟨J, _, κ, hJ, hκ, hσ⟩ := kreps k v n M'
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
  obtain ⟨good, hgood⟩ : ∃ good : J → Prop, ∀ j, good j ↔ ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ up n.le_succ (finitePlaceEmbedding v (κ j) : G k n) = b * η := ⟨_, fun _ => Iff.rfl⟩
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
  refine ⟨ρ⁻¹ • groupAlgebraMul (∑ j, Finsupp.single (up n.le_succ (finitePlaceEmbedding v (κ j) : G k n)) (1 : ℂ)) μ₁, fun y hy => ?_, fun Φ cΦ iΦ lΦ => ?_⟩
  · obtain ⟨a, ha, b, hb', rfl⟩ := cmp_supp _ _ (Finsupp.support_smul hy)
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ha)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact on_mul (upQ _).1 (h1 b hb').1
  have dg0 : (dg fun i => ϖ ^ (0 : Fin n → ℤ) i : GL (Fin n) (v.adicCompletion k)) = 1 := by
    refine Units.ext ?_
    show Matrix.diagonal _ = (1 : Matrix _ _ _)
    rw [← Matrix.diagonal_one]; congr 1
  have lΦ0 : Lev {v} M₀ Φ := fun y g hy => lΦ y g (near_mono (fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact leM) hy)
  have L1 := (h4 Φ lΦ0).1
  have hval := (h4 (co c 0 Φ) (lev_co coL c cΦ lΦ0)).2
  have TyW : ∀ Y g, Uni Y → co c 0 Φ (Y * g) = psi (algebraMap k _ c * sup 0 Y) * co c 0 Φ g := fun Y g hY =>
    (coC k (n + 1) c Φ (n + 1) cΦ iΦ 0 (Nat.zero_le _)).2.2.1 Y g ((MA.z0 Y).2.2.1.1 hY)
  have Ty : IsPartialWhittakerType c {v} 0 (co c 0 Φ) := fun y g hy _ => TyW y g hy.1
  have term : ∀ (l : Fin n → ℤ) y, gv v y = 1 → ∀ j, act μ₁ (co c 0 Φ) (up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y) = if l = 0 ∧ good j then co c 0 Φ y else 0 := fun l y hy j => by
    have ofs : Ofs {v} y := fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hy
    by_cases ex : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) = b * η
    · obtain ⟨b, η, hη, hb', hg⟩ := ex
      have hη' := h2 η hη
      have onb : IsTrivialOffPlaces {v} b := by
        have : b = up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * η⁻¹ := by rw [hg, mul_inv_cancel_right]
        rw [this]
        exact on_mul (upQ _).1 (on_inv ⟨infinitePart_eq_one_of_near_zero hη', by rw [ce]; exact hη'.2.1⟩)
      have qb : IsUnipotentFromRow 0 (gv v b) := ((MA.map _ (pv v)).2.2.2 b).2.2.1 0 hb'
      have ub : Uni (gv v b) := fun a c h => qb a c (Nat.zero_le _) h
      have hloc : up n.le_succ ((dg fun i => ϖ ^ l i) * κ j) = gv v b * gv v η := by rw [← map_mul, ← hg, (upQ _).2.2]
      obtain ⟨rfl, hs⟩ := key0 Bs Cn C hmat hϖ (hκ j) ub (hη'.2.2 v).1 hloc
      rw [((hval _ y (upQ _).1 (upQ _).2.1 ofs).2 Ty).1 b η hη hb' hg]
      rw [dg0, one_mul] at hg
      rw [if_pos ⟨rfl, (hgood j).2 ⟨b, η, hη, hb', hg⟩⟩]
      obtain ⟨d1, d2⟩ := unipotent_localEmbedding₂ Bs v ub
      have ps : psi (algebraMap k (Ad k) c * ev v (sup 0 (gv v b))) = 1 := by
        have := (cond Bs hUn hD (sup 0 (gv v b))).2 hs 1 (by simp)
        rwa [mul_one] at this
      rw [ofOn onb, TyW _ _ d1, d2, ps, one_mul]
    · rw [((hval _ y (upQ _).1 (upQ _).2.1 ofs).2 Ty).2 fun b η hη hb' hg => ex ⟨b, η, hη, hb', hg⟩, if_neg]
      rintro ⟨rfl, gj⟩
      obtain ⟨b, η, hη, hb', hg⟩ := (hgood j).1 gj
      exact ex ⟨b, η, hη, hb', by rw [dg0, one_mul]; exact hg⟩
  have W : ∀ (l : Fin n → ℤ) y, gv v y = 1 → co c 0 (act (ρ⁻¹ • groupAlgebraMul (∑ j, Finsupp.single (up n.le_succ (finitePlaceEmbedding v (κ j) : G k n)) (1 : ℂ)) μ₁) Φ) (y * up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n)) = if l = 0 then co c 0 Φ y else 0 := fun l y hy => by
    have gj : ∀ j, y * up n.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i) : G k n) * up n.le_succ (finitePlaceEmbedding v (κ j) : G k n) = up n.le_succ (finitePlaceEmbedding v ((dg fun i => ϖ ^ l i) * κ j) : G k n) * y := fun j => by
      rw [mul_assoc, ← map_mul, ← map_mul, blockEmbedding_localEmbedding hmat Cn C, comm_v C hy]
    rw [coL k (n + 1) c 0 _ Φ cΦ, aμ]
    simp only [gj, term l y hy]
    by_cases hl : l = 0
    · simp only [hl, true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hρ, ← mul_assoc, inv_mul_cancel₀ ρ0, one_mul]
    · simp only [hl, false_and, if_false, Finset.sum_const_zero, mul_zero]
  refine ⟨⟨fun κ' hκ' g => ?_, fun y l hy hl => by rw [W l y hy, if_neg hl]⟩, fun y hy => ?_⟩
  · rw [aμ, aμ]
    congr 1
    obtain ⟨σ, hs⟩ := hσ κ' hκ'
    rw [← Equiv.sum_comp σ fun j => act μ₁ Φ (g * up n.le_succ (finitePlaceEmbedding v (κ j) : G k n))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := L1 _ (g * up n.le_succ (finitePlaceEmbedding v (κ (σ j)) : G k n)) (nearUp _ (hs j))
    rw [← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · have := W 0 y hy
    rwa [dg0, map_one, map_one, mul_one, if_pos rfl] at this

end GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector
