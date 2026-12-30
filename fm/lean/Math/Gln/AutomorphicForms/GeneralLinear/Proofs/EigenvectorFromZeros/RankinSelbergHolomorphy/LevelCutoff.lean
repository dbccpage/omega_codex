import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.CharacterOrthogonality
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.SupportCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem levelCutoff_relation [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {F : G k (J + 1 + 1) → ℂ} (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (J + 1 + 1) F)
    {g : G k (J + 1 + 1)} (hg : gv u g = 1) (x : Fin (J + 1) → u.adicCompletion k) (h : G k (J + 1)) :
    RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) h = pc u c (∑ b, (gv u h).val (Fin.last J) b * x b) * RestrictedWhittakerTranslate c F g h := by
  have hm := K.mat
  obtain ⟨h0, h01, eh, -, -, -⟩ := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.split K u h
  have c0 : gv u (uh h0) = 1 := by rw [localComponent_adelicBlockEmbed₂, h01, map_one]
  have key : ∀ hu : GL (Fin (J + 1)) (u.adicCompletion k), uh (h0 * finitePlaceEmbedding u hu) * (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) =
      finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) (hu.val *ᵥ x)) * (uh (h0 * finitePlaceEmbedding u hu) * g) := by
    intro hu
    rw [map_mul, adelicBlockEmbed_localEmbed K.cmp, comm1 K.cmp hg, ← mul_assoc, mul_assoc (uh h0), ← map_mul, ((hm _ (J + 1 + 1)).cj (J + 1) (J + 1).le_succ hu x).1,
      map_mul, ← mul_assoc, comm1 K.cmp c0]
    simp only [mul_assoc]
  have e := key (gv u h)
  rw [← eh] at e
  unfold RestrictedWhittakerTranslate pc
  rw [e, (hC k (J + 1 + 1) c F (J + 1 + 1) hF hI 0 (Nat.zero_le _)).2.2.1 _ _
    ((((hm (Ad k) (J + 1 + 1)).z0 _).2.2.1).1 (uni_jFin K.bas K.cmp u (uni_col hm _ _))), sup_jFin K.bas K.cmp hm,
    ((hm _ (J + 1 + 1)).col (J + 1) _ 0).2.2 0, if_pos ⟨Nat.succ_pos J, Nat.lt_succ_self _⟩, lastEntry_eq_last]
  rfl

theorem last_uni {R : Type} [CommRing R] {n : ℕ} {y x : GL (Fin (n + 1)) R} (hy : Uni y) (b) : (y * x).val (Fin.last n) b = x.val (Fin.last n) b := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [hy _ _ le_rfl, if_pos rfl, one_mul]
  · intro c _ hc
    rw [hy _ c (Fin.le_last c), if_neg (Ne.symm hc), zero_mul]
  · simp

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ConverseTheoremPreliminaries.St_L1 → WhittakerSummandGaugeDominated → RankinSelbergIntegralCongruenceCase := by
  intro K hC hL1 hG k _ _ _ _ J c S a l F Θ aw φ Sg u M' ws hφ hSS hu hε g hg hgu
  have hb := K.bas
  have huS : u ∉ S := fun h => hu (hSS h)
  have hU : IsUnramifiedCharacterOff c {u}ᶜ := ⟨ws.un.1, fun D hD w hw => by
    have e : w = u := by simpa using hw
    subst e
    exact ws.un.2 D hD w (by simpa using huS)⟩
  have ht : pv u M'.val ≠ 0 := (M'.isUnit.map (pv u)).ne_zero
  obtain ⟨X, N, hN, hX⟩ := exists_finite_character_sum_eq_ite hb K.psi K.dif K.sa hU ht (J + 1)
  have hgY : g ∈ CentreMirabolicLocus S := mem_centreMirabolicSet_of_mem_trivialOnSet hg
  obtain ⟨hGg, -, -⟩ := hG k J c S a l F Θ aw ws g hgY
  obtain ⟨σ₀, hσ⟩ := hL1 k (J + 1) (RestrictedWhittakerTranslate c F g) hGg
  refine ⟨N⁻¹, X, σ₀ + 1 / 2, fun s hs => ?_⟩
  have hs1 : s.re - 1 / 2 ≥ σ₀ := by linarith
  obtain ⟨-, hI⟩ := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.integrable_mul_whittakerCoeff_mul_exp_logDet K hC c (RestrictedWhittakerTranslate c F g) hGg.1 φ hφ s (hσ _ hs1 _)
  set f : G k (J + 1) → ℂ := fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) with hf
  have hW := (hC k _ (-c) φ _ φ.continuous hφ 0 (Nat.zero_le _)).1
  have hfx : ∀ x h, RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) =
      pc u c (∑ b, (gv u h).val (Fin.last J) b * x b) * f h := fun x h => by
    rw [levelCutoff_relation K hC ws.cont ws.inv hgu]; simp only [hf]; ring
  have hix : ∀ x, Integrable (fun h => RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) (qm k (J + 1) 0) := by
    intro x
    have hc' := (hG k J c S a l F Θ aw ws _ (mul_localEmbed_mem_centreMirabolicSet K.cmp hgY (centreMirabolic_of_unipotent (uni_col K.mat (J + 1) x)))).1.1
    refine hI.mono (((hc'.mul hW).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_logDet₃ K.ln))))).aestronglyMeasurable) (ae_of_all _ fun h => ?_)
    rw [hfx, norm_mul]
    have : ‖pc u c (∑ b, (gv u h).val (Fin.last J) b * x b)‖ = 1 := (K.psi k).2.1 _
    rw [this, one_mul]
  set E₀ : Set (G k (J + 1)) := {h | ∀ w ∉ Sg, NK w h} with hE0
  set B : Set (G k (J + 1)) := {h | ∀ b, ‖((gv u h).val - 1) (Fin.last J) b‖ ≤ ‖pv u M'.val‖} with hB
  have mE : MeasurableSet E₀ := (GeneralLinearForms.Proofs₂.RankinSelbergSupportCutoff.isClosed_unipotent_compact_away K Sg).measurableSet
  have mB : MeasurableSet B := by
    have : B = ⋂ b, {h | ‖((gv u h).val - 1) (Fin.last J) b‖ ≤ ‖pv u M'.val‖} := by ext; simp [hB]
    rw [this]
    refine (isClosed_iInter fun b => isClosed_le ?_ continuous_const).measurableSet
    have c1 : Continuous fun h : G k (J + 1) => (gv u h).val := Units.continuous_val.comp ((K.cmp k (J + 1)).cont.2.2 u)
    exact ((continuous_apply_apply (Fin.last J) b).comp (c1.sub continuous_const)).norm
  have hset : {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)} = E₀ ∩ B := by
    ext h
    constructor
    · rintro ⟨h1, y, hy, hK⟩
      refine ⟨fun w hw => ?_, fun b => ?_⟩
      · by_cases e : w = u
        · subst e; exact ⟨y, hy, hK.1⟩
        · exact h1 w (by simp [e, hw])
      · have := hK.2 b
        rwa [Matrix.sub_apply, last_uni hy, ← Matrix.sub_apply] at this
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, hK⟩ := h1 u hu
      refine ⟨fun w hw => h1 w fun e => hw (Finset.mem_insert_of_mem e), y, hy, hK, fun b => ?_⟩
      rw [Matrix.sub_apply, last_uni hy, ← Matrix.sub_apply]; exact h2 b
  have hpt : ∀ h ∈ E₀, ∑ x ∈ X, conj (psi (algebraMap k _ c * ev u (x (Fin.last J)))) *
      (RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) = B.indicator (fun h => N * f h) h := by
    intro h hh
    obtain ⟨y, hy, hK⟩ := hh u hu
    have hr : ∀ b, ‖((gv u h).val - 1) (Fin.last J) b‖ ≤ 1 := fun b => by
      rw [Matrix.sub_apply, ← last_uni hy]
      refine norm_sub_le_of_le₄ hb ((((K.cmp k _).ko u _).1 hK) _ _).1 ?_
      rw [Matrix.one_apply]; split_ifs <;> simp
    have e1 : ∀ x : Fin (J + 1) → u.adicCompletion k, conj (psi (algebraMap k _ c * ev u (x (Fin.last J)))) *
        (RestrictedWhittakerTranslate c F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) =
        pc u c (∑ b, ((gv u h).val - 1) (Fin.last J) b * x b) * f h := by
      intro x
      rw [hfx, ← mul_assoc]
      congr 1
      have : conj (psi (algebraMap k _ c * ev u (x (Fin.last J)))) = pc u c (-x (Fin.last J)) := conj_localChar hb K.psi c _
      rw [this, ← localChar_add hb K.psi]
      congr 1
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_mul, hX _ hr]
    by_cases hhB : h ∈ B
    · rw [Set.indicator_of_mem hhB, if_pos (show ∀ b, ‖((gv u h).val - 1) (Fin.last J) b‖ ≤ ‖pv u M'.val‖ from hhB)]
    · rw [Set.indicator_of_notMem hhB, if_neg (show ¬ ∀ b, ‖((gv u h).val - 1) (Fin.last J) b‖ ≤ ‖pv u M'.val‖ from hhB), zero_mul]
  unfold PartialRankinSelbergIntegral
  rw [hset]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => ((hix x).const_mul _).integrableOn, setIntegral_congr_fun mE hpt, setIntegral_indicator mB,
    integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

end GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
