import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointUnipotentConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]

theorem level_singleton_of_maximalCompact_invariant₂ {n : ℕ} (hc : AdelicGLComponentProperties k n) (W : G k n → ℂ) (v : Pl k)
    (hsat : ∀ κ ∈ KO v n, ∀ g, W (g * finitePlaceEmbedding v κ) = W g) (M : (Ad k)ˣ) : Lev {v} M W := by
  intro y g ⟨hy0, hyAt, hyK⟩
  have hg1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy0))
  have hy : y = finitePlaceEmbedding v (gv v y) := by
    apply hc.ext
    · rw [hg1, (hc.jF v _).1]
    · intro w
      by_cases hw : w = v
      · subst hw; rw [(hc.jF w _).2.1]
      · rw [hyAt w (fun h => hw (Set.mem_singleton_iff.1 h)), (hc.jF v _).2.2 w hw]
  rw [hy]
  exact hsat _ (hyK v).1 g

theorem final (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (S : Set (Pl k)) (W : G k n → ℂ) (hWc : Continuous W)
    (hsat : ∀ v ∉ S, ∀ κ ∈ KO v n, ∀ g, W (g * finitePlaceEmbedding v κ) = W g) (x h : G k n)
    (hK : ∀ v ∉ S, gv v h ∈ KO v n) : ∃ g, IsTrivialOff S g ∧ W (x * g) = W (x * h) := by
  obtain ⟨κ, hκ0, hκ⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else (gv v h)⁻¹) (Eventually.of_forall fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact inv_mem (hK v hv))
  refine ⟨h * κ, fun v hv => ?_, ?_⟩
  · rw [map_mul, hκ v, if_neg hv, mul_inv_cancel]
  · rw [← mul_assoc]
    refine hc.lev Sᶜ 1 W hWc (fun v hv => level_singleton_of_maximalCompact_invariant₂ hc W v (hsat v hv) 1) κ (x * h) ⟨?_, ?_, fun v => ⟨?_, fun a b => ?_⟩⟩
    · rw [hκ0, Units.val_one, sub_self, norm_zero]
    · intro v hv
      rw [hκ v, if_pos (by simpa using hv)]
    · rw [hκ v]
      split_ifs with hv
      · exact one_mem _
      · exact inv_mem (hK v hv)
    · have hk := ((hc.ko v (gv v κ)).1 (by
        rw [hκ v]
        split_ifs with hv
        · exact one_mem _
        · exact inv_mem (hK v hv)) a b).1
      have h1 : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      rw [Units.val_one, map_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
      exact ((hb.nrm v _).2.2 _).2.trans (max_le hk (by rw [norm_neg]; exact h1))

theorem local_step (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (hm : MatApi (Ad k) n) (t : Fin n → (Ad k)ˣ)
    (W : G k n → ℂ) (heq : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → ∃ z : ℂ, z ≠ 0 ∧ W (y * g) = z * W g) (v : Pl k)
    (ϖ : (v.adicCompletion k)ˣ) (s : (Fin n → ℤ) → ℂ) (hs : ∀ g, gv v g ∈ KO v n → ∀ l,
       W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * W (dg t * g))
    (hiw : ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧
      g = y * dg (fun j => ϖ ^ l j) * x)
    (h : G k n) (hW : W (dg t * h) ≠ 0) :
    ∃ h' : G k n, gv v h' ∈ KO v n ∧ (∀ w ≠ v, gv w h' = gv w h) ∧ W (dg t * h') ≠ 0 := by
  obtain ⟨l, y, x, hy, hx, hg⟩ := hiw (gv v h)
  obtain ⟨h', hh'⟩ : ∃ h' : G k n, h' = (finitePlaceEmbedding v y * finitePlaceEmbedding v (dg fun j => ϖ ^ l j))⁻¹ * h := ⟨_, rfl⟩
  have hv' : gv v h' = x := by
    rw [hh', map_mul, map_inv, map_mul, (hc.jF v _).2.1, (hc.jF v _).2.1, hg]
    group
  refine ⟨h', hv' ▸ hx, fun w hw => ?_, fun h0 => hW ?_⟩
  · rw [hh', map_mul, map_inv, map_mul, (hc.jF v _).2.2 w hw, (hc.jF v _).2.2 w hw, mul_one, inv_one, one_mul]
  · have hh : h = finitePlaceEmbedding v y * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * h' := by rw [hh', mul_inv_cancel_left]
    have e : dg t * h = (dg t * finitePlaceEmbedding v y * (dg t)⁻¹) * (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * h') := by
      rw [hh]; group
    obtain ⟨z, -, hz⟩ := heq _ (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * h') (zs_one_diagonal_conj_unipotent hm t _ (uni_jFin hb hc v y hy))
    rw [e, hz, hs h' (hv' ▸ hx) l, h0, mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.WhittakerBasePoint
