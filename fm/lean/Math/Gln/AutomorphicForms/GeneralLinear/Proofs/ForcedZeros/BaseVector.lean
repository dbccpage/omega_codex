import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.WhittakerBasePoint
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.SupportDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBaseVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.WhittakerBasePoint

section
variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem final' (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (S : Set (Pl k)) (W : G k n → ℂ) (hWc : Continuous W)
    (hsat : ∀ v ∉ S, ∀ κ ∈ KO v n, ∀ g, W (g * finitePlaceEmbedding v κ) = W g) (x h : G k n)
    (hK : ∀ v ∉ S, gv v h ∈ KO v n) : ∃ g, IsTrivialOff S g ∧ (∀ v ∈ S, gv v g = gv v h) ∧ W (x * g) = W (x * h) := by
  obtain ⟨κ, hκ0, hκ⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else (gv v h)⁻¹) (Eventually.of_forall fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact inv_mem (hK v hv))
  refine ⟨h * κ, fun v hv => ?_, fun v hv => by rw [map_mul, hκ v, if_pos hv, mul_one], ?_⟩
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

end

theorem reduce' {k : Type} [Field k] [NumberField k] (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (hm : MatApi (Ad k) n)
    (t : Fin n → (Ad k)ˣ) (W : G k n → ℂ) (heq : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → ∃ z : ℂ, z ≠ 0 ∧ W (y * g) = z * W g) (S : Set (Pl k))
    (hloc : ∀ v ∉ S, ∃ ϖ : (v.adicCompletion k)ˣ, ∃ s : (Fin n → ℤ) → ℂ, (∀ g, gv v g ∈ KO v n → ∀ l,
      W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * W (dg t * g)) ∧
      ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ l j) * x) :
    ∀ T : Finset (Pl k), ∀ h : G k n, (∀ v ∉ S, v ∉ T → gv v h ∈ KO v n) → W (dg t * h) ≠ 0 →
      ∃ h', (∀ v ∉ S, gv v h' ∈ KO v n) ∧ (∀ v ∈ S, gv v h' = gv v h) ∧ W (dg t * h') ≠ 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun h hK hW => ⟨h, fun v hv => hK v hv (Finset.notMem_empty v), fun _ _ => rfl, hW⟩
  | @insert v T hvT ih =>
    intro h hK hW
    by_cases hvS : v ∈ S
    · refine ih h (fun w hw hwT => hK w hw ?_) hW
      rw [Finset.mem_insert]
      rintro (h1 | h1)
      · exact hw (h1 ▸ hvS)
      · exact hwT h1
    · obtain ⟨ϖ, s, hs, hiw⟩ := hloc v hvS
      obtain ⟨h', hv', hw', hW'⟩ := local_step hb hc hm t W heq v ϖ s hs hiw h hW
      have hK' : ∀ w ∉ S, w ∉ T → gv w h' ∈ KO w n := by
        intro w hw hwT
        by_cases hwv : w = v
        · rw [hwv]; exact hv'
        · rw [hw' w hwv]
          refine hK w hw ?_
          rw [Finset.mem_insert]
          rintro (h1 | h1)
          · exact hwv h1
          · exact hwT h1
      obtain ⟨h'', a1, a2, a3⟩ := ih h' hK' hW'
      exact ⟨h'', a1, fun w hw => by rw [a2 w hw, hw' w fun e => hvS (e ▸ hw)], a3⟩

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.St_fac → ForcedZeros.WhittakerCoefficientBasePoint := by
  intro _ hbas hcmp hpsi hmat hiwa hco1 hco2 hfac k _ _ _ n c D S η a t φ y₀ hc hD hIn ha hB hg0
  have hinv : IsInvariantRationalUnipotentFromRow n (φ : G k n → ℂ) := hIn.1.1
  have psi_ne : ∀ x : Ad k, psi x ≠ 0 := fun x h0 => by
    have := (hpsi k).2.1 x
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hWc : Continuous (co c 0 (φ : G k n → ℂ)) := by
    obtain ⟨L, -, hL⟩ := (hco1 k n c).clm 0
    rw [← hL φ]; exact (L φ).continuous
  have heq : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → ∃ z : ℂ, z ≠ 0 ∧ co c 0 (φ : G k n → ℂ) (y * g) = z * co c 0 (φ : G k n → ℂ) g := by
    intro y g hy
    refine ⟨_, ?_, (hco2 k n c φ hinv 0).2.1 y g hy⟩
    exact psi_ne _
  have hsat : ∀ v ∉ S, ∀ κ ∈ KO v n, ∀ g, co c 0 (φ : G k n → ℂ) (g * finitePlaceEmbedding v κ) = co c 0 (φ : G k n → ℂ) g :=
    fun v hv κ hκ g => by
      rw [← (hco1 k n c).rt 0 φ (finitePlaceEmbedding v κ) g]
      congr 1
      funext x; exact (hIn.2.2 v hv).2.1 κ hκ x
  have hloc : ∀ v ∉ S, ∃ ϖ : (v.adicCompletion k)ˣ, ∃ s : (Fin n → ℤ) → ℂ, (∀ g, gv v g ∈ KO v n → ∀ l,
      co c 0 (φ : G k n → ℂ) (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
        s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 (φ : G k n → ℂ) (dg t * g)) ∧
      ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧
        g = y * dg (fun j => ϖ ^ l j) * x := by
    intro v hv
    obtain ⟨ϖ, hϖ⟩ := unif_ex v
    obtain ⟨s, hs⟩ := hfac k n c D v ϖ (a v) hD hϖ (ha v hv)
    exact ⟨ϖ, s, fun g hg l => (hs φ S t g hinv (hIn.2.2 v hv) hv hB hg).2 l, fun g => (hiwa k v n ϖ hϖ g).exists⟩
  have hfin := Filter.eventually_cofinite.1 ((hcmp k n).ae ((dg t)⁻¹ * y₀))
  obtain ⟨h, hK, hS, hW⟩ := reduce' (hbas k) (hcmp k n) (hmat (Ad k) n) t _ heq S hloc hfin.toFinset ((dg t)⁻¹ * y₀)
    (fun v _ hvT => by_contra fun h => hvT ((Set.Finite.mem_toFinset _).2 h)) (by rwa [mul_inv_cancel_left])
  obtain ⟨g, hg, hgS, he⟩ := final' (hbas k) (hcmp k n) S _ hWc hsat (dg t) h hK
  refine ⟨g, hg, fun v hv => ?_, by rw [he]; exact hW⟩
  rw [hgS v hv, hS v hv, map_mul, map_inv, TestFunctionSupport.localComponent_diagonalGL_eq_one hmat v t fun i => (hB i).2.1 v hv, inv_one, one_mul]

end GeneralLinearForms.Proofs₂.ForcedZeroBaseVector
