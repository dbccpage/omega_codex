import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.WhittakerBasePoint
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.OrthogonalForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.WhittakerBasePoint

variable {k : Type} [Field k] [NumberField k]

theorem reduceV (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (hm : MatApi (Ad k) n)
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
      obtain ⟨h2, a1, a2, a3⟩ := ih h' (fun w hw hwT => by
        by_cases hwv : w = v
        · rw [hwv]; exact hv'
        · rw [hw' w hwv]
          refine hK w hw ?_
          rw [Finset.mem_insert]
          rintro (h1 | h1)
          · exact hwv h1
          · exact hwT h1) hW'
      exact ⟨h2, a1, fun w hw => (a2 w hw).trans (hw' w fun e => hvS (e ▸ hw)), a3⟩

theorem finalV (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (S : Set (Pl k)) (W : G k n → ℂ) (hWc : Continuous W)
    (hsat : ∀ v ∉ S, ∀ κ ∈ KO v n, ∀ g, W (g * finitePlaceEmbedding v κ) = W g) (x h : G k n)
    (hK : ∀ v ∉ S, gv v h ∈ KO v n) : ∃ g, IsTrivialOff S g ∧ (∀ v ∈ S, gv v g = gv v h) ∧ W (x * g) = W (x * h) := by
  obtain ⟨κ, hκ0, hκ⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else (gv v h)⁻¹) (Eventually.of_forall fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact inv_mem (hK v hv))
  refine ⟨h * κ, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [map_mul, hκ v, if_neg hv, mul_inv_cancel]
  · rw [map_mul, hκ v, if_pos hv, mul_one]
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

theorem gv_dg_eq_one_of_pv_eq_one {n : ℕ} (v : Pl k) (t : Fin n → (Ad k)ˣ) (ht : ∀ i, pv v (t i).val = 1) : gv v (dg t : G k n) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show pv v ((dg t : G k n).val a b) = _
  simp only [dg, Matrix.diagonal_apply, Units.val_one, Matrix.one_apply]
  split_ifs with h
  · exact ht a
  · exact map_zero _

theorem exists_fourierCoefficient_diagonal_mul_ne_zero [AdeleTopologyProperties k] (hpl : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hpsi : AdelicAnalysis.St_psi) (hmat : ReductionTheory.St_mat) (hco1 : St_co1) (hco2 : St_co2)
    (hco5 : CoefficientSatakeParameters) (hfac : St_fac) (n : ℕ) (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) (hD : IsDif D) (η : (Ad k)ˣ →* ℂ) (a : Sys k) (t : Fin n → (Ad k)ˣ) (φ : AdelicBoundedContinuous k n)
    (hIn : In η S a φ) (ha : ∀ v ∉ S, (a v).prod ≠ 0) (hB : Base c D S t) (g0 : G k n) (hg0 : co c 0 (φ : G k n → ℂ) g0 ≠ 0) :
    ∃ g, IsTrivialOff S g ∧ (∀ v ∈ S, gv v g = gv v g0) ∧ co c 0 φ (dg t * g) ≠ 0 := by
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
    fun v hv κ hκ g => (hco5 k n c φ 0 v (a v) (hIn.2.2 v hv)).2.1 κ hκ g
  have hloc : ∀ v ∉ S, ∃ ϖ : (v.adicCompletion k)ˣ, ∃ s : (Fin n → ℤ) → ℂ, (∀ g, gv v g ∈ KO v n → ∀ l,
      co c 0 (φ : G k n → ℂ) (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
        s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 (φ : G k n → ℂ) (dg t * g)) ∧
      ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧
        g = y * dg (fun j => ϖ ^ l j) * x := by
    intro v hv
    obtain ⟨ϖ, hϖ⟩ := (hpl k n v).1
    obtain ⟨s, hs⟩ := hfac k n c D v ϖ (a v) hD hϖ (ha v hv)
    exact ⟨ϖ, s, fun g hg l => (hs φ S t g hinv (hIn.2.2 v hv) hv hB hg).2 l, fun g => (hiwa k v n ϖ hϖ g).exists⟩
  have hfin := Filter.eventually_cofinite.1 ((hcmp k n).ae ((dg t)⁻¹ * g0))
  obtain ⟨h, hK, hS, hW⟩ := reduceV (hbas k) (hcmp k n) (hmat (Ad k) n) t _ heq S hloc hfin.toFinset ((dg t)⁻¹ * g0)
    (fun v _ hvT => by_contra fun h => hvT ((Set.Finite.mem_toFinset _).2 h)) (by rwa [mul_inv_cancel_left])
  obtain ⟨g, hg, hgS, he⟩ := finalV (hbas k) (hcmp k n) S _ hWc hsat (dg t) h hK
  refine ⟨g, hg, fun v hv => ?_, by rw [he]; exact hW⟩
  rw [hgS v hv, hS v hv, map_mul, map_inv, gv_dg_eq_one_of_pv_eq_one v t fun i => (hB i).2.1 v hv, inv_one, one_mul]
