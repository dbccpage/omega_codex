import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.RootChain.IteratedIntegral
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRootChain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem core (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hmt : GeneralLinearForms.SpinorGroup.AllLeviEmbeddingProperties) (hnn : GeneralLinearForms.SpinorGroup.St_nn) (hrot : GeneralLinearForms.SpinorGroup.St_rot)
    (hcont : GeneralLinearForms.SpinorGroup.St_cont) (hwall : GeneralLinearForms.SpinorGroup.St_wall) (hmuv : LocalHaarMeasureProperties) (hsec : St_sec) (hstep : St_step)
    (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) (hθ : θ = 0 ∨ θ = 1) (m : ℕ) :
    ∀ (L : Fin m → RadicalRoot d n) (τ : ℤ) (ε : ℂ) (b : Fin n → ℂ) (F : SpinorGL (kv v) n → ℂ),
    StrictMono (fun j => wall (L j)) → (∀ α : RadicalRoot d n, τ ≤ wall α ↔ α ∈ Set.range L) → (∀ α : RadicalRoot d n, wall α ≠ τ) →
    τ ≤ 2 * 3 ^ n + 1 → ε ≠ 0 → (∀ i, b i ≠ 0 ∧ ‖b i‖ < 1) → ChamberTransformationLaws d θ ε (cχ d (q v) ε b τ) τ F →
    (∀ g ∈ SpinorNormaliser _ n d, Integrable (fun x : Fin m → kv v => F (RootElementProduct L x * g)) (localProductMeasure v _)) ∧
    ChamberTransformationLaws d θ ε (cχ d (q v) ε b (2 * 3 ^ n + 1)) (2 * 3 ^ n + 1) (fun g => ∫ x : Fin m → kv v, F (RootElementProduct L x * g) ∂localProductMeasure v _) ∧
    ∫ x : Fin m → kv v, F (RootElementProduct L x) ∂localProductMeasure v _ = (∏ j, fac θ (q v) b (L j)) * F 1 := by
  have hq : 0 < q v := by have := (hq1 k).1 v; linarith
  induction m with
  | zero =>
    intro L τ ε b F hmono hrange hne hT hε hb hch
    have hnone : ∀ α : RadicalRoot d n, ¬ τ ≤ wall α := fun α h => by obtain ⟨j, _⟩ := (hrange α).1 h; exact j.elim0
    have hB := fun g => base (v := v) hmuv L F g
    have hcN : (cN d τ : Fin n → ℕ) = cN d (2 * 3 ^ n + 1) := cN_congr_of_wall_lt_iff fun β => by
      have h1 := ((hwall n d).2.2.2.1 β).2.1
      constructor
      · intro h; linarith
      · intro _; exact not_le.1 (hnone β)
    have hchi : cχ d (q v) ε b τ = cχ d (q v) ε b (2 * 3 ^ n + 1) := by funext i; unfold cχ; rw [hcN]
    refine ⟨fun g _ => (hB g).1, ?_, ?_⟩
    · have e : (fun g => ∫ x : Fin 0 → kv v, F (RootElementProduct L x * g) ∂localProductMeasure v _) = F := funext fun g => (hB g).2
      rw [e, ← hchi]
      exact chainCondition_mono hch (ps_shift hwall hT fun α h => absurd h (hnone α))
    · have h1 := (hB 1).2
      simp only [mul_one] at h1
      rw [h1]; simp
  | succ m ih =>
    intro L τ ε b F hmono hrange hne hT hε hb hch
    have hWα := (hwall n d).2.2.2.1 (L 0)
    have hτα : τ ≤ wall (L 0) := (hrange (L 0)).2 ⟨0, rfl⟩
    have hmin : ∀ β : RadicalRoot d n, τ ≤ wall β → wall (L 0) ≤ wall β := by
      intro β hβ; obtain ⟨j, rfl⟩ := (hrange β).1 hβ; exact hmono.monotone (Fin.zero_le j)
    have huniq : ∀ β : RadicalRoot d n, τ ≤ wall β → wall β ≤ wall (L 0) → β = L 0 := by
      intro β hβ hle; obtain ⟨j, rfl⟩ := (hrange β).1 hβ
      have : j = 0 := by
        by_contra hj
        have h' : wall (L 0) < wall (L j) := hmono (Fin.pos_of_ne_zero hj)
        linarith
      rw [this]
    have hc1 : (cN d τ : Fin n → ℕ) = cN d (wall (L 0)) := cN_congr_of_wall_lt_iff fun β =>
      ⟨fun h => lt_of_lt_of_le h hτα, fun h => not_le.1 fun h' => absurd (hmin β h') (not_le.2 h)⟩
    have hps : ∀ (a : Fin n × Bool) b, IsPositiveRoot d (wall (L 0) - 1) a b → IsPositiveRoot d τ a b :=
      ps_shift hwall (by have := hne (L 0); have : τ ≠ wall (L 0) := fun e => this e.symm; omega)
        fun β h => by have := hmin β h; linarith
    have hwid : (cN d τ (L 0).1.1 : ℤ) + cN d τ (L 0).1.2 + 1 + (L 0).1.1.val + (L 0).1.2.val = 2 * n - 2 + d.toNat := by
      rw [hc1]; exact hWα.2.2.2.2
    have hc3 : ∀ i, cN d (wall (L 0) + 1) i = cN d τ i + if i = (L 0).1.1 ∨ i = (L 0).1.2 then 1 else 0 :=
      rootChainConstant_succ (L 0) hτα huniq
    have hchiG : ∀ (ε : ℂ) (b : Fin n → ℂ), (fun i => cχ d (q v) ε b τ i * if i = (L 0).1.1 ∨ i = (L 0).1.2 then (q v : ℂ) else 1) =
        cχ d (q v) ε b (wall (L 0) + 1) := fun ε b => funext fun i => (chainCharacter_succ hq ε b i _ (hc3 i)).symm
    have stepW : ∀ (ε : ℂ) (b : Fin n → ℂ) (F : SpinorGL (kv v) n → ℂ), ε ≠ 0 → (∀ i, b i ≠ 0 ∧ ‖b i‖ < 1) →
        ChamberTransformationLaws d θ ε (cχ d (q v) ε b τ) τ F →
        (∀ g ∈ SpinorNormaliser _ n d, Integrable (fun y => F (nb (Pi.single (L 0) y) * g)) (normalizedLocalHaarMeasure v)) ∧
        ChamberTransformationLaws d θ ε (cχ d (q v) ε b (wall (L 0) + 1)) (wall (L 0) + 1) (fun g => ∫ y, F (nb (Pi.single (L 0) y) * g) ∂normalizedLocalHaarMeasure v) ∧
        ∫ y, F (nb (Pi.single (L 0) y)) ∂normalizedLocalHaarMeasure v = fac θ (q v) b (L 0) * F 1 := by
      intro ε b F hε hb hch
      have hb2 : ‖b (L 0).1.1 * b (L 0).1.2‖ < 1 := by
        rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hb _).2 (hb _).2.le
      obtain ⟨s1, s2, s3⟩ := hstep k v n d θ ε (cχ d (q v) ε b τ) b (L 0) F hθ hε
        (fun i => chainCharacter_ne_zero hq hε (fun i => (hb i).1) τ i) (chainCondition_mono hch hps) (chainCharacter_mul_pair hq ε b τ (L 0) hwid)
        (fun e => chainCharacter_short_root hq ε b τ (L 0).1.1 (by rw [← e] at hwid; exact hwid)) hb2
      refine ⟨s1, ?_, s3⟩
      rw [← hchiG ε b]; exact s2
    obtain ⟨A1, A2, A3⟩ := stepW ε b F hε hb hch
    have hbn : ∀ i, ((‖b i‖ : ℝ) : ℂ) ≠ 0 ∧ ‖((‖b i‖ : ℝ) : ℂ)‖ < 1 := fun i =>
      ⟨by exact_mod_cast norm_ne_zero_iff.2 (hb i).1, by rw [Complex.norm_of_nonneg (norm_nonneg _)]; exact (hb i).2⟩
    have hεn : ((‖ε‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hε
    have hchn : ChamberTransformationLaws d θ (‖ε‖ : ℂ) (cχ d (q v) (‖ε‖ : ℂ) (fun i => (‖b i‖ : ℂ)) τ) τ (fun g => (‖F g‖ : ℂ)) := by
      have h := chainCondition_norm hch
      rwa [show (fun i => ((‖cχ d (q v) ε b τ i‖ : ℝ) : ℂ)) = cχ d (q v) (‖ε‖ : ℂ) (fun i => (‖b i‖ : ℂ)) τ from
        funext fun i => norm_chainCharacter hq ε b τ i] at h
    obtain ⟨N1, N2, N3⟩ := stepW _ _ _ hεn hbn hchn
    have hmono' : StrictMono (fun j : Fin m => wall (L j.succ)) := fun a c h => hmono (Fin.succ_lt_succ_iff.2 h)
    have hrange' : ∀ β : RadicalRoot d n, wall (L 0) + 1 ≤ wall β ↔ β ∈ Set.range (fun j : Fin m => L j.succ) := by
      intro β; constructor
      · intro h
        obtain ⟨j, rfl⟩ := (hrange β).1 (by linarith)
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · linarith
        · exact ⟨j', rfl⟩
      · rintro ⟨j', rfl⟩
        have : wall (L 0) < wall (L j'.succ) := hmono (Fin.succ_pos j')
        linarith
    have hne' : ∀ β : RadicalRoot d n, wall β ≠ wall (L 0) + 1 := by
      intro β e
      obtain ⟨r1, h1⟩ := ((hwall n d).2.2.2.1 β).2.2.1
      obtain ⟨r2, h2⟩ := hWα.2.2.1
      omega
    have hT' : wall (L 0) + 1 ≤ 2 * 3 ^ n + 1 := by linarith [hWα.2.1]
    obtain ⟨I1, I2, I3⟩ := ih (fun j => L j.succ) (wall (L 0) + 1) ε b _ hmono' hrange' hne' hT' hε hb A2
    obtain ⟨J1, -, -⟩ := ih (fun j => L j.succ) (wall (L 0) + 1) _ _ _ hmono' hrange' hne' hT' hεn hbn N2
    have hF := F_cont hsec hε hch
    have hsplit : ∀ g ∈ SpinorNormaliser (kv v) n d, Integrable (fun x => F (RootElementProduct L x * g)) (localProductMeasure v (Fin (m + 1))) ∧
        ∫ x, F (RootElementProduct L x * g) ∂localProductMeasure v (Fin (m + 1)) =
          ∫ x', (∫ y, F (nb (Pi.single (L 0) y) * (RootElementProduct (fun j => L j.succ) x' * g)) ∂normalizedLocalHaarMeasure v) ∂localProductMeasure v (Fin m) := by
      intro g hg
      refine split hmuv hnn hcont L F hF g hg A1 ?_
      refine (J1 g hg).re.congr (Filter.Eventually.of_forall fun x' => ?_)
      simp only [RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
    refine ⟨fun g hg => (hsplit g hg).1, chainCondition_congr hmt hrot I2 fun g hg => (hsplit g hg).2, ?_⟩
    have h1 := (hsplit 1 (Subgroup.one_mem _)).2
    simp only [mul_one] at h1 I3
    rw [h1, I3, A3, Fin.prod_univ_succ]; ring

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.SpinorGroup.AllLeviEmbeddingProperties → GeneralLinearForms.SpinorGroup.St_nn → GeneralLinearForms.SpinorGroup.St_rot → GeneralLinearForms.SpinorGroup.St_cont → GeneralLinearForms.SpinorGroup.St_wall →
    LocalHaarMeasureProperties → St_sec → St_step → St_chain := by
  intro hq1 hmt hnn hrot hcont hwall hmuv hsec hstep k _ _ v n d θ m L τ ε b F hθ hmono hrange hne hT hε hb hch
  exact core hq1 hmt hnn hrot hcont hwall hmuv hsec hstep k v n d θ hθ m L τ ε b F hmono hrange hne hT hε hb hch

end GeneralLinearForms.Proofs₂.SphericalRootChain
