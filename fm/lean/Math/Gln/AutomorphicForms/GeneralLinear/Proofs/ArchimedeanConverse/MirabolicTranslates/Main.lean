import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.SingleTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem key (hb : St_base) {T : Finset (Pl k)} {a : G k m → ℂ} {W : G k (m + 1) → ℂ} (ha : IsWhittakerWeight T a) (hW : Fam T 1 W) {h₁ : G k m}
    {b : Fin m → Ad k} (hbb : ∀ i, pinf (b i) = 0 ∧ ∀ v ∉ T, pv v (b i) = 0) (ν₁ : GL (Fin m) k) (β : Fin m → k) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ h, a (h * h₁) ≠ 0 → ∀ v ∈ T, ∀ i, ‖RankinSelbergDefinitions.lastRow₄ (gv v h) i‖ ≤ C) {Ma : (Ad k)ˣ} (hMa : Lev (↑T) Ma a)
    (hν : Cong T Ma (h₁⁻¹ * rat ν₁)) (hβ : ∀ i, ∀ v ∈ T, ‖pv v (b i) - pv v (ra β i)‖ ≤ C⁻¹) (y : G k (m + 1)) :
    uw (mirabolicTwistedWeight a h₁ b) W y = uw a W ((rat (RankinSelbergDefinitions.col m β * up m.le_succ ν₁))⁻¹ * y) := by
  set z : G k (m + 1) := (rat (RankinSelbergDefinitions.col m β * up m.le_succ ν₁))⁻¹ * y with hz
  have hne := ne hb T _ a (fam_tr hW z) ha
  let F : GL (Fin m) k → ℂ := fun γ => rs (fun x => W (x * z)) a (rat γ)
  have hF : ∀ y ∈ Subgroup.closure {y : GL (Fin m) k | Uni y}, ∀ g, F (y * g) = F g := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      intro g
      show rs (fun x => W (x * z)) a (rat (y * g)) = rs (fun x => W (x * z)) a (rat g)
      have hu : Uni (rat y : G k m) := by
        intro i j hij
        show algebraMap k (Ad k) (y.val i j) = _
        rw [hy i j hij]; split_ifs <;> simp
      rw [map_mul, hne _ _ hu]
      have : sup 0 (rat y : G k m) = algebraMap k (Ad k) (sup 0 y) := (((hb.mat k m).map _ (algebraMap k (Ad k))).2.2.2 y).2.1 0
      rw [this, ← map_mul, (hb.psi k).2.2.2.1, one_mul]
    | one => intro g; rw [one_mul]
    | mul y z _ _ hy hz => intro g; rw [mul_assoc, hy, hz]
    | inv y _ hy => intro g; rw [← hy (y⁻¹ * g), mul_inv_cancel_left]
  have key := shift _ F hF ν₁
  unfold uw sumOverUnipotentCosets
  simp_rw [mul_one]
  refine Eq.trans (tsum_congr fun γ => ?_) key
  exact term hb ha hW hbb ν₁ β hC0 hC hMa hν hβ y γ.out

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → ChineseRemainderAtPlaces → St_blk → MirabolicTranslates := by
  intro hb hwap hcrt _ k _ _ m T M a 𝒲 h₁ b _ hW ha h1 hbb hInv
  refine ⟨wq hb ha h1 hbb, ?_⟩
  obtain ⟨Ma, -, hMa⟩ := ha.lev
  obtain ⟨C, hC0, hC⟩ := exists_lastRow_bound_on_support hb ha h₁
  obtain ⟨γ₁, hγ₁⟩ := ((hwap k m T Ma).2.2 h₁).1
  have hν : Cong T Ma (h₁⁻¹ * rat γ₁⁻¹) := by
    have := (((hwap k m T Ma).2.2 (rat γ₁ * h₁)).2 hγ₁).1
    rwa [_root_.mul_inv_rev, ← map_inv] at this
  choose β hβ _ using fun i => hcrt k T (fun u => pv u (b i)) C⁻¹ (inv_pos.2 hC0)
  have hβ' : ∀ i, ∀ v ∈ T, ‖pv v (b i) - pv v (ra β i)‖ ≤ C⁻¹ := fun i v hv => by
    rw [norm_sub_rev]; exact hβ i v hv
  obtain ⟨M', hM'0, hM'⟩ := exists_modulus_congruence_conj hb T M (rat (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹) : G k (m + 1))
  refine ⟨M', hM'0, fun W hWW γ y hc => ?_⟩
  rw [key hb ha (hW W hWW) hbb γ₁⁻¹ β hC0 hC hMa hν hβ', key hb ha (hW W hWW) hbb γ₁⁻¹ β hC0 hC hMa hν hβ']
  have e : (rat (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹) : G k (m + 1))⁻¹ * (rat γ * y) =
      rat ((RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹)⁻¹ * γ * (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹)) * ((rat (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹))⁻¹ * y) := by
    generalize (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹ : GL (Fin (m + 1)) k) = ν
    rw [map_mul, map_mul, map_inv]; group
  rw [e]
  refine hInv W hWW _ _ ?_
  have := hM' _ hc
  revert this
  generalize (RankinSelbergDefinitions.col m β * up m.le_succ γ₁⁻¹ : GL (Fin (m + 1)) k) = ν
  intro this
  rw [map_mul, map_mul, map_inv]
  exact this

end GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
