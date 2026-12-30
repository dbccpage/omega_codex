import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Jets
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.ThetaDifferentiable

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) (D B S : (Fin n → ℂ) → Mat ℂ g)

def changeFrame : Raw K₀ n g := ⟨Φ.ι, Φ.o, Φ.E, Φ.b, Φ.d, Φ.T, Φ.y, Φ.sec, Φ.a, fun i τ => rf (B τ) (S τ) (Φ.θ i τ), fun τ => D τ * Φ.P τ,
  fun τ => (B τ)ᵀ * Φ.η τ + (S τ + S τ) * (D τ * Φ.P τ)⟩
def AnM {a b : Type} (T : Set (Fin n → ℂ)) (M : (Fin n → ℂ) → Matrix a b ℂ) : Prop := ∀ i j, AnalyticOnNhd ℂ (fun τ => M τ i j) T
def Adm : Prop := (∀ τ ∈ Φ.T, B τ * D τ = 1 ∧ (S τ).IsSymm) ∧ AnM Φ.T D ∧ AnM Φ.T B ∧ AnM Φ.T S

section
variable {a b c : Type} {T : Set (Fin n → ℂ)} {M M' : (Fin n → ℂ) → Matrix a b ℂ}
theorem AnM.mul [Fintype b] {N : (Fin n → ℂ) → Matrix b c ℂ} (h : AnM T M) (h' : AnM T N) : AnM T fun τ => M τ * N τ :=
  fun i j => Finset.analyticOnNhd_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem AnM.add (h : AnM T M) (h' : AnM T M') : AnM T fun τ => M τ + M' τ := fun i j => (h i j).add (h' i j)
theorem AnM.tr (h : AnM T M) : AnM T fun τ => (M τ)ᵀ := fun i j => h j i
theorem AnM.smul {f : Fn n} (hf : AnalyticOnNhd ℂ f T) (h : AnM T M) : AnM T fun τ => f τ • M τ := fun i j => hf.mul (h i j)
theorem AnM.det {M : (Fin n → ℂ) → Mat ℂ g} (h : AnM T M) : AnalyticOnNhd ℂ (fun τ => (M τ).det) T := by
  simp only [det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ => h _ _)
theorem AnM.adj {M : (Fin n → ℂ) → Mat ℂ g} (h : AnM T M) : AnM T fun τ => (M τ).adjugate := fun i j => by
  simp only [adjugate_apply]
  refine AnM.det fun s t => ?_
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticOnNhd_const, h s t]
end

theorem top_per (τ) : AH.top ((2 * Real.pi * I : ℂ) • Φ.per τ) = Φ.P τ ∧ AH.bot ((2 * Real.pi * I : ℂ) • Φ.per τ) = Φ.η τ := by
  rw [Raw.per, smul_smul, mul_inv_cancel₀ AH.two_mul_pi_mul_I_ne_zero₂, one_smul]
  exact ⟨Matrix.ext fun i j => congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) i) j,
    Matrix.ext fun i j => congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) i) j⟩
theorem analytic_period_iff : AnM Φ.T Φ.per ↔ AnM Φ.T Φ.P ∧ AnM Φ.T Φ.η := by
  refine ⟨fun h => ⟨fun i j => ?_, fun i j => ?_⟩, fun h i j => ?_⟩
  · simp only [← fun τ => (top_per Φ τ).1]; exact analyticOnNhd_const.mul (h _ _)
  · simp only [← fun τ => (top_per Φ τ).2]; exact analyticOnNhd_const.mul (h _ _)
  · refine analyticOnNhd_const.mul ?_
    induction i using Fin.addCases with
    | left i => exact (h.1 i j).congr' (.of_forall fun τ => (congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) i) j).symm)
    | right i => exact (h.2 i j).congr' (.of_forall fun τ => (congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) i) j).symm)
theorem sym_dot {S : Mat ℂ g} (h : S.IsSymm) (u v : Fin g → ℂ) : u ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

variable {Φ D B S}
theorem Adm.dot (h : Adm Φ D B S) {τ} (t : τ ∈ Φ.T) (u w) : ((changeFrame Φ D B S).η τ *ᵥ u) ⬝ᵥ ((changeFrame Φ D B S).P τ *ᵥ w) =
    (Φ.η τ *ᵥ u) ⬝ᵥ (Φ.P τ *ᵥ w) + 2 * (((D τ * Φ.P τ) *ᵥ w) ⬝ᵥ S τ *ᵥ (D τ * Φ.P τ) *ᵥ u) := by
  have e : ((B τ)ᵀ *ᵥ Φ.η τ *ᵥ u) ⬝ᵥ ((D τ * Φ.P τ) *ᵥ w) = (Φ.η τ *ᵥ u) ⬝ᵥ (Φ.P τ *ᵥ w) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, (h.1 τ t).1, Matrix.one_mul]
  change (((B τ)ᵀ * Φ.η τ + (S τ + S τ) * (D τ * Φ.P τ)) *ᵥ u) ⬝ᵥ ((D τ * Φ.P τ) *ᵥ w) = _
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec u (S τ + S τ), add_mulVec, add_dotProduct, e, add_dotProduct,
    dotProduct_comm (S τ *ᵥ _), two_mul]
theorem Adm.psi (h : Adm Φ D B S) {τ} (t : τ ∈ Φ.T) (i x) : (changeFrame Φ D B S).Ψ i x τ 0 = Φ.Ψ i x τ 0 := by
  simp only [Raw.Ψ, add_zero, dotProduct_smul, h.dot t]
  change _ * rf (B τ) (S τ) (Φ.θ i τ) ((D τ * Φ.P τ) *ᵥ x) = _
  rw [rf, ← mul_assoc, ← Complex.exp_add, mulVec_mulVec x (B τ), ← Matrix.mul_assoc, (h.1 τ t).1, Matrix.one_mul]
  congr 2
  simp only [smul_eq_mul]; ring
theorem Adm.std (h : Adm Φ D B S) {Z c} (s : Std Φ Z c) : Std (changeFrame Φ D B S) Z c := by
  refine ⟨s.fin, s.E_eq, s.rng, fun τ t => ⟨(s.sieg τ t).1, ?_⟩, ?_, s.full, s.sat, s.gen⟩
  · obtain ⟨A, hA⟩ := (s.sieg τ t).2
    exact ⟨D τ * A, by rw [Matrix.mul_assoc, ← hA]; rfl⟩
  · obtain ⟨β, hβ⟩ := s.th
    refine ⟨β, fun τ t => ?_⟩
    obtain ⟨ν, a, b⟩ := hβ τ t
    exact ⟨ν, a, fun i x => (h.psi t i _).trans (b i x)⟩
theorem Adm.bas (h : Adm Φ D B S) {l} (s : Bas Φ l) : Bas (changeFrame Φ D B S) l := by
  obtain ⟨p, q⟩ := (analytic_period_iff Φ).1 s.an.2.1
  refine ⟨s.b_dvd, ⟨s.dom.1, s.dom.2.1, fun τ t => ⟨(s.dom.2.2 τ t).1, AH.legendre_relation_of_top_bot_blocks fun u w => ?_⟩⟩, s.chart, ⟨s.an.1,
    (analytic_period_iff _).2 ⟨h.2.1.mul p, (h.2.2.1.tr.mul q).add ((h.2.2.2.add h.2.2.2).mul (h.2.1.mul p))⟩, fun i w hw => ?_⟩, s.etale⟩
  · have := AH.top_bot_blocks_of_legendre_relation (s.dom.2.2 τ t).2 u w
    rw [(top_per _ τ).1, (top_per _ τ).2, dotProduct_comm] at this ⊢
    rw [h.dot t, h.dot t, ← this, sym_dot (h.1 τ t).2]; ring
  · have c : ∀ j, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => w.2 j) w := fun j => (analyticEverywhere_coordinate j _).comp analyticAt_snd
    have m : ∀ M : (Fin n → ℂ) → Mat ℂ g, AnM Φ.T M → ∀ j, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => (M w.1 *ᵥ w.2) j) w :=
      fun M hM j => by
        simp only [mulVec, dotProduct]
        exact Finset.analyticAt_fun_sum _ fun k _ => ((hM j k _ hw.1).comp analyticAt_fst).mul (c k)
    refine (AnalyticAt.cexp (Finset.analyticAt_fun_sum _ fun k _ => (c k).mul (m S h.2.2.2 k))).mul ?_
    exact (s.an.2.2 i (w.1, B w.1 *ᵥ w.2) ⟨hw.1, trivial⟩).comp (f := fun w : (Fin n → ℂ) × (Fin g → ℂ) => (w.1, B w.1 *ᵥ w.2))
      (analyticAt_fst.prod (analyticAt_pi_iff.2 (m B h.2.2.1)))
theorem relations_changeFrame {R} (s : Rel Φ R) : Rel (changeFrame Φ D B S) R := by
  obtain ⟨⟨c, r, a⟩, b, d⟩ := s
  refine ⟨⟨c, r, fun y t => ⟨fun i => (reframe_apply_zero _ _).trans ((a y t).1 i), (a y t).2⟩⟩, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨c, a⟩ := b i
    refine ⟨c, fun y t z => ?_⟩
    have e : exp (z ⬝ᵥ S y *ᵥ z) ^ 4 = exp ((z + z) ⬝ᵥ S y *ᵥ (z + z)) := by
      rw [← Complex.exp_nat_mul, mulVec_add, add_dotProduct, dotProduct_add]; congr 1; push_cast; ring
    change rf _ _ _ _ ^ 4 = ∑ s : Φ.ι, _ * rf (B y) (S y) (Φ.θ s y) _
    simp only [rf]
    rw [mul_pow, a y t, e, mulVec_add (B y), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨c, a⟩ := d i j
    refine ⟨c, fun y t z w => ?_⟩
    have e : exp ((z + w) ⬝ᵥ S y *ᵥ (z + w)) * exp ((z - w) ⬝ᵥ S y *ᵥ (z - w)) = (exp (z ⬝ᵥ S y *ᵥ z) * exp (w ⬝ᵥ S y *ᵥ w)) ^ 2 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
      simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_sub, sub_dotProduct, dotProduct_sub]
      congr 1; push_cast; ring
    change rf _ _ _ _ * rf _ _ _ _ = ∑ s : Φ.ι × Φ.ι × Φ.ι × Φ.ι, _ * (rf (B y) (S y) (Φ.θ s.1 y) _ * rf (B y) (S y) (Φ.θ s.2.1 y) _ *
      (rf (B y) (S y) (Φ.θ s.2.2.1 y) _ * rf (B y) (S y) (Φ.θ s.2.2.2 y) _))
    simp only [rf]
    rw [mul_mul_mul_comm, e, mulVec_add (B y), mulVec_sub (B y), a y t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem shape_changeFrame {p : ℕ} [Fact p.Prime] {io : ℂ ≃+* ℂ_[p]} {w} (s : Shp Φ io w) : Shp (changeFrame Φ D B S) io w := ⟨relations_changeFrame s.1, s.2⟩

end MumfordTateTateForms.LG.LevelRing.J
