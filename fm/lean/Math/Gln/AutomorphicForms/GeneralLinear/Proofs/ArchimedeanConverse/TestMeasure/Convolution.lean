import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.Generation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseTestMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def cv {H : Type} [Group H] (a b : H →₀ ℂ) : H →₀ ℂ := a.sum fun y c => b.sum fun x d => Finsupp.single (y * x) (c * d)

theorem act_convolution {H : Type} [Group H] (a b : H →₀ ℂ) (φ : H → ℂ) : act (cv a b) φ = act a (act b φ) := (GeneralLinearForms.Proofs₂.BigCellGeneration.act_act a b φ).symm

theorem exists_mul_of_mem_support_convolution {H : Type} [Group H] (a b : H →₀ ℂ) (y : H) (hy : y ∈ (cv a b).support) : ∃ y₁ ∈ a.support, ∃ y₂ ∈ b.support, y = y₁ * y₂ := by
  have h1 := Finsupp.support_sum hy
  obtain ⟨y₁, h₁, h2⟩ := Finset.mem_biUnion.1 h1
  have h3 := Finsupp.support_sum h2
  obtain ⟨y₂, h₂, h4⟩ := Finset.mem_biUnion.1 h3
  exact ⟨y₁, h₁, y₂, h₂, Finset.mem_singleton.1 (Finsupp.support_single_subset h4)⟩

theorem on_mul {S : Finset (Pl k)} {y z : G k n} (hy : IsTrivialOffPlaces S y) (hz : IsTrivialOffPlaces S z) : IsTrivialOffPlaces S (y * z) :=
  ⟨by rw [map_mul, hy.1, hz.1, one_mul], fun v hv => by rw [map_mul, hy.2 v hv, hz.2 v hv, one_mul]⟩

theorem on_mono {S : Finset (Pl k)} {u₀ : Pl k} (hu : u₀ ∈ S) {y : G k n} (hy : IsTrivialOffPlaces {u₀} y) : IsTrivialOffPlaces S y :=
  ⟨hy.1, fun v hv => hy.2 v (by intro e; simp at e; subst e; exact hv (by simpa using hu))⟩

theorem supportedOn_blockEmbed (hm : St_mat) {S : Finset (Pl k)} {x : G k m} (hx : IsTrivialOffPlaces S x) : IsTrivialOffPlaces S (uh x) := by
  refine ⟨?_, fun v hv => ?_⟩
  · have := ((hm (Ad k) (m + 1)).map _ (pinf (k := k))).2.1 m m.le_succ x
    have e : glInfiniteComponent (uh x) = up m.le_succ (glInfiniteComponent x) := this
    rw [e, hx.1, map_one]
  · have := ((hm (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ x
    have e : gv v (uh x) = up m.le_succ (gv v x) := this
    rw [e, hx.2 v hv, map_one]

theorem qs_localComponent (v : Pl k) (p : ℕ) {g : G k n} (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow p (gv v g) := by
  intro a b h1 h2
  show pv v (g.val a b) = _
  rw [hg a b h1 h2]
  split_ifs <;> simp

theorem qs_uh_of_mat (hm : St_mat) (x : G k m) : IsUnipotentFromRow m (uh x) :=
  ((hm (Ad k) (m + 1)).qz m m.le_succ _).2 ⟨1, x, ((hm (Ad k) (m + 1)).zs m).1, (one_mul _).symm⟩

theorem whittakerType_act {S : Finset (Pl k)} {p : ℕ} {Λ : G k n → ℂ} (h : IsPartialWhittakerType 1 S p Λ) (μ : G k n →₀ ℂ) : IsPartialWhittakerType 1 S p (act μ Λ) := by
  intro y g h1 h2
  unfold act Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  show μ z * Λ (y * g * z) = _ * (μ z * Λ (g * z))
  rw [mul_assoc, h y _ h1 h2]
  ring

theorem near_le {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) {y : G k n} (hy : Near S 0 M' y) : Near S 0 M y :=
  ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (h v)⟩⟩

theorem lev_le {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) {φ : G k n → ℂ} (hφ : Lev S M φ) : Lev S M' φ :=
  fun y g hy => hφ y g (near_le h hy)

theorem lev_univ {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (hφ : Lev Set.univ M φ) : Lev S M φ :=
  fun y g hy => hφ y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩

theorem cS_spec (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (h : G k n) : glInfiniteComponent (EisensteinSums.cS S h) = 1 ∧ ∀ v, gv v (EisensteinSums.cS S h) = if v ∈ S then gv v h else 1 := by
  have ex : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then gv v h else 1 :=
    hc.ex 1 _ ((hc.ae h).mono fun v hv => by split_ifs; exacts [hv, one_mem _])
  unfold EisensteinSums.cS
  rw [dif_pos ex]
  exact ex.choose_spec

theorem cS_j (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {u₀ : Pl k} (hu : u₀ ∈ S) (g : G k n) (x : GL (Fin n) (u₀.adicCompletion k)) :
    EisensteinSums.cS S (g * finitePlaceEmbedding u₀ x) = EisensteinSums.cS S g * finitePlaceEmbedding u₀ x := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (cS_spec hc S _).1, (cS_spec hc S _).1, (hc.jF u₀ x).1, one_mul]
  · rw [map_mul, (cS_spec hc S _).2, (cS_spec hc S _).2, map_mul]
    split_ifs with h
    · rfl
    · have : v ≠ u₀ := fun e => h (e ▸ hu)
      rw [(hc.jF u₀ x).2.2 v this, one_mul]

end GeneralLinearForms.Proofs₂.ConverseTestMeasure
