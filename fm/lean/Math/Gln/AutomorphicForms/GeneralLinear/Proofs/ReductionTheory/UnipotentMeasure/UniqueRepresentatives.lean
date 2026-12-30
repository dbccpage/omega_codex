import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ColumnDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentUniqueRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section glob
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n l : ℕ}

theorem hrc (hm : St_mat) (ζ : Fin l → k) :
    rat (RankinSelbergDefinitions.col l ζ : GL (Fin n) k) = RankinSelbergDefinitions.col l (algebraMap k (Ad k) ∘ ζ) :=
  ((hm k n).map (Ad k) (algebraMap k (Ad k))).1 l ζ

theorem columnUnipotent_rational (hm : St_mat) {p : ℕ} {δ : GL (Fin n) k} (h : IsUnipotentTrivialColumns₂ p δ) : IsUnipotentTrivialColumns₂ p (rat δ) :=
  (((hm k n).map (Ad k) (algebraMap k (Ad k))).2.2.2 δ).2.2.2 p h

theorem uniq (hsa : AdelicAnalysis.St_sa) (hm : St_mat) (hl : l < n) {ν : Measure (G k n)} {B : Set (G k n)} (hZ : UnipotentHaarMeasureProperties (l + 1) ν B)
    (g : G k n) (hg : g ∈ columnStepDomain l B) (δ : GL (Fin n) k) (hδ : IsUnipotentTrivialColumns₂ l δ) (h2 : rat δ * g ∈ columnStepDomain l B) : δ = 1 := by
  have A := hm (Ad k) n
  have Ak := hm k n
  obtain ⟨x1, hx1, y1, hy1, rfl⟩ := hg
  obtain ⟨x2, hx2, y2, hy2, e⟩ := h2
  obtain ⟨ζ, δ', hδ', rfl⟩ := Ak.zc l δ hδ
  have hz1 := hZ.zB y1 hy1
  have hYz : IsUnipotentTrivialColumns₂ (l + 1) (rat δ' * (RankinSelbergDefinitions.col l (algebraMap k (Ad k) ∘ ζ) * y1 * (RankinSelbergDefinitions.col l (algebraMap k (Ad k) ∘ ζ))⁻¹)) :=
    (A.zs (l + 1)).2.1 _ _ (columnUnipotent_rational hm hδ') (conj A _ hz1)
  have e' : rat δ' * (RankinSelbergDefinitions.col l (algebraMap k (Ad k) ∘ ζ) * y1 * (RankinSelbergDefinitions.col l (algebraMap k (Ad k) ∘ ζ))⁻¹) *
      RankinSelbergDefinitions.col l ((algebraMap k (Ad k) ∘ ζ) + x1) = y2 * RankinSelbergDefinitions.col l x2 := by
    rw [← e, map_mul, hrc hm, mul_assoc, ← dec A, mul_assoc, mul_assoc]
  obtain ⟨hx, hY⟩ := dec_uniq A hl hYz (hZ.zB y2 hy2) e'
  have hζ : ζ = 0 := by
    funext i
    have u := (hsa k).1 (x1 i)
    refine (u.unique (y₁ := 0) (y₂ := ζ i) ?_ ?_).symm
    · rw [map_zero, zero_add]; exact hx1 i (Set.mem_univ _)
    · have := hx2 i (Set.mem_univ _); rw [← hx] at this; exact this
  subst hζ
  rw [show algebraMap k (Ad k) ∘ (0 : Fin l → k) = 0 from funext fun _ => map_zero _, col_zero A, one_mul, inv_one,
    mul_one] at hY
  obtain ⟨γ, -, hu⟩ := hZ.uq y1 hz1
  have a := hu ⟨δ', hδ'⟩ (by show rat δ' * y1 ∈ B; rw [hY]; exact hy2)
  have b := hu ⟨1, (Ak.zs (l + 1)).1⟩ (by show rat 1 * y1 ∈ B; rw [map_one, one_mul]; exact hy1)
  have : δ' = 1 := congrArg Subtype.val (a.trans b.symm)
  rw [this, col_zero Ak, one_mul]

end glob

theorem main : AdelicAnalysis.St_sa → St_mat → ColumnStepFundamentalDomain := by
  intro hsa hm k _ _ _ n l ν B hl hZ y hy
  have A := hm (Ad k) n
  have Ak := hm k n
  obtain ⟨γ0, h0⟩ : ∃ γ0 : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ}, rat γ0.1 * y ∈ columnStepDomain l B := by
    obtain ⟨x, y', hy', rfl⟩ := A.zc l y hy
    have hξ : ∀ i, algebraMap k (Ad k) ((hsa k).1 (x i)).exists.choose + x i ∈ D0 k :=
      fun i => ((hsa k).1 (x i)).exists.choose_spec
    obtain ⟨γ', hγ', -⟩ := hZ.uq _ (conj A (algebraMap k (Ad k) ∘ fun i => ((hsa k).1 (x i)).exists.choose) hy')
    refine ⟨⟨γ'.1 * RankinSelbergDefinitions.col l (fun i => ((hsa k).1 (x i)).exists.choose),
      (Ak.zs l).2.1 _ _ (columnUnipotent_of_columnUnipotent_succ Ak γ'.2) (Ak.col l _ 0).1⟩, ?_⟩
    refine ⟨(algebraMap k (Ad k) ∘ fun i => ((hsa k).1 (x i)).exists.choose) + x, fun i _ => hξ i, _, hγ', ?_⟩
    show rat (γ'.1 * RankinSelbergDefinitions.col l _) * (y' * RankinSelbergDefinitions.col l x) = _
    rw [map_mul, hrc hm, mul_assoc (rat γ'.1), ← mul_assoc (RankinSelbergDefinitions.col l _), dec A, ← mul_assoc]
  refine ⟨γ0, h0, fun γ2 h2 => Subtype.ext ?_⟩
  have hd : IsUnipotentTrivialColumns₂ l (γ2.1 * γ0.1⁻¹) := (Ak.zs l).2.1 _ _ γ2.2 ((Ak.zs l).2.2 _ γ0.2)
  have := uniq hsa hm hl hZ _ h0 _ hd (by
    rw [map_mul, mul_assoc, ← mul_assoc (rat γ0.1⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]; exact h2)
  exact mul_inv_eq_one.1 this

end GeneralLinearForms.Proofs₂.UnipotentUniqueRepresentatives
