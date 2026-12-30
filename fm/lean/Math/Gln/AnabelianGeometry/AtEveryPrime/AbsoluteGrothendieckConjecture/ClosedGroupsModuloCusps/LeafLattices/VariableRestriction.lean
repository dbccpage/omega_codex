import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.VariableRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables AbsoluteGrothendieck.ClosedSurfaceClasses.S Filter
  Topology

noncomputable section
open AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m m' : ℕ}
  (e : Fin (m + 1) ↪ Fin (m' + 1)) [IsUltrametricDist CC] [CharZero CC] {r : Fin (m' + 1) → ℝ}

theorem lfW_acts_of_more_variables_atEveryPrime (M : DatAtEveryPrime p) (lam ζ : Fin M.h → ℂ_[p]) (io : ℂ_[p] →+* CC) {β : Fin (m' + 1) → (Fin M.h → ℤ_[p]) → CC}
    (w : Fin (m' + 1) → ℤ) (h0 : e 0 = 0) (hβ : ∀ i, i ∉ Set.range e → β i = 0) (hr : ∀ i, 0 ≤ r i)
    {a : Fin m' → ℕ∞} (ha : ∀ i, a i = ⊤ → i.succ ∉ Set.range e) {Γ : Finset CC} {μ : ℝ}
    (H : ∃ K0 : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (ψ : Fin M.R → LeafSeriesFractionField m' CC) (K : ℝ), PLe Γ μ P B →
      ψ ∈ (lfWAtEveryPrime M lam ζ io β w).W1 →
      (∀ i, ∃ f g : PS m' CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ ψ i * ik g = ik f) →
      (lfWAtEveryPrime M lam ζ io β w).Bd r ψ K →
      (lfWAtEveryPrime M lam ζ io β w).Bd r ((lfWAtEveryPrime M lam ζ io β w).pol P ψ) (K0 * B * K)) :
    (lfWAtEveryPrime M lam ζ io (fun i => β (e i)) fun i => w (e i)).Acts (fun i => r (e i)) Γ μ := by
  obtain ⟨K0, H⟩ := H
  set L := lfWAtEveryPrime M lam ζ io (fun i => β (e i)) fun i => w (e i) with hL
  set L' := lfWAtEveryPrime M lam ζ io β w with hL'
  have hd : ∀ i, renameFractionFieldHom e (L.dK i) = L'.dK i := fun i =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (rename_leafRestriction e io β hβ _))
  have hT : ∀ i j, renameFractionFieldHom e (ik (L.T i j)) = ik (L'.T i j) := fun i j =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (by
      simp only [hL, hL', lfWAtEveryPrime, DatAtEveryPrime.lfF, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, map_add,
        apply_ite (rename (R := CC) e), map_zero, rename_leafRestriction e io β hβ]))
  have hρ : ∀ k j, renameFractionFieldHom e (ik (L.ρ k j)) = ik (L'.ρ k j) := fun i j =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (rename_leafRestriction e io β hβ _))
  have hB : ∀ ψ K, L'.Bd r (fun i => renameFractionFieldHom e (ψ i)) K ↔ L.Bd (fun i => r (e i)) ψ K := fun ψ K =>
    forall₂_congr fun i j => by
      rw [← hd, ← hd, ← map_mul, ← map_mul, ← map_sub]; exact normLe_renameFractionFieldHom_iff e h0 hβ hr _ K
  have hna : ∀ ψ, L'.na (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.na ψ i) := fun ψ => by
    funext i
    simp only [LeafModule₂.na, LeafModule₂.LeafThetaConnection, Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_sum, map_inv₀, renameFractionFieldHom_sK e h0, hT]
    congr 2
    exact (renameFractionFieldHom_euler e w _).symm
  have hit : ∀ k ψ, L'.na^[k] (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.na^[k] ψ i) := fun k => by
    induction k with
    | zero => intro ψ; rfl
    | succ k ih => intro ψ; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hna, ih]
  have polarization_condition : ∀ P ψ, L'.pol P (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.pol P ψ i) := fun P ψ => by
    funext i
    simp only [LeafModule₂.pol, Polynomial.sum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      renameFractionFieldHom_algebraMap, rename_C, hit]
  refine ⟨K0, fun P B ψ K hP hψ hb => ?_⟩
  rw [← hB, ← polarization_condition]
  refine H P B _ K hP ((mem_W1 _ _).2 fun k => ?_) (fun i => ?_) ((hB ψ K).2 hb)
  · have := congrArg (renameFractionFieldHom e) ((mem_W1 _ _).1 hψ k)
    simpa only [map_sum, map_mul, hρ, map_zero] using this
  · obtain ⟨f, s, hs, hf⟩ := exists_ne_zero_mul_eq_of_fractionField (ψ i)
    exact ⟨rename e f, rename e s, specialize_rename e ha f, specialize_rename e ha s, rename_series_ne_zero e hs,
      by rw [← renameFractionFieldHom_algebraMap, ← map_mul, hf, renameFractionFieldHom_algebraMap]⟩

end

theorem lfW_acts_cons_radii_atEveryPrime {p : ℕ} [Fact p.Prime] {m m2 : ℕ} (Z : LeafData₂AtEveryPrime p (m + m2)) (lam ζ : Fin Z.M.h → ℂ_[p])
    (b : Fin m → Fin Z.M.h → ℂ_[p])
    (b2 : Fin m2 → Fin Z.M.h → ℂ_[p]) (w : Fin m → ℤ) (w2 : Fin m2 → ℤ) (hb : Z.b = Fin.append b b2)
    (hw : Z.w = Fin.append w w2) (a0 : Fin m → ℕ) (n : ℕ) (Γ : Finset Z.G.CC) (μ : ℝ)
    (H : ActsAcAtEveryPrime Z lam ζ (Fin.append (fun i => (a0 i : ℕ∞)) fun _ => ⊤) n Γ μ) :
    (lfWAtEveryPrime Z.M lam ζ Z.G.io (Z.M.bt Z.G Z.c b) (Fin.cons 1 w)).Acts
      (Fin.cons ((p : ℝ) ^ n * Z.R) fun i => Z.δ (Fin.castAdd m2 i) * ((p : ℝ) ^ (n - a0 i) * Z.R)) Γ μ := by
  have h := lfW_acts_of_more_variables_atEveryPrime (firstVariablesEmbedding m m2) Z.M lam ζ Z.G.io
    (β := zb (Fin.append (fun i => (a0 i : ℕ∞)) fun _ => ⊤) Z.β) Z.B.wt
    (firstVariablesEmbedding_zero m m2) (fun i hi => ?_) (leaf_radius_nonneg_atEveryPrime Z n _) (fun i hi => ?_) H
  · convert h using 2
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [zb, LeafData₂AtEveryPrime.β, DatAtEveryPrime.bt, hb]
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [LatticeWithFormBasis.wt, Z.hw, hw]
    · rename_i i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [rd]
  · revert hi
    refine Fin.cases (fun hi => absurd ⟨0, rfl⟩ hi) (fun i => ?_) i
    refine Fin.addCases (fun i hi => absurd ⟨i.succ, rfl⟩ hi) (fun i _ => ?_) i
    simp [zb]
  · revert hi
    refine Fin.addCases (fun i hi => ?_) (fun i _ => natAdd_succ_not_mem_range_firstVariablesEmbedding m m2 i) i
    simp at hi

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
