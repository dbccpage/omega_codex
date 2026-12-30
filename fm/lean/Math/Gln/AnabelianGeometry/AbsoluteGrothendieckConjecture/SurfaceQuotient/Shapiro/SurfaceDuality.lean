import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.Naturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Alg
variable {R : Type} [CommRing R] {g : ℕ}

theorem cup_product_operator_eq_self_genus_zero (u : Gen g 0 → Rˣ) (w : Gen g 0 → R) : UnderlyingCochain u w = w := by
  funext j
  rcases j with i | i | c
  · simp [UnderlyingCochain, jd]
  · simp [UnderlyingCochain, jd]
  · exact c.elim0

theorem sh_relativeCochain {V : Type} (s : Gen g 0 → V) (φ : V → R) (m : Fin 0 → R) : relativeCochain s φ m = φ ∘ s := by
  funext j
  rcases j with i | i | c
  · rfl
  · rfl
  · exact c.elim0

theorem coboundary_eq_boundary_inv (u : Gen g 0 → Rˣ) : cb u = bd u⁻¹ := by
  rw [← (cup_product_operator_eq_self_genus_zero u (cb u))]
  funext j
  rcases j with i | i | c
  · simp [UnderlyingCochain, jd, cb]
  · simp [UnderlyingCochain, jd, cb]
  · exact c.elim0

theorem dualityMatrix_mulVec_gram_mulVec {u : Gen g 0 → Rˣ} (hu : surfaceRelator₄ u = 1) (w : Gen g 0 → R) : ChainToCochainMatrix u *ᵥ (CupProductMatrix u *ᵥ w) = w := by
  rw [(compactSupportCohomologyCone_holds R g 0 u hu).2.2.2.2.1, cup_product_operator_eq_self_genus_zero]

theorem gram_mulVec_dualityMatrix_mulVec {u : Gen g 0 → Rˣ} (hu : surfaceRelator₄ u = 1) (k : Gen g 0 → R) : CupProductMatrix u *ᵥ (ChainToCochainMatrix u *ᵥ k) = k := by
  obtain ⟨w, rfl⟩ := (compactSupportCohomologyCone_holds R g 0 u hu).1.2 k
  rw [dualityMatrix_mulVec_gram_mulVec hu]

theorem sh_skew {u : Gen g 0 → Rˣ} (hu : surfaceRelator₄ u = 1) {h : Gen g 0 → R} (hh : bd u ⬝ᵥ h = 0) (h' : Gen g 0 → R) :
    h' ⬝ᵥ (ChainToCochainMatrix u *ᵥ h) = -(h ⬝ᵥ (ChainToCochainMatrix u⁻¹ *ᵥ h')) := by
  have e := (openSubgroupFormulation_holds₃ R g 0 u hu).2.2.2.2.2.2.2.1 h h'
  rw [hh, zero_mul, neg_zero] at e
  exact eq_neg_of_add_eq_zero_left e
end Alg

variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {s : Gen g 0 → V}
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] {ψ : V →* Rˣ}

theorem sh_rel (hs : Pres p s) (ψ : V →* Rˣ) : surfaceRelator₄ (ψ ∘ s) = 1 := by
  rw [W71.Du.map_relG, hs.1, map_one]

theorem sh_cyc (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R)) {y : V} {k : Gen g 0 → R}
    (hk : ∀ φ, IsCoc ψ φ → φ y = (φ ∘ s) ⬝ᵥ k) (hy : ψ y = 1) : bd (ψ ∘ s) ⬝ᵥ k = 0 := by
  have := hR.2.1
  have e := hk _ (DualityTheorem.as_cob ψ hψ)
  simp only [hy, Units.val_one, sub_self] at e
  exact e.symm

theorem exists_cocycle_of_cycle (hP : ProP p V) (hs : Pres p s) (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R))
    {k : Gen g 0 → R} (hk : bd (ψ ∘ s) ⬝ᵥ k = 0) : ∃ β, IsCoc ψ⁻¹ β ∧ β ∘ s = ChainToCochainMatrix (ψ ∘ s) *ᵥ k := by
  have h1 := (((compactSupportCohomologyCone_holds R g 0 _ (sh_rel hs ψ)).2.2.2.2.2.1 (ChainToCochainMatrix (ψ ∘ s) *ᵥ k)).1 ⟨k, hk, rfl⟩).1
  exact ((cuspGroupConditionsImply_holds p V g 0 s hP hs R hR ψ⁻¹ (DualityTheorem.as_cont_inv ψ hψ)).2 _ h1).exists

theorem cycle_of_cocycle (hP : ProP p V) (hs : Pres p s) (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R))
    {β : V → R} (hβ : IsCoc ψ⁻¹ β) : bd (ψ ∘ s) ⬝ᵥ (CupProductMatrix (ψ ∘ s) *ᵥ (β ∘ s)) = 0 := by
  rw [(compactSupportCohomologyCone_holds R g 0 _ (sh_rel hs ψ)).2.2.2.1, cup_product_operator_eq_self_genus_zero, neg_eq_zero]
  exact (cuspGroupConditionsImply_holds p V g 0 s hP hs R hR ψ⁻¹ (DualityTheorem.as_cont_inv ψ hψ)).1 β hβ

theorem sh_cob (hP : ProP p V) (hs : Pres p s) (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R))
    {φ : V → R} (hφ : IsCoc ψ φ) : (φ ∘ s) ⬝ᵥ (CupProductMatrix (ψ ∘ s) *ᵥ bd (ψ ∘ s)⁻¹) = 0 := by
  rw [← coboundary_eq_boundary_inv, (compactSupportCohomologyCone_holds R g 0 _ (sh_rel hs ψ)).2.1, ← (openSubgroupFormulation_holds₃ R g 0 _ (sh_rel hs ψ)).1]
  exact (cuspGroupConditionsImply_holds p V g 0 s hP hs R hR ψ hψ).1 φ hφ

theorem cocycle_pairing_eq_degree_smul (hP : ProP p V) (hs : Pres p s) (hR : IsCoef p R) (hψ : Continuous fun v : V => (ψ v : R))
    {g' : ℕ} {s' : Gen g' 0 → V} (hs' : surfaceRelator₄ s' = 1) {d : ℤ_[p]}
    (hd : ∀ l l' : V → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p s' l l' = d * omG p s l l')
    {φ β : V → R} (hφ : IsCoc ψ φ) (hβ : IsCoc ψ⁻¹ β) :
    (φ ∘ s') ⬝ᵥ (CupProductMatrix (ψ ∘ s') *ᵥ (β ∘ s')) = d • ((φ ∘ s) ⬝ᵥ (CupProductMatrix (ψ ∘ s) *ᵥ (β ∘ s))) := by
  have hO : Over p s s' d Fin.elim0 Fin.elim0 Fin.elim0 :=
    ⟨hs', ⟨Fin.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩, fun c => c.elim0, fun _ => hd⟩
  have e := (cupProductMulDegree_holds p V g 0 g' 0 s s' d _ _ _ hP hs hO R hR ψ hψ φ β Fin.elim0 Fin.elim0 hφ hβ
    (by rw [cup_product_operator_eq_self_genus_zero, sh_relativeCochain]) (fun c => c.elim0)).2
  have hu' : surfaceRelator₄ (ψ ∘ s') = 1 := by rw [W71.Du.map_relG, hs', map_one]
  rw [sh_relativeCochain, sh_relativeCochain, (openSubgroupFormulation_holds₃ R g' 0 _ hu').2.2.2.1, (openSubgroupFormulation_holds₃ R g 0 _ (sh_rel hs ψ)).2.2.2.1] at e
  exact e

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
