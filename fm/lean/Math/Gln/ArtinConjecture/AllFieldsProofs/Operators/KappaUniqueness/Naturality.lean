import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function Matrix Topology Filter IsLocalRing
namespace KappaUniqueness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) (a b : ℕ)
  [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [Algebra (Witt p) Λ] [Agree p Λ]
  {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] [Algebra (Witt p) Λ'] [Agree p Λ']
  {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem map_𝕀_le : E.𝕀 Λ ≤ (E'.𝕀 Λ').comap (Edge.map hφ j) := by
  show Ideal.map (algebraMap _ _) (E.I Λ) ≤ _
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]
  exact Ideal.mem_map_of_mem _ (hφ.I_le j hx)

theorem map_alg (r : Λ) : Edge.map hφ j (algebraMap Λ (E.𝔸 Λ) r) = algebraMap Λ' (E'.𝔸 Λ') (j r) := by
  have e1 : algebraMap Λ (E.𝔸 Λ) r = algebraMap (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (ArtinSoluble.Iwasawa Λ G) r) := rfl
  have e2 : algebraMap Λ' (E'.𝔸 Λ') (j r) = algebraMap (ArtinSoluble.Iwasawa Λ' G') (E'.𝔸 Λ') (algebraMap Λ' (ArtinSoluble.Iwasawa Λ' G') (j r)) := rfl
  rw [e1, e2, Edge.map_algebraMap]
  congr 1
  simp

omit [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] [IsAdicComplete (maximalIdeal Λ) Λ] [IsAdicComplete (maximalIdeal Λ') Λ'] in
theorem map_algebraMap_Z2 (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (z : Z2 p) :
    j (algebraMap (Z2 p) Λ z) = algebraMap (Z2 p) Λ' z := by
  rw [← WittRing.alg_alg (Λ := Λ), hj, WittRing.alg_alg]

theorem map_algebraMap_quadraticIntegers (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (z : Z2 p) :
    Edge.map hφ j (algebraMap (Z2 p) (E.𝔸 Λ) z) = algebraMap (Z2 p) (E'.𝔸 Λ') z := by
  rw [← alg_alg, map_alg, map_algebraMap_Z2 Λ j hj, alg_alg]

theorem map_smul (r : Λ) (x : E.𝔸 Λ) : Edge.map hφ j (r • x) = j r • Edge.map hφ j x := by
  rw [Algebra.smul_def, map_mul, map_alg, Algebra.smul_def]

theorem mu_map (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
    {N : ℕ} [NeZero N] {f : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (hs : support f ⊆ cpt K N) (α : Pole p (F.Idx N)) :
    Edge.map hφ j (mu F s S Λ f α) = mu F s S' Λ' (fun x => Edge.map hφ j (f x)) α := by
  simp only [mu]
  rw [map_adic ((isMeas F s N S Λ).dist α) hf _ (map_𝕀_le Λ hφ j)]
  refine adic_congr (hf.map _ (map_𝕀_le Λ hφ j)) fun U t => ?_
  refine meas_map F s S Λ S' hφ j hS (map_algebraMap_Z2 Λ j hj) (fun g hg => hS _ ?_) α
  have hg' : g ∈ support f := fun h0 => (t.3 hg) (by simp only [h0, map_zero])
  exact (hs hg').2

theorem support_ind₁ (N n : ℕ) [NeZero N] (t : Z2 p) : support (ind₁ (F := F) (E := E) (Λ := Λ) N n t) ⊆ cpt K N :=
  fun l hl => by
    by_contra h
    exact hl (if_neg fun k => h (slab_subset_cpt F N n t k))

theorem support_cy₂ (N n : ℕ) [NeZero N] (t : Z2 p) : support (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) N n t) ⊆ cpt K N :=
  fun l hl => by
    by_contra h
    exact hl (by simp only [cy₂]; rw [if_neg fun k => h (slab_subset_cpt F N n t k), mul_zero])

theorem map_testFunction (n : ℕ) (w : Z2 p × Z2 p) :
    (fun g => Edge.map hφ j (tf p F a b (E.𝔸 Λ) n w g)) = tf p F a b (E'.𝔸 Λ') n w := by
  funext g; simp only [tf]; split_ifs <;> simp

theorem map_ind₁ (N n : ℕ) [NeZero N] (t : Z2 p) :
    (fun l => Edge.map hφ j (ind₁ (F := F) (E := E) (Λ := Λ) N n t l)) = ind₁ (F := F) (E := E') (Λ := Λ') N n t := by
  funext l; simp only [ind₁]; split_ifs <;> simp

theorem map_cy₂ (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (N n : ℕ) [NeZero N] (t : Z2 p) :
    (fun l => Edge.map hφ j (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) N n t l)) = cy₂ (F := F) (E := E') (Λ := Λ') (a := a) N n t := by
  funext l; simp only [cy₂, map_mul, map_algebraMap_quadraticIntegers Λ hφ j hj]; split_ifs <;> simp

theorem map_scalarFactor (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (z : (Z2 p)ˣ) :
    Edge.map hφ j (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z) = cz (F := F) (E := E') (Λ := Λ') (a := a) (b := b) z := by
  simp only [cz, map_algebraMap_quadraticIntegers Λ hφ j hj]

theorem map_Gt (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
    (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) (z : (Z2 p)ˣ × (Z2 p)ˣ) :
    Edge.map hφ j (KappaTestFunction F s S Λ n w β z) = KappaTestFunction F s S' Λ' n w β z := by
  simp only [KappaTestFunction, map_mul, map_scalarFactor F a b Λ hφ j hj]
  rw [mu_map F s S Λ S' hφ j hS hj (isCont_ind₁ F Λ a n _) (support_ind₁ F Λ a n _),
    mu_map F s S Λ S' hφ j hS hj (isCont_cy₂ F Λ b n _) (support_cy₂ F a Λ b n _), map_ind₁ F Λ hφ j, map_cy₂ F a Λ hφ j hj]

variable {k : Type} [Field k] [NumberField k]

theorem map_main (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z)
    (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) {κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ}
    {κ' : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E'.𝔸 Λ'} (hκ : IsKappa F s a b S Λ κ) (hκ' : IsKappa F s a b S' Λ' κ') :
    (fun U => Edge.map hφ j (κ U)) = κ' := by
  refine kappa_eq_of_testFunctions F s a b S' Λ' Q hκ' (hκ.dist.map (Edge.map hφ j).toAddMonoidHom)
    (fun U hU => by simp only [hκ.junk U hU, map_zero]) fun n w β D hD => ?_
  have hG : (fun z : (Z2 p)ˣ × (Z2 p)ˣ => mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ =>
      cterm (tf p F a b (E.𝔸 Λ) n w) (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1) = KappaTestFunction F s S Λ n w β :=
    funext fun z => G_eq F s S Λ n w z β
  have h1 := hκ.eq β D hD _ (isCont_testFunction F _ n w) (radInv_testFunction F n w)
  rw [hG] at h1
  have h2 := h1.map (Weak.continuous_map hφ j)
  rw [map_adic hκ.dist (isCont_Gt F s a b S Λ n w β) _ (map_𝕀_le Λ hφ j)] at h2
  have e1 : (fun x => Edge.map hφ j (KappaTestFunction F s S Λ n w β x)) = KappaTestFunction F s S' Λ' n w β :=
    funext (map_Gt F s a b S Λ S' hφ j hS hj n w β)
  have e2 : (fun α => Edge.map hφ j (algebraMap (Witt p) Λ (D α) • mu F s S Λ (tf p F a b (E.𝔸 Λ) n w) α)) =
      fun α => algebraMap (Witt p) Λ' (D α) • mu F s S' Λ' (tf p F a b (E'.𝔸 Λ') n w) α := funext fun α => by
    rw [map_smul Λ hφ j, hj, mu_map F s S Λ S' hφ j hS hj (isCont_testFunction F _ n w) (support_testFunction_subset_cpt F n w), map_testFunction F a b Λ hφ j]
  rw [e1, e2] at h2
  exact h2

end KappaUniqueness
