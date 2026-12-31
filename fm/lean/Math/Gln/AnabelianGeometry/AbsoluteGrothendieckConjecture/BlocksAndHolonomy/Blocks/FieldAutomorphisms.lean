import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.SemilinearSymmetries

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h b : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ} (Q : Rg β r b)

theorem algebraMap_plane_field_injective : Function.Injective (algebraMap Q.k (LeafSeriesFractionField 1 CC)) := (algebraMap Q.k (LeafSeriesFractionField 1 CC)).injective

theorem tau_const₂ {γ : CC ≃+* CC} {u : CC} (hA : Adm (β 1) γ u) (a : CC) : Q.τ γ u (Q.cst a) = Q.cst (γ a) := by
  apply algebraMap_plane_field_injective Q
  rw [Q.τ_eq γ u hA _ _ (Q.cst_eq a), seriesTwist_C, Q.cst_eq]
  rfl

theorem tau_const_mul_s1 {γ : CC ≃+* CC} {u : CC} (hA : Adm (β 1) γ u) (a : CC) :
    Q.τ γ u (Q.cst a * Q.s1) = Q.cst (u * γ a) * Q.s1 := by
  rw [map_mul, tau_const₂ Q hA, mul_comm u, map_mul, mul_assoc]
  congr 1
  apply algebraMap_plane_field_injective Q
  rw [Q.τ_eq γ u hA _ _ Q.s1_eq, seriesTwist_X, map_mul, map_mul, Q.cst_eq, Q.s1_eq]
  rfl

def isometricAutOver (io : ℂ_[p] →+* CC) : Subgroup (RingAut CC) where
  carrier := {γ | (∀ a, ‖γ a‖ = ‖a‖) ∧ ∀ a, γ (io a) = io a}
  mul_mem' := by
    rintro γ γ' ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun a => (h1 _).trans (h3 a), fun a => (congrArg γ (h4 a)).trans (h2 a)⟩
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro γ ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a => γ.injective ?_⟩
    · rw [← h1]; exact congrArg norm (γ.apply_symm_apply a)
    · rw [h2]; exact γ.apply_symm_apply _

theorem fixed_by_isometric_aut_of_isSubquotientOf (hD : SimpleFactorDescent) (io : ℂ_[p] →+* CC)
    (hF : ∀ x : CC, (∀ γ : CC ≃+* CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (io a) = io a) → γ x = x) → ∃ a, x = io a)
    (hβ : ∀ a, ∃ c, β 1 a = io c) {tn : Q.k → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E} {ac : (Q.k ≃+* Q.k) → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E}
    (hA : Acts Q.E tn ac) {R : ℕ} (B : Matrix (Fin R) (Fin R) Q.k) (T : Matrix (Fin R) (Fin R) (PS 1 CC))
    (hB : ∀ i j, algebraMap Q.k (LeafSeriesFractionField 1 CC) (B i j) = -ik (res (T j i)))
    (hT : ∀ i j I, ∃ c, MvPowerSeries.coeff I (res (T i j)) = io c) (y : SimpleObjectsUpToShift Q.E)
    (hy : IsSubquotientOf Q.E (nb Q.E B) y ⊥ ⊤) (γ : CC ≃+* CC) (h1 : ∀ a, ‖γ a‖ = ‖a‖) (h2 : ∀ a, γ (io a) = io a) :
    ac (Q.τ γ 1) y = y := by
  have hAd : ∀ δ : isometricAutOver io, Adm (β 1) δ.1 1 := fun δ => ⟨δ.2.1, norm_one, Equiv.refl _, fun a => by
    obtain ⟨c, hc⟩ := hβ a
    rw [Equiv.refl_apply, hc, one_mul]
    exact (δ.2.2 c).symm⟩
  refine hD Q.k CC (isometricAutOver io) ℤ Q.E tn ac Q.cst (fun δ => δ.1) (fun δ => Q.τ δ.1 1) Q.co Q.der hA
    (fun δ => Q.τ_comm _ _ (hAd δ)) (fun δ δ' a => ?_) Q.const (fun δ c => tau_const₂ Q (hAd δ) c) Q.co_inj
    Q.co_cst (fun δ a i => Q.co_τ _ (hAd δ) a i) (fun P hP hc => ?_) R B (fun δ i j => ?_) y hy ⟨γ, h1, h2⟩
  · have := Q.τ_mul _ _ _ _ (hAd δ) (hAd δ')
    rw [map_one, one_mul] at this
    exact congrArg (fun e : Q.k ≃+* Q.k => e a) this
  · have hl : P ∈ Polynomial.lifts io := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨a, ha⟩ := hF (P.coeff n) fun δ k1 k2 => hc ⟨δ, k1, k2⟩ n
      exact ⟨a, ha.symm⟩
    obtain ⟨P0, rfl⟩ := (Polynomial.mem_lifts P).1 hl
    rw [Polynomial.natDegree_map] at hP
    obtain ⟨c, hc0⟩ := IsAlgClosed.exists_root P0 (Polynomial.natDegree_pos_iff_degree_pos.1 hP).ne'
    exact ⟨io c, hc0.map, fun δ => δ.2.2 c⟩
  · apply algebraMap_plane_field_injective Q
    have e1 : algebraMap Q.k (LeafSeriesFractionField 1 CC) (B i j) = ik (-res (T j i)) := by rw [hB, map_neg]
    rw [Q.τ_eq _ _ (hAd δ) _ _ e1, e1]
    congr 1
    ext I
    obtain ⟨c, hc⟩ := hT j i I
    rw [coeff_seriesTwist, map_neg, hc, map_neg, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    exact congrArg Neg.neg (δ.2.2 c)

theorem der_euler {m : ℕ} (w : Fin (m + 1) → ℤ) : Der (EulerDerivationFractionField w : LeafSeriesFractionField m CC → LeafSeriesFractionField m CC) := ⟨fractionEuler_add w, fractionEuler_mul w⟩

theorem leibniz_euler_ThK {m n : ℕ} (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) :
    Leib (EulerDerivationFractionField w : LeafSeriesFractionField m CC → LeafSeriesFractionField m CC) (ThK (CC := CC) w wt) := by
  refine ⟨fun v v' => funext fun k => ?_, fun a v => funext fun k => ?_⟩
  · simp only [ThK, Pi.add_apply, fractionEuler_add]; ring
  · simp only [ThK, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionEuler_mul]; ring

theorem sK_ne_zero : sK 1 CC ≠ 0 := toFraction_ne_zero (by
  intro h0
  simpa using congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0)

theorem ThK_mem_biSup {m n : ℕ} (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) {ι : Type}
    (W : ι → Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) (hW : ∀ x, ∀ g ∈ W x, ThK w wt g ∈ W x) (S : Set ι) :
    ∀ g ∈ ⨆ x ∈ S, W x, ThK w wt g ∈ ⨆ x ∈ S, W x := by
  intro g hg
  rw [iSup_subtype'] at hg ⊢
  induction hg using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hW _ _ hx)
  | zero =>
    have : ThK w wt (0 : Fin n → LeafSeriesFractionField m CC) = 0 := funext fun k => by simp [ThK, fractionEuler_zero]
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [(leibniz_euler_ThK w wt).1]; exact Submodule.add_mem _ hx hy

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
