import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Quotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.HorizontalSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Simplicity

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k}

theorem top_ne_bot_fin_fun_of_pos {t : ℕ} (ht : 0 < t) : (⊤ : Submodule k (Fin t → k)) ≠ ⊥ := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact top_ne_bot

theorem rank_pos_of_occurs {R : ℕ} {B : Matrix (Fin R) (Fin R) k} {y : SimpleObjectsUpToShift E} (h : IsSubquotientOf E (nb E B) y ⊥ ⊤) : 0 < R := by
  obtain ⟨S, A, π, -, -, -, hm, -, -⟩ := h
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact absurd (by rw [← hm, Subsingleton.elim A ⊥, Submodule.map_bot]) (top_ne_bot_fin_fun_of_pos (k := k) S.pos)
  · exact hR

theorem eq_class_of_occurs_simple (hE : Der E) {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hA : Acts E tn ac)
    (S0 : Sm E) {y : SimpleObjectsUpToShift E} (h : IsSubquotientOf E (nb E S0.B) y ⊥ ⊤) : y = S0.cl := by
  obtain ⟨S, A, π, rfl, -, hst, hm, hπ, -⟩ := h
  have hA1 : A = ⊤ := (S0.simple A hst).resolve_left fun h0 =>
    top_ne_bot_fin_fun_of_pos (k := k) S.pos (by rw [← hm, h0, Submodule.map_bot])
  subst hA1
  have hr : LinearMap.range π = ⊤ := by rw [← Submodule.map_top, hm]
  have hk : LinearMap.ker π = ⊥ := by
    refine (S0.simple (LinearMap.ker π) fun v hv => ?_).resolve_right fun h0 => ?_
    · rw [LinearMap.mem_ker] at hv ⊢
      rw [hπ v Submodule.mem_top, hv, connection_zero hE]
    · rw [LinearMap.ker_eq_top] at h0
      exact top_ne_bot_fin_fun_of_pos (k := k) S.pos (by rw [← hr, h0, LinearMap.range_zero])
  have h1 := hA.twist_spec₂ S0 S 0
    (LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩) (fun v => by
      rw [zero_smul, add_zero]
      exact (hπ v Submodule.mem_top).symm)
  rw [h1, hA.additiveActionZero]

def vectorMapAddEquiv (σ : k ≃+* k) (t : ℕ) : (Fin t → k) ≃+ (Fin t → k) where
  toFun := vectorMap σ
  invFun := vectorMap σ.symm
  left_inv := vectorMap_symm_vectorMap σ
  right_inv := vectorMap_vectorMap_symm σ
  map_add' := vectorMap_add σ

theorem isSubquotientOf_bot_top_of_intertwining [CharZero k] (hP : SubquotientTransport) (hE : Der E) {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E}
    {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hA : Acts E tn ac) {R n : ℕ} (B : Matrix (Fin R) (Fin R) k)
    (M : Matrix (Fin n) (Fin n) k) (f : (Fin R → k) →ₗ[k] (Fin n → k)) (U' U : Submodule k (Fin R → k))
    (h1 : ∀ v ∈ U, f v = 0 → v ∈ U') (h2 : ∀ v ∈ U, f (nb E B v) = nb E M (f v)) {y : SimpleObjectsUpToShift E}
    (h : IsSubquotientOf E (nb E B) y U' U) : IsSubquotientOf E (nb E M) y ⊥ ⊤ := by
  have h3 := (hP k E tn ac _ _ (nb E B) (nb E M) hE hA (leib_nb_of_der hE B) (leib_nb_of_der hE M)).1 f.toAddMonoidHom
    (RingEquiv.refl k) 0 0 y U' U ⊥ ⊤ (fun _ => rfl) (fun a v _ => f.map_smul a v)
    (st_bot (connection_zero hE M)) bot_le (fun _ _ => Submodule.mem_top)
    (fun v hv h0 => h1 v hv ((Submodule.mem_bot k).mp h0))
    (fun v hv => by simp [h2 v hv]) h
  rwa [hA.ac_one, hA.additiveActionZero] at h3

theorem simpleFactorDescent_of_subquotientTransport (hO : SubquotientProperties) (hP : SubquotientTransport) : SimpleFactorDescent := by
  intro k C Γ I _ _ _ _ E tn ac cst g τ co hE hA hc hm hcs hcg hi hco hcτ hroot R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    intro B hB y hy γ
    by_cases hirr : ∀ W : Submodule k (Fin R → k), IsStableSubmodule₈ (nb E B) W → isGroupStableSubspace τ W → W = ⊥ ∨ W = ⊤
    · have hR := rank_pos_of_occurs hy
      have hsc : ∀ P, isHorizontalMatrix E B P → ∃ x : k, ∀ v, P.mulVec v = x • v := by
        intro P hPz
        obtain ⟨n, a, Q, hQ, hQf, rfl⟩ := horizontal_eq_sum_fixed_horizontal hE hc cst g hcs co hi hco hcτ hB hPz
        choose x hx using fun l => fixed_horizontal_matrix_is_scalar hE cst g hcs hcg hroot hR hirr (hQ l) (hQf l)
        refine ⟨∑ l, a l * x l, fun v => ?_⟩
        rw [sum_smul_matrix_mulVec, Finset.sum_smul]
        exact Finset.sum_congr rfl fun l _ => by rw [hx, smul_smul]
      let S0 : Sm E := ⟨R, B, hR, stable_eq_bot_or_top_of_horizontal_scalar hE hc hm hB hirr hsc⟩
      rw [eq_class_of_occurs_simple hE hA S0 hy]
      exact (hA.ac_spec S0 S0 (τ γ) (vectorMapAddEquiv (τ γ) R) (hc γ) (vectorMap_smul (τ γ))
        (connection_vectorMap (hc γ) (hB γ))).symm
    · push Not at hirr
      obtain ⟨W, hS, hG, hb, ht⟩ := hirr
      rcases (hO k E _ (nb E B) hE (leib_nb_of_der hE B)).1 y ⊥ W ⊤ hS hy with h | h
      · obtain ⟨n, M, f, hn, hM, h1, h2⟩ := exists_fixed_matrix_of_stable_subspace hE hc B hB W hG ht
        exact ih n hn M hM y (isSubquotientOf_bot_top_of_intertwining hP hE hA B M f ⊥ W
          (fun v hv h0 => (Submodule.mem_bot k).mpr (h1 v hv h0)) h2 h) γ
      · obtain ⟨n, M, f, hn, hM, h1, h2⟩ := exists_fixed_matrix_of_stable_quotient hE hc B hB W hS hG hb
        exact ih n hn M hM y (isSubquotientOf_bot_top_of_intertwining hP hE hA B M f W ⊤ (fun v _ => h1 v) (fun v _ => h2 v) h) γ

end
end AbsoluteGrothendieck.HolonomyTower.Desc
