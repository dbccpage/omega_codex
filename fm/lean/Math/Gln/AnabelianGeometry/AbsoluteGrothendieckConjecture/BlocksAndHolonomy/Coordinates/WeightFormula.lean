import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Coordinates.WeightAdditivity

namespace AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m n : ℕ}

open Classical in
theorem nu_top_eq (wt : Fin n → ℤ) (b : ℤ) :
    nu (CC := CC) (m := m) wt b ⊤ = (Finset.univ.filter fun k => wt k = b).card := by
  have h1 : constantTermFibre (⊤ : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) = ⊤ :=
    eq_top_iff.mpr fun v _ => ⟨fun k => C (v k), trivial, by funext k; simp⟩
  rw [nu_eq_finrank_map_constantTermFibre, h1, Submodule.map_top]
  have h2 : (crP wt b : (Fin n → CC) →ₗ[CC] _) = (Matrix.diagonal fun k => if wt k = b then (1 : CC) else 0).mulVecLin := by
    refine LinearMap.ext fun v => funext fun k => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    change (if wt k = b then v k else 0) = _
    split_ifs <;> simp
  rw [h2]
  change Matrix.rank _ = _
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  ext k; simp

theorem nu_bot_eq (wt : Fin n → ℤ) (b : ℤ) : nu (CC := CC) (m := m) wt b ⊥ = 0 := by
  have h1 : constantTermFibre (⊥ : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    funext k
    have : a k = 0 := toFraction_injective₂ (by simpa using congrFun ((Submodule.mem_bot _).mp ha) k)
    simp [this]
  rw [nu_eq_finrank_map_constantTermFibre, h1, Submodule.map_bot, finrank_bot]

theorem nu_eq_of_intertwining [CharZero CC] (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) (b : ℤ) (γ : CC ≃+* CC) (u : Fin (m + 1) → CC)
    (γK : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC) (a : Fin (m + 1) → CC) (G : (Fin n → LeafSeriesFractionField m CC) ≃+ (Fin n → LeafSeriesFractionField m CC))
    (W W' : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) (hγ : ∀ g, γK (ik g) = ik (tw (γ : CC →+* CC) u g))
    (hs : ∀ (x : LeafSeriesFractionField m CC) g, G (x • g) = γK x • G g) (hi : ∀ g, Int (G g) ↔ Int g)
    (hT : ∀ g, ThK w wt (G g) = G (ThK w wt g) + (ik (∑ i, C (a i) * X i) : LeafSeriesFractionField m CC) • G g)
    (hW : ∀ g, G g ∈ W' ↔ g ∈ W) : nu wt b W' = nu wt b W := by
  choose J hJ using fun l => (hi _).mpr (int_pi_single_one (CC := CC) (m := m) (n := n) l)
  have hc : ∀ f : PS m CC, constantCoeff (tw (γ : CC →+* CC) u f) = γ (constantCoeff f) := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesTwist]; simp
  have h1 : ∀ x : Fin n → PS m CC, G (crI x) = crI fun k => ∑ l, tw (γ : CC →+* CC) u (x l) * J l k := by
    intro x
    rw [crI_eq_sum_ik_smul_single x, map_sum]
    funext k
    simp only [hs, hγ, hJ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, toFractionVector_apply]
  have hJw : ∀ l k, wt k ≠ wt l → constantCoeff (J l k) = 0 := by
    intro l k hne
    have h2 : ThK w wt (Pi.single l 1 : Fin n → LeafSeriesFractionField m CC) = (wt l : LeafSeriesFractionField m CC) • Pi.single l 1 := by
      funext j
      by_cases h : j = l
      · subst h; simp [ThK, fractionEuler_one]
      · simp [ThK, h, fractionEuler_zero]
    have h3 := hT (Pi.single l 1)
    rw [h2, hs, show G (Pi.single l 1) = crI (J l) from funext (hJ l), thK_toFractionVector, map_intCast] at h3
    have h4 : WeightedEulerOperator w (J l k) + (wt k : PS m CC) * J l k = (wt l : PS m CC) * J l k + (∑ i, C (a i) * X i) * J l k :=
      toFraction_injective₂ (by simpa using congrFun h3 k)
    have h5 := congrArg constantCoeff h4
    simp [constantCoeff_euler_eq_zero₃] at h5
    exact h5.resolve_left hne
  let Lm : (Fin n → CC) →ₗ[CC] (Fin n → CC) := (Matrix.of fun k l => constantCoeff (J l k)).mulVecLin
  let φ : (Fin n → CC) →+ (Fin n → CC) := Lm.toAddMonoidHom.comp (AddMonoidHom.compLeft (γ : CC →+ CC) (Fin n))
  have hφ : ∀ v k, φ v k = ∑ l, γ (v l) * constantCoeff (J l k) := fun v k => by
    simp [φ, Lm, Matrix.mulVec, dotProduct, mul_comm]
  have h6 : ∀ x : Fin n → PS m CC, (crC fun k => ∑ l, tw (γ : CC →+* CC) u (x l) * J l k) = φ (crC x) := by
    intro x; funext k; simp [hφ, hc]
  have h7 : ∀ x' : Fin n → PS m CC, ∃ x : Fin n → PS m CC, G (crI x) = crI x' ∧ φ (crC x) = crC x' := by
    intro x'
    obtain ⟨g, hg⟩ := G.surjective (crI x')
    choose x hx using (hi g).mp (hg ▸ fun k => ⟨x' k, rfl⟩)
    obtain rfl : g = crI x := funext hx
    refine ⟨x, hg, ?_⟩
    rw [← h6]
    rw [h1] at hg
    congr 1
    funext k
    exact toFraction_injective₂ (congrFun hg k)
  have hinj : Function.Injective φ := by
    have : Function.Surjective Lm := fun v => by
      obtain ⟨x, -, hx⟩ := h7 fun k => C (v k)
      exact ⟨_, hx.trans (by funext k; simp)⟩
    exact (LinearMap.injective_iff_surjective.mpr this).comp fun v v' h => funext fun k => γ.injective (congrFun h k)
  have hP : ∀ v, φ (crP wt b v) = crP wt b (φ v) := by
    intro v
    funext k
    change _ = if wt k = b then φ v k else 0
    rw [hφ, hφ]
    change ∑ l, γ (if wt l = b then v l else 0) * _ = _
    split_ifs with h
    · refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h'
      · rfl
      · rw [hJw l k (by rw [h]; exact Ne.symm h')]; simp
    · refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h'
      · rw [hJw l k (by rw [h']; exact h)]; simp
      · simp
  have hm : ∀ v ∈ (constantTermFibre W).map (crP wt b), φ v ∈ (constantTermFibre W').map (crP wt b) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, h1 x ▸ (hW _).mpr hx, h6 x⟩, (hP _).symm⟩
  let j : (constantTermFibre W).map (crP wt b) →+ (constantTermFibre W').map (crP wt b) :=
    { toFun := fun v => ⟨φ v, hm v v.2⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun v v' => Subtype.ext (map_add φ _ _) }
  have hj : Function.Bijective j := by
    refine ⟨fun v v' h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, _, ⟨x', hx', rfl⟩, rfl⟩
    obtain ⟨x, h8, h9⟩ := h7 x'
    exact ⟨⟨_, _, ⟨x, (hW _).mp (h8 ▸ hx'), rfl⟩, rfl⟩, Subtype.ext ((hP _).trans (by rw [h9]))⟩
  rw [nu_eq_finrank_map_constantTermFibre, nu_eq_finrank_map_constantTermFibre]
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv γ (AddEquiv.ofBijective j hj) γ.bijective fun r v => Subtype.ext (by
    funext k
    change φ (r • (v : Fin n → CC)) k = γ r * φ v k
    simp [hφ, Finset.mul_sum, mul_assoc])]

theorem weightNumberNu_holds : WeightNumberNu := fun _ _ _ _ _ w wt b =>
  ⟨nu_top_eq wt b, nu_bot_eq wt b, fun W1 W2 W3 h1 h2 _ c1 _ s1 _ => nu_sup_eq_add_of_isCompl w wt b W1 W2 W3 h1 h2 c1 s1, nu_eq_of_intertwining w wt b⟩

end
end AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
