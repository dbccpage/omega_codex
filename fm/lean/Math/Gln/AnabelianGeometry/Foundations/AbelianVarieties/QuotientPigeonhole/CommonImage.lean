import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GenericRatios

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem infinitelyManyLevelsSameImage_of (hFw : LevelImagesFinitelyManyEquations) (hPicZeroTorsionFree : GenericRatiosFree) (hSig : FreeFamiliesConjugate) (hGen : AutPreservesGeneric)
    (hRoot : HomogeneousRootsFinite) (hDh : HomogeneousScaling) (hS2 : S2) : InfinitelyManyLevelsSameImage := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l W hl hlp hW
  obtain ⟨N, D, R, N₀, 𝒮, hN₀, h𝒮, hF⟩ := hFw p K k Ω hp hU h T hT hKf l hl hlp
  have hCk := (c0_of p K k Ω hp hU).1
  have hΛ : ∀ q : ℕ, T.Λ ≤ W (q + 1) := fun q =>
    lattice_le_of_isStableMaximalIsotropic hS2 hp hU hT hl hlp (hW (q + 1) (by omega))
  have hpν : ∀ q : ℕ, ¬ p ∣ l ^ (2 * (q + 1)) := fun q hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have hWT : ∀ q : ℕ, W (q + 1) ≤ T.TorsionPreimageSubgroup (l ^ (2 * (q + 1))) := fun q A hA =>
    (((hW (q + 1) (by omega)).1 A).1 hA).1
  choose ψf Af hBf hsepf hrelf hTpf using fun q : ℕ =>
    hF (q + 1) (W (q + 1)) (hΛ q) (hW (q + 1) (by omega)) (by omega)
  choose Tpf hTp𝒮 hTpE using hTpf
  obtain ⟨X, hXg⟩ := hT.o6c _ hCk
  choose j0f hj0f using fun q => (hBf q).2.2.2 X
  have hsepT : ∀ q (X Y : T.M), (∃ c : Ω, ∀ j, ψf q j Y = c * ψf q j X) →
      Y - X ∈ T.TorsionPreimageSubgroup (l ^ (2 * (q + 1))) := fun q X Y hc => hWT q (((hsepf q) X Y).1 hc)
  choose ixf hixf using fun q => hPicZeroTorsionFree p K k Ω hp hU h T hT _ _ N _ (ψf q) (hpν q) (hBf q)
    (hsepT q) X hXg (j0f q) (hj0f q)
  haveI : Finite ↥𝒮 := h𝒮.to_subtype
  let c₁ : ℕ → ↥𝒮 × Fin N × (Fin h → Fin N) := fun q => (⟨Tpf q, hTp𝒮 q⟩, j0f q, ixf q)
  obtain ⟨v₁, hv₁⟩ := Finite.exists_infinite_fiber c₁
  have hS₁ : (c₁ ⁻¹' {v₁}).Infinite := Set.infinite_coe_iff.1 hv₁
  obtain ⟨q₁, hq₁⟩ := hS₁.nonempty
  have hTpS : ∀ q ∈ c₁ ⁻¹' {v₁}, Tpf q = v₁.1 := fun q hq => by
    have hq' : c₁ q = v₁ := hq
    rw [← hq']
  have hjS : ∀ q ∈ c₁ ⁻¹' {v₁}, j0f q = v₁.2.1 := fun q hq => by
    have hq' : c₁ q = v₁ := hq
    rw [← hq']
  have hiS : ∀ q ∈ c₁ ⁻¹' {v₁}, ixf q = v₁.2.2 := fun q hq => by
    have hq' : c₁ q = v₁ := hq
    rw [← hq']
  set j₀ : Fin N := v₁.2.1 with hj₀def
  set i₁ : Fin h → Fin N := v₁.2.2 with hi₁def
  have hx : ∀ q ∈ c₁ ⁻¹' {v₁},
      AlgebraicIndependent (k0 K k Ω) (fun a => ψf q (i₁ a) X / ψf q j₀ X) := by
    intro q hq
    have := hixf q
    rw [hiS q hq, hjS q hq] at this
    exact this
  have hj0 : ∀ q ∈ c₁ ⁻¹' {v₁}, ψf q j₀ X ≠ 0 := by
    intro q hq; have := hj0f q; rwa [hjS q hq] at this
  let τ : Fin h → Ω := fun a => ψf q₁ (i₁ a) X / ψf q₁ j₀ X
  have hτ : AlgebraicIndependent (k0 K k Ω) τ := hx q₁ hq₁
  let S₁ := c₁ ⁻¹' {v₁}
  choose σf hσk hσx using fun q : S₁ => hSig p K k Ω hp hU h _ τ (hx q q.2) hτ
  let Xq : S₁ → T.M := fun q => σf q • X
  have hXqg : ∀ q : S₁, T.Gen h (k0 K k Ω) (Xq q) := fun q =>
    hGen p K k Ω hp hU h T hT (σf q) (hσk q) X hXg
  choose cf hcf using fun q : S₁ => basePointFree_family_galois_proportional hp hU hT (hBf q) (σf q) (hσk q) X
  have hnz : ∀ q : S₁, ψf q j₀ (Xq q) ≠ 0 := by
    intro q h0
    obtain ⟨j, hj⟩ := (hBf q).2.2.2 (Xq q)
    have hc0 : cf q = 0 := by
      have := hcf q j₀
      rw [show σf q • X = Xq q from rfl, h0] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact h
      · exact absurd ((map_eq_zero_iff (σf q) (σf q).injective).1 h) (hj0 q q.2)
    apply hj; rw [show Xq q = σf q • X from rfl, hcf q j, hc0, zero_mul]
  let ρ : S₁ → Fin N → Ω := fun q j => ψf q j (Xq q) / ψf q j₀ (Xq q)
  have hρσ : ∀ (q : S₁) j, ρ q j = σf q (ψf q j X / ψf q j₀ X) := by
    intro q j
    have hc0 : cf q ≠ 0 := by
      intro h0; apply hnz q; rw [show Xq q = σf q • X from rfl, hcf q j₀, h0, zero_mul]
    show ψf q j (σf q • X) / ψf q j₀ (σf q • X) = _
    rw [hcf q j, hcf q j₀, map_div₀]
    field_simp
  have hρτ : ∀ (q : S₁) a, ρ q (i₁ a) = τ a := fun q a => by rw [hρσ, hσx q a]
  have hρ0 : ∀ q : S₁, ρ q j₀ = 1 := fun q => div_self (hnz q)
  let ix : Fin N → Fin (h + 2) → Fin N := fun j => Fin.cons j₀ (Fin.snoc i₁ j)
  choose Gf hG0 hGh hGv using fun j => hrelf q₁ (ix j)
  let wt : Ω → Fin (h + 2) → Ω := fun t => Fin.cons 1 (Fin.snoc τ t)
  have hfin : ∀ j, {t : Ω | MvPolynomial.aeval (wt t) (Gf j) = 0}.Finite := fun j =>
    hRoot K Ω (k0 K k Ω) h D (Gf j) τ wt (hG0 j) (hGh j) hτ (fun t => by simp [wt])
      (fun t a => by simp [wt]) (fun t => by simp [wt])
  have hmem : ∀ q : S₁, ρ q ∈ Set.pi Set.univ (fun j => {t : Ω | MvPolynomial.aeval (wt t) (Gf j) = 0}) := by
    intro q j _
    have hren : (MvPolynomial.rename (ix j) (Gf j)).IsHomogeneous D :=
      (hGh j).rename_isHomogeneous
    have hv1 : ∀ Z, MvPolynomial.aeval (fun k' => ψf q₁ k' Z) (MvPolynomial.rename (ix j) (Gf j)) = 0 := by
      intro Z; rw [MvPolynomial.aeval_rename]; exact hGv j Z
    have hv2 := (hTpE q₁ _ hren).2 hv1
    rw [hTpS q₁ hq₁] at hv2
    have hv3 := (hTpE q _ hren).1 (by rw [hTpS q q.2]; exact hv2) (Xq q)
    rw [MvPolynomial.aeval_rename] at hv3
    have hsc : ((fun j' => ψf q j' (Xq q)) ∘ ix j) = fun q' => ψf q j₀ (Xq q) * ρ q (ix j q') := by
      funext q'
      show ψf q (ix j q') (Xq q) = ψf q j₀ (Xq q) * (ψf q (ix j q') (Xq q) / ψf q j₀ (Xq q))
      field_simp [hnz q]
    rw [hsc, hDh K Ω (k0 K k Ω) (h + 2) D (Gf j) _ _ (hGh j)] at hv3
    have hv4 := (mul_eq_zero.1 hv3).resolve_left (pow_ne_zero _ (hnz q))
    have hw : (fun q' => ρ q (ix j q')) = wt (ρ q j) := by
      apply fin_funext_zero_middle_last
      · simp [ix, wt, hρ0 q]
      · intro a; simp [ix, wt, hρτ q a]
      · simp [ix, wt]
    show MvPolynomial.aeval (wt (ρ q j)) (Gf j) = 0
    rw [← hw]; exact hv4
  haveI : Infinite S₁ := hS₁.to_subtype
  haveI : Finite ↥(Set.pi Set.univ (fun j => {t : Ω | MvPolynomial.aeval (wt t) (Gf j) = 0})) :=
    (Set.Finite.pi (fun j => hfin j)).to_subtype
  let c₂ : S₁ → ↥(Set.pi Set.univ (fun j => {t : Ω | MvPolynomial.aeval (wt t) (Gf j) = 0})) :=
    fun q => ⟨ρ q, hmem q⟩
  obtain ⟨v₂, hv₂⟩ := Finite.exists_infinite_fiber c₂
  have hS₂ : (c₂ ⁻¹' {v₂}).Infinite := Set.infinite_coe_iff.1 hv₂
  obtain ⟨q₀, hq₀⟩ := hS₂.nonempty
  have hT₂ : (Subtype.val '' (c₂ ⁻¹' {v₂}) : Set ℕ).Infinite :=
    hS₂.image Subtype.val_injective.injOn
  have hρeq : ∀ q ∈ c₂ ⁻¹' {v₂}, ρ q = ρ q₀ := by
    intro q hq
    have e1 : c₂ q = v₂ := hq
    have e2 : c₂ q₀ = v₂ := hq₀
    have := congrArg Subtype.val (e1.trans e2.symm)
    exact this
  refine ⟨(q₀ : ℕ) + 1, by omega, fun a => ?_⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hqa⟩ := hT₂.exists_gt a
  refine ⟨(q : ℕ) + 1, by omega, N, N₀ ^ 2 * l ^ (2 * ((q₀ : ℕ) + 1)), N₀ ^ 2 * l ^ (2 * ((q : ℕ) + 1)),
    Af q₀, Af q, ψf q₀, ψf q, hBf q₀, hBf q, by ring, hsepf q₀, hsepf q, ?_, ?_⟩
  ·
    have hpar : ∀ j, ψf q j (Xq q) = (ψf q j₀ (Xq q) / ψf q₀ j₀ (Xq q₀)) * ψf q₀ j (Xq q₀) := by
      intro j
      have := congrFun (hρeq q hq) j
      have h1 : ψf q j (Xq q) / ψf q j₀ (Xq q) = ψf q₀ j (Xq q₀) / ψf q₀ j₀ (Xq q₀) := this
      rw [div_eq_div_iff (hnz q) (hnz q₀)] at h1
      field_simp [hnz q₀]
      linear_combination h1
    intro X'
    obtain ⟨s, hs, hsX, -⟩ := (hT.o6d _ hCk (Xq q₀) (hXqg q₀)).2 X'
    obtain ⟨c, hc⟩ := proportional_reduction_of_proportional hp hU hT (hBf q) (hBf q₀) s hs (Xq q₀) (Xq q) _ hpar
    obtain ⟨c', hc'⟩ := ((hsepf q₀) X' (T.red s (Xq q₀))).2 (hΛ q₀ hsX)
    exact ⟨T.red s (Xq q), c * c', fun j => by rw [hc j, hc' j, mul_assoc]⟩
  ·
    have hpar : ∀ j, ψf q₀ j (Xq q₀) = (ψf q₀ j₀ (Xq q₀) / ψf q j₀ (Xq q)) * ψf q j (Xq q) := by
      intro j
      have := congrFun (hρeq q hq) j
      have h1 : ψf q j (Xq q) / ψf q j₀ (Xq q) = ψf q₀ j (Xq q₀) / ψf q₀ j₀ (Xq q₀) := this
      rw [div_eq_div_iff (hnz q) (hnz q₀)] at h1
      field_simp [hnz q]
      linear_combination -h1
    intro Y'
    obtain ⟨s, hs, hsY, -⟩ := (hT.o6d _ hCk (Xq q) (hXqg q)).2 Y'
    obtain ⟨c, hc⟩ := proportional_reduction_of_proportional hp hU hT (hBf q₀) (hBf q) s hs (Xq q) (Xq q₀) _ hpar
    obtain ⟨c', hc'⟩ := ((hsepf q) Y' (T.red s (Xq q))).2 (hΛ q hsY)
    exact ⟨T.red s (Xq q₀), c * c', fun j => by rw [hc j, hc' j, mul_assoc]⟩

end PadicSections.G.ZarhinThetaJacobians
