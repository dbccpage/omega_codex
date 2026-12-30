import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Projector

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V U : Subgroup F}
  {hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U} {ψ : V →* ℂ_[p]ˣ} [Fintype (V ⧸ U.subgroupOf V)]

theorem characterProjectorOnHom_fix {f : U → ℂ_[p]}
    (hc : ∀ (v : V) (u : U), f ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ = (ψ v : ℂ_[p]) * f u) :
    characterProjectorOnHom hN ψ f = f := by
  funext u
  have e : ∀ q : V ⧸ U.subgroupOf V, (ψ q.out : ℂ_[p]) * f (conjInvOnNormalSubgroup hN q.out u) = f u := by
    intro q
    have e1 : conjInvOnNormalSubgroup hN q.out u = ⟨((q.out⁻¹ : V) : F) * u * ((q.out⁻¹ : V) : F)⁻¹,
        hN _ (q.out⁻¹).2 u u.2⟩ := Subtype.ext (by simp [conjInvOnNormalSubgroup_coe])
    rw [e1, hc, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_mul]
  have hcard : ((Fintype.card (V ⧸ U.subgroupOf V) : ℕ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [characterProjectorOnHom, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem characterProjectorOnHom_sum {n : ℕ} (c : Fin n → ℂ_[p]) (g : Fin n → U → ℂ_[p]) :
    characterProjectorOnHom hN ψ (fun u => ∑ i, c i * g i u) = fun u => ∑ i, c i * characterProjectorOnHom hN ψ (g i) u := by
  funext u
  simp only [characterProjectorOnHom, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun q _ => by ring))

theorem characterProjectorOnHom_eig (hψ : ∀ n ∈ U.subgroupOf V, ψ n = 1) {H0 : Subgroup (padicInertiaSubgroup p)}
    (ρ : H0 →* MulAut F) (σ : H0) (k : ℤ)
    (hV : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V) (hU : ∀ u : F, ρ σ u ∈ U ↔ u ∈ U)
    (hψσ : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))
    {f : U → ℂ_[p]} (hf : isContinuousHomToCp p U f)
    (hfe : ∀ u : U, ∀ h : ρ σ (u : F) ∈ U,
      f ⟨ρ σ (u : F), h⟩ = cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • f u))
    (u : U) (h : ρ σ (u : F) ∈ U) :
    characterProjectorOnHom hN ψ f ⟨ρ σ (u : F), h⟩ =
      cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • characterProjectorOnHom hN ψ f u) := by
  set ρs := ρ σ with hρs
  set τ : padicInertiaSubgroup p := (σ : padicInertiaSubgroup p)
  set χk := cyclotomicCharPow p τ k
  let α : V → V := fun w => ⟨ρs.symm w, (hV _).1 (by simp)⟩
  have hα : ∀ w : V, ρs (α w : F) = w := fun w => by simp [α]
  set hu : V → ℂ_[p] := fun w => (ψ w : ℂ_[p]) * f (conjInvOnNormalSubgroup hN w u) with hhu
  have hinv : ∀ g, ∀ n ∈ U.subgroupOf V, hu (g * n) = hu g := by
    intro g n hn
    simp only [hhu, map_mul, hψ n hn, mul_one, conjInvOnNormalSubgroup_right hf u g n hn]
  have hterm : ∀ r : V, (ψ r : ℂ_[p]) * f (conjInvOnNormalSubgroup hN r ⟨ρs u, h⟩) = χk * (τ • hu (α r)) := by
    intro r
    have hr : r = ⟨ρs (α r : F), by rw [hα]; exact r.2⟩ := Subtype.ext (hα r).symm
    have h1 : ρs ((conjInvOnNormalSubgroup hN (α r) u : U) : F) ∈ U := by
      rw [conjInvOnNormalSubgroup_coe, map_mul, map_mul, map_inv, hα]
      have := hN _ (V.inv_mem r.2) _ h
      rwa [inv_inv] at this
    have e1 : conjInvOnNormalSubgroup hN r ⟨ρs u, h⟩ = ⟨ρs ((conjInvOnNormalSubgroup hN (α r) u : U) : F), h1⟩ := by
      apply Subtype.ext
      simp only [conjInvOnNormalSubgroup_coe, map_mul, map_inv, hα]
    have e2 : (ψ r : ℂ_[p]) = τ • (ψ (α r) : ℂ_[p]) := by
      conv_lhs => rw [hr]
      exact hψσ (α r) _
    rw [e1, e2, hfe _ h1]
    show _ = χk * (τ • ((ψ (α r) : ℂ_[p]) * f (conjInvOnNormalSubgroup hN (α r) u)))
    rw [show ∀ a b : ℂ_[p], τ • (a * b) = τ • a * τ • b from
      fun a b => smul_mul' (τ : padicAbsGaloisGroup p) a b]
    ring
  let π : V ⧸ U.subgroupOf V → V ⧸ U.subgroupOf V := fun q => ((α q.out : V) : V ⧸ U.subgroupOf V)
  have hπi : Function.Injective π := by
    intro q1 q2 he
    have hm := QuotientGroup.eq.mp he
    rw [Subgroup.mem_subgroupOf] at hm
    have e : (((α q1.out)⁻¹ * α q2.out : V) : F) = ρs.symm ((q1.out : F)⁻¹ * q2.out) := by
      simp [α, map_mul, map_inv]
    rw [e] at hm
    have hm2 : (q1.out : F)⁻¹ * q2.out ∈ U := by
      have := (hU _).2 hm
      simpa using this
    rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hm2)
  have hπ : Function.Bijective π := Finite.injective_iff_bijective.mp hπi
  have hsum : ∑ q : V ⧸ U.subgroupOf V, hu (α q.out) = ∑ q : V ⧸ U.subgroupOf V, hu q.out :=
    Fintype.sum_bijective π hπ _ _ (fun q =>
      eq_of_quotient_mk_eq_of_mul_invariant (U.subgroupOf V) hu hinv (QuotientGroup.out_eq' (π q)).symm)
  have hsm : ∀ x : ℂ_[p], τ • x = (τ : padicAbsGaloisGroup p) • x := fun x => rfl
  have hcinv : (τ : padicAbsGaloisGroup p) • ((Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹) =
      (Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹ := by
    rw [show (τ : padicAbsGaloisGroup p) • ((Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹) =
      MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p)
        ((Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹) from rfl, map_inv₀, map_natCast]
  simp only [characterProjectorOnHom]
  rw [Finset.sum_congr rfl (fun q _ => hterm q.out)]
  simp only [hsm] at hsum ⊢
  rw [← Finset.mul_sum]
  have hT : ∀ x : ℂ_[p], (τ : padicAbsGaloisGroup p) • x =
      MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p) x := fun x => rfl
  simp only [hT] at hcinv ⊢
  rw [← map_sum, hsum, map_mul, hcinv]
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
