import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}

theorem ht_fix (σ τ : padicInertiaSubgroup p) (k : ℤ) : τ • cyclotomicCharPow p σ k = cyclotomicCharPow p σ k :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) τ _

theorem padicInertia_smul_add (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b :=
  map_add (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a b
theorem inertia_smul_sub_Cp (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b :=
  map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a b
theorem ht_zeroFirstPair (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
theorem padicInertia_one_smul (a : ℂ_[p]) : (1 : padicInertiaSubgroup p) • a = a := one_smul (padicAbsGaloisGroup p) a
theorem inertia_smul_inv_smul_Cp (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : σ • σ⁻¹ • a = a := by
  rw [← inertia_mul_smul, mul_inv_cancel, padicInertia_one_smul]
theorem ht_sinv' (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a := by
  rw [← inertia_mul_smul, inv_mul_cancel, padicInertia_one_smul]
theorem padicInertia_smul_iota (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ _

theorem ht_tate (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) {z : ℂ_[p]}
    (h : ∀ σ : H0, cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • z) = z) : z = 0 := by
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hp) H0 hH 1 one_ne_zero z fun σ hσ => ?_
  have h2 := congrArg (fun w : ℂ_[p] => σ • w) (h ⟨σ, hσ⟩)
  simp only [padicInertia_smul_mul, inertia_smul_inv_smul_Cp, ht_fix] at h2
  exact h2.symm

theorem ht_ker {K M : Type} [Field K] [AddCommGroup M] [Module K M] (L : M →ₗ[K] K) {S : Set M}
    (h : ∀ s ∈ S, L s = 0) {a : M} (ha : a ∈ Submodule.span K S) : L a = 0 :=
  (Submodule.span_le (p := LinearMap.ker L)).2 h ha

variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M] (B : M →ₗ[ℂ_[p]] M →ₗ[ℂ_[p]] ℂ_[p]) (T : H0 → M → M)
  (V G : Submodule ℂ_[p] M)

theorem ht_orth (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hGV : G ≤ V)
    (hGs : G ≤ Submodule.span ℂ_[p] {g | g ∈ G ∧ ∀ σ, T σ g = g})
    (hB : ∀ σ : H0, ∀ a ∈ V, ∀ b ∈ V, B (T σ a) (T σ b) = cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • B a b))
    {a b : M} (ha : a ∈ Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q - q ∈ G})
    (hb : b ∈ Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q - q ∈ G}) : B a b = 0 := by
  have key : ∀ a ∈ V, ∀ b ∈ V, (∀ σ, B (T σ a) (T σ b) = B a b) → B a b = 0 := fun a ha b hb h =>
    ht_tate hp hH fun σ => by rw [← hB σ a ha b hb, h]
  have s0 : ∀ g ∈ G, ∀ g' ∈ G, B g g' = 0 := fun g hg g' hg' =>
    ht_ker (B.flip g') (fun s hs => ht_ker (B s) (fun s' hs' =>
      key s (hGV hs.1) s' (hGV hs'.1) fun σ => by rw [hs.2, hs'.2]) (hGs hg')) (hGs hg)
  have e : ∀ (σ : H0) (q : M), T σ q = q + (T σ q - q) := fun σ q => by abel
  have s1 : ∀ g ∈ G, ∀ q ∈ V, (∀ σ, T σ q - q ∈ G) → B g q = 0 := fun g hg q hq h =>
    ht_ker (B.flip q) (fun s hs => key s (hGV hs.1) q hq fun σ => by
      rw [hs.2, e σ q, map_add, s0 s hs.1 _ (h σ), add_zero]) (hGs hg)
  have s2 : ∀ g ∈ G, ∀ q ∈ V, (∀ σ, T σ q - q ∈ G) → B q g = 0 := fun g hg q hq h =>
    ht_ker (B q) (fun s hs => key q hq s (hGV hs.1) fun σ => by
      rw [hs.2, e σ q, map_add, LinearMap.add_apply, s0 _ (h σ) s hs.1, add_zero]) (hGs hg)
  refine ht_ker (B.flip b) (fun q hq => ht_ker (B q) (fun q' hq' => key q hq.1 q' hq'.1 fun σ => ?_) hb) ha
  rw [e σ q, e σ q', map_add B, LinearMap.add_apply, map_add, map_add, s2 _ (hq'.2 σ) q hq.1 hq.2,
    s1 _ (hq.2 σ) q' hq'.1 hq'.2, s0 _ (hq.2 σ) _ (hq'.2 σ)]
  simp

theorem ht_dual (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hadd : ∀ σ a b, T σ (a + b) = T σ a + T σ b)
    (hsm : ∀ (σ : H0) (c : ℂ_[p]) a, T σ (c • a) = ((σ : padicInertiaSubgroup p)⁻¹ • c) • T σ a) (hGV : G ≤ V)
    (hGs : G ≤ Submodule.span ℂ_[p] {g | g ∈ G ∧ ∀ σ, T σ g = g})
    (hB : ∀ σ : H0, ∀ a ∈ V, ∀ b ∈ V, B (T σ a) (T σ b) = cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • B a b))
    (hnd : ∀ a ∈ V, (∀ b ∈ V, B a b = 0) → a = 0) {r : ℕ} (b : Fin r → M) (hbV : ∀ j, b j ∈ V)
    (hb : ∀ (σ : H0) j, T σ (b j) = cyclotomicCharPow p σ 1 • b j)
    (hsp : V ≤ Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q - q ∈ G} ⊔ Submodule.span ℂ_[p] (Set.range b)) :
    Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q - q ∈ G} ≤
      Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q = q} := by
  have horth := fun a b => ht_orth B T V G hp hH hGV hGs hB (a := a) (b := b)
  set P := Submodule.span ℂ_[p] {q | q ∈ V ∧ ∀ σ, T σ q - q ∈ G} with hP
  have hPV : P ≤ V := Submodule.span_le.2 fun q hq => hq.1
  have hGP : G ≤ P := hGs.trans (Submodule.span_mono fun g hg =>
    ⟨hGV hg.1, fun σ => by rw [hg.2, sub_self]; exact G.zero_mem⟩)
  have hst : ∀ σ, ∀ a ∈ P, T σ a ∈ P := by
    intro σ a ha
    induction ha using Submodule.span_induction with
    | mem q hq =>
      have e : T σ q = q + (T σ q - q) := by abel
      rw [e]
      exact P.add_mem (Submodule.subset_span hq) (hGP (hq.2 σ))
    | zero =>
      have e := hsm σ 0 0
      rw [smul_zero, ht_zeroFirstPair, zero_smul] at e
      rw [e]
      exact P.zero_mem
    | add a b _ _ ha hb => rw [hadd]; exact P.add_mem ha hb
    | smul c a _ ha => rw [hsm]; exact P.smul_mem _ ha
  let L : M →ₗ[ℂ_[p]] (Fin r → ℂ_[p]) := LinearMap.pi fun j => B.flip (b j)
  have hL : ∀ a j, L a j = B a (b j) := fun a j => rfl
  have hLT : ∀ σ : H0, ∀ a ∈ P, ∀ j, L (T σ a) j = (σ : padicInertiaSubgroup p)⁻¹ • L a j := by
    intro σ a ha j
    have h := hB σ a (hPV ha) _ (hbV j)
    rw [hb, map_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ (chiPow_ne _ _) h
  have hinj : ∀ a ∈ P, L a = 0 → a = 0 := by
    intro a ha h0
    refine hnd a (hPV ha) fun c hc => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hsp hc)
    rw [map_add, horth a u ha hu, zero_add]
    refine ht_ker (B a) ?_ hv
    rintro _ ⟨j, rfl⟩
    exact congrFun h0 j
  have hech := AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.le_span_fixed_vectors_of_stable₂ p H0 (P.map L) (by
    rintro σ hσ _ ⟨a, ha, rfl⟩
    refine ⟨T ⟨σ⁻¹, H0.inv_mem hσ⟩ a, hst _ a ha, funext fun j => ?_⟩
    rw [hLT _ a ha]
    simp only [inv_inv])
  intro q hq
  have h1 : L q ∈ (Submodule.span ℂ_[p] {a | a ∈ P ∧ ∀ σ, T σ a = a}).map L := by
    refine (Submodule.span_le.2 ?_ : _ ≤ _) (hech ⟨q, hq, rfl⟩)
    rintro _ ⟨⟨a, ha, rfl⟩, hfix⟩
    refine ⟨a, Submodule.subset_span ⟨ha, fun σ => sub_eq_zero.1 (hinj _ (P.sub_mem (hst σ a ha) ha) ?_)⟩, rfl⟩
    funext j
    rw [map_sub, Pi.sub_apply, hLT σ a ha, hfix _ (H0.inv_mem σ.2), sub_self, Pi.zero_apply]
  obtain ⟨a, ha, he⟩ := h1
  have haP : a ∈ P := (Submodule.span_le.2 fun u hu => hu.1 : _ ≤ P) ha
  have e : q = a := sub_eq_zero.1 (hinj _ (P.sub_mem hq haP) (by rw [map_sub, he, sub_self]))
  rw [e]
  refine Submodule.span_mono ?_ ha
  exact fun u hu => ⟨hPV hu.1, hu.2⟩

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
