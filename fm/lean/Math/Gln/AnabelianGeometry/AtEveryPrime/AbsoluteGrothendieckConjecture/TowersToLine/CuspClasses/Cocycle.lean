import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Cocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CyclotomicConjugators


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Multiplicative AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem weightOne_cocycle_at_cusp_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (c : Fin X.n) (t y : X.F) (U V : Subgroup X.F) (H1 : Subgroup (padicInertiaSubgroup p))
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hU : IsOpen (U : Set X.F)) (hVU : V ≤ U) (hyV : y ∈ V)
    (hV : IsOpen (V : Set X.F)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hle : H1 ≤ X.H0) (hk : actionPreservesSubgroup p X.ρ H1 V) :
    ∃ (e : Multiplicative ℤ_[p] →* X.F) (H : Subgroup (padicInertiaSubgroup p)), Continuous e ∧ e (ofAdd 1) = y ∧
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H1 ∧
      (∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ c' ∈ V, X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹) ∧
      (∀ (σ : X.H0) (c' v : X.F), (σ : padicInertiaSubgroup p) ∈ H → c' ∈ V → v ∈ V →
        X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ → v * X.ρ σ y * v⁻¹ ∈ Cyc y → v * c' ∈ Cyc y) ∧
      ∀ w : X.F → ℂ_[p], ContinuousOn w V → (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → w y = 0 →
        (∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ v ∈ V, w (X.ρ σ v) =
          chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • w v) →
        ∃ a : ℂ_[p], ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ c' ∈ V, X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ →
          w c' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a - a := by
  classical
  obtain ⟨e, hec, he1, hN, hI, hex, hnear⟩ := exists_conjugators_cyclotomic_power_atEveryPrime h X c t y U hy hU
  have hρc : ∀ σ : X.H0, Continuous (X.ρ σ) := fun σ => X.hyp.1.2.2.2.2.1.comp (Continuous.prodMk_right σ)
  have hext : ∀ (σ : X.H0) (g : X.F), X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ → ∀ a,
      X.ρ σ (e (ofAdd a)) = g * e (ofAdd (inertiaCyclotomicCharVal p σ * a)) * g⁻¹ := fun σ g hg =>
    CuspGroups₂.grp_loc_ext p (X.ρ σ) (hρc σ) e hec _ g (he1.symm ▸ hg)
  have hchi : ∀ σ τ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := fun σ τ => by
    simp only [inertiaCyclotomicCharVal, map_mul, Units.val_mul]
  have hmul : ∀ (σ τ : X.H0) (g g' : X.F), X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ →
      X.ρ τ y = g' * e (ofAdd (inertiaCyclotomicCharVal p τ)) * g'⁻¹ →
      X.ρ (σ * τ) y = (X.ρ σ g' * g) * e (ofAdd (inertiaCyclotomicCharVal p (σ * τ : X.H0))) * (X.ρ σ g' * g)⁻¹ := fun σ τ g g' a b => by
    rw [map_mul, MulAut.mul_apply, b, map_mul, map_mul, map_inv, hext σ g a, Subgroup.coe_mul, hchi]
    group
  have hwin : ∀ W : Set X.F, IsOpen W → 1 ∈ W → ∀ᶠ σ : X.H0 in 𝓝 1, ∃ c' ∈ W,
      X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ := fun W hW h1 => (hnear W hW h1).mono fun σ hσ => by
    obtain ⟨g, hg⟩ := hex σ
    obtain ⟨c', hc', i, hi, rfl⟩ := hσ g hg
    refine ⟨c', hc', ?_⟩
    rw [hg, mul_assoc c', CuspGroups₂.grp_cyc_comm hi (hI _)]
    group
  let H : Subgroup (padicInertiaSubgroup p) :=
    { carrier := {σ | σ ∈ H1 ∧ ∀ hσ : σ ∈ X.H0, ∃ c' ∈ V,
        X.ρ ⟨σ, hσ⟩ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹}
      one_mem' := ⟨H1.one_mem, fun _ => ⟨1, V.one_mem, by
        have : (⟨1, _⟩ : X.H0) = 1 := rfl
        rw [this]
        simp [inertiaCyclotomicCharVal, he1]⟩⟩
      mul_mem' := fun {σ τ} a b => ⟨H1.mul_mem a.1 b.1, fun _ => by
        obtain ⟨g, hg, a'⟩ := a.2 (hle a.1)
        obtain ⟨g', hg', b'⟩ := b.2 (hle b.1)
        exact ⟨_, V.mul_mem ((hk ⟨σ, hle a.1⟩ a.1 g').mpr hg') hg, hmul ⟨σ, hle a.1⟩ ⟨τ, hle b.1⟩ g g' a' b'⟩⟩
      inv_mem' := fun {σ} a => ⟨H1.inv_mem a.1, fun hσ => by
        obtain ⟨g, hg, a'⟩ := a.2 (hle a.1)
        refine ⟨X.ρ ⟨σ⁻¹, hσ⟩ g⁻¹, (hk ⟨σ⁻¹, hσ⟩ (H1.inv_mem a.1) _).mpr (V.inv_mem hg), ?_⟩
        have h1 := hext ⟨σ, hle a.1⟩ g a' (inertiaCyclotomicCharVal p σ⁻¹)
        have h2 : inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p σ⁻¹ = 1 := by rw [← hchi, mul_inv_cancel]; simp [inertiaCyclotomicCharVal]
        rw [h2, he1] at h1
        apply (X.ρ ⟨σ, hle a.1⟩).injective
        have h3 : ∀ z, X.ρ ⟨σ, hle a.1⟩ (X.ρ ⟨σ⁻¹, hσ⟩ z) = z := fun z => by
          rw [← MulAut.mul_apply, ← map_mul]
          have : (⟨σ, hle a.1⟩ * ⟨σ⁻¹, hσ⟩ : X.H0) = 1 := Subtype.ext (mul_inv_cancel σ)
          rw [this, map_one]
          rfl
        simp only [map_mul, map_inv, h3, h1]
        group⟩ }
  have hmap : Filter.map (Subtype.val : X.H0 → padicInertiaSubgroup p) (𝓝 1) = 𝓝 1 :=
    X.hyp.1.2.1.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : X.H0)
  have hH : IsOpen (H : Set (padicInertiaSubgroup p)) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    rw [← hmap, mem_map]
    filter_upwards [hwin V hV V.one_mem, continuous_subtype_val.continuousAt.eventually
      (hH1.mem_nhds (x := ((1 : X.H0) : padicInertiaSubgroup p)) H1.one_mem)] with σ a b
    exact ⟨b, fun _ => a⟩
  have huniq : ∀ (σ : X.H0) (c' v : X.F), c' ∈ V → v ∈ V →
      X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ → v * X.ρ σ y * v⁻¹ ∈ Cyc y → v * c' ∈ Cyc y :=
    fun σ c' v a b d f => by
      rw [hy]
      refine ⟨hN σ _ ?_, hVU (V.mul_mem b a)⟩
      rw [hy, d] at f
      have : v * c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * (v * c')⁻¹ = v * (c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹) * v⁻¹ := by group
      rw [this]
      exact f.1
  refine ⟨e, H, hec, he1, hH, fun _ a => a.1, fun σ a => a.2 σ.2, fun σ c' v _ => huniq σ c' v, ?_⟩
  intro w hwc hwa hwy hww
  have hw0 : ∀ z ∈ Cyc y, w z = 0 := fun z hz => by
    obtain ⟨a, ha⟩ := (CU.padicPowers_proof_atEveryPrime X y z).1.mp hz
    obtain ⟨E, a1, a2, a3⟩ := ha
    rw [← a3, CU.additiveOn_apply_padicPower hV hwc hwa E a1 (a2.symm ▸ hyV), a2, hwy, mul_zero]
  have hwd : ∀ (σ : X.H0) (c' c'' : X.F), c' ∈ V → c'' ∈ V → X.ρ σ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ →
      X.ρ σ y = c'' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c''⁻¹ → w c' = w c'' := fun σ c' c'' a b d f => by
    have h1 := hw0 _ (huniq σ c' c''⁻¹ a (V.inv_mem b) d (by
      rw [f]
      simpa [mul_assoc] using he1 ▸ CuspGroups₂.padicInt_hom_mem_cyc p e hec _))
    rw [hwa _ (V.inv_mem b) _ a, CU.additiveOn_apply_inv hwa b] at h1
    linear_combination h1
  have hch : ∀ σ : padicInertiaSubgroup p, ∃ c', ∀ hσ : σ ∈ H, c' ∈ V ∧
      X.ρ ⟨σ, hle hσ.1⟩ y = c' * e (ofAdd (inertiaCyclotomicCharVal p σ)) * c'⁻¹ := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨c', a⟩ := hσ.2 (hle hσ.1)
      exact ⟨c', fun _ => a⟩
    · exact ⟨1, fun a => (hσ a).elim⟩
  choose k hk' using hch
  have hcoc : ∀ u ∈ H, ∀ u' ∈ H, w (k (u * u')) = w (k u) + chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • w (k u') :=
    fun u a u' b => by
      have h1 := (hk ⟨u, hle a.1⟩ a.1 _).mpr (hk' u' b).1
      rw [hwd ⟨u * u', _⟩ _ _ (hk' _ (H.mul_mem a b)).1 (V.mul_mem h1 (hk' u a).1) (hk' _ (H.mul_mem a b)).2
        (hmul ⟨u, hle a.1⟩ ⟨u', hle b.1⟩ _ _ (hk' u a).2 (hk' u' b).2), hwa _ h1 _ (hk' u a).1,
        hww ⟨u, hle a.1⟩ a.1 _ (hk' u' b).1, add_comm]
  have h0 : Tendsto (fun u => w (k u)) (𝓝 1) (𝓝 0) := by
    intro S hS
    have h1 : w ⁻¹' S ∩ V ∈ 𝓝 (1 : X.F) := inter_mem
      ((hwc.continuousAt (hV.mem_nhds V.one_mem)).preimage_mem_nhds (by rwa [CU.additiveOn_apply_one₂ hwa])) (hV.mem_nhds V.one_mem)
    obtain ⟨W, a1, a2, a3⟩ := mem_nhds_iff.mp h1
    rw [← hmap, mem_map, mem_map]
    filter_upwards [hwin W a2 a3, continuous_subtype_val.continuousAt.eventually
      (hH.mem_nhds (x := ((1 : X.H0) : padicInertiaSubgroup p)) H.one_mem)] with σ a b
    obtain ⟨c', b1, b2⟩ := a
    change w (k σ) ∈ S
    rw [hwd σ _ _ (hk' _ b).1 (a1 b1).2 (hk' _ b).2 b2]
    exact (a1 b1).1
  have hcont : ContinuousOn (fun u => w (k u)) H := fun u hu => by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Tendsto (fun v => u⁻¹ * v) (𝓝 u) (𝓝 1) := by
      have := (continuous_mul_left u⁻¹).tendsto u
      rwa [inv_mul_cancel] at this
    have h2 : Continuous fun a : ℂ_[p] => (u : padicAbsGaloisGroup p) • a := galoisExtendCompletion_continuous _
    have h3 := (((h2.tendsto 0).comp (h0.comp h1)).const_mul (chi p (u : padicAbsGaloisGroup p))).const_add (w (k u))
    have h4 : (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 := map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u)
    rw [h4, mul_zero, add_zero] at h3
    refine h3.congr' ((hH.eventually_mem hu).mono fun v hv => ?_)
    have h5 := hcoc u hu _ (H.mul_mem (H.inv_mem hu) hv)
    rw [mul_inv_cancel_left] at h5
    exact h5.symm
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨a, ha⟩ := h.h1 p H 1 _ hp hH one_ne_zero hcont fun u a u' b => by rw [zpow_one]; exact hcoc u a u' b
  refine ⟨a, fun σ b c' d f => ?_⟩
  have h6 := ha σ b
  rw [zpow_one] at h6
  rw [hwd σ _ _ d (hk' _ b).1 f (hk' _ b).2]
  exact h6

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
