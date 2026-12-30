import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.ImageDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.CuspCentralisers


section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Multiplicative AbsoluteGrothendieck.SenDataFromTilt.Stmt in
theorem eventually_conjugator_mem_mul_cyc_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F)
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hU : IsOpen (U : Set X.F)) :
    ∃ e : Multiplicative ℤ_[p] →* X.F, Continuous e ∧ e (ofAdd 1) = y ∧
      (∀ (σ : padicInertiaSubgroup p) (g : X.F), g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ ∈ Cyc (t * X.x c * t⁻¹) →
        g ∈ Cyc (t * X.x c * t⁻¹)) ∧ (∀ a, e a ∈ Cyc (t * X.x c * t⁻¹)) ∧
      (∀ σ : X.H0, ∃ g, X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹) ∧
      ∀ W : Set X.F, IsOpen W → 1 ∈ W → ∀ᶠ σ : X.H0 in 𝓝 1, ∀ g, X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ →
        ∃ c' ∈ W, ∃ i ∈ Cyc (t * X.x c * t⁻¹), g = c' * i := by
  have descentField1 := CU.genusZeroGroupCentreless_of_inputs₂_atEveryPrime p h
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hact : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  obtain ⟨e0, h0c, h01, h0⟩ := X.hyp.2.2 c
  obtain ⟨e, hec, he1, -⟩ := CuspGroups₂.exists_padicInt_hom_range_cyc p hP y
  have hyI : y ∈ Cyc (t * X.x c * t⁻¹) := (hy ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1
  obtain ⟨a, ha⟩ : ∃ a, e0 (ofAdd a) = t⁻¹ * y * t := by
    obtain ⟨e1, h1c, h11, h1⟩ := CuspGroups₂.exists_padicInt_hom_range_cyc p hP (X.x c)
    obtain ⟨u, hu⟩ := (h1 _).mp ((cyc_conj_iff t).mp hyI)
    exact ⟨toAdd u, (CuspGroups₂.padicInt_hom_ext_one p e0 e1 h0c h1c (h01.trans h11.symm) u).trans hu⟩
  have hee : ∀ b, e (ofAdd b) = t * e0 (ofAdd (a * b)) * t⁻¹ := fun b =>
    CuspGroups₂.padicInt_hom_ext_one p e ((MulAut.conj t).toMonoidHom.comp (e0.comp (AddMonoidHom.toMultiplicative
      (AddMonoidHom.mulLeft a)))) hec (by
        change Continuous fun u : Multiplicative ℤ_[p] => t * e0 (ofAdd (a * toAdd u)) * t⁻¹
        exact (continuous_const.mul (h0c.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)))).mul
          continuous_const) (by
        change _ = t * e0 (ofAdd (a * 1)) * t⁻¹
        rw [mul_one, ha, he1]
        group) (ofAdd b)
  have hI : ∀ u, e u ∈ Cyc (t * X.x c * t⁻¹) := fun u =>
    (hy ▸ he1 ▸ CuspGroups₂.padicInt_hom_mem_cyc p e hec u : e u ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1
  have hy1 : y ≠ 1 := fun h1 => by
    have hx : t * X.x c * t⁻¹ ≠ 1 := fun h2 => (CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 hP X.hyp.2.1 c).1 (by
      have : X.x c = t⁻¹ * (t * X.x c * t⁻¹) * t := by group
      rw [this, h2]
      group)
    obtain ⟨k, k0, hk⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hU (t * X.x c * t⁻¹)
    have h3 : (t * X.x c * t⁻¹) ^ k ∈ Cyc y := hy ▸ ⟨pow_mem (self_cyc _) k, hk⟩
    have h4 : Cyc (1 : X.F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
    exact (descentField1 X c t _ (self_cyc _) hx).1 k k0 (h4 (h1 ▸ h3))
  have hN : ∀ (σ : padicInertiaSubgroup p) (g : X.F), g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ ∈ Cyc (t * X.x c * t⁻¹) →
      g ∈ Cyc (t * X.x c * t⁻¹) := fun σ g hg => by
    refine (descentField1 X c t _ (hI _) fun h1 => hy1 ?_).2.2 g hg
    have h3 := CuspGroups₂.padicInt_hom_ext_one p (e.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (inertiaCyclotomicCharVal p σ)))) 1
      (hec.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd))) continuous_const
      (by change e (ofAdd (inertiaCyclotomicCharVal p σ * 1)) = 1; rw [mul_one, h1]) (ofAdd (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    change e (ofAdd (inertiaCyclotomicCharVal p σ * _)) = 1 at h3
    rwa [toAdd_ofAdd, Units.mul_inv, he1] at h3
  refine ⟨e, hec, he1, hN, hI, fun σ => ?_, fun W hW h1 => ?_⟩
  · obtain ⟨s, hs⟩ := h0 σ
    have h2 := CuspGroups₂.grp_loc_ext p (X.ρ σ) (hact.comp (Continuous.prodMk_right σ)) e0 h0c _ s (h01.symm ▸ hs) a
    refine ⟨X.ρ σ t * s * t⁻¹, ?_⟩
    have h3 : y = t * e0 (ofAdd a) * t⁻¹ := by rw [ha]; group
    rw [hee, mul_comm a]
    conv_lhs => rw [h3, map_mul, map_mul, map_inv, h2]
    group
  · let K : Set X.F := {g | ∃ c' ∈ W, ∃ i ∈ Cyc (t * X.x c * t⁻¹), g = c' * i}
    have hK : IsOpen K := by
      have : K = ⋃ i ∈ Cyc (t * X.x c * t⁻¹), (fun g => g * i⁻¹) ⁻¹' W := by
        ext g
        simp only [K, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
        constructor
        · rintro ⟨c', a1, i, a2, rfl⟩
          exact ⟨i, a2, by simpa using a1⟩
        · rintro ⟨i, a2, a1⟩
          exact ⟨_, a1, i, a2, by simp⟩
      rw [this]
      exact isOpen_biUnion fun i _ => hW.preimage (continuous_mul_right _)
    let Z : Set (X.H0 × X.F) := {q | X.ρ q.1 y = q.2 * e (ofAdd (inertiaCyclotomicCharVal p q.1)) * q.2⁻¹ ∧ q.2 ∉ K}
    have hZ : IsClosed Z := IsClosed.inter (isClosed_eq (hact.comp (continuous_fst.prodMk continuous_const))
      ((continuous_snd.mul (hec.comp (continuous_ofAdd.comp (inertiaCyclotomicChar_cont.comp
        (continuous_subtype_val.comp continuous_fst))))).mul continuous_snd.inv))
      (hK.isClosed_compl.preimage continuous_snd)
    have h2 : (1 : X.H0) ∈ (Prod.fst '' Z)ᶜ := by
      rintro ⟨⟨σ, g⟩, ⟨a1, a2⟩, rfl⟩
      refine a2 ⟨1, h1, g, hN ((1 : X.H0) : padicInertiaSubgroup p) g ?_, (one_mul g).symm⟩
      have a3 : X.ρ 1 y = g * e (ofAdd (inertiaCyclotomicCharVal p ((1 : X.H0) : padicInertiaSubgroup p))) * g⁻¹ := a1
      rw [← a3, map_one]
      exact hyI
    filter_upwards [(isClosedMap_fst_of_compactSpace Z hZ).isOpen_compl.mem_nhds h2] with σ a1 g hg
    by_contra a2
    exact a1 ⟨(σ, g), ⟨hg, a2⟩, rfl⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem pow_other_cusp_not_mem_cyc_atEveryPrime (h : InAtEveryPrime p) (A : ArithAtEveryPrime X) {c0 c1 : Fin X.n} (hc : c1 ≠ c0) {k : ℕ} (hk : 0 < k) :
    X.x c1 ^ k ∉ Cyc (X.x c0) := fun h1 => by
  have h2 : X.x c1 ∈ Cyc (1 * X.x c1 * 1⁻¹) := by simpa using self_cyc (X.x c1)
  exact hc ((h.cuspCondition₂ X A ⊤ isOpen_univ).1 c1 c0 1 1 _ ((CU.genusZeroGroupCentreless_of_inputs₂_atEveryPrime p h X c1 1 _ h2 (cuspElement_ne_one_atEveryPrime X c1)).1 k hk)
    (pow_mem h2 k) (by simpa using h1)).1

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Multiplicative AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem exists_cocycle_of_form_vanishing_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (c : Fin X.n) (t y : X.F) (U V : Subgroup X.F) (H1 : Subgroup (padicInertiaSubgroup p))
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
  obtain ⟨e, hec, he1, hN, hI, hex, hnear⟩ := eventually_conjugator_mem_mul_cyc_atEveryPrime h X c t y U hy hU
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

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_forms_eq_zero₃_atEveryPrime (h : InAtEveryPrime p) {Y : CtxAtEveryPrime p} {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (a : M.B) (ha : ∀ j, form (z.c j) a = 0) : a = 0 := by
  obtain ⟨e, he, h4⟩ := (h.cl Y M z).2.1
  have h5 := h4 a
  simp only [PtAtEveryPrime.β, ha, map_zero, mul_zero, Finset.sum_const_zero, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))

theorem mem_of_form_values_coboundary_atEveryPrime (h : InAtEveryPrime p) (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p) {Y : CtxAtEveryPrime p} {M M0 : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hf : M.IsFull) {k : ℕ}
    {W : Subgroup Y.F} (hW : M0.IsModPowerKernel k W) (hle : M.V ≤ W) {γ : Y.F} (hγ : γ ∈ M0.V) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : z.Grp H) (a0 a1 : Fin (M.d + 1) → ℂ_[p]) (b0 : M.B) (hb : ∀ j, a0 j = a1 j + form (z.c j) b0)
    (hσ : ∀ σ : Y.H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ c0 ∈ M.V, ∃ c1 ∈ M.V, c1 * γ = Y.ρ σ γ * c0 ∧ ∀ j,
      form (z.c j) (M.ab c0) = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a0 j - a0 j ∧
      form (z.c j) (M.ab c1) = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a1 j - a1 j) :
    γ ∈ W := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := Y.hyp.1.1
    omega
  have hle0 : M.V ≤ M0.V := fun v hv => ((hW v).mp (hle hv)).1
  obtain ⟨z0⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.1
  obtain ⟨pr, hpr⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.2.2.1 M hle0 hf
  obtain ⟨U0, hU0, -⟩ := (h.cl Y M0 z0).2.2.2.2.2.2.2.1
  obtain ⟨v0, hv0, rfl⟩ := CU.exists_mem_ab_eq₅_atEveryPrime M b0
  have hg : γ * v0 ∈ M0.V := M0.V.mul_mem hγ (hle0 hv0)
  have hfix : ∀ σ : Y.H0, (σ : padicInertiaSubgroup p) ∈ H ⊓ U0 → M0.ab (Y.ρ σ (γ * v0)) = M0.ab (γ * v0) := fun σ hs => by
    obtain ⟨c0, h0, c1, h1, h2, h3⟩ := hσ σ hs.1
    have hρ : Y.ρ σ v0 ∈ M.V := (hH.2.2.1 σ hs.1 v0).mpr hv0
    have hργ : Y.ρ σ γ ∈ M0.V := (hU0.2.2.1 σ hs.2 γ).mpr hγ
    have h4 : M.ab c1 + M.ab (Y.ρ σ v0) + -(M.ab c0 + M.ab v0) = 0 := eq_zero_of_forms_eq_zero₃_atEveryPrime h z _ fun j => by
      rw [form_apply_add, form_apply_add, form_apply_neg, form_apply_add, (h3 j).1, (h3 j).2, hH.2.2.2 σ hs.1 v0 hv0, hb,
        galois_smul_add]
      ring
    have h5 := congrArg pr h4
    rw [map_add, map_add, map_neg, map_add, map_zero, ← hpr _ h1, ← hpr _ hρ, ← hpr _ h0, ← hpr _ hv0] at h5
    have h6 := congrArg M0.ab h2
    rw [CU.ab_mul₃_atEveryPrime M0 (hle0 h1) hγ, CU.ab_mul₃_atEveryPrime M0 hργ (hle0 h0)] at h6
    rw [map_mul, CU.ab_mul₃_atEveryPrime M0 hργ (hle0 hρ), CU.ab_mul₃_atEveryPrime M0 hγ (hle0 hv0)]
    linear_combination h5 - h6
  have h0 : M0.ab (γ * v0) = 0 := eq_zero_of_forms_eq_zero₃_atEveryPrime h z0 _ fun j => by
    refine z0.G.io.injective ((htw hp _ z0.G (H ⊓ U0) _ 1 (hH.1.inter hU0.1) fun σ u hu => ?_).trans (map_zero _).symm)
    have h1 : ∀ i, z0.G.io (chi p (u i)) * σ i (z0.G.io (form (z0.c j) (M0.ab (γ * v0)))) =
        z0.G.io (form (z0.c j) (M0.ab (γ * v0))) := fun i => by
      have h2 := hU0.2.2.2 ⟨u i, hU0.2.1 (hu i).1.2⟩ (hu i).1.2 _ hg j
      rw [hfix _ (hu i).1] at h2
      rw [(hu i).2.2.1, ← map_mul, ← h2]
    exact ⟨0, 1, by decide, by rw [h1, h1]⟩
  have h1 : γ * v0 ∈ W := (hW _).mpr ⟨hg, fun i => by rw [h0]; exact dvd_zero _⟩
  simpa using W.mul_mem h1 (W.inv_mem (hle hv0))
variable {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

theorem cap_cyc_mem_ker_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {f d : X.F} (hf : f ∈ U) (hd : d ∈ Cyc (f * y0 * f⁻¹)) : d ∈ U ∧ π d = 1 := by
  have h1 : d ∈ U := CU.cyc_le_of_isOpen_of_mem hc.1 (U.mul_mem (U.mul_mem hf hc.2.1) (U.inv_mem hf)) hd
  refine ⟨h1, (hc.2.2.2.2.2.1 d h1).mpr (Subgroup.topologicalClosure_mono ?_ hd)⟩
  rw [Subgroup.zpowers_le]
  exact Subgroup.subset_closure ⟨f, hf, rfl⟩

open AbsoluteGrothendieck.SenSplittingMarkedGroup in
theorem cap_pair_pullback_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {V' : Subgroup Y.F} {n : ℕ} {act : OpenInertiaAction p n} {ab : Y.F → Fin n → ℤ_[p]}
    (hP : Pair p Y.ρ V' act ab) : Pair p X.ρ (CU.capPreimageSubgroupAtEveryPrime hc V') act fun v => ab (π v) := by
  have hH : Y.H0 ≤ X.H0 := hc.2.2.2.2.2.2.2.1
  have hk : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ u ∈ CU.capPreimageSubgroupAtEveryPrime hc V', X.ρ σ u ∈ CU.capPreimageSubgroupAtEveryPrime hc V' := fun σ hσ u hu => by
    obtain ⟨h1, h2⟩ := CU.cap_proj_rho_comm_atEveryPrime hc σ ⟨σ, hP.1 hσ⟩ rfl hu.1
    exact ⟨h1, by rw [h2]; exact (hP.2.1 _ hσ _).mpr hu.2⟩
  refine ⟨hP.1.trans hH, fun σ hσ u => ⟨fun hu => ?_, hk σ hσ u⟩, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · rw [← CU.action_inv_apply_action₂_atEveryPrime X σ u]
    exact hk σ⁻¹ (act.G.inv_mem hσ) _ hu
  · exact (hP.2.2.1 i).1.comp (hc.2.2.1.mono fun v hv => hv.1) fun v hv => hv.2
  · change ab (π (a * b)) i = _
    rw [hc.2.2.2.1 a ha.1 b hb.1]
    exact (hP.2.2.1 i).2 _ ha.2 _ hb.2
  · obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    obtain ⟨u, hu, rfl⟩ := hc.2.2.2.2.1 v
    exact ⟨u, ⟨hu, hv⟩, rfl⟩
  · change ((ab (π (X.ρ σ v)) i : ℤ_[p]) : ℚ_[p]) = _
    rw [(CU.cap_proj_rho_comm_atEveryPrime hc σ ⟨σ, hP.1 hσ⟩ rfl hv.1).2]
    exact hP.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ hv.2 i

theorem cap_form_rho1_equivariant_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A') :
    ∃ U0 : Subgroup (padicAbsGaloisGroup p), IsOpen (U0 : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 →
      ∀ v ∈ CU.capPreimageSubgroupAtEveryPrime hc M.V, A.ρ1 u v ∈ CU.capPreimageSubgroupAtEveryPrime hc M.V ∧ ∀ j, form (z.c j) (M.ab (π (A.ρ1 u v))) =
        chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab (π v)) := by
  obtain ⟨U0, h0, h1⟩ := hz
  refine ⟨U0 ⊓ A'.G1, h0.inter A'.G1_open, fun u hu v hv => ?_⟩
  obtain ⟨h2, h3⟩ := hc.2.2.2.2.2.2.2.2.2 u ⟨u, hu.2⟩ rfl v hv.1
  obtain ⟨h4, h5⟩ := h1 ⟨u, hu.2⟩ hu.1 _ hv.2
  exact ⟨⟨h2, h3 ▸ h4⟩, fun j => h3 ▸ h5 j⟩

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem cap_foxDerivationMatrix_image_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {V' : Subgroup Y.F} {n R q : ℕ} {act : OpenInertiaAction p n}
    {ab : Y.F → Fin n → ℤ_[p]} (hP : Pair p Y.ρ V' act ab) {b' : Fin R → V'} {D' : Y.F → Fin R → padicIntMvPowerSeries p n}
    {U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p n)}
    (hF' : IsFoxDerivationMatrix (R := R) (m := 0) p Y.ρ V' V' act ab b' Fin.elim0 D' U') {b : Fin (R + q) → CU.capPreimageSubgroupAtEveryPrime hc V'}
    (hb : IsFreeProPBasis p (CU.capPreimageSubgroupAtEveryPrime hc V') (R + q) b) (hb1 : ∀ i, π (b (Fin.castAdd q i)) = b' i)
    (hb2 : ∀ k, π (b (Fin.natAdd R k)) = 1) {D : X.F → Fin (R + q) → padicIntMvPowerSeries p n}
    {U1 : padicInertiaSubgroup p → Matrix (Fin (R + q)) (Fin (R + q)) (padicIntMvPowerSeries p n)}
    (hF : IsFoxDerivationMatrix (R := R + q) (m := 0) p X.ρ (CU.capPreimageSubgroupAtEveryPrime hc V') (CU.capPreimageSubgroupAtEveryPrime hc V') act (fun v => ab (π v)) b Fin.elim0 D U1)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (v : Fin (R + q) → padicIntMvPowerSeries p n) (i : Fin R) :
    auxiliaryActionDatum p act U1 σ v (Fin.castAdd q i) = auxiliaryActionDatum p act U' σ (fun r => v (Fin.castAdd q r)) i := by
  have hP1 := cap_pair_pullback_atEveryPrime hc hP
  have hD : ∀ r, D (b r) = Pi.single r 1 := hF.2.1
  have hD' : ∀ r, D' (b' r) = Pi.single r 1 := hF'.2.1
  have h1 : D' 1 = 0 := CU.foxDerivative_one₂ hP.2.2.1 hF'.1
  have hπ : Continuous fun u : CU.capPreimageSubgroupAtEveryPrime hc V' => (⟨π u, u.2.2⟩ : V') :=
    (hc.2.2.1.comp_continuous continuous_subtype_val fun u : CU.capPreimageSubgroupAtEveryPrime hc V' => u.2.1).subtype_mk _
  have hE : ∀ u : CU.capPreimageSubgroupAtEveryPrime hc V', D u (Fin.castAdd q i) = D' (π u) i :=
    OpenGroupFoxCalculus.crossedMap_ext_of_basis hb (a := fun u => ab (π u)) (fun u w => OpenGroupFoxCalculus.abelianCoords_mul hP1.2.2.1 u.2 w.2)
      (fun k => OpenGroupFoxCalculus.isLocallyConstant_pi_fin fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hP1.2.2.1 j).1.domRestrict)
      (E1 := fun u => D u (Fin.castAdd q i)) (E2 := fun u => D' (π u) i)
      (fun u w => congrFun (hF.1 u u.2 w w.2) _)
      (fun u w => by
        change D' (π (u * w)) i = _
        rw [hc.2.2.2.1 _ u.2.1 _ w.2.1]
        exact congrFun (hF'.1 _ u.2.2 _ w.2.2) i)
      (fun k => hF.2.2.2.1 k _) (fun k => (hF'.2.2.2.1 k i).comp_continuous hπ)
      fun r => by
        change D (b r) _ = D' (π (b r)) i
        refine Fin.addCases (fun r => ?_) (fun r => ?_) r
        · rw [hD, hb1, hD', Pi.single_apply, Pi.single_apply]
          simp [Fin.ext_iff]
        · rw [hD, hb2, h1, Pi.single_eq_of_ne (fun h => by
            have := congrArg Fin.val h
            simp at this
            omega)]
          rfl
  have hcol : ∀ r, U1 σ (Fin.castAdd q i) r = auxiliaryActionDatum p act U' σ (D' (π (b r))) i := fun r => by
    have h2 := hF.2.2.2.2 ⟨σ, hP1.1 hσ⟩ hσ _ (b r).2
    have h3 : auxiliaryActionDatum p act U1 σ (D (b r)) = fun i => U1 σ i r := by rw [hD]; exact OpenGroupFoxCalculus.omv_single_eq_column _ _ _ _
    have h4 := hF'.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (b r).2.2
    rw [← (CU.cap_proj_rho_comm_atEveryPrime hc ⟨σ, hP1.1 hσ⟩ ⟨σ, hP.1 hσ⟩ rfl (b r).2.1).2] at h4
    exact (congrFun (h2.trans h3) _).symm.trans ((hE ⟨_, (hP1.2.1 _ hσ _).mpr (b r).2⟩).trans (congrFun h4 i))
  have h0 : auxiliaryActionDatum p act U' σ 0 = 0 := by
    have := OpenGroupFoxCalculus.omv_smul_semilinear act U' σ 0 0
    rwa [OpenGroupFoxCalculus.openActionSubst_map_zero, zero_smul, zero_smul] at this
  change ∑ r, U1 σ (Fin.castAdd q i) r * _ = ∑ r, U' σ i r * _
  rw [Fin.sum_univ_add]
  simp only [hcol, hb1, hb2, h1, h0, hD', OpenGroupFoxCalculus.omv_single_eq_column, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

end
