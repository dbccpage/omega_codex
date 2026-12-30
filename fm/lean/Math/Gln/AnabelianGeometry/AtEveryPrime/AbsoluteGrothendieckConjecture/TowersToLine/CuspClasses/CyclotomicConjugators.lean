import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CyclotomicConjugators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Centraliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Multiplicative AbsoluteGrothendieck.SenDataFromTilt.Stmt in
theorem exists_conjugators_cyclotomic_power_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F)
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hU : IsOpen (U : Set X.F)) :
    ∃ e : Multiplicative ℤ_[p] →* X.F, Continuous e ∧ e (ofAdd 1) = y ∧
      (∀ (σ : padicInertiaSubgroup p) (g : X.F), g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ ∈ Cyc (t * X.x c * t⁻¹) →
        g ∈ Cyc (t * X.x c * t⁻¹)) ∧ (∀ a, e a ∈ Cyc (t * X.x c * t⁻¹)) ∧
      (∀ σ : X.H0, ∃ g, X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹) ∧
      ∀ W : Set X.F, IsOpen W → 1 ∈ W → ∀ᶠ σ : X.H0 in 𝓝 1, ∀ g, X.ρ σ y = g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ →
        ∃ c' ∈ W, ∃ i ∈ Cyc (t * X.x c * t⁻¹), g = c' * i := by
  have descentField1 := CU.genusZeroGroupCentreless_of_in_atEveryPrime p h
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

end AbsoluteGrothendieck.TowerFormsPoints.KY
