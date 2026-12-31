import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.OpenNormalSubgroupReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements

namespace AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SmoothCurveNoNode AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem noStableClass_of_open_normal_subgroup_atEveryPrime (hCen : TowerFormsPoints.CentraliserPropertiesAtEveryPrime p) : Red_Cut_atEveryPrime p := by
  classical
  intro X Y A B ι hsub hNY
  obtain ⟨hιc, hιi, hιo, hιn, hG, hρ, hcY, -⟩ := hsub
  have mX := DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p X.F X.g X.n X.α X.β X.x X.hyp.1.2.2.1 X.hyp.2.1
  have mY := DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p Y.F Y.g Y.n Y.α Y.β Y.x Y.hyp.1.2.2.1 Y.hyp.2.1
  rintro c hc hx ⟨H, hH, hHc⟩
  have hfin : Finite (X.F ⧸ ι.range) := Subgroup.quotient_finite_of_isOpen _ hιo
  obtain ⟨a, b, hab, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (QuotientGroup.mk (c ^ k) : X.F ⧸ ι.range))
  rw [QuotientGroup.eq] at he
  obtain ⟨c', hc'⟩ := he
  have hc'eq : ι c' = c ^ ((b : ℤ) - a) := by
    rw [hc', show ((b : ℤ) - a) = -(a : ℤ) + b by ring, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
  set m : ℤ := (b : ℤ) - a with hm
  obtain ⟨e, -, he1, -, hinj⟩ := mX.2.2 c
  have hne : c ^ m ≠ 1 := by
    have hcm : c ^ m = e (Multiplicative.ofAdd ((m : ℤ_[p]))) := by
      rw [← zsmul_one, ofAdd_zsmul, map_zpow, he1]
    rw [hcm, ← map_one e]
    intro h
    have h1 := hinj hc.1 h
    have h2 : ((m : ℤ_[p])) = 0 := by simpa using congrArg Multiplicative.toAdd h1
    have h3 : m = 0 := by exact_mod_cast h2
    omega
  have hc'ne : c' ≠ 1 := fun h => hne (by rw [← hc'eq, h, map_one])
  obtain ⟨c'', hmax, hc'c''⟩ := mY.1 c' hc'ne
  have hcm_mem : c ^ m ∈ Cyc c := Subgroup.zpow_mem _ (mem_procyclic_self₂ c) m
  have hnc : c'' ∉ Cusp Y.x := by
    rintro ⟨e0, s0, hs0⟩
    obtain ⟨c1, t1, h1⟩ := hcY e0 s0
    have : ι c' ∈ Cyc (t1 * X.x c1 * t1⁻¹) := (h1 c').1 (procyclic_le_of_mem hs0 hc'c'')
    rw [hc'eq] at this
    exact hx ⟨c1, t1, (hCen X c1 t1 (c ^ m) this hne).2.1 c hcm_mem (mem_procyclic_self₂ c)⟩
  have hcomm : c' * c'' = c'' * c' := mul_comm_of_mem_procyclic hc'c'' (mem_procyclic_self₂ c'')
  have hι'' : ι c'' ∈ Cyc c := by
    refine mX.2.1 c (ι c'') (c ^ m) hc hne hcm_mem ?_
    have : ι c'' * c ^ m * (ι c'')⁻¹ = c ^ m := by
      rw [← hc'eq, ← map_inv, ← map_mul, ← map_mul, ← hcomm, mul_inv_cancel_right]
    rw [this]; exact hcm_mem
  let zf : X.F ⧸ ι.range → Y.F := fun q =>
    if h : ∃ z : Y.F, MaxCyc z ∧ ι z ∈ Cyc (q.out * c * q.out⁻¹) then h.choose else 1
  have hsame : ∀ (d1 d2 : Y.F) (g : X.F), MaxCyc d1 → MaxCyc d2 → ι d1 ∈ Cyc g → ι d2 ∈ Cyc g →
      Cyc d1 = Cyc d2 := by
    intro d1 d2 g h1 h2 m1 m2
    have hcm : ι (d2 * d1 * d2⁻¹) = ι d1 := by
      rw [map_mul, map_mul, map_inv, mul_comm_of_mem_procyclic m2 m1, mul_inv_cancel_right]
    have e3 : d2 * d1 * d2⁻¹ = d1 := hιi hcm
    have hd : d2 ∈ Cyc d1 := mY.2.1 d1 d2 d1 h1 h1.1 (mem_procyclic_self₂ d1) (by rw [e3]; exact mem_procyclic_self₂ d1)
    exact le_antisymm (h2.2 d1 (procyclic_le_of_mem hd)) (procyclic_le_of_mem hd)
  have key : ∀ τ : B.G1, (τ : padicAbsGaloisGroup p) ∈ H → ∃ z ∈ Set.range zf, ConjCyc z (B.ρ1 τ c'') := by
    intro τ hτ
    let σ : A.G1 := ⟨τ, hG τ.2⟩
    obtain ⟨t, ht⟩ := hHc σ hτ
    have hA := continuous_mulAut_action_and_symm A.ρ1 A.cont σ
    have hB := continuous_mulAut_action_and_symm B.ρ1 B.cont τ
    have m1 : ι (B.ρ1 τ c'') ∈ Cyc (t * c * t⁻¹) := by
      rw [hρ τ σ c'' rfl, ← ht]; exact map_mem_procyclic_map (A.ρ1 σ) hA.1 hA.2 hι''
    obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul ι.range t
    have hg : (QuotientGroup.mk t : X.F ⧸ ι.range).out * t⁻¹ ∈ ι.range := by
      rw [hh0]; exact hιn.conj_mem _ h0.2 t
    obtain ⟨y0, hy0⟩ := hg
    set r := (QuotientGroup.mk t : X.F ⧸ ι.range).out with hr
    have m2 : ι (y0 * B.ρ1 τ c'' * y0⁻¹) ∈ Cyc (r * c * r⁻¹) := by
      have := conj_mem_procyclic_conj (r * t⁻¹) m1
      rw [show r * t⁻¹ * (t * c * t⁻¹) * (r * t⁻¹)⁻¹ = r * c * r⁻¹ by group] at this
      rw [map_mul, map_mul, map_inv, hy0]; exact this
    have hd'max : MaxCyc (y0 * B.ρ1 τ c'' * y0⁻¹) :=
      maxProcyclic_conj y0 ((maxProcyclic_map_iff (B.ρ1 τ) hB.1 hB.2 c'').2 hmax)
    have hex : ∃ z : Y.F, MaxCyc z ∧ ι z ∈ Cyc (r * c * r⁻¹) := ⟨_, hd'max, m2⟩
    have hz : zf (QuotientGroup.mk t) = hex.choose := by
      simp only [zf]; exact dif_pos hex
    have hzd : Cyc (zf (QuotientGroup.mk t)) = Cyc (y0 * B.ρ1 τ c'' * y0⁻¹) := by
      rw [hz]; exact hsame _ _ _ hex.choose_spec.1 hd'max hex.choose_spec.2 m2
    refine ⟨zf (QuotientGroup.mk t), ⟨_, rfl⟩, y0⁻¹, ?_⟩
    rw [procyclic_conj_congr y0⁻¹ _ _ hzd]; congr 1; group
  let G' : Subgroup B.G1 := H.comap B.G1.subtype
  let ρ' : G' →* MulAut Y.F := B.ρ1.comp G'.subtype
  have hcont' : Continuous fun q : G' × Y.F => ρ' q.1 q.2 :=
    B.cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hop := isOpen_procyclicClassStabiliser ρ' hcont' c'' _ (Set.finite_range zf) fun σ => key σ.1 σ.2
  refine hNY c'' hmax hnc ⟨((procyclicClassStabiliser ρ' hcont' c'').map G'.subtype).map B.G1.subtype, ?_, fun τ hτ => ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_map]
    exact B.G1_open.isOpenMap_subtype_val _
      ((hH.preimage continuous_subtype_val).isOpenMap_subtype_val _ hop)
  · obtain ⟨τ1, hτ1, e1⟩ := Subgroup.mem_map.1 hτ
    obtain ⟨τ2, hτ2, e2⟩ := Subgroup.mem_map.1 hτ1
    have : τ1 = τ := Subtype.ext e1
    subst this
    subst e2
    exact hτ2

end

end AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
