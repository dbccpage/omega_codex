import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g k : ℕ} {α β : Fin g → (⊤ : Subgroup F)}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem surfaceGroup_not_procyclic (hM : SurfSys p ⊤ g α β) (z : F) (h : ∀ s : F, s ∈ Cyc z) : False := by
  have h2 := hM.1
  let i0 : Fin g := ⟨0, by omega⟩
  have hP : IsPGroup p (Multiplicative (ZMod p × ZMod p)) :=
    IsPGroup.of_card (n := 2) (by simp [pow_two])
  obtain ⟨t, ⟨ht, ha, hb⟩, -⟩ := hM.2.2 (Multiplicative (ZMod p × ZMod p)) hP
    (fun _ => Multiplicative.ofAdd (1, 0)) (fun _ => Multiplicative.ofAdd (0, 1)) (by
      rw [List.prod_eq_one]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      rw [mul_comm (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)))]
      group)
  let s : F →* Multiplicative (ZMod p × ZMod p) := t.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
  have hs : IsLocallyConstant s := ht.comp_continuous (continuous_id.subtype_mk _)
  have key : ∀ x : F, s x ∈ Subgroup.zpowers (s z) := fun x =>
    Subgroup.topologicalClosure_minimal (Subgroup.zpowers z) (t := (Subgroup.zpowers (s z)).comap s)
      (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers _)) ⟨hs {a | a ∉ Subgroup.zpowers (s z)}⟩ (h x)
  obtain ⟨m, hm⟩ := key (α i0)
  obtain ⟨n, hn⟩ := key (β i0)
  have e1 := congrArg Multiplicative.toAdd (hm.trans (ha i0))
  have e2 := congrArg Multiplicative.toAdd (hn.trans (hb i0))
  simp only [toAdd_zpow, toAdd_ofAdd, Prod.ext_iff, zsmul_eq_mul, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_intCast, Prod.snd_intCast] at e1 e2
  apply one_ne_zero (α := ZMod p)
  linear_combination (-(n : ZMod p) * (s z).toAdd.2) * e1.1 - e2.2 + ((n : ZMod p) * (s z).toAdd.1) * e1.2

variable (p) in
theorem malnormal_main : Mal_Cut p := by
  intro F _ _ _ _ _ _ g a b hP hM
  obtain ⟨hTors, -, hMax, -, -, hSelf, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p
  have hb : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  have h1 : ∀ d : F, d ≠ 1 → ∃ c : F, MaxCyc c ∧ d ∈ Cyc c := fun d hd =>
    (hMax F g a b hP hM d hd).imp fun c h => h.symm
  have h2 : ∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c := by
    intro c s d hc hd hdc hsd
    by_contra hsn
    have hmem : s * d * s⁻¹ ∈ Cyc c ⊓ Cyc (s * c * s⁻¹) := ⟨hsd, conj_mem_cyc_conj_of_mem₂ s hdc⟩
    rw [hSelf F g a b hP hM c s hc hsn, Subgroup.mem_bot] at hmem
    exact hd (by
      calc d = s⁻¹ * (s * d * s⁻¹) * s := by group
        _ = 1 := by rw [hmem]; group)
  refine ⟨h1, h2, fun c => ?_, fun c hc => ?_⟩
  · obtain ⟨e, he, he1, hr'⟩ := exists_padicInt_hom_range_cyc p hP c
    refine ⟨e, he, he1, ?_, fun hc => ?_⟩
    · ext z
      rw [hr', MonoidHom.mem_range]
    · rw [injective_iff_map_eq_one]
      intro a' ha
      by_contra ha1
      have ha0 : Multiplicative.toAdd a' ≠ 0 := fun h => ha1 (by rw [← ofAdd_toAdd a', h]; rfl)
      have hs := PadicInt.unitCoeff_spec ha0
      have h1 := Top.padicPower_mul_mem_cyc p e he (Multiplicative.toAdd a') ((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]ˣ)
      rw [ofAdd_toAdd, ha] at h1
      have h2 := Subgroup.mem_bot.1 (hb h1)
      have h3 : (((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Multiplicative.toAdd a' =
          (p ^ (Multiplicative.toAdd a').valuation : ℕ) • (1 : ℤ_[p]) := by
        rw [Units.inv_mul_eq_iff_eq_mul, nsmul_one]
        push_cast
        exact hs
      rw [h3, ofAdd_nsmul, map_pow, he1] at h2
      exact hc (hTors F g a b hP hM c _ (pow_pos (Fact.out : p.Prime).pos _) h2)
  · by_contra h0
    obtain ⟨z, hz, hcz⟩ := h1 c h0
    exact surfaceGroup_not_procyclic hM z fun s => h2 z s c hz h0 hcz (by rwa [hc, mul_inv_cancel_right])

theorem as_norm (hP : ProP p F) (hM : SurfSys p ⊤ g α β) {y s : F} (hy : MaxCyc y)
    (h : s * y * s⁻¹ ∈ Cyc y) : s ∈ Cyc y :=
  (malnormal_main p F g α β hP hM).2.1 y s y hy hy.1 (grp_self y) h

theorem as_center (hP : ProP p F) (hM : SurfSys p ⊤ g α β) {c : F} (hc : ∀ s : F, s * c = c * s) : c = 1 :=
  (malnormal_main p F g α β hP hM).2.2.2 c hc

theorem padicPow_exponent_unique (hP : ProP p F) (hM : SurfSys p ⊤ g α β) {y w : F} {u u' : ℤ_[p]} (hy : y ≠ 1)
    (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p y u' w) : u = u' := by
  obtain ⟨e, he, he1, -, hi⟩ := (malnormal_main p F g α β hP hM).2.2.1 y
  exact Multiplicative.ofAdd.injective (hi hy ((padicPower_unique ⟨e, he, he1, rfl⟩ h).trans
    (padicPower_unique ⟨e, he, he1, rfl⟩ h').symm))

theorem exists_unit_padicPow_of_procyclic_eq (hP : ProP p F) (hM : SurfSys p ⊤ g α β) {y w : F} (hy : y ≠ 1) (h : Cyc w = Cyc y) :
    ∃ u : ℤ_[p]ˣ, IsPadicPower₄ p y u w := by
  obtain ⟨a, ha⟩ := exists_padicPower_of_mem_cyc hP (h ▸ grp_self w : w ∈ Cyc y)
  obtain ⟨b, hb⟩ := exists_padicPower_of_mem_cyc hP (h.symm ▸ grp_self y : y ∈ Cyc w)
  exact ⟨Units.mkOfMulEqOne a b (padicPow_exponent_unique hP hM hy (padicPower_trans ha hb) (padicPower_one_self ha)), ha⟩

theorem flag_generator_maximal_procyclic {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (hC : G.Cls (nl F)) (b : GraphFlag k 0) : MaxCyc (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have h := maxCyc_conj_of_maxCyc (G.t e)⁻¹ (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (as_edge hS e) (hC.1 e).1)
    rwa [show (G.t e)⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * (G.t e)⁻¹⁻¹ =
      G.y (Sum.inl (e, false)) by group] at h
  · exact (hC.1 e).1
  · exact j.elim0

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem not_mem_cusp_nl (z : F) : z ∉ Cusp (nl F) := fun ⟨j, _⟩ => j.elim0
end

end
end AbsoluteGrothendieck.NodalSurfaceGroup
