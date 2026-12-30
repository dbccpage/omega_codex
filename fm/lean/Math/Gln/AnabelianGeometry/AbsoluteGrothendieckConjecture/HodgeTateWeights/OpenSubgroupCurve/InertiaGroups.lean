import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem map_inertia_mem_cyc_of_nu (hP : ProP p F) {π : RatFuncAbsGaloisGroup p →* F} (hπ : Continuous π) {ε : ℕ → Qb p} (hε : Eps p ε)
    {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} {γ δ : RatFuncAbsGaloisGroup p} (hγ : ScalesUniformiserRootsAtPlace p ε O d γ) (hδ : Ine p O δ) :
    π δ ∈ Cyc (π γ) := by
  have hp : p.Prime := Fact.out
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro U hU hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul (π δ))) (by simpa using hy)
  obtain ⟨k, hk⟩ := hP N.toSubgroup N.isOpen inferInstance
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (un p d) hn
  obtain ⟨m, hm⟩ := LineKummerCharacters.exists_apply_eq_root_pow_mul p hn (hε k).1 (In.in_ne p hn hr) δ (by rw [hr, galois_apply_un])
  let φ : RatFuncAbsGaloisGroup p →* F ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp π
  have hφ : IsLocallyConstant φ := LineKummerCharacters.isLocallyConstant_of_eq_one_on_open₂ φ (π ⁻¹' (N.toSubgroup : Set F)) (N.isOpen.preimage hπ)
    (by simp) fun u hu => (QuotientGroup.eq_one_iff _).2 hu
  have h := w84_Pow p ε O d γ δ k m r _ φ hε hγ hδ (by rw [← hk]; exact dvd_rfl) hφ hr hm
  rw [← map_pow] at h
  have h2 : (π δ)⁻¹ * π (γ ^ m) ∈ N.toSubgroup := QuotientGroup.eq.1 h
  refine ⟨π γ ^ m, ?_, Subgroup.npow_mem_zpowers _ _⟩
  have h3 := hN h2
  simpa using h3

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_nu_map_eq_of_isPi {n : ℕ} {x : Fin n → F} {d : Fin n → Option (Qb p)} {π : RatFuncAbsGaloisGroup p →* F} {ε : ℕ → Qb p}
    (h : IsPi p x d π ε) (c : Fin n) :
    ∃ (O : ValuationSubring (RatFuncAlgClosure p)) (γ : RatFuncAbsGaloisGroup p), ScalesUniformiserRootsAtPlace p ε O (d c) γ ∧ π γ = x c := by
  obtain ⟨O, γ, hγ, hc⟩ := h.2.2.2.2.2 c
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  obtain ⟨g, rfl⟩ := h.2.2.1 u
  let O' : ValuationSubring (RatFuncAlgClosure p) := O.comap (g.symm : RatFuncAlgClosure p →+* RatFuncAlgClosure p)
  have hm : ∀ z : RatFuncAlgClosure p, z ∈ O' ↔ g.symm z ∈ O := fun z => Iff.rfl
  refine ⟨O', g * γ * g⁻¹, ⟨⟨fun a => ?_, ?_⟩, fun z => ?_, fun k r hr => ?_⟩, by rw [map_mul, map_mul, map_inv, hu]⟩
  · rw [hm, galois_fixes_const₂]
    exact hγ.1.1 a
  · rw [comap_valuation_lt_one_iff₆]
    show O.valuation (g.symm (un p (d c))) < 1
    rw [galois_apply_un]
    exact hγ.1.2
  · show _ ↔ g (γ (g.symm z)) ∈ O'
    rw [hm, hm, g.symm_apply_apply]
    exact hγ.2.1 _
  · show g (γ (g.symm r)) = _
    rw [hγ.2.2 k (g.symm r) (by rw [← map_pow, hr, galois_apply_un]), map_mul, galois_fixes_const₂, g.apply_symm_apply]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
