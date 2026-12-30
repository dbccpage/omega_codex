import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction

private def actionAlongInjective {k : Type} [Field k] {Z : NodalCurve k} {Γ Γ' : Type} [Group Γ] [Group Γ'] (B : Z.Ac Γ) (e : Γ' →* Γ)
    (he : Function.Injective e) : Z.Ac Γ' where
  V := B.V.comp e
  H := B.H.comp e
  s := fun γ η => B.s (e γ) η
  ι := fun γ η => B.ι (e γ) η
  P := B.P.comp e
  F := B.F.comp e
  pv := fun γ z => B.pv (e γ) z
  ph := fun γ z => B.ph (e γ) z
  fv := fun γ => B.fv (e γ)
  fp := fun γ => B.fp (e γ)
  fr := fun γ z h => (B.fr (e γ) z h).imp_left fun h1 => he (by rw [h1, map_one])

private lemma odd_orderOf_of_isPGroup {p : ℕ} {Γ : Type} [Group Γ] (hp : p.Prime) (h2 : p ≠ 2) (hG : IsPGroup p Γ) (γ : Γ) :
    Odd (orderOf γ) := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 hG γ
  rw [hn]
  exact (hp.odd_of_ne_two h2).pow

private lemma act_ne_reverse_of_odd_orderOf {Y : GenusWeightedGraph} {Γ : Type} [Group Γ] (A : Y.Ac Γ) (δ : Γ) (ho : Odd (orderOf δ)) (η : Y.H) :
    A.H δ η ≠ Y.ι η := by
  intro h
  obtain ⟨n, hn⟩ := ho
  have h2 : A.H (δ ^ 2) η = η := by
    rw [pow_two, map_mul, Equiv.Perm.mul_apply, h, ← A.ι, h, (Y.inv η).1]
  have h3 : ∀ j : ℕ, A.H ((δ ^ 2) ^ j) η = η := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, Equiv.Perm.mul_apply, h2, ih]
  have h4 : δ * (δ ^ 2) ^ n = 1 := by
    rw [← pow_mul, ← pow_succ', ← hn, pow_orderOf_eq_one]
  have h5 : A.H (δ * (δ ^ 2) ^ n) η = η := by rw [h4]; simp
  rw [map_mul, Equiv.Perm.mul_apply, h3, h] at h5
  exact (Y.inv η).2 h5

private lemma exists_fix_vertex_move_edge {Y : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] (A : Y.Ac Γ) (G : Subgroup Γ) {p : ℕ} (hp : p.Prime)
    (hE : IsElementaryAbelianQuotient p ⊥ G) (η : Y.H) (x : G) (hx : ∀ γ : G, γ ∈ Subgroup.zpowers x ↔ A.H γ η = η)
    (hv : p ^ 2 ≤ {γ ∈ G | A.V γ (Y.s η) = Y.s η}.ncard) :
    ∃ γ ∈ G, A.V γ (Y.s η) = Y.s η ∧ A.H γ η ≠ η := by
  by_contra hc
  have hs : {γ ∈ G | A.V γ (Y.s η) = Y.s η} ⊆ (Subgroup.zpowers (x : Γ) : Set Γ) := by
    rintro γ ⟨h1, h2⟩
    have h3 : A.H γ η = η := by
      by_contra h3
      exact hc ⟨γ, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := (hx ⟨γ, h1⟩).2 h3
    exact ⟨j, by simpa using congrArg Subtype.val hj⟩
  have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
  have h2 : (Subgroup.zpowers (x : Γ) : Set Γ).ncard = orderOf (x : Γ) := by
    rw [← Nat.card_zpowers]; rfl
  have h3 : orderOf (x : Γ) ≤ p :=
    Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (Subgroup.mem_bot.1 (hE x x.2).1))
  have h4 := hp.two_le
  nlinarith

theorem nodalCurveFixedElements_of_genusGrowth : NodalCurveReduction.CoveringStatement₂ → NodalCurveReduction.QuotientStatement → SharpCount₂ → GenusGrowthRamifiedEdges → FlowOverEdgeExists → G1L → FixedPointElementsNodalImage → NodalCurveFixedElements := by
  intro hcov hquo hsh hgr hfl hg1 hfa k _ _ _ X h ω hcn hcq hh hbs p m Γ Γ' _ _ _ φ A ρ F hP hφ hE hc hD heu hdg hch hρ γ hγ
  have hp : p.Prime := hD.1
  have h2 : p ≠ 2 := hD.2.1
  obtain ⟨Z, q, r, hw, hkm, hac⟩ := hquo k p X Γ A φ.ker hp h2 hP
  have hkm := hkm hE
  obtain ⟨B⟩ := hac
  obtain ⟨zc, ze, -⟩ := hcov p X.G Γ A.toAc φ.ker Z.G q r hp h2 hP hcn hw
  have ze' : Z.G.eu = m - 2 := by
    rw [heu, hc] at ze
    push_cast at ze
    exact (mul_left_cancel₀ (pow_ne_zero m (Int.natCast_ne_zero.2 hp.ne_zero)) ze).symm
  have zd : ∀ w, 0 < Z.G.dg w := by
    intro w
    obtain ⟨v, rfl⟩ := hw.sq.1 w
    have h1 := hdg v
    rw [hw.hu v] at h1
    by_contra h0
    exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (not_lt.1 h0)))
  let e := (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm
  obtain ⟨zb, zg⟩ := hg1 k p Z Γ' (actionAlongInjective B e.toMonoidHom e.injective) zc zd (ze' ▸ hD)
  obtain ⟨s1, s2⟩ := hsh p X.G Γ A.toAc φ.ker Z.G q r hp h2 hP hcn hw m hE hkm hc ze'
  have g2 : ∀ v, 2 ≤ X.G.g v := fun v =>
    (hgr p X.G Γ A.toAc φ.ker Z.G q r hp h2 hP hcn hw (fun η => s1 η (zb _)) v (hdg v)).2 (zg _)
  obtain ⟨x, hx, -⟩ := hkm
  have fl := hfl p X.G Γ A.toAc φ.ker Z.G q r hp h2 hP hcn hw fun η =>
    exists_fix_vertex_move_edge A.toAc φ.ker hp hE η (x (r η)) (hx η)
      (le_trans (Nat.pow_le_pow_right hp.pos (by have := zg (q (X.G.s η)); omega)) (s2 _))
  refine ((hfa k X h ω hcn hcq hh hbs Γ A ρ F γ hch hρ).2 g2 (odd_orderOf_of_isPGroup hp h2 hP γ) hγ).imp_right ?_
  rintro ⟨η, hη⟩
  obtain ⟨a, ha, a0, hs⟩ := fl η
  have hb : X.G.HalfEdgeWeightCondition fun θ => (a θ : k) := by
    refine ⟨fun θ => ?_, fun v => ?_⟩
    · show ((a _ : ℚ) : k) = -((a _ : ℚ) : k)
      rw [ha.1, Rat.cast_neg]
    · have := congrArg (fun t : ℚ => (t : k)) (ha.2 v)
      simpa [Rat.cast_sum] using this
  have a1 : a (A.H γ η) ≠ 0 := by
    intro h0
    have := hη _ hb (by show ((a _ : ℚ) : k) = 0; rw [h0, Rat.cast_zero])
    exact a0 (Rat.cast_eq_zero.1 this)
  rcases hs _ a1 with h1 | h1
  · obtain ⟨g, hg, h3⟩ := (hw.sr.2 _ _).1 h1
    refine ⟨η, g * γ, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]; exact h3
    · rw [map_mul, MonoidHom.mem_ker.1 hg, one_mul]
  · rw [(hw.s η).2] at h1
    obtain ⟨g, -, h3⟩ := (hw.sr.2 _ _).1 h1
    refine absurd ?_ (act_ne_reverse_of_odd_orderOf A.toAc (g * γ) (odd_orderOf_of_isPGroup hp h2 hP _) η)
    rw [map_mul, Equiv.Perm.mul_apply]; exact h3
end ProPGrothendieck.SurfaceActionLimitTower.J
