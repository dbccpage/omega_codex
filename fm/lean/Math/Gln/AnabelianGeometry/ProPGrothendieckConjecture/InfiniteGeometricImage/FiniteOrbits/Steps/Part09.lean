import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TowerAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.ChangeOfLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Multiplicative ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.SurfaceActionWeightCriterion
theorem false_of_conj_mem_closure_zpowers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : ℕ} (L1 L2 : G →* Multiplicative (ZMod N)) (h1 : IsLocallyConstant L1) (h2 : IsLocallyConstant L2) (T : Finset G) (hN : T.card < N)
    (z : ℕ → G) (z1 : ∀ k, L1 (z k) = ofAdd (k : ZMod N)) (z2 : ∀ k, L2 (z k) = ofAdd 1) (hT : ∀ k, ∃ t ∈ T, ∃ q, q * z k * q⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure) : False := by
  have key : ∀ k : ℕ, ∃ t ∈ T, ∃ s : ZMod N, s * (L1 t).toAdd = (k : ZMod N) ∧ s * (L2 t).toAdd = 1 := fun k => by
    obtain ⟨t, ht, q, hq⟩ := hT k
    let L := L1.prod L2
    have hL : IsLocallyConstant L := h1.prodMk h2
    have le : (Subgroup.zpowers t).topologicalClosure ≤ (Subgroup.zpowers (L t)).comap L :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers (L t))) ⟨hL (SetLike.coe (Subgroup.zpowers (L t)))ᶜ⟩
    obtain ⟨s, hs⟩ := le hq
    have e : L t ^ s = L (z k) := (show L t ^ s = _ from hs).trans (by rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left])
    refine ⟨t, ht, s, ?_, ?_⟩
    · have := congrArg (fun v => v.1.toAdd) e
      simpa [L, z1, Prod.pow_fst, toAdd_zpow, zsmul_eq_mul] using this
    · have := congrArg (fun v => v.2.toAdd) e
      simpa [L, z2, Prod.pow_snd, toAdd_zpow, zsmul_eq_mul] using this
  choose tt ht s e1 e2 using key
  obtain ⟨k, hk, k', hk', ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range N) (t := T) (by simpa using hN) (f := tt) fun k _ => ht k
  have ss : s k = s k' := by
    calc s k = s k * (s k' * (L2 (tt k')).toAdd) := by rw [e2, mul_one]
      _ = s k' * (s k * (L2 (tt k)).toAdd) := by rw [eq]; ring
      _ = s k' := by rw [e2, mul_one]
  have : (k : ZMod N) = k' := by rw [← e1 k, ← e1 k', ss, eq]
  have := (ZMod.natCast_eq_natCast_iff' k k' N).1 this
  rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hk), Nat.mod_eq_of_lt (Finset.mem_range.1 hk')] at this
  exact ne this
theorem constantVertexExample_of_hypotheses (db : MarkedSurfaceGroups.DoubleExists) (xm : MarkedSurfaceGroups.ExistsMemberAllMovingTypes) (kf : U.OrthogonalFamiliesFinite) : ConstantVertexExample := fun p hp o => by_contra fun H => xm p 2 1 1 o (by simp) le_rfl (by
  intro Ω Q E _ _ _ F _ S₀ R _ _ _ _ _ _ _ _ _ _ g n a b x j π u h1 _ s pr c1 c2 _ c4 c5 _ c7 e e' _ _
  subst e e'
  have : T2Space Q := .of_injective_continuous c2 c1
  obtain ⟨Y, i, i', r, t, w, d, f⟩ := db p Q 2 1 a b x o (fun U o _ => pr ⟨U, o⟩) s
  let M : MarkedGroupWithDouble p := ⟨Q, 2, 1, a, b, x, u, Y, i, i', r, t, w, fun U o _ => pr ⟨U, o⟩, s, fun c => ⟨(c7 c).1, (c7 c).2.1⟩, d, f⟩
  obtain ⟨c, n⟩ := exists_ne w
  obtain ⟨τ, cτ, h⟩ := SO.A.am_tw M n
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨E', _, _, _, j', κ, π', σ, l, -, -, ij, cπ, -, hj, cσ, cl, a5, a6⟩ := SurfaceGraphMultiplier.sd_E (Q := Y.Q) d.1 cτ
  refine H ⟨Y, fun ae => ?_⟩
  have cκ : Continuous fun z : E' × Y.Q => κ z.1 z.2 := (((cl.comp continuous_fst).mul (cτ.comp ((cπ.comp continuous_fst).prodMk continuous_snd))).mul (cl.comp continuous_fst).inv).congr
    fun z => (DFunLike.congr_fun (a6 z.1) z.2).symm
  have ir : MulAut.conj.range ≤ κ.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨j' q, MulEquiv.ext fun y => ij (by rw [hj]; simp)⟩
  have fo : ∀ y, HasFiniteCyclicOrbit κ (i y) := fun y => .of_forall fun e => ⟨l e, by
    rw [a6 e, MulAut.mul_apply, show τ (π' e) (i y) = i y from (h _).1 y]
    exact SO.M.self_mem_cyc₆ _⟩
  rcases ae E' κ cκ ir with cn | og
  · have tp : Filter.Tendsto (fun m : ℕ => σ (ofAdd (1 : ℤ_[p]) ^ p ^ m)) Filter.atTop (nhds 1) := by
      have := ((cσ.comp continuous_ofAdd).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(p : ℤ_[p])‖ < 1 from Padic.norm_p_lt_one))
      replace this : Filter.Tendsto (fun m : ℕ => σ (ofAdd ((p : ℤ_[p]) ^ m))) Filter.atTop (nhds 1) := by simpa [Function.comp_def] using this
      exact this.congr fun m => congrArg σ (by rw [← ofAdd_nsmul, nsmul_one, Nat.cast_pow])
    obtain ⟨m, y, hy⟩ := (tp.eventually cn).exists
    have z : MulAut.conj y = τ (ofAdd 1) ^ p ^ m := MulEquiv.ext fun v => by
      have := hy v trivial
      rw [a6, (a5 _).1, show l (σ (ofAdd (1 : ℤ_[p]) ^ p ^ m)) = 1 by simpa using (a5 (ofAdd (1 : ℤ_[p]) ^ p ^ m)).2 1, map_one, one_mul, map_pow] at this
      exact this.symm
    obtain ⟨ℓ, ⟨-, -, -, hl⟩, -⟩ := s.2.2.2 (Multiplicative (ZMod (p ^ p ^ m))) (.of_card (n := p ^ m) (by simp)) 1 1 (fun d => ofAdd (if d = c then 1 else -1)) (by
      rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]; fin_cases c <;> simp)
    have := congrArg (ℓ.comp r) ((DFunLike.congr_fun z (t c)).trans (map_pow τ _ (p ^ m) ▸ (h (ofAdd 1 ^ p ^ m)).2.2 c))
    simp only [MulAut.conj_apply, map_mul, map_inv, mul_inv_cancel_comm, if_true, map_pow, (M.lop c).2] at this
    rw [right_eq_mul, show ℓ.comp r (M.i (M.x c)) = _ from (congrArg ℓ (d.2.2.2.2.2.1 _)).trans (hl c), if_pos rfl, ← ofAdd_nsmul, nsmul_one] at this
    exact (pow_pos hp.out.pos m).ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (Nat.lt_pow_self hp.out.one_lt))
  · obtain ⟨T, hT⟩ := kf p Y {v | HasFiniteCyclicOrbit κ v} fun a ha b hb => og a b ha hb
    obtain ⟨ℓ1, ⟨q1, qa, qb, -⟩, -⟩ := s.2.2.2 (Multiplicative (ZMod (p ^ (T.card + 1)))) (.of_card (n := T.card + 1) (by simp)) (fun k => if k = 0 then ofAdd 1 else 1) 1 1 (by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel])
    obtain ⟨ℓ2, ⟨q2, ra, rb, -⟩, -⟩ := s.2.2.2 (Multiplicative (ZMod (p ^ (T.card + 1)))) (.of_card (n := T.card + 1) (by simp)) 1 (fun k => if k = 0 then ofAdd 1 else 1) 1 (by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel])
    exact false_of_conj_mem_closure_zpowers (ℓ1.comp r) (ℓ2.comp r) (q1.comp_continuous d.2.2.2.2.1) (q2.comp_continuous d.2.2.2.2.1) T ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.out.one_lt)) (fun k => i (a 0 ^ k * b 0))
      (fun k => show ℓ1 (r (i _)) = _ by rw [d.2.2.2.2.2.1, map_mul, map_pow, qa, qb, if_pos rfl, Pi.one_apply, mul_one, ← ofAdd_nsmul, nsmul_one])
      (fun k => show ℓ2 (r (i _)) = _ by rw [d.2.2.2.2.2.1, map_mul, map_pow, ra, rb, if_pos rfl, Pi.one_apply, one_pow, one_mul]) fun k => hT _ (fo _))
end ProPGrothendieck.SO.FiniteOrbits₃
