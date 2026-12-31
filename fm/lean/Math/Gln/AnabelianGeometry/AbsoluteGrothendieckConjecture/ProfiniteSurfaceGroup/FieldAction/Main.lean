import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.OpenNormalSubgroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ac_iso (hUp : Up_Cut) (malnormal_quotientKernel : Mal_Cut p) (hSub : Sub_Cut) (hNum : Num_Cut p) (hTr : Tr_Cut p) : Iso_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x U EU F1 _ _ _ _ _ _ q g1 n1 α1 β1 y cb tb KK _ _ ac KK' _ _ ac' hΓ hπ hs h1 h3 hP
    hK hN hE hm hq hL hI hM hA hA'
  have := TowerChain.as_cpt p hπ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨m1, -, m3⟩ := malnormal_quotientKernel hp π.ker n x U F1 q g1 n1 α1 β1 y cb tb hN.1 (TowerChain.as_normal p hN) hq hL hI hM
  have hnum := hNum π.ker g n α β x U F1 q g1 n1 α1 β1 y h1 h3 hP hN.1 hq hM
  have hz : 2 * (g1 : ℤ) - 2 + n1 = U.index * (2 * (g : ℤ) - 2 + n) := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * g + n = r + 2 := ⟨2 * g + n - 2, by omega⟩
    rw [hr, Nat.add_sub_cancel] at hnum
    have e1 : 2 * (g : ℤ) - 2 + n = r := by omega
    have e2 : ((2 * g1 + n1 : ℕ) : ℤ) = ((U.index * r + 2 : ℕ) : ℤ) := congrArg _ hnum
    push_cast at e2
    rw [e1]
    linarith
  obtain ⟨af, g2, a1, a2, a3⟩ := hSub (Qb p) π.ker g n x _ U F1 q n1 y cb tb KK _ hA.2.2 m1 hN.1 hq.1 hq.2.1 rfl hL hI
  obtain ⟨af', g3, b1, b2, b3⟩ := hSub (Qb p) π.ker g n x _ U F1 q n1 y cb tb KK' _ hA'.2.2 m1 hN.1 hq.1 hq.2.1 rfl hL hI
  obtain rfl : g1 = g2 := by omega
  obtain rfl : g1 = g3 := by omega
  obtain ⟨κ, hκ⟩ := ac_kap p hUp hπ hN hq
  have ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)) := by
    have h := ac_open p (EU := ⊤) hπ hE le_top isOpen_univ (by
      convert hΓ using 2
      refine le_antisymm ?_ fun σ hσ => ?_
      · rintro _ ⟨e, rfl⟩
        exact (π e).2
      · obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
        exact ⟨⟨e, trivial⟩, congrArg Subtype.val he⟩)
    rwa [subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype]
  have T := fun e : E => hTr hp F1 g1 n1 α1 β1 y KK af KK' af' EU (subgroupGaloisProjection p π EU) (ac.comp EU.subtype)
    (ac'.comp EU.subtype) (κ.comp EU.subtype) (π e : padicAbsGaloisGroup p) (κ e) ((hUp p π.ker U hN.1).2 F1 q hq).1 hM a2 b2
    (action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho (fun d => hA.1 d) (fun z => (hA.2.1 z).preimage continuous_subtype_val) a1)
    (action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho (fun d => hA'.1 d) (fun z => (hA'.2.1 z).preimage continuous_subtype_val) b1)
    (fun d f => ⟨extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) a1 d f, extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) b1 d f⟩)
    (hκ e).1 (m3 _ _ (TowerChain.as_cont p π e) (TowerChain.as_iff p hN e) (hK e) (hκ e).2) (ac_germ p hπ hN hE hm ho κ e)
  obtain ⟨θ, ⟨t1, t2⟩, -⟩ := T 1
  rw [map_one] at t1 t2
  have t1' : ∀ s : Qb p, θ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK' s := t1
  have t2' : ∀ (f : F1) (z : KK), θ (af f z) = af' f (θ z) := t2
  refine ⟨AlgEquiv.ofRingEquiv (f := θ) t1', fun e z => ?_⟩
  have cj : ∀ {K : Type} [Field K] {c : E →* RingAut K} {a : F1 →* RingAut K},
      (∀ u : U, c ((u : π.ker) : E) = a (q u)) → ∀ (f : F1) (w : K), c e (a f w) = a (κ e f) (c e w) := by
    intro K _ c a h f w
    obtain ⟨u, rfl⟩ := hq.2.1 f
    rw [← (hκ e).2 u ⟨_, hN.2 e _ u.2⟩ rfl, ← h, ← h, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    simp
  have h := (T e).unique (y₁ := (ac e : KK ≃+* KK).trans θ) (y₂ := θ.trans (ac' e : KK' ≃+* KK'))
    ⟨fun s => by rw [RingEquiv.trans_apply, hA.1 e s, t1'], fun f w => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← t2']
      exact congrArg θ (cj a1 f w)⟩
    ⟨fun s => by rw [RingEquiv.trans_apply, t1', hA'.1 e s], fun f w => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, t2']
      exact cj b1 f _⟩
  exact DFunLike.congr_fun h z

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
