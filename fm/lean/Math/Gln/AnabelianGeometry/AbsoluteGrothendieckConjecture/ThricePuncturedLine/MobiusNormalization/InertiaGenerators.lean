import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lb_exp {ε ε' : ℕ → Qb p} (h : Eps p ε) (h' : Eps p ε') :
    ∃ u : ℤ_[p]ˣ, ∀ k : ℕ, ε' k = ε k ^ (PadicInt.toZModPow k (u : ℤ_[p])).val := by
  have hp : p.Prime := Fact.out
  have hm : ∀ k : ℕ, ∃ m : ℕ, ε k ^ m = ε' k := fun k => by
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    obtain ⟨m, -, hm⟩ := (h k).1.eq_pow_of_pow_eq_one (h' k).1.pow_eq_one
    exact ⟨m, hm⟩
  choose m hm using hm
  have hne : ∀ k : ℕ, ε k ≠ 0 := fun k => (h k).1.ne_zero (pow_ne_zero k hp.ne_zero)
  have hd : ∀ i : ℕ, (p : ℤ) ^ i ∣ (m (i + 1) : ℤ) - (m i : ℤ) := fun i => by
    have h1 : ε i ^ m (i + 1) = ε i ^ m i := by
      rw [hm i, ← (h' i).2, ← hm (i + 1), ← pow_mul, mul_comm, pow_mul, (h i).2]
    have h2 := ((h i).1.zpow_eq_one_iff_dvd ((m (i + 1) : ℤ) - (m i : ℤ))).1 (by
      rw [zpow_sub₀ (hne i), zpow_natCast, zpow_natCast, h1, div_self (pow_ne_zero _ (hne i))])
    exact_mod_cast h2
  let u : ℤ_[p] := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => (m i : ℤ)) p hd)
  have hu : ∀ k : ℕ, ε' k = ε k ^ (PadicInt.toZModPow k u).val := fun k => by
    have h1 : PadicInt.toZModPow k u = ((m k : ℤ) : ZMod (p ^ k)) :=
      PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => (m i : ℤ)) p hd k
    rw [h1, Int.cast_natCast, ZMod.val_natCast, ← hm k]
    conv_lhs => rw [← Nat.mod_add_div (m k) (p ^ k), pow_add, pow_mul, (h k).1.pow_eq_one, one_pow, mul_one]
  have hU : IsUnit u := by
    by_contra hn
    have h1 : u ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
      rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
      exact hn
    have h2 := hu 1
    rw [RingHom.mem_ker.1 h1, ZMod.val_zero, pow_zero] at h2
    exact (h' 1).1.ne_one (by rw [pow_one]; exact hp.one_lt) h2
  exact ⟨hU.unit, hu⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem lb_key {π : RatFuncAbsGaloisGroup p →* F} {ε : ℕ → Qb p} {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} {γ δ : RatFuncAbsGaloisGroup p}
    {e : Multiplicative ℤ_[p] →* F} {u : ℤ_[p]} (hF : ProP p F) (hπ : Continuous π) (hε : Eps p ε)
    (hγ : ScalesUniformiserRootsAtPlace p ε O d γ) (hI : Ine p O δ) (he : e (Multiplicative.ofAdd 1) = π γ)
    (hact : ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = un p d → δ r = cst p (ε k) ^ (PadicInt.toZModPow k u).val * r) :
    π δ = e (Multiplicative.ofAdd u) := by
  have hp : p.Prime := Fact.out
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (π δ)⁻¹ * e (Multiplicative.ofAdd u)))
    (fun h => hne (inv_mul_eq_one.1 (Eq.symm h)))
  refine hN ?_ rfl
  obtain ⟨k, hk⟩ := hF N.toSubgroup N.isOpen inferInstance
  have hn : 0 < p ^ k := pow_pos hp.pos k
  haveI : Finite (F ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero (hk ▸ hn.ne' : N.toSubgroup.index ≠ 0)
  haveI : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (un p d) hn
  let q := QuotientGroup.mk' N.toSubgroup
  have h1 := w84_Pow p ε O d γ _ k _ r (F ⧸ N.toSubgroup) (q.comp π) hε hγ hI (dvd_of_eq hk)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hπ)) hr (hact k r hr)
  set m := (PadicInt.toZModPow k u).val
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], u = m • (1 : ℤ_[p]) + p ^ k • w := by
    haveI : NeZero (p ^ k) := ⟨hn.ne'⟩
    have h2 : u - m ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
    obtain ⟨w, hw⟩ := h2
    exact ⟨w, by rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, ← hw]; ring⟩
  have h3 : q (e (Multiplicative.ofAdd u)) = q (π γ) ^ m := by
    have h4 : ∀ y : F ⧸ N.toSubgroup, y ^ p ^ k = 1 := fun y => by
      rw [← hk]; exact pow_card_eq_one'
    conv_lhs => rw [hw]
    rw [ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, he, h4,
      mul_one]
  show _ ∈ N.toSubgroup
  rw [← QuotientGroup.eq]
  exact h1.trans h3.symm

theorem lb_mark {n : ℕ} {x : Fin n → F} {d : Fin n → Option (Qb p)} {π : RatFuncAbsGaloisGroup p →* F} {ε ε' : ℕ → Qb p}
    (h : IsPi p x d π ε) (h' : Eps p ε') : ∃ u : ℤ_[p]ˣ, ∀ (c : Fin n) (O : ValuationSubring (RatFuncAlgClosure p)) (ν : RatFuncAbsGaloisGroup p),
      ScalesUniformiserRootsAtPlace p ε' O (d c) ν → ∃ f y : F, AbsoluteGrothendieck.GenusZeroProLGluing.IsPadicPower₂ p (x c) (u : ℤ_[p]) y ∧ π ν = f * y * f⁻¹ := by
  have hF := LineKummerCharacters.proP_of_isPi p h
  obtain ⟨u, hu⟩ := lb_exp p h.2.2.2.2.1 h'
  refine ⟨u, fun c O' ν hν => ?_⟩
  obtain ⟨O, γ, hγ, hc⟩ := h.2.2.2.2.2 c
  obtain ⟨v, hv⟩ := isConj_iff.1 hc
  obtain ⟨e, he, he1⟩ := proPPadicPowers_holds₂ p F (x c) hF
  obtain ⟨g, hg⟩ := ((w84_Nu p).2 (d c)).2.1 O' O hν.1 hγ.1
  have hI : Ine p O (g * ν * g⁻¹) := fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (ν (g.symm (g z))) ∈ O
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hν.2.1 z
  have key := lb_key p (e := (MulAut.conj v⁻¹).toMonoidHom.comp e) (u := (u : ℤ_[p])) hF h.2.1 h.2.2.2.2.1 hγ hI
    (by simp [he1, ← hv, mul_assoc]) (fun k r hr => by
      obtain ⟨r, rfl⟩ := g.surjective r
      have h1 : r ^ p ^ k = un p (d c) := by
        apply g.injective
        rw [map_pow, hr, galois_apply_un]
      show g (ν (g.symm (g r))) = _
      rw [g.symm_apply_apply, hν.2.2 k r h1, map_mul, galois_fixes_const₂, hu k, in_cst_pow])
  refine ⟨(π g)⁻¹ * v⁻¹, e (Multiplicative.ofAdd (u : ℤ_[p])), ⟨e, he, he1, rfl⟩, ?_⟩
  have k2 : π g * π ν * (π g)⁻¹ = v⁻¹ * e (Multiplicative.ofAdd (u : ℤ_[p])) * v := by
    rw [← map_inv, ← map_mul, ← map_mul, key]; simp
  calc π ν = (π g)⁻¹ * (π g * π ν * (π g)⁻¹) * π g := by group
    _ = _ := by rw [k2]; group

end
end AbsoluteGrothendieck.ThricePuncturedLine
