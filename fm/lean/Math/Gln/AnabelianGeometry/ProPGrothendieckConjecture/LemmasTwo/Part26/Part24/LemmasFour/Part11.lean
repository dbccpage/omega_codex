import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn IsResidueFieldOf DivisorDivisibleBy DividesOrders CoveringFullnessCondition)
section
variable {P : Type} [Group P] [TopologicalSpace P] (V : Subgroup P) (n : ℕ)
def levelCommonKernel : Subgroup V := ⨅ (f : V →* Multiplicative (ZMod n)) (_ : IsLocallyConstant f), f.ker
variable {V n}
theorem mem_levelCommonKernel_iff {d : V} : d ∈ levelCommonKernel V n ↔ ∀ f : V →* Multiplicative (ZMod n), IsLocallyConstant f → f d = 1 := by
  simp [levelCommonKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem coe_mem_levelKernel_iff_mem_levelCommonKernel {d : V} : (d : P) ∈ Lw V n ↔ d ∈ levelCommonKernel V n :=
  Subgroup.mem_map_iff_mem (f := V.subtype) V.subtype_injective
instance levelCommonKernel_normal : (levelCommonKernel V n).Normal := ⟨fun d hd g => mem_levelCommonKernel_iff.2 fun f hf => by
  rw [map_mul, map_mul, mem_levelCommonKernel_iff.1 hd f hf, mul_one, map_inv, mul_inv_cancel]⟩
theorem pow_mem_levelCommonKernel (a : V) : a ^ n ∈ levelCommonKernel V n := mem_levelCommonKernel_iff.2 fun f _ => by
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
theorem commutator_mem_levelCommonKernel (a b : V) : (a * b)⁻¹ * (b * a) ∈ levelCommonKernel V n := mem_levelCommonKernel_iff.2 fun f _ => by
  rw [map_mul, map_inv, map_mul, map_mul, mul_comm (f b), inv_mul_cancel]
theorem Lw_normal [IsTopologicalGroup P] (hV : V.Normal) : (Lw V n).Normal := ⟨by
  rintro _ ⟨d, hd, rfl⟩ g
  have m : g * (d : P) * g⁻¹ ∈ V := hV.conj_mem d.1 d.2 g
  refine (coe_mem_levelKernel_iff_mem_levelCommonKernel (d := ⟨_, m⟩)).2 (mem_levelCommonKernel_iff.2 fun f hf => ?_)
  let c : V →* V := (MulAut.conjNormal g : MulAut V).toMonoidHom
  have cc : Continuous c := Continuous.subtype_mk (by
    show Continuous fun z : V => ((MulAut.conjNormal g z : V) : P)
    simp only [MulAut.conjNormal_apply]
    fun_prop) _
  have := mem_levelCommonKernel_iff.1 hd (f.comp c) (hf.comp_continuous cc)
  rwa [MonoidHom.comp_apply, show c d = ⟨_, m⟩ from Subtype.ext (MulAut.conjNormal_apply g d)] at this⟩
end

theorem dvd_mapDomain_apply_of_dvd {A B : Type} (a : A →₀ ℤ) (s : A → B) (n : ℤ) (h : ∀ u, n ∣ a u) (w : B) : n ∣ a.mapDomain s w := by
  classical
  simp only [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.dvd_sum fun u _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact h u
  · exact dvd_zero _

theorem levelReducesToLevel_of (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (rc : CurvesPositiveChar.ReductionBasicStatement) (hs : CurvesPositiveChar.HS) (rd : CurvesPositiveChar.ReductionDivisorsAndGenus) (se : CurvesPositiveChar.TorsionRank) : LevelReducesToLevel := by
  intro p hp X ζ V hζ hV k _ ρ hρ n hn Y d r K R hK T d' r' K' R' _ ψ cp
  obtain ⟨ac, cp', hk⟩ := (rc p).2 k ρ hρ
  have n0 : n ≠ 0 := fun e => hn (e ▸ dvd_zero p)
  obtain ⟨hv, hc, dx, -⟩ := X.gd
  obtain ⟨-, -, gn, gal, -, mL, -, eig⟩ := km p X V.toOpenSubgroup _ rfl
  obtain ⟨Wo, ri, -, du, -, -⟩ := ly p X V.toOpenSubgroup n _ n0 rfl
  have Wn : (Lw V.toSubgroup n).Normal := Lw_normal V.isNormal'
  have WV : Lw V.toSubgroup n ≤ V.toSubgroup := by
    rintro _ ⟨e, -, rfl⟩
    exact e.2
  have iW : ¬ p ∣ (Lw V.toSubgroup n).index := by
    rw [← Subgroup.relIndex_mul_index WV]
    exact fun h => (hp.1.dvd_mul.1 h).elim (fun h => hn (hp.1.dvd_of_dvd_pow (ri ▸ h))) hV
  obtain ⟨-, tl'⟩ := tl p X ζ ⟨⟨Lw V.toSubgroup n, Wo⟩, Wn⟩ hζ iW
  obtain ⟨gd, LL, fe⟩ := tl' V.toSubgroup WV
  obtain ⟨gd', -⟩ := tl' (Lw V.toSubgroup n) le_rfl
  obtain ⟨-, -, -, -, -, mL', -, -⟩ := km p X ⟨Lw V.toSubgroup n, Wo⟩ _ rfl
  obtain ⟨ig, s, -, rdA⟩ := rd p X.T.KK X.v X.D _ X.odd hv hc _ X.x gn gal dx gd k ρ Y d r K hρ R hK
  have xL := gd.1.1
  have dxb : d (r X.x) = 1 := by rw [(R.1 _ xL.1 _ xL.1 xL.2.1 xL.2.1).2.2.2, dx, residueMap_one R]
  obtain ⟨t, ht⟩ := (hs p k Y d _ dxb).1
  have se' := se p k Y d _ dxb _ t K ig ht hK hk
  have No : IsOpen (levelCommonKernel V.toSubgroup n : Set V.toSubgroup) := by
    have : (levelCommonKernel V.toSubgroup n : Set V.toSubgroup) = Subtype.val ⁻¹' (Lw V.toSubgroup n : Set X.P) := Set.ext fun e => coe_mem_levelKernel_iff_mem_levelCommonKernel.symm
    rw [this]
    exact Wo.preimage continuous_subtype_val
  have ix : (levelCommonKernel V.toSubgroup n).index = n ^ (2 * (V.toSubgroup.index * (X.g - 1) + 1)) := by
    rw [← ri]
    show _ = ((levelCommonKernel V.toSubgroup n).map V.toSubgroup.subtype).relIndex V.toSubgroup
    rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective V.toSubgroup.subtype_injective]
  let _ : CommGroup (V.toSubgroup ⧸ levelCommonKernel V.toSubgroup n) := { (QuotientGroup.Quotient.group (levelCommonKernel V.toSubgroup n)) with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.2 (commutator_mem_levelCommonKernel a b) }
  have : Finite (V.toSubgroup ⧸ levelCommonKernel V.toSubgroup n) := Nat.finite_of_card_ne_zero (by
    show (levelCommonKernel V.toSubgroup n).index ≠ 0
    rw [ix]; exact pow_ne_zero _ n0)
  let _ : Fintype (V.toSubgroup ⧸ levelCommonKernel V.toSubgroup n) := Fintype.ofFinite _
  have p1 : ∀ e : V.toSubgroup, QuotientGroup.mk' (levelCommonKernel V.toSubgroup n) e = 1 ↔ (e : X.P) ∈ Lw V.toSubgroup n := fun e =>
    (QuotientGroup.eq_one_iff e).trans coe_mem_levelKernel_iff_mem_levelCommonKernel.symm
  have dt : DiscreteTopology (V.toSubgroup ⧸ levelCommonKernel V.toSubgroup n) := QuotientGroup.discreteTopology No
  have lc : IsLocallyConstant (QuotientGroup.mk' (levelCommonKernel V.toSubgroup n)) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  refine valuationRoot_mid hv hc ψ R R' LL cp n _ hn se' (Γ := V.toSubgroup) (G := V.toSubgroup ⧸ levelCommonKernel V.toSubgroup n)
    (by rw [← Nat.card_eq_fintype_card]; exact ix) (X.T.af.comp V.toSubgroup.subtype) (fun e c => X.T.lin.1 e c)
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) (fun a => ⟨fun h e => (mL a).1 h e e.2, fun h => (mL a).2 fun e he => h ⟨e, he⟩⟩)
    (fun a => ⟨fun h e he => (mL' a).1 h e ((p1 e).1 he), fun h => (mL' a).2 fun e he => h ⟨e, WV he⟩ ((p1 _).2 he)⟩) ?_ ?_ ?_ ?_ ?_
  · intro e a aL
    exact ((fe (AlgEquiv.ofRingEquiv (f := X.T.af e) fun m => (mL m.1).1 m.2 e e.2)).1 a aL).2
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (pow_mem_levelCommonKernel a)
  · intro χ
    exact eig ((Units.coeHom (Qb p)).comp (χ.comp (QuotientGroup.mk' _))) (lc.comp fun x => ((χ x : (Qb p)ˣ) : Qb p))
  · intro a aL a0
    obtain ⟨N, ϖ, -, hA, -, hN⟩ := gd'.1.2.1 {⟨a, aL⟩}
    obtain ⟨m, hm⟩ := (hN a (hA _ (Finset.mem_singleton_self _))).1 a0
    exact ⟨ϖ ^ m, by rw [norm_zpow]; exact hm⟩
  · intro f fL vf hy
    have f0 : f ≠ 0 := fun e => by rw [e, map_zero] at vf; exact zero_ne_one vf
    obtain ⟨-, h, hD⟩ := (du f).2 ⟨f0, fL, hy⟩
    obtain ⟨i1, i2, i3, -⟩ := gn
    intro w
    let A : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv (Qb p) (fx (Qb p) X.T.af V.toSubgroup) := Finsupp.ofSupportFinite
      (fun U => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord U (⟨f, h⟩ : fx (Qb p) X.T.af V.toSubgroup)) (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_finite (k := Qb p) _)
    rw [← (rdA A).1 ⟨f, h⟩ vf (fun _ => rfl) w]
    exact dvd_mapDomain_apply_of_dvd A s n (fun u => hD u) w
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
