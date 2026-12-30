import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem st_le {W Q : Type} [Group W] [TopologicalSpace W] [Group Q] [TopologicalSpace Q] {g h : ℕ} {a b : Fin g → W} {a' b' : Fin h → Q}
    (s : IsProPSurfaceGroup p a b) (s' : IsProPSurfaceGroup p a' b') (ρ : W →* Q) (c : Continuous ρ) (o : Function.Surjective ρ) : h ≤ g := by
  have G : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have r : ∀ {n : ℕ} (α β : Fin n → Multiplicative (ZMod p)), rel α β = 1 := fun α β => by simp [rel]
  choose t ht _ using fun x : (Fin h → Multiplicative (ZMod p)) × (Fin h → Multiplicative (ZMod p)) => s'.2.2 _ G x.1 x.2 (r _ _)
  have i : Function.Injective fun x => (((t x).comp ρ) ∘ a, ((t x).comp ρ) ∘ b) := fun x y e => by
    have k := (s.2.2 _ G _ _ (r (((t y).comp ρ) ∘ a) (((t y).comp ρ) ∘ b))).unique (y₁ := (t x).comp ρ) (y₂ := (t y).comp ρ)
      ⟨(ht x).1.comp_continuous c, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩ ⟨(ht y).1.comp_continuous c, rfl, rfl⟩
    rw [MonoidHom.cancel_right o] at k
    exact Prod.ext (by rw [← (ht x).2.1, ← (ht y).2.1, k]) (by rw [← (ht x).2.2, ← (ht y).2.2, k])
  have := Nat.card_le_card_of_injective _ i
  simp only [Nat.card_prod, Nat.card_fun, show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this
  omega
theorem center_eq_bot_and_topologically_fg (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : Subgroup.center Y.Q = ⊥ ∧ ∃ s : Finset Y.Q, Dense (Subgroup.closure (s : Set Y.Q) : Set Y.Q) := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have g2 := Y.sf.1
  have r : ∀ {G : Type} [Group G] (a b : Fin Y.g → G) (c : Fin 0 → G), CuspidalExtension.rel a b c = rel a b := fun _ _ _ => by simp [CuspidalExtension.rel, rel]
  let R : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, (r _ _ _).trans Y.sf.2.1, fun G _ _ h a b c e => by simpa [funext_iff] using Y.sf.2.2 G h a b ((r _ _ _).symm.trans e)⟩
  exact ⟨(CuspidalExtension.unitriangular_CU_holds p _ _ _ R (by omega)).1, (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact R.dense⟩
variable {P : Type} [Group P] [TopologicalSpace P]
omit hp in
theorem st_lq (U : Subgroup P) : {O : Subgroup U | IsOpenNormalOfPrimePowerIndex p O} = pcS p U := Set.ext fun _ => and_left_comm
theorem proPQuotientKernel_eq_of_normal_pPower_layer [IsTopologicalGroup P] [CompactSpace P] {O U : OpenSubgroup P} (l : O ≤ U) (h : IsOpenNormalOfPrimePowerIndex p (O.toSubgroup.subgroupOf U)) : ProPQuotientKernel p O.toSubgroup = ProPQuotientKernel p U.toSubgroup := by
  refine le_antisymm (M.proPKernel_mono l) ?_
  rintro _ ⟨x, m, rfl⟩
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨-, n, e, he⟩ := id h
  refine ⟨⟨x, Subgroup.mem_sInf.1 m _ h⟩, Subgroup.mem_sInf.2 fun N ⟨o, n', f, hf⟩ => ?_, rfl⟩
  let N' : Subgroup U.toSubgroup := (N.map O.toSubgroup.subtype).subgroupOf U
  have o' : IsOpen (N' : Set U.toSubgroup) := (O.isOpen.isOpenMap_subtype_val _ o).preimage continuous_subtype_val
  have : Finite (U.toSubgroup ⧸ N') := Subgroup.quotient_finite_of_isOpen _ o'
  have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have k : N'.normalCore ∈ pcS p U.toSubgroup := pPower_index_of_forall_pow_prime_pow_mem inferInstance (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N'.normalCore_isClosed (N'.isClosed_of_isOpen o'))) fun y => ⟨e + f, fun u => by
    have a : u * y ^ p ^ e * u⁻¹ ∈ O.toSubgroup.subgroupOf U := n.conj_mem _ (he ▸ Subgroup.pow_index_mem _ y) u
    refine ⟨⟨_, a⟩ ^ p ^ f, hf ▸ Subgroup.pow_index_mem N _, ?_⟩
    rw [pow_add, pow_mul, ← conj_pow (i := p ^ f)]
    rfl⟩
  obtain ⟨z, zm, ze⟩ := N'.normalCore_le (Subgroup.mem_sInf.1 m _ ((st_lq _).ge k))
  exact (Subtype.ext ze : z = ⟨x, _⟩) ▸ zm
end
theorem st_of (pc : ProPQuotientCocyclesPass) : ST := by
  intro p hp X U
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨a, b, sf⟩ := X.sq.2 U p hp.out
  have g2 : 2 ≤ X.g := by
    have := sf.1
    by_contra c
    rw [show X.g - 1 = 0 by omega] at this
    omega
  obtain ⟨Y, r, yg, rc, rs, rk, -, ac⟩ := pc p U.toSubgroup _ a b X.odd sf
  have ce := center_eq_bot_and_topologically_fg Y
  have kn : r.ker.map U.toSubgroup.subtype = ProPQuotientKernel p U.toSubgroup := by rw [ProPQuotientKernel, st_lq, rk]; rfl
  refine ⟨?_, fun O l h => proPQuotientKernel_eq_of_normal_pPower_layer l h, fun d n h => ?_⟩
  · let Z : A.P.Su p := { Q := Y.Q, g := Y.g, nn := fun _ => 2, odd := Y.odd, pro := Y.pro, sf := ⟨fun _ => le_rfl, ce⟩ }
    obtain ⟨T, i, he, hr⟩ := allQuotientTowerExists_holds (Qb p) Y.Q X.P X.T U.toSubgroup r U.isOpen rc rs
    have fu : T.IsFreeOnPlacesWithGenus Y.g := by
      refine ⟨genus_fixedField_top_of_genus_fixedField rs he hr (gn_holds₂ _) (yg ▸ mem_lev X.T X.auxiliaryFullCondition g2 _ U.isOpen), fun P d hP => ?_⟩
      obtain ⟨v, rfl⟩ := rs d
      obtain ⟨O, hO⟩ := (quo_orb hr U.isOpen rc).1 P
      obtain ⟨w, hw, hwm⟩ := quo_up he hr U.isOpen rc hO hO hP
      rw [← hw, show w = 1 from Subtype.ext (X.auxiliaryFullCondition.2 O _ hwm), map_one]
    refine ⟨⟨Z, T, r, i, rc, rs, kn, ?_, he, fu, V.hyperellipticLayerLemma_holds p Z T Y.a Y.b Y.sf fu, Y.a, Y.b, Y.sf⟩⟩
    ext y
    rw [tower_mem_fixedField_iff, ← kn]
    exact (hr y).trans ⟨by rintro k _ ⟨v, m, rfl⟩; exact k v m, fun k v m => k _ ⟨v, m, rfl⟩⟩
  · obtain ⟨κ, -, kr⟩ := ac X.P MulAut.conjNormal (Continuous.subtype_mk (show Continuous fun z : X.P × U.toSubgroup => z.1 * z.2.1 * z.1⁻¹ by fun_prop) _)
    have ci : Function.Injective (MulAut.conj : Y.Q →* _) := (injective_iff_map_eq_one _).2 fun x o => ce.1.le (Subgroup.mem_center_iff.2 fun g =>
      (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun o g)).symm)
    have ku : ∀ u : U.toSubgroup, κ u = MulAut.conj (r u) := fun u => MulEquiv.ext (rs.forall.2 fun y => by
      rw [← kr, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
      rfl)
    have kd : κ d = 1 := MulEquiv.ext (rs.forall.2 fun y => by
      obtain ⟨z, m, e⟩ := kn.ge (h y y.2)
      rw [← kr, MulAut.one_apply, show MulAut.conjNormal d y = z * y from Subtype.ext (mul_inv_eq_iff_eq_mul.1 e.symm), map_mul, show r z = 1 from m, one_mul])
    have le : U.toSubgroup ≤ MulAut.conj.range.comap κ := fun u m => ⟨_, (ku ⟨u, m⟩).symm⟩
    let W : OpenSubgroup X.P := ⟨MulAut.conj.range.comap κ, Subgroup.isOpen_mono le U.isOpen⟩
    choose f hf using fun w : W.toSubgroup => (w.2 : ∃ q, MulAut.conj q = κ w)
    let ρ : W.toSubgroup →* Y.Q := .mk' f fun x y => ci (by rw [map_mul, hf, hf, hf, ← map_mul]; rfl)
    have ρu : ρ ∘ Subgroup.inclusion le = r := funext fun u => ci ((hf _).trans (ku u))
    have ρc : Continuous ρ := continuous_of_continuousAt_one ρ
      (((Topology.IsOpenEmbedding.inclusion le (U.isOpen.preimage continuous_subtype_val)).continuousAt_iff (g := ρ) (x := (1 : U.toSubgroup))).1 (by
        show ContinuousAt (ρ ∘ Subgroup.inclusion le) 1
        rw [ρu]
        exact rc.continuousAt))
    obtain ⟨a', b', sf'⟩ := X.sq.2 W p hp.out
    have k := st_le sf' Y.sf ρ ρc (Function.Surjective.of_comp (ρu ▸ rs))
    rw [yg, Nat.add_le_add_iff_right, Nat.mul_le_mul_right_iff (by omega)] at k
    have : Finite (X.P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have du : d ∈ U.toSubgroup := by
      by_contra c
      exact (Subgroup.index_strictAnti (lt_of_le_of_ne le fun e => c (e.ge ⟨1, by rw [kd, map_one]⟩))).not_ge k
    exact kn.le ⟨⟨d, du⟩, ci (by rw [← ku, map_one]; exact kd), rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
