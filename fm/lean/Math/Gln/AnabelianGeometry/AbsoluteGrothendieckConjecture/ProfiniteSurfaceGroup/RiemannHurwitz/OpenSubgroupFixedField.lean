import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.FixedFieldDegree
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] {af : G →* RingAut KK}

theorem card_range_eq_card_map_mul_index {Q : Type} [Group Q] (r : G →* Q) (U : Subgroup G) (hkr : r.ker ≤ U) :
    Nat.card r.range = Nat.card (U.map r) * U.index := by
  have e1 : (U.map r.rangeRestrict).index = U.index :=
    Subgroup.index_map_eq _ r.rangeRestrict_surjective (by rw [MonoidHom.ker_rangeRestrict]; exact hkr)
  have e2 := Subgroup.card_mul_index (U.map r.rangeRestrict)
  have e3 := Nat.card_congr (Subgroup.equivMapOfInjective (U.map r.rangeRestrict) r.range.subtype
    Subtype.val_injective).toEquiv
  rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict] at e3
  rw [← e2, e1, e3]

variable [CompactSpace G]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_fixedField_open_subgroup {M : Type} [Field M] [Algebra k M] (j : M →ₐ[k] KK) (hlin : Lin k af) (hfix : Fix af j)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (hker : ∀ f : G, af f = 1 → f ∈ U) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra k B) (j' : B →ₐ[k] KK) (i : M →ₐ[k] B),
      Fix (af.comp U.subtype) j' ∧ (∀ m : M, j' (i m) = j m) ∧
      (letI : Algebra M B := i.toRingHom.toAlgebra; Module.finrank M B = U.index) := by
  classical
  obtain ⟨N0, hN, hNo, hNU, hNk⟩ := exists_open_normal_le_fixer_fixedField af hlin.2 U hU hker
  have hk := hlin.1
  let L := subgroupFixedField af hk N0
  let r := subgroupFixedFieldAction hk hN
  have hN1 : N0 ≤ r.ker := fun n hn => MonoidHom.mem_ker.2 (RingEquiv.ext fun z =>
    Subtype.ext ((mem_subgroupFixedField af hk N0 z).1 z.2 n hn))
  have hkr : r.ker ≤ U := fun f hf => hNU (hNk f fun z hz => by
    have := congrArg (fun s : RingAut L => ((s ⟨z, (mem_subgroupFixedField af hk N0 z).2 hz⟩ : L) : KK)) (MonoidHom.mem_ker.1 hf)
    exact this)
  have : Finite (G ⧸ r.ker) := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono hN1 hNo)
  have : Finite r.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange r).toEquiv
  have hkH : ∀ h ∈ r.range, ∀ s : k, h (algebraMap k L s) = algebraMap k L s := by
    rintro _ ⟨f, rfl⟩ s; exact Subtype.ext (hk f s)
  have hkU : ∀ h ∈ U.map r, ∀ s : k, h (algebraMap k L s) = algebraMap k L s := by
    rintro _ ⟨f, -, rfl⟩ s; exact Subtype.ext (hk f s)
  have : Finite (U.map r) := Finite.of_injective
    (fun x : U.map r => (⟨x.1, Subgroup.map_le_range r U x.2⟩ : r.range))
    fun a b h => Subtype.ext (Subtype.ext_iff.1 h :)
  let A := autSubgroupFixedField r.range hkH
  let B := autSubgroupFixedField (U.map r) hkU
  have hAB : A ≤ B := fun z hz => (mem_groupFixedField_iff hkU z).2 fun h hh =>
    (mem_groupFixedField_iff hkH z).1 hz h (Subgroup.map_le_range r U hh)
  have hAL : Module.finrank A L = Nat.card r.range := finrank_groupFixedField_eq_card hkH
  have hBL : Module.finrank B L = Nat.card (U.map r) := finrank_groupFixedField_eq_card hkU
  letI : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
  haveI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a => rfl
  have htow := Module.finrank_mul_finrank A B L
  have hdeg : Module.finrank A B = U.index := by
    rw [hAL, hBL, card_range_eq_card_map_mul_index r U hkr] at htow
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (htow.trans (mul_comm _ _))
  have hjL : ∀ m : M, j m ∈ L := fun m =>
    (mem_subgroupFixedField af hk N0 _).2 fun n _ => (hfix (j m)).2 ⟨m, rfl⟩ n
  have hjA : ∀ m : M, (⟨j m, hjL m⟩ : L) ∈ A := fun m =>
    (mem_groupFixedField_iff hkH _).2 (by rintro _ ⟨f, rfl⟩; exact Subtype.ext ((hfix (j m)).2 ⟨m, rfl⟩ f))
  let ψ0 : M →+* A :=
    { toFun := fun m => ⟨⟨j m, hjL m⟩, hjA m⟩
      map_one' := Subtype.ext (Subtype.ext (map_one j))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul j a b))
      map_zero' := Subtype.ext (Subtype.ext (map_zero j))
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add j a b)) }
  have hsurj : Function.Surjective ψ0 := by
    intro a
    have h1 : ∀ f : G, af f ((a : L) : KK) = ((a : L) : KK) := fun f =>
      congrArg Subtype.val ((mem_groupFixedField_iff hkH _).1 a.2 (r f) ⟨f, rfl⟩)
    obtain ⟨m, hm⟩ := (hfix _).1 h1
    exact ⟨m, Subtype.ext (Subtype.ext hm)⟩
  let ψ : M ≃+* A := RingEquiv.ofBijective ψ0 ⟨ψ0.injective, hsurj⟩
  let i : M →ₐ[k] B :=
    { toFun := fun m => ⟨⟨j m, hjL m⟩, hAB (hjA m)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one j))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul j a b))
      map_zero' := Subtype.ext (Subtype.ext (map_zero j))
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add j a b))
      commutes' := fun c => Subtype.ext (Subtype.ext (j.commutes c)) }
  refine ⟨B, inferInstance, inferInstance, L.val.comp B.val, i, fun z => ⟨fun hz => ?_, ?_⟩, fun m => rfl, ?_⟩
  · have hzL : z ∈ L := (mem_subgroupFixedField af hk N0 z).2 fun n hn => hz ⟨n, hNU hn⟩
    have hzB : (⟨z, hzL⟩ : L) ∈ B :=
      (mem_groupFixedField_iff hkU _).2 (by rintro _ ⟨u, hu, rfl⟩; exact Subtype.ext (hz ⟨u, hu⟩))
    exact ⟨⟨_, hzB⟩, rfl⟩
  · rintro ⟨b, rfl⟩ u
    exact congrArg Subtype.val ((mem_groupFixedField_iff hkU _).1 b.2 (r u) ⟨u, u.2, rfl⟩)
  · letI : Algebra M B := i.toRingHom.toAlgebra
    rw [Algebra.finrank_eq_of_equiv_equiv ψ (RingEquiv.refl B) (RingHom.ext fun m => Subtype.ext (Subtype.ext rfl))]
    exact hdeg

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
