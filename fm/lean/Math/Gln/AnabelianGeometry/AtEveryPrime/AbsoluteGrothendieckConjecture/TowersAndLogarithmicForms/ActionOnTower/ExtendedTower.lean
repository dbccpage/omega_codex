import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ExtendedTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.PlaceStabilizers

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

structure e3_Crd_atEveryPrime (T : PreAtEveryPrime A) (ac : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK) (φ : RatFunc (Qb p) →ₐ[Qb p] T.KK) : Prop where
  fix : ∀ (d : X.F) (r : RatFunc (Qb p)), ac (SemidirectProduct.inl d) (φ r) = φ r
  fin : ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z
variable {T : PreAtEveryPrime A} {ac : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem e3_eq_inl_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

@[reducible] def extendedActionTowerAtEveryPrime (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) : Pre0AtEveryPrime A where
  KK := T.KK
  iF := T.iF
  iR := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => (φ.commutes s).symm
  E := ⊤
  act := ac.comp (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime A)).subtype
  faith := h.inj.comp Subtype.val_injective
  semi := fun e s => h.semi e s
  cont := fun z => by
    obtain ⟨N, U, h1, h2, h3⟩ := h.cont z
    exact ⟨N, U, h1, h2, fun e => h3 e⟩
  img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ =>
    ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e he r => by
    show ac e (φ r) = φ r
    rw [e3_eq_inl_atEveryPrime he]; exact hφ.fix _ r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := hφ.fin
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    rw [towerAction_eq_extended_action_inl_atEveryPrime h hd.1]
    exact hz ⟨SemidirectProduct.inl d, trivial⟩ rfl

theorem e3_new_a_atEveryPrime (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) (d : X.F) (z : T.KK) :
    (extendedActionTowerAtEveryPrime h hφ).a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ (extendedActionTowerAtEveryPrime h hφ).E := trivial
  rw [Pre0AtEveryPrime.a, dif_pos hE]; rfl

theorem e3_new_mv_atEveryPrime (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) (d : X.F) (O O' : Place (Qb p) T.KK) :
    (extendedActionTowerAtEveryPrime h hφ).MapsPlaceTo₃ d O O' ↔ e3_Mv_atEveryPrime T ac d O O' := by
  refine (and_iff_right (show d ∈ (extendedActionTowerAtEveryPrime h hφ).D from trivial)).trans (forall_congr' fun z => ?_)
  rw [e3_new_a_atEveryPrime]

@[reducible] def e3_new_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T)
    (hφ : e3_Crd_atEveryPrime T ac φ) : PreAtEveryPrime A where
  toPre0AtEveryPrime := extendedActionTowerAtEveryPrime h hφ
  ram := by
    obtain ⟨S, hS⟩ := exists_finset_ramified_place_representatives_atEveryPrime hGi hC h hb
    refine ⟨S, fun O e he he1 hO => ?_⟩
    obtain ⟨O0, h0, t, ht⟩ := hS O (e : ArithSemidirectProduct₂AtEveryPrime A).left
      (fun k => he1 (Subtype.ext ((e3_eq_inl_atEveryPrime he).trans (by rw [k, map_one]; rfl))))
      (fun z => by rw [← e3_eq_inl_atEveryPrime he]; exact hO z)
    exact ⟨O0, h0, ⟨SemidirectProduct.inl t, trivial⟩, rfl, ht⟩
  cusp := fun O => by
    obtain ⟨c, t, h1⟩ := exists_extended_stabilizer_le_cyc_conj_atEveryPrime hGi hC h hb O
    exact ⟨c, t, fun e he hO => h1 _ fun z => by rw [← e3_eq_inl_atEveryPrime he]; exact hO z⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
