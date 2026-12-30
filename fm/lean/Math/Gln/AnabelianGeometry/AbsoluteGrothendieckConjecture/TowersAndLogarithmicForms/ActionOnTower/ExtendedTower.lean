import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.PlaceStabilizers

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

structure e3_Crd (T : Pre A) (ac : ArithSemidirectProduct₂ A →* RingAut T.KK) (φ : RatFunc (Qb p) →ₐ[Qb p] T.KK) : Prop where
  fix : ∀ (d : X.F) (r : RatFunc (Qb p)), ac (SemidirectProduct.inl d) (φ r) = φ r
  fin : ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z

variable {T : Pre A} {ac : ArithSemidirectProduct₂ A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem e3_eq_inl {e : ArithSemidirectProduct₂ A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

@[reducible] def extendedActionTower (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) : Pre0 A where
  KK := T.KK
  iF := T.iF
  iR := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => (φ.commutes s).symm
  E := ⊤
  act := ac.comp (⊤ : Subgroup (ArithSemidirectProduct₂ A)).subtype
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
    rw [e3_eq_inl he]; exact hφ.fix _ r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := hφ.fin
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    rw [towerAction_eq_extended_action_inl h hd.1]
    exact hz ⟨SemidirectProduct.inl d, trivial⟩ rfl

theorem e3_new_a (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) (d : X.F) (z : T.KK) :
    (extendedActionTower h hφ).a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ (extendedActionTower h hφ).E := trivial
  rw [Pre0.a, dif_pos hE]; rfl

theorem e3_new_mv (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) (d : X.F) (O O' : Place (Qb p) T.KK) :
    (extendedActionTower h hφ).MapsPlaceTo₃ d O O' ↔ e3_Mv T ac d O O' := by
  refine (and_iff_right (show d ∈ (extendedActionTower h hφ).D from trivial)).trans (forall_congr' fun z => ?_)
  rw [e3_new_a]

@[reducible] def e3_new (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut p) (h : e3_Ext T ac) (hb : e3_B T)
    (hφ : e3_Crd T ac φ) : Pre A where
  toPre0 := extendedActionTower h hφ
  ram := by
    obtain ⟨S, hS⟩ := exists_finset_ramified_place_representatives hGi hC h hb
    refine ⟨S, fun O e he he1 hO => ?_⟩
    obtain ⟨O0, h0, t, ht⟩ := hS O (e : ArithSemidirectProduct₂ A).left
      (fun k => he1 (Subtype.ext ((e3_eq_inl he).trans (by rw [k, map_one]; rfl))))
      (fun z => by rw [← e3_eq_inl he]; exact hO z)
    exact ⟨O0, h0, ⟨SemidirectProduct.inl t, trivial⟩, rfl, ht⟩
  cusp := fun O => by
    obtain ⟨c, t, h1⟩ := exists_extended_stabilizer_le_cyc_conj hGi hC h hb O
    exact ⟨c, t, fun e he hO => h1 _ fun z => by rw [← e3_eq_inl he]; exact hO z⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
