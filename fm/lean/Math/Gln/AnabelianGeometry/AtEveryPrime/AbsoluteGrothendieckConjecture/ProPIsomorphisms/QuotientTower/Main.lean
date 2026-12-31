import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.GenusAndBranchPoints

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂ AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tower_quotient_open_normal_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hP : Plc_Cut p) (hR : RiemannHurwitzWithPoints) : Quot_Cut_atEveryPrime p := by
  classical
  intro X A V _ M _ _ _ _ _ n y b S π ε ac hV hN h1 h2 h3 hC hd hg hs ha hc
  let al : X.F →* RingAut (KernelFixedField₃ π) := ac.comp SemidirectProduct.inl
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := (hP M V n y b S π ε h1 h2 h3).2 (al.comp V.subtype) ha
  have hfix : ∀ z : KernelFixedField₃ π, (∀ d, al d z = z) → ∃ m, algebraMap M (KernelFixedField₃ π) m = z := fun z k => (p3 z).1 fun d => k d
  have hcst : ∀ d s, al d (algebraMap (Qb p) (KernelFixedField₃ π) s) = algebraMap (Qb p) (KernelFixedField₃ π) s := fun d s => hs _ s
  have hinl : ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e.right = 1 → e = SemidirectProduct.inl e.left := fun e he => SemidirectProduct.ext rfl he
  have hinj : Function.Injective ac := (injective_iff_map_eq_one ac).2 fun e he => by
    have e1 : e.right = 1 := Subtype.ext (AlgEquiv.ext fun s => (algebraMap (Qb p) (KernelFixedField₃ π)).injective (by
      have := hs e s
      rw [he] at this
      exact this.symm))
    have e2 : al e.left = 1 := (congrArg ac (hinl e e1)).symm.trans he
    refine SemidirectProduct.ext ((hZ X).2.1 V e.left hV fun v hv => ?_) e1
    have e3 := @p1 ⟨_, hN.conj_mem v hv e.left⟩ ⟨v, hv⟩ (by
      show al (e.left * v * e.left⁻¹) = al v
      rw [map_mul, map_mul, map_inv, e2, one_mul, inv_one, mul_one])
    exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val e3)
  have hx : Transcendental (Qb p) (algebraMap M (KernelFixedField₃ π) (algebraMap (RatFunc (Qb p)) M RatFunc.X)) :=
    (transcendental_algebraMap_iff (algebraMap M (KernelFixedField₃ π)).injective).2
      ((transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) M).injective).2 RatFunc.transcendental_X)
  obtain ⟨y0, y1, y2⟩ := E3.e3_fixed_tr al _ hx (by
    obtain ⟨N, U, n1, -, n2⟩ := hc (algebraMap M (KernelFixedField₃ π) (algebraMap (RatFunc (Qb p)) M RatFunc.X))
    exact finite_orbit_of_open_subgroup_fixes al _ N n1 fun d hd => n2 _ hd U.one_mem)
  obtain ⟨m, rfl⟩ := hfix y0 y2
  obtain ⟨φ, f1, -, f3⟩ := exists_ratFunc_algHom_finite_of_transcendental m ((transcendental_algebraMap_iff (algebraMap M (KernelFixedField₃ π)).injective).1 y1)
  let ψ : RatFunc (Qb p) →+* KernelFixedField₃ π := (algebraMap M (KernelFixedField₃ π)).comp φ.toRingHom
  have hψ : ∀ s, ψ (algebraMap (Qb p) _ s) = algebraMap (Qb p) (KernelFixedField₃ π) s := fun s =>
    (congrArg (algebraMap M (KernelFixedField₃ π)) (φ.commutes s)).trans (IsScalarTower.algebraMap_apply _ _ _ s).symm
  have hψ2 : ∀ d r, al d (ψ r) = ψ r := fun d r =>
    RingHom.congr_fun (E3.ratFunc_ringHom_ext_const_X ((al d).toRingHom.comp ψ) ψ (fun s => by
      show al d (ψ _) = _
      rw [hψ, hcst]) (by
      show al d (algebraMap M (KernelFixedField₃ π) (φ RatFunc.X)) = algebraMap M (KernelFixedField₃ π) (φ RatFunc.X)
      rw [f1, y2])) r
  let T : Pre0AtEveryPrime A :=
    { KK := KernelFixedField₃ π
      iR := ψ.toAlgebra
      iT := by
        let _ : Algebra (RatFunc (Qb p)) (KernelFixedField₃ π) := ψ.toAlgebra
        exact IsScalarTower.of_algebraMap_eq fun s => (hψ s).symm
      E := ⊤
      act := ac.comp (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime A)).subtype
      faith := hinj.comp Subtype.val_injective
      semi := fun e s => hs e s
      cont := fun z => by
        obtain ⟨N, U, k1, k2, k3⟩ := hc z
        exact ⟨N, U, k1, k2, fun e => k3 e⟩
      img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ =>
        ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
      D_closed := isClosed_univ
      fixX := fun e he r => (congrArg (fun u => ac u (ψ r)) (hinl e.1 he)).trans (hψ2 e.1.left r)
      fin := by
        let _ : Algebra (RatFunc (Qb p)) (KernelFixedField₃ π) := ψ.toAlgebra
        obtain ⟨B, hB⟩ := exists_finset_mem_span_of_finite φ.toRingHom (algebraMap M (KernelFixedField₃ π)) f3 fun _ => rfl
        refine ⟨B, fun z hz => ?_⟩
        obtain ⟨m, rfl⟩ := hfix z fun d => hz ⟨SemidirectProduct.inl d, trivial⟩ rfl
        exact hB m }
  have hE : T.E = ⊤ := rfl
  have hMv : ∀ (d : X.F) (O O' : Place (Qb p) (KernelFixedField₃ π)), T.MapsPlaceTo₃ d O O' ↔ ∀ z, z ∈ O.1 ↔ al d z ∈ O'.1 :=
    fun d O O' => moves_place_iff_lineAction_atEveryPrime T hE d O O'
  have hS : ∀ (O : Place (Qb p) (KernelFixedField₃ π)) (W : Place (Qb p) M), O.1.comap (algebraMap M (KernelFixedField₃ π)) = W.1 → W ∉ S →
      ∀ d ∈ V, T.MapsPlaceTo₃ d O O → d = 1 := fun O W k1 k2 d d1 d2 => by
    obtain ⟨W', q1, q2, -⟩ := p6 O
    obtain rfl : W' = W := Subtype.ext (q1.symm.trans k1)
    exact congrArg Subtype.val (q2 k2 ⟨d, d1⟩ ((hMv d O O).1 d2))
  have hL : placesOverCuspsAtEveryPrime T V y fun (O : Place (Qb p) (KernelFixedField₃ π)) c => O.1.comap (algebraMap M (KernelFixedField₃ π)) = (b c).1 :=
    { h1 := fun O => by
        obtain ⟨W, q1, -⟩ := p6 O
        by_cases k : W ∈ S
        · obtain ⟨c, rfl⟩ := (h3.2.1 W).1 k
          exact Or.inr ⟨c, q1⟩
        · exact Or.inl (hS O W q1 k)
      h2 := fun O c k => by
        obtain ⟨W, q1, -, q3⟩ := p6 O
        obtain ⟨t, ht⟩ := q3 c (Subtype.ext (q1.symm.trans k))
        exact ⟨t, t.2, fun d d1 => (hMv d O O).trans ((ht ⟨d, d1⟩).trans (mem_cyc_subgroup_iff_coe V _ _))⟩
      h3 := fun O O' c k k' => by
        obtain ⟨d, q⟩ := p5 O O' (k.trans k'.symm)
        exact ⟨d, d.2, (hMv d O O').2 q⟩
      h4 := fun c => p4 (b c)
      h5 := hd }
  have hF : IsFullTowerAtEveryPrime T := isFullTower_of_placesOverCusps_atEveryPrime h hZ hE hV hN hL hC
  have hfd := (h.w.w.gal X A T ⊤ isOpen_univ).1
  have hcard : S.card = n := by
    rw [show S = Finset.univ.image b from Finset.ext fun W => by simpa using h3.2.1 W,
      Finset.card_image_of_injective _ h3.1, Finset.card_univ, Fintype.card_fin]
  refine ⟨fullActionTowerAtEveryPrime T hF, hfd, hF, genus_quotient_le_atEveryPrime h hZ hR T hF hV hN (algebraMap M (KernelFixedField₃ π))
    (fun c => (IsScalarTower.algebraMap_apply _ _ _ c).symm) (fun z => ?_) S hS (hcard ▸ hg)⟩
  exact ⟨fun k => (p3 z).1 fun d => (mem_fixedField_iff_lineAction_atEveryPrime T hE V z).1 k d d.2,
    fun k => (mem_fixedField_iff_lineAction_atEveryPrime T hE V z).2 fun d d1 => (p3 z).2 k ⟨d, d1⟩⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
