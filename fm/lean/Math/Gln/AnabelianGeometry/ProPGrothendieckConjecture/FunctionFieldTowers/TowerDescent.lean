import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.LevelDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FullTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q]

theorem exists_nonconstant_of_genus {M : Type} [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) : ∃ x : M, ∀ c, algebraMap k M c ≠ x := by
  obtain ⟨_, _, _, -⟩ := h
  refine ⟨algebraMap (RatFunc k) M RatFunc.X, fun c hc => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) M] at hc
  have := congrArg RatFunc.intDegree ((algebraMap (RatFunc k) M).injective hc)
  rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C, RatFunc.intDegree_X] at this
  exact zero_ne_one this

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] in
theorem dn_free (hP : ConstantExtensionUniquePlace k k') {ι : k →+* k'} {K U : Type} [Field K] [Algebra k K] [Field U] [Algebra k' U] {J : K →+* U}
    (hC : Cx ι J) (hR : AllPlacesRational k K) (af : Q →* RingAut K) (bf : Q →* RingAut U) (hl : ProfiniteSurfaceGroupLocal.Lin k' bf)
    (he : ∀ d z, J (af d z) = bf d (J z)) (O : Place k K) (d : Q) (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O) :
    ∃ O' : Place k' U, ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d O' O' := by
  obtain ⟨O', h1, h2⟩ := hP ι K U J hC hR O
  let P : Place k' U := ⟨O'.1.comap (bf d).toRingHom, fun c => by
      show bf d _ ∈ O'.1
      rw [hl.1]; exact O'.2.1 c, fun ht => O'.2.2 <| eq_top_iff.2 fun w _ => by
      have : (bf d).symm w ∈ O'.1.comap (bf d).toRingHom := by rw [ht]; trivial
      have h' : bf d ((bf d).symm w) ∈ O'.1 := this
      rwa [RingEquiv.apply_symm_apply] at h'⟩
  have hP : P = O' := h2 P (by
    ext z
    show bf d (J z) ∈ O'.1 ↔ _
    rw [← he, h z, ← h1]
    rfl)
  refine ⟨O', fun z => ?_⟩
  conv_lhs => rw [← hP]
  rfl

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] in
theorem constant_extension_of_subfield {ι : k →+* k'} {K U U1 : Type} [Field K] [Algebra k K] [Field U] [Algebra k' U] [Field U1] [Algebra k' U1]
    {J : K →+* U} (hC : Cx ι J) (K0 : IntermediateField k K) (θ : U1 →ₐ[k'] U) (J1 : K0 →+* U1)
    (hJ : ∀ z, θ (J1 z) = J z.1) (hg : adjoin k' (Set.range J1) = ⊤) : Cx ι J1 where
  cst c := θ.toRingHom.injective <| by
    show θ _ = θ _
    rw [hJ, θ.commutes]; exact hC.cst c
  gen := hg
  ld n z hz := by
    have h1 := hC.ld n _ (hz.map' K0.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    refine LinearIndependent.of_comp θ.toLinearMap ?_
    convert h1 using 1
    funext i
    exact hJ _
  ld' n c z hc hz := by
    have h1 := hC.ld' n c (fun i => (z i).1) hc (by
      have := congrArg θ hz
      simpa only [map_sum, map_mul, θ.commutes, hJ, map_zero] using this)
    funext i
    exact Subtype.ext (congrFun h1 i)

variable (k k' Q) in
theorem dn_core (hGN : GenusBasicProperties k) (hGA' : TowerGaloisCorrespondence k' Q) (hT : SolutionsMoveAlongTwist k' Q) (hG : LinearDisjointnessGluing k k' Q) (hX : TowerExtensionIsConstantExtension k k' Q) (hA : FiniteOrbitsTranscendenceOne k Q)
    (hS : RationalResidueOfAlgebraic k) (hP : ConstantExtensionUniquePlace k k') : SolutionDescendsConstantExtension k k' Q := by
  rintro ι T U J n hE ⟨K1, ⟨U1, θ, hF, hM, hR⟩, hu⟩
  have hθ : Function.Injective θ := θ.toRingHom.injective
  have hm : ∀ y, y ∈ K1 ↔ ∃ w, θ w = y := fun y => by rw [← hR]; rfl
  have hK : ∀ (σ : k' ≃+* k') τ, U.LiesOverWithActionFixing σ τ 1 ∅ → ∀ z ∈ K1, τ z ∈ K1 := fun σ τ h z hz => by
    obtain ⟨K2, h2, h3⟩ := (hT U σ τ 1 ∅ h).2 n K1 ⟨U1, θ, hF, hM, hR⟩
    rw [← hu K2 h2]; exact (h3 z).2 hz
  have lev := dn_level hGA' hG hE K1 hK
  let K0 : IntermediateField k T.KK := (K1.toSubfield.comap J).toIntermediateField fun c => by
    show J _ ∈ K1
    rw [hE.cst]; exact K1.algebraMap_mem _
  have hK0 : ∀ z, z ∈ K0 ↔ J z ∈ K1 := fun _ => Iff.rfl
  have st : ∀ d, ∀ z ∈ K0, T.af d z ∈ K0 := fun d z hz => by
    obtain ⟨w, hw⟩ := (hm _).1 ((hK0 z).1 hz)
    rw [hK0, hE.eqv, ← hw, ← hM]
    exact (hm _).2 ⟨_, rfl⟩
  have st' : ∀ d z, T.af d z ∈ K0 ↔ z ∈ K0 := fun d z => ⟨fun h => by
    have := st d⁻¹ _ h
    rwa [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at this, st d z⟩
  let af : Q →* RingAut K0 :=
    { toFun := fun d => dn_res K0 (T.af d) (st' d)
      map_one' := RingEquiv.ext fun z => Subtype.ext (by show T.af 1 z.1 = z.1; rw [map_one]; rfl)
      map_mul' := fun d e => RingEquiv.ext fun z => Subtype.ext (by
        show T.af (d * e) z.1 = T.af d (T.af e z.1); rw [map_mul]; rfl) }
  have haf : ∀ d z, (af d z).1 = T.af d z.1 := fun _ _ => rfl
  choose f hf using fun z : K0 => (hm _).1 ((hK0 z.1).1 z.2)
  let J1 : K0 →+* U1.KK :=
    { toFun := f
      map_one' := hθ (by simp [hf])
      map_mul' := fun x y => hθ (by simp [hf])
      map_zero' := hθ (by simp [hf])
      map_add' := fun x y => hθ (by simp [hf]) }
  have hJ : ∀ z, θ (J1 z) = J z.1 := hf
  have he : ∀ d z, J1 (af d z) = U1.af d (J1 z) := fun d z => hθ (by rw [hJ, hM, hJ, haf, hE.eqv])
  have hg : adjoin k' (Set.range J1) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let V : Subgroup Q := (MulAction.stabilizer (RingAut U.KK) (θ w)).comap U.af
    have h1 := lev V (U.lin.2 (θ w)) (θ w) ((hm _).2 ⟨w, rfl⟩) fun d hd => hd
    have h2 : adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ V, T.af d z = z}) ≤ (adjoin k' (Set.range J1)).map θ := by
      rw [adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨J1 ⟨z, hz.1⟩, subset_adjoin k' _ ⟨_, rfl⟩, hJ _⟩
    obtain ⟨w', hw', e⟩ := h2 h1
    rwa [← hθ e]
  have hC := constant_extension_of_subfield (hX ι T U J hE) K0 θ J1 hJ hg
  have lin : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun d c => Subtype.ext (T.lin.1 d c), fun z => by
    convert T.lin.2 z.1 using 3
    exact Subtype.ext_iff⟩
  have inj : Function.Injective af := by
    rw [injective_iff_map_eq_one]
    intro d hd
    refine U1.inj ?_
    rw [map_one]
    have h1 : adjoin k' (Set.range J1) ≤ fx k' U1.af (Subgroup.zpowers d) := by
      refine adjoin.mono _ _ _ ?_
      rintro _ ⟨z, rfl⟩ e ⟨m, rfl⟩
      simp only
      rw [← he, map_zpow, hd, one_zpow]; rfl
    ext w
    exact ((hGA' U1).1 _ w).1 (h1 (by rw [hg]; trivial)) d (Subgroup.mem_zpowers d)
  obtain ⟨-, hfx, hal⟩ := hA K0 af lin
  have curveCondition : ∃ m, IsFunctionFieldOfGenus k (fx k af ⊤) m := by
    obtain ⟨m, hm0⟩ := T.curveCondition
    have hs : ∀ z : fx k af ⊤, (K0.val.comp (fx k af ⊤).val) z ∈ (fx k T.af ⊤).toSubalgebra := fun z =>
      subset_adjoin k _ fun d hd => congrArg Subtype.val ((hfx ⊤ z.1).1 z.2 d hd)
    let j : fx k af ⊤ →ₐ[k] fx k T.af ⊤ := (K0.val.comp (fx k af ⊤).val).codRestrict _ hs
    obtain ⟨m', -, h, -⟩ := (hGN _ (fx k af ⊤) m hm0).2 j fun hb => by
      obtain ⟨x, hx⟩ := exists_nonconstant_of_genus hF.1
      have h1 := lev ⊤ isOpen_univ (θ x.1) ((hm _).2 ⟨_, rfl⟩) fun d hd => by
        rw [← hM, ((hGA' U1).1 _ x.1).1 x.2 d hd]
      have h2 : adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ (⊤ : Subgroup Q), T.af d z = z}) ≤ ⊥ := by
        rw [adjoin_le_iff]
        rintro _ ⟨z, hz, rfl⟩
        have h3 : j ⟨⟨z, hz.1⟩, (hfx ⊤ _).2 fun d hd => Subtype.ext (hz.2 d hd)⟩ ∈ (⊥ : IntermediateField k _) :=
          hb ▸ ⟨_, rfl⟩
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h3
        have h4 : algebraMap k T.KK c = z := congrArg Subtype.val hc
        exact IntermediateField.mem_bot.2 ⟨ι c, by rw [← h4, hE.cst]⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h2 h1)
      exact hx c (Subtype.ext (hθ ((θ.commutes c).trans hc)))
    exact ⟨m', h⟩
  have hRs : AllPlacesRational k K0 := by
    obtain ⟨m, h⟩ := curveCondition
    obtain ⟨x, -, -, hx⟩ := hal m h
    exact hS K0 x hx
  let T1 : BranchedGaloisCover k Q :=
    { KK := K0, af := af, lin := lin, inj := inj, curveCondition := curveCondition
      ram := ⟨∅, fun O d hd h => by
        obtain ⟨O', h'⟩ := dn_free hP hC hRs af U1.af U1.lin he O d h
        exact absurd (hF.2 O' d h') hd⟩ }
  have hE1 : T1.Ext ι U1 J1 := ⟨hC.cst, he, hg⟩
  exact ⟨_, T1, K0.val, ((hG ι T1 T1 U1 U1 J1 J1 hE1 hE1).2.2.2.2 n).2 hF, fun _ _ => rfl, rfl⟩

variable (k k' Q) in
theorem dn_of (hGN : GenusBasicProperties k) (_hGN' : GenusBasicProperties k') (_hGA : TowerGaloisCorrespondence k Q) (hGA' : TowerGaloisCorrespondence k' Q) (_hD : SubfieldGaloisDescent) (hT : SolutionsMoveAlongTwist k' Q) (hG : LinearDisjointnessGluing k k' Q)
    (hX : TowerExtensionIsConstantExtension k k' Q) (hA : FiniteOrbitsTranscendenceOne k Q) (hS : RationalResidueOfAlgebraic k) (hP : ConstantExtensionUniquePlace k k') : SolutionDescendsConstantExtension k k' Q :=
  dn_core k k' Q hGN hGA' hT hG hX hA hS hP

variable (k) in
theorem dn_member (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : BranchedGaloisCover k PUnit, T.Ext (RingHom.id k) T (RingHom.id _) ∧ ∃! K1, T.Sol n K1 := by
  obtain ⟨T, hF, hS⟩ := exists_full_tower_trivial_group k n
  exact ⟨T, ⟨fun _ => rfl, fun _ _ => rfl, eq_top_iff.2 fun z _ => subset_adjoin k _ ⟨z, rfl⟩⟩, ⊤, hS,
    fun K h => fullTowerSolutionEqTop_of_genus_galois k PUnit (genusBasicProperties_holds k) (towerGaloisCorrespondence_holds k PUnit) T n K hn hF h⟩

end ProPGrothendieck
