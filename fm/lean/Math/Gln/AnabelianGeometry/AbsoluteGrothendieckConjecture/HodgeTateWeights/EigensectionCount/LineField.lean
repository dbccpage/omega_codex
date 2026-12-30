import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount.ClosureLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Places

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dec_a {X : R.Ctx p} {A : R.Arith X} (T : R.Pre0 A) (d : X.F) (h : SemidirectProduct.inl d ∈ T.E)
    (z : T.KK) : T.a d z = T.act ⟨_, h⟩ z := dif_pos h

set_option maxHeartbeats 500000 in
theorem dec_lt : LT_Cut p := by
  intro X A n α β x d π ε hn hW hM
  classical
  suffices h : ∃ (T : R.Pre A) (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p), T.E = ⊤ ∧
      (∀ (γ : RatFuncAbsGaloisGroup p) (h : SemidirectProduct.inl (π γ) ∈ T.E) (z : T.KK), j (T.act ⟨_, h⟩ z) = γ (j z)) ∧
      ∀ z : RatFuncAlgClosure p, z ∈ Set.range j ↔ ∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 → γ z = z by
    obtain ⟨T, j, h1, h2, h3⟩ := h
    have h4 : ∀ e, e ∈ T.E := fun e => h1 ▸ trivial
    exact ⟨T, j, h1, fun γ z => by rw [dec_a _ _ (h4 _), h2], h3⟩
  obtain ⟨⟨-, hπ, hs, hker, -⟩, hT⟩ := hW
  have hZ := dec_cen X hn hM
  choose L hL using exists_isClosureLift (A := A) hs fun σ => (hT σ).2
  let K := IntermediateField.fixedField π.ker
  have hfix : ∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 → ∀ z ∈ K, γ z = z := fun γ h z hz =>
    (IntermediateField.mem_fixedField_iff _ _).mp hz γ h
  have hcl : IsClosed (π.ker : Set (RatFuncAbsGaloisGroup p)) := isClosed_singleton.preimage hπ
  have hfix' : ∀ γ : RatFuncAbsGaloisGroup p, (∀ z ∈ K, γ z = z) → π γ = 1 := fun γ h => by
    have h1 : γ ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).mpr h
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, hcl⟩] at h1
  have huq : ∀ {e : R.ArithmeticSemidirectProduct A} {T T'}, isClosureLift π e T → isClosureLift π e T' → ∀ z ∈ K, T z = T' z := fun {e T T'} h h' z hz => by
    obtain ⟨γ, e1, e2⟩ := exists_geometric_of_isClosureLift_of_right_eq_one hs hZ (isClosureLift_mul (isClosureLift_inv h) h') (by rw [inv_mul_cancel]; rfl)
    rw [inv_mul_cancel] at e2
    have h1 : T.symm (T' z) = z := (DFunLike.congr_fun e1 z).symm.trans (hfix γ e2 z hz)
    rw [← T.apply_symm_apply (T' z), h1]
  obtain ⟨f, hf⟩ : ∃ f : R.ArithmeticSemidirectProduct A →* RingAut K, ∀ {e T}, isClosureLift π e T → ∀ z : K, (f e z : RatFuncAlgClosure p) = T z := by
    let f : R.ArithmeticSemidirectProduct A → RingAut K := fun e =>
      { toFun := fun z => ⟨L e z, apply_mem_fixedField_ker_of_isClosureLift (hL e) z.2⟩
        invFun := fun z => ⟨(L e)⁻¹ z, apply_mem_fixedField_ker_of_isClosureLift (isClosureLift_inv (hL e)) z.2⟩
        left_inv := fun z => Subtype.ext ((L e).symm_apply_apply z)
        right_inv := fun z => Subtype.ext ((L e).apply_symm_apply z)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have hf : ∀ {e T}, isClosureLift π e T → ∀ z : K, (f e z : RatFuncAlgClosure p) = T z := fun h z => huq (hL _) h z z.2
    exact ⟨MonoidHom.mk' f fun a b => RingEquiv.ext fun z => Subtype.ext (hf (isClosureLift_mul (hL a) (hL b)) z), hf⟩
  let act : (⊤ : Subgroup (R.ArithmeticSemidirectProduct A)) →* RingAut K := f.comp (Subgroup.subtype ⊤)
  have hone : ∀ e : R.ArithmeticSemidirectProduct A, e.right = 1 → ∃ γ : RatFuncAbsGaloisGroup p, π γ = e.left ∧ ∀ z : K, (f e z : RatFuncAlgClosure p) = γ z := fun e he => by
    obtain ⟨γ, e1, e2⟩ := exists_geometric_of_isClosureLift_of_right_eq_one hs hZ (hL e) he
    exact ⟨γ, e2, fun z => (hf (hL e) z).trans (DFunLike.congr_fun e1 (z : RatFuncAlgClosure p)).symm⟩
  have hc : ∀ s : Qb p, ((algebraMap (Qb p) K s : K) : RatFuncAlgClosure p) = cst p s := fun s => CrossedProductTowers.LN.algebraMap_eq_const p s
  have hsemi : ∀ (e : R.ArithmeticSemidirectProduct A) s, f e (algebraMap (Qb p) K s) = algebraMap (Qb p) K ((e.right : padicAbsGaloisGroup p) s) :=
    fun e s => Subtype.ext (by
      rw [hf (hL e), hc, hc, ← (hL e).1]
      exact (res_Lift (L e)).2 s)
  have hpl : ∀ O : ValuationSubring (RatFuncAlgClosure p), (∀ c, cst p c ∈ O) → O.valuation (0 : RatFuncAlgClosure p) < 1 → ∀ a, IsPlaceOverPoint₃ p O a →
      O.comap (algebraMap K (RatFuncAlgClosure p)) ≠ ⊤ := fun O _ _ a ha h => by
    obtain ⟨r, hr⟩ : ∃ r : RatFunc (Qb p), algebraMap _ (RatFuncAlgClosure p) r = un p a := ⟨_, (FunctionFieldAdelesRiemannRoch.un_eq_algebraMap_ratFunc p a).symm⟩
    rcases (FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).mp ha.2 with h1 | h1
    · exact CrossedProductTowers.LN.un_ne_zero₂ p a h1
    · have h2 : algebraMap (RatFunc (Qb p)) K r⁻¹ ∈ O.comap (algebraMap K (RatFuncAlgClosure p)) := h ▸ trivial
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, map_inv₀, hr] at h2
      exact h1 h2
  choose Oc hOc using fun c => FunctionFieldAdelesRiemannRoch.exists_place_over_point_of_line p (d c)
  refine ⟨{ KK := K, E := ⊤, act := act, faith := ?_, semi := fun e => hsemi e, cont := fun z => ?_, img := ?_,
            D_closed := by simp, fixX := fun e he r => ?_, fin := ⟨{1}, fun z hz => ?_⟩, ram := ?_ },
    K.val, rfl, fun γ _ z => hf (isClosureLift_inl_geometricGaloisInclusion γ) z, fun z => ?_⟩
  · refine (injective_iff_map_eq_one act).mpr fun e he => Subtype.ext ?_
    have h0 : ∀ z, f e z = z := fun z => DFunLike.congr_fun he z
    have h1 : (e : R.ArithmeticSemidirectProduct A).right = 1 := Subtype.ext (AlgEquiv.ext fun s =>
      (algebraMap (Qb p) K).injective ((hsemi e s).symm.trans (h0 _)))
    obtain ⟨γ, e1, e2⟩ := hone e h1
    exact SemidirectProduct.ext (e1.symm.trans (hfix' γ fun z hz =>
      (e2 ⟨z, hz⟩).symm.trans (congrArg Subtype.val (h0 _)))) h1
  · obtain ⟨U, U1, U2⟩ := dec_small (A := A) hπ hs hZ z.2
    have hq : IsOpenMap π := MonoidHom.isOpenMap_of_sigmaCompact π hs hπ
    refine ⟨(MulAction.stabilizer (RatFuncAbsGaloisGroup p) (z : RatFuncAlgClosure p)).map π, U,
      hq _ (stabilizer_isOpen_of_isIntegral (K := RatFunc (Qb p)) (z : RatFuncAlgClosure p)), U1, fun e ⟨γ, g1, g2⟩ h2 => ?_⟩
    have h3 := isClosureLift_mul (isClosureLift_inl_geometricGaloisInclusion (A := A) γ) (hL (SemidirectProduct.inr (e : R.ArithmeticSemidirectProduct A).right))
    rw [g2, SemidirectProduct.inl_left_mul_inr_right] at h3
    refine Subtype.ext ((hf h3 z).trans ?_)
    rw [AlgEquiv.mul_apply, U2 _ _ h2 (hL _)]
    exact g1
  · exact fun N _ => ⟨A.G1, A.G1_open, fun σ hσ => ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  · obtain ⟨γ, -, e2⟩ := hone e he
    exact Subtype.ext ((e2 _).trans (γ.commutes r))
  · obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := RatFunc (Qb p)) (z : RatFuncAlgClosure p)).mpr fun γ =>
      (hf (isClosureLift_inl_geometricGaloisInclusion γ) z).symm.trans (congrArg Subtype.val (hz ⟨SemidirectProduct.inl (π γ), trivial⟩ rfl))
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨r, Subtype.ext (by simpa [Algebra.smul_def] using hr)⟩
  · refine ⟨Finset.univ.image fun c => ⟨(Oc c).comap (algebraMap K (RatFuncAlgClosure p)), fun s => by
      show ((algebraMap (Qb p) K s : K) : RatFuncAlgClosure p) ∈ Oc c
      rw [hc]
      exact (hOc c).1 s, hpl _ (hOc c).1 (by simp) _ (hOc c)⟩,
      fun O e he hne hst => ?_⟩
    obtain ⟨O', hO'⟩ := CrossedProductTowers.DE.exists_valuationSubring_comap_eq₁₆ (algebraMap K (RatFuncAlgClosure p)) O.1
    have hm : ∀ z : K, (z : RatFuncAlgClosure p) ∈ O' ↔ z ∈ O.1 := fun z => by rw [← hO']; rfl
    obtain ⟨a, ha⟩ := exists_ov_of_ne_top O' (fun s => hc s ▸ (hm _).mpr (O.2.1 s)) fun h => O.2.2 (by rw [← hO', h]; rfl)
    obtain ⟨γ, e1, e2⟩ := hone e he
    by_cases hd : a ∈ Set.range d
    · obtain ⟨c, rfl⟩ := hd
      obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (Qb p)) (Oc c) O' (CrossedProductTowers.LN.ratFunc_mem_iff_of_same_point p (hOc c) ha)
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), ⟨SemidirectProduct.inl (π g), trivial⟩, rfl,
        fun z => (hg z).trans ?_⟩
      rw [← hm]
      exact Iff.of_eq (congrArg (· ∈ O') (hf (isClosureLift_inl_geometricGaloisInclusion g) z).symm)
    · have : IsGalois K (RatFuncAlgClosure p) := IsGalois.tower_top_of_isGalois (RatFunc (Qb p)) K (RatFuncAlgClosure p)
      obtain ⟨k, hk⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := K) (O'.comap (γ.symm : RatFuncAlgClosure p →+* RatFuncAlgClosure p)) O' fun z => by
        obtain ⟨w, rfl⟩ := (f e).surjective z
        change γ.symm (f e w : RatFuncAlgClosure p) ∈ O' ↔ (f e w : RatFuncAlgClosure p) ∈ O'
        rw [hm, ← show w ∈ O.1 ↔ f e w ∈ O.1 from hst w, e2, γ.symm_apply_apply, hm]
      have h1 : π (k.restrictScalars (RatFunc (Qb p))) = 1 := hfix' _ fun z hz => k.commutes ⟨z, hz⟩
      have h2 : π (k.restrictScalars (RatFunc (Qb p)) * γ) = 1 := (hker _).mpr fun N _ _ _ hN =>
        hN a hd O' ha _ fun z => by
          refine Iff.trans ?_ (hk (γ z))
          change _ ↔ γ.symm (γ z) ∈ O'
          rw [γ.symm_apply_apply]
      rw [map_mul, h1, one_mul, e1] at h2
      exact absurd (Subtype.ext (SemidirectProduct.ext h2 he)) hne
  · refine ⟨fun hz γ h => ?_, fun h => ⟨⟨z, (IntermediateField.mem_fixedField_iff _ _).mpr h⟩, rfl⟩⟩
    obtain ⟨w, rfl⟩ := hz
    exact hfix γ h _ w.2

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
