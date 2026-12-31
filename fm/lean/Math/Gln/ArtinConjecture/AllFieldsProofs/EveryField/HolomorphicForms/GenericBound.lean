import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CoordinateFiltration
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericJetVanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericRank
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericSpan
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericIndependence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem generic_bound {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {Fr : Blk.Frame K}
    {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ} (cont : r.Cont Λ) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ)
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m (r.map ι) Fr w e)
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (hi : High t m w) (card : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * N)
    (h : Chars 𝒯.G C → σ → Form K.fixingSubgroup (Fin N) C)
    (s : Finset (K.fixingSubgroup × Fin N)) (sup : ∀ χ i, (h χ i).support ⊆ s) (hol : ∀ i a, HolOn (𝒯.hyp t C m) fun χ => h χ i a)
    (ke : ∀ χ ∈ 𝒯.hyp t C m, ∀ i a, (h χ i).val (e χ a) = 0)
    (kc : ∀ χ ∈ 𝒯.hyp t C m, ∀ i v, (h χ i).val (cob (𝒯 := 𝒯) (r.map ι) χ v) = 0)
    (c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧) (hc : ∀ i a, c i a = γ.jet fun χ => h χ i a) (cond : IsCond (γ.tay pt) (locTw 𝒯.π r) c)
    (k : Type) [Field k] (f : C⟦X⟧ →+* k) (inj : Function.Injective f) (i : Fin N) :
    grRank (f.comp (γ.tay pt)) (locTw 𝒯.π r) (fun i => (c i).map f) i ≤ Module.finrank ℚ_[p] K / 2 + 1 := by
  classical
  obtain ⟨fdZ, rkZ⟩ := finrank_genericCocycleSpan_le γ pt cont one o anti hi k f inj
  obtain ⟨spE, spC⟩ := genJet_mem γ pt cont one he o anti hi k f inj
  set Z := genericCocycleSpan γ pt r f with hZ
  have := fdZ
  let vl : σ → (K.fixingSubgroup → Fin N → k) →ₗ[k] k := fun a =>
    { toFun := fun z => ((c a).map f).val z
      map_add' := fun z z' => by simp only [Form.val, Pi.add_apply, mul_add, Finsupp.sum_add]
      map_smul' := fun b z => by
        simp only [Form.val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum]
        exact Finsupp.sum_congr fun _ _ => mul_left_comm _ _ _ }
  have vl_apply : ∀ a z, vl a z = ((c a).map f).val z := fun _ _ => rfl
  let Ψ : Z →ₗ[k] (σ → k) := LinearMap.pi fun a => (vl a).comp Z.subtype
  let W : Submodule k (K.fixingSubgroup → Fin N → k) := (LinearMap.ker Ψ).map Z.subtype
  have mem_W : ∀ z, z ∈ W ↔ z ∈ Z ∧ ∀ a, ((c a).map f).val z = 0 := fun z => by
    constructor
    · rintro ⟨⟨x, hx⟩, hk, rfl⟩
      refine ⟨hx, fun a => ?_⟩
      have := congrFun (LinearMap.mem_ker.1 hk) a
      exact this
    · rintro ⟨hz, hk⟩
      exact ⟨⟨z, hz⟩, LinearMap.mem_ker.2 (funext fun a => hk a), rfl⟩
  have : FiniteDimensional k W := Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  have surj : LinearMap.range Ψ = ⊤ := by
    obtain ⟨y, hy⟩ := cond.indep
    set A := Matrix.of fun a l => (c a).on (γ.tay pt) (locTw 𝒯.π r) (y l) with hA
    have hM : IsUnit (f.mapMatrix A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
      exact hy.map f
    have MapsIntoDomain : ∀ l, (fun g => (f.comp (γ.tay pt)) ∘ (y l).1 g) ∈ Z := fun l => Submodule.subset_span ⟨y l, rfl⟩
    have hval : ∀ a l, vl a (fun g => (f.comp (γ.tay pt)) ∘ (y l).1 g) = f.mapMatrix A a l := fun a l => by
      rw [vl_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hA, Matrix.of_apply, Form.on, gen_val_map]
      rfl
    rw [eq_top_iff]
    rintro v -
    obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hM) v
    refine ⟨⟨∑ l, x l • (fun g => (f.comp (γ.tay pt)) ∘ (y l).1 g), Z.sum_mem fun l _ => Z.smul_mem _ (MapsIntoDomain l)⟩, ?_⟩
    rw [← hx]
    funext a
    simp only [Ψ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_sum, map_smul, hval, smul_eq_mul, Matrix.mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have rkW : Module.finrank k W + Fintype.card σ = Module.finrank k Z := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [surj, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    have h2 : Module.finrank k W = Module.finrank k (LinearMap.ker Ψ) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Z.injective_subtype _)).symm
    omega
  have low : ∀ j : Fin N, (cmType K t).card + 1 ≤ Module.finrank k ↥((W ⊓ cochainsVanishingFrom (j.val + 1)).map (coordL j)) := by
    intro j
    set T := (W ⊓ cochainsVanishingFrom (j.val + 1)).map (coordL j) with hT
    let v : Option (cmType K t) → (K.fixingSubgroup → k) := fun o => match o with
      | none => fun g => (f.comp (γ.tay pt)) (locTw 𝒯.π r g j j) - 1
      | some b => fun g => genJet γ e f (b, j) g j
    have vmem : ∀ o, v o ∈ T := by
      rintro (_ | b)
      · refine ⟨fun g => (locTw 𝒯.π r g).map (f.comp (γ.tay pt)) *ᵥ Pi.single j 1 - Pi.single j 1, ⟨(mem_W _).2 ⟨spC _, fun a => ?_⟩, ?_⟩, ?_⟩
        · have := congrArg f (cond.cycle a (Pi.single j 1))
          rw [gen_val_map, map_zero] at this
          convert this using 2
          funext g l
          simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, Pi.single_apply,
            RingHom.comp_apply, map_sub]
          split_ifs <;> simp
        · refine mem_cochainsVanishingFrom.2 fun g l hl => ?_
          have hjl : j < l := by rw [Fin.lt_def]; omega
          have z0 := tay_locTw_tri γ pt o anti g hjl
          simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, Pi.single_apply,
            RingHom.comp_apply, if_neg (ne_of_gt hjl)]
          rw [z0, map_zero, sub_zero]
        · funext g
          simp [coordL_apply, v]
      · refine ⟨genJet γ e f (b, j), ⟨(mem_W _).2 ⟨spE _, fun a => ?_⟩, ?_⟩, rfl⟩
        · have := congrArg f (genJet_kill γ he h s sup hol ke c hc a (b, j))
          rw [gen_val_map, map_zero] at this
          exact this
        · refine mem_cochainsVanishingFrom.2 fun g l hl => ?_
          have hjl : j < l := by rw [Fin.lt_def]; omega
          have h0 : (fun χ => e χ (b, j) g l) = fun _ => (0 : C) := funext fun χ => he.tri χ (b, j) g l (anti hjl)
          simp only [genJet, h0, Path.jet_const, map_zero]
    have li : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro g' hg' oo
      have rel : ∀ x, ∑ b, g' (some b) * genJet γ e f (b, j) x j + g' none * ((f.comp (γ.tay pt)) (locTw 𝒯.π r x j j) - 1) = 0 := by
        intro x
        have := congrFun hg' x
        rw [Fintype.sum_option] at this
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [add_comm]; exact this
      obtain ⟨ha, hb⟩ := gen_indep γ pt cont one he o anti hi k f inj j (fun b => g' (some b)) (g' none) rel
      rcases oo with _ | b
      · exact hb
      · exact congrFun ha b
    have li' : LinearIndependent k (fun o => (⟨v o, vmem o⟩ : T)) := LinearIndependent.of_comp T.subtype li
    have := li'.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_coe] at this
    exact this
  have gr : grRank (f.comp (γ.tay pt)) (locTw 𝒯.π r) (fun i => (c i).map f) i = Module.finrank k ↥((W ⊓ cochainsVanishingFrom (i.val + 1)).map (coordL i)) := by
    unfold grRank Set.finrank
    have hset : ((fun z : K.fixingSubgroup → Fin N → k => (z · i)) '' {z | z ∈ Submodule.span k (Set.range fun (z : contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅) g => (f.comp (γ.tay pt)) ∘ z.1 g) ∧
        (∀ a, ((c a).map f).val z = 0) ∧ ∀ g j, i < j → z g j = 0}) = ((W ⊓ cochainsVanishingFrom (i.val + 1)).map (coordL i) : Set _) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map, Submodule.mem_inf, mem_cochainsVanishingFrom, mem_W, coordL_apply]
      constructor
      · rintro ⟨z, ⟨hz, hk, hu⟩, rfl⟩
        exact ⟨z, ⟨⟨hz, hk⟩, fun g l hl => hu g l (by rw [Fin.lt_def]; omega)⟩, rfl⟩
      · rintro ⟨z, ⟨⟨hz, hk⟩, hu⟩, rfl⟩
        exact ⟨z, ⟨hz, hk, fun g l hl => hu g l (by rw [Fin.lt_def] at hl; omega)⟩, rfl⟩
    rw [hset, Submodule.span_eq]
  have hq := CohomologyPosition.BoundarySplittingRank.two_card K t
  have hle := graded_le W i ((cmType K t).card + 1) fun j _ => low j
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hX : (N - 1) * ((cmType K t).card + 1) + ((cmType K t).card + 1) = N * ((cmType K t).card + 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel hN]
  rw [gr]
  have hd : Module.finrank ℚ_[p] K / 2 = (cmType K t).card := by omega
  rw [hd]
  rw [← hq] at card rkZ
  nlinarith [hle, rkW, rkZ, card, hX]

end ArtinAllFieldsProofs.CochainLinearForms
