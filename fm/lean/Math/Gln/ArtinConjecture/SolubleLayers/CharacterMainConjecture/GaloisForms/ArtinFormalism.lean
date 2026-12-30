import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.GroupDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinSoluble.C.Gal
open Matrix Lines

variable {p : ℕ} [Fact p.Prime] {A R ι σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] {K L : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p}

theorem ArtinFormalism.exists_group {O : Type} [CommRing O] [IsDomain O] {η : σ → K.toSubgroup →* Oˣ} (hη : Function.Injective η)
    (hηL : ∀ j (g : K.toSubgroup), ↑g ∈ L → η j g = 1) {t : σ → K.toSubgroup} (ht : IsCosetReps K.toSubgroup L fun j => t j) :
    ∃ (_ : CommGroup σ) (π : K.toSubgroup →* σ) (χ : σ → σ →* O), (∀ g, π g = 1 ↔ g.1 ∈ L.toSubgroup) ∧ (∀ j, π (t j) = j) ∧
      ∀ j g, χ j (π g) = η j g := by
  let H : K.toSubgroup →* σ → Oˣ := .mk' (fun g j => η j g) fun _ _ => funext fun _ => map_mul ..
  have eq {a g : K.toSubgroup} (h : a.1⁻¹ * g ∈ L) : H a = H g := funext fun j => by simpa [H, inv_mul_eq_one] using hηL j (a⁻¹ * g) h
  have inj (a b) (e : H (t a) = H (t b)) : a = b := by
    by_contra n
    obtain ⟨v, hv, z⟩ := exists_mulVec_eq_zero_iff.2 (det_zero_of_row_eq (M := .of fun a j => (H (t a) j : O)) n (by ext; simp [e]))
    refine hv (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K.toSubgroup O).comp (fun j => (Units.coeHom O).comp (η j))
      fun i j h => hη (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))) v (funext fun g => ?_)))
    obtain ⟨a, ha⟩ := ht.surj g g.2
    have := congrFun z a
    simp only [mulVec, of_apply, eq ha] at this
    simpa [H, dotProduct, mul_comm] using this
  let e : σ ≃ H.range := .ofBijective (fun a => H.rangeRestrict (t a)) ⟨fun a b h => inj a b (congrArg Subtype.val h),
    fun ⟨_, g, h⟩ => (ht.surj g g.2).imp fun a ha => Subtype.ext ((eq ha).trans h)⟩
  let G := e.commGroup
  let E : σ ≃* H.range := e.mulEquiv
  refine ⟨G, E.symm.toMonoidHom.comp H.rangeRestrict, fun j => (Units.coeHom O).comp ((Pi.evalMonoidHom _ j).comp (H.range.subtype.comp E.toMonoidHom)),
    fun g => E.symm.map_eq_one_iff.trans ⟨fun h => ?_, fun h => Subtype.ext (funext fun j => hηL j g h)⟩, e.symm_apply_apply,
    fun j g => congrArg (fun x : H.range => (x.1 j).1) (E.apply_symm_apply _)⟩
  obtain ⟨a, ha⟩ := ht.surj g g.2
  obtain ⟨b, hb⟩ := ht.surj 1 (one_mem _)
  obtain rfl := inj a b (by rw [eq ha, eq (g := 1) hb, map_one]; exact congrArg Subtype.val h)
  simpa using mul_mem (inv_mem hb) ha

theorem IsDet.artin [IsLocalRing R] {ρ : MatRep K.toSubgroup Unit R} (hZ : Defect K S Z z (Fintype.card ι))
    (hL : L.toSubgroup ≤ K) (hu : UnramOutside K L S) (hρ : ρ.IsRep A S) {O : Type} [CommRing O] [IsDomain O] (φ : O →+* R)
    {η : σ → K.toSubgroup →* Oˣ} (hη : Function.Injective η) (hηL : ∀ j (g : K.toSubgroup), ↑g ∈ L → η j g = 1)
    {t : σ → 𝔾 p} (ht : IsCosetReps K.toSubgroup L t) {Δ' : (ι × σ → 𝔾 p) → R} (h' : IsGal A (K := L) (ρ.res hL) S Z z Δ')
    {Δ : σ → (ι → 𝔾 p) → R} (h : ∀ j, IsGal A (ρ.twist ((Units.map φ.toMonoidHom).comp (η j))) S Z z (Δ j)) :
    ∃ u : Rˣ, ∀ (R' : Type) [CommRing R'] (f : R →+* R') (c : ι → 𝔾 p →₀ R'),
      (∀ i, IsCycle (K := L) ((ρ.res hL).map f) ⊤ (c i)) →
      app (f ∘ Δ') (fun x => (c x.1).mapDomain fun g => t x.2 * g * (t x.2)⁻¹) = f u * ∏ j, app (f ∘ Δ j) c := by
  lift t to σ → K.toSubgroup using ht.mem
  obtain ⟨_, π, χ, hπ, πt, hχ⟩ := ArtinFormalism.exists_group hη hηL ht
  let P : σ →* Matrix σ σ R := ⟨⟨fun g => .of fun a b => if a * g = b then 1 else 0, by ext; simp [one_apply]⟩,
    fun g h => by ext; simp [mul_apply, -mul_ite, mul_assoc]⟩
  let reg := MonoidAlgebra.lift R _ _ P
  let ψ (j) := MonoidAlgebra.lift R _ _ (φ.toMonoidHom.comp (χ j))
  have lc : IsLocallyConstant π := by
    let _ : TopologicalSpace σ := ⊥
    have : DiscreteTopology σ := ⟨rfl⟩
    refine (IsLocallyConstant.iff_continuous _).2 (continuous_of_continuousAt_one π (Filter.EventuallyEq.continuousAt (y := 1) ?_))
    exact Filter.mem_of_superset ((L.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem L)) fun g => (hπ g).2
  have hW := (hρ.base (MonoidAlgebra R σ)).twist (χ := (MonoidAlgebra.of R σ).toHomUnits.comp π)
    (.of_isLocallyConstant (lc.comp (MonoidAlgebra.of R σ))) fun g ⟨w, hw, hg⟩ => by simp [(hπ g).2 (hu w hw ⟨hg, g.2⟩)]
  obtain ⟨Θ, hΘ⟩ := exists_isGal hZ hW
  obtain ⟨Θ', k, e⟩ := ArtinFormalism.core (ρ := ρ) reg ht hπ πt (fun g a b => by simp [reg, P]) hZ.level.stable hZ.stable hu hZ.mem
    (fun β a b => by simp [reg, P, MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, ← eq_inv_mul_iff_mul_eq]) (χ := χ)
    (fun i j h => hη (by ext; simp [← hχ, h])) φ (fun j => (ψ j).toRingHom)
    (fun j β => by simp [reg, ψ, P, MonoidAlgebra.lift_apply, Finsupp.sum_fintype, Matrix.sum_apply]) hΘ
  obtain ⟨u, rfl⟩ := k.unique h'
  have (j : σ) : ∃ v : Rˣ, (ψ j).toRingHom ∘ Θ = fun g => v * Δ j g := (h j).unique <| by
    have := hΘ.map hZ.level.toIsPrimeSet hZ.stable hW (ψ j).toRingHom (.id A) ((ψ j).restrictScalars A).commutes
    change IsGal A _ S Z z _
    convert this using 1
    ext; simp [ψ, hχ, mul_comm]
  choose v hv using this
  obtain ⟨w, hw⟩ : IsUnit (∏ x : ι × σ, ρ (t x.2) () ()) := IsUnit.prod_univ_iff.2 fun x => by
    simpa using (isUnit_iff_isUnit_det _).1 ((Group.isUnit (t x.2)).map ρ)
  refine ⟨u * w * ∏ j, v j, fun R' _ f c hc => ?_⟩
  specialize e R' f c hc
  simp only [RingHom.coe_comp, Function.comp_assoc, hv, ← hw] at e
  simp only [Function.comp_def, map_mul, app_mul] at e ⊢
  rw [e]; simp [Finset.prod_mul_distrib, mul_assoc]

end ArtinSoluble.C.Gal
