import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicElement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
namespace UnipotentRadicalQuotient
open Function Matrix ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh

theorem rk_of_emb {Δ V : Type} [CommGroup Δ] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (φ : Additive Δ →+ V)
    (inj : Injective φ) (s : Finset Δ) :
    ∃ e : Fin (Module.finrank ℚ V) → Δ, Subgroup.closure (s : Set Δ) = Subgroup.closure (Set.range e) := by
  let L : Submodule ℤ V := Submodule.span ℤ ((fun γ => φ (Additive.ofMul γ)) '' (s : Set Δ))
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (s.finite_toSet.image _)
  have : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  have : Module.Free ℤ L := inferInstance
  let b := Module.finBasis ℤ L
  have li : LinearIndependent ℚ fun i => (b i : V) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' L.subtype L.ker_subtype)
  have le : Module.finrank ℤ L ≤ Module.finrank ℚ V := by simpa using li.fintype_card_le_finrank
  have ex (x : V) (hx : x ∈ L) : ∃ γ ∈ Subgroup.closure (s : Set Δ), φ (Additive.ofMul γ) = x := by
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨γ, h, rfl⟩ := h; exact ⟨γ, Subgroup.subset_closure h, rfl⟩
    | zero => exact ⟨1, one_mem _, by simp⟩
    | add x y _ _ a c =>
      obtain ⟨γ, h, rfl⟩ := a; obtain ⟨γ', h', rfl⟩ := c
      exact ⟨γ * γ', mul_mem h h', by simp⟩
    | smul n x _ a => obtain ⟨γ, h, rfl⟩ := a; exact ⟨γ ^ n, zpow_mem h n, by simp⟩
  choose e' m he using fun i => ex _ (b i).2
  refine ⟨fun j => if h : j.1 < Module.finrank ℤ L then e' ⟨j, h⟩ else 1, le_antisymm ((Subgroup.closure_le _).2 fun γ hγ => ?_)
    ((Subgroup.closure_le _).2 ?_)⟩
  · have e := congrArg L.subtype (b.sum_repr ⟨_, Submodule.subset_span ⟨γ, hγ, rfl⟩⟩)
    have : γ = ∏ i, e' i ^ b.repr ⟨_, Submodule.subset_span ⟨γ, hγ, rfl⟩⟩ i := by
      refine Additive.ofMul.injective (inj ?_)
      rw [ofMul_prod, map_sum]
      simp only [ofMul_zpow, map_zsmul, he]
      rw [map_sum] at e
      exact e.symm
    rw [this]
    exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range.2 ⟨⟨i, i.2.trans_le le⟩, by simp⟩)) _
  · rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs
    exacts [m _, one_mem _]

theorem eq_one_of_isOfFinOrder_of_injective {Δ V : Type} [CommGroup Δ] [AddCommGroup V] [Module ℚ V] (φ : Additive Δ →+ V)
    (inj : Injective φ) (γ : Δ) (h : IsOfFinOrder γ) : γ = 1 := by
  have : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
  have : n • φ (Additive.ofMul γ) = 0 := by rw [← map_nsmul, ← ofMul_pow, e]; simp
  refine Additive.ofMul.injective (inj ?_)
  simpa [n0.ne'] using this

variable {N : ℕ} {K : Type} [Field K] [NumberField K] {F : CoordSubspace K N}

theorem off_mul (γ δ : rad F) : (γ * δ).1.1.1 - 1 = (γ.1.1.1 - 1) + (δ.1.1.1 - 1) := by
  have z : (γ.1.1.1 - 1) * (δ.1.1.1 - 1) = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
      γ.2.1 _ (δ.2.2 _), sub_self]
  simp only [Subgroup.coe_mul, Units.val_mul] at z ⊢
  linear_combination (norm := noncomm_ring) z

theorem rad_ext {γ δ : rad F} (h : γ.1.1.1 - 1 = δ.1.1.1 - 1) : γ = δ :=
  Subtype.ext (Subtype.ext (Units.ext (sub_left_injective h)))

abbrev radComm (F : CoordSubspace K N) : CommGroup (rad F) :=
  { (inferInstance : Group (rad F)) with mul_comm := fun a b => rad_ext (by rw [off_mul, off_mul, add_comm]) }

def off (F : CoordSubspace K N) : Additive (rad F) →+ Matrix (Fin N) (Fin N) K := .mk' (fun γ => γ.toMul.1.1.1 - 1) fun _ _ => off_mul _ _

theorem off_inj : Injective (off F) := fun _ _ h => Additive.toMul.injective (rad_ext h)

theorem rad_torsionFree (γ : rad F) (h : IsOfFinOrder γ) : γ = 1 :=
  letI := radComm F
  eq_one_of_isOfFinOrder_of_injective (off F) off_inj γ h

theorem rad_rk (s : Finset (rad F)) : ∃ e : Fin (Module.finrank ℚ (Matrix (Fin N) (Fin N) K)) → rad F,
    Subgroup.closure (s : Set (rad F)) = Subgroup.closure (Set.range e) :=
  letI := radComm F
  rk_of_emb (off F) off_inj s

theorem sc_iff' {e : Matrix (Fin N) (Fin N) K} (he : e * e = e) (hF : ∀ x, x ∈ F ↔ e *ᵥ x = x) (u : K)
    (γ : Matrix (Fin N) (Fin N) K) : IsScalarOnImage e u γ ↔ (∀ x ∈ F, γ *ᵥ x = u • x) ∧ ∀ x, γ *ᵥ x - x ∈ F := by
  refine and_congr ⟨fun h x m => ?_, fun h => ext_iff_mulVec.2 fun x => ?_⟩ ?_
  · simpa only [← mulVec_mulVec, smul_mulVec, (hF x).1 m] using congrArg (· *ᵥ x) h
  · rw [← mulVec_mulVec, smul_mulVec]
    exact h _ ((hF _).2 (by rw [mulVec_mulVec, he]))
  · rw [ext_iff_mulVec]
    refine forall_congr' fun x => ?_
    rw [hF, ← mulVec_mulVec, add_mulVec, sub_mulVec, one_mulVec, mulVec_sub, sub_eq_iff_eq_add]

theorem exists_kappa (p : ℕ) [Fact p.Prime] {e : Matrix (Fin N) (Fin N) K} (he : e * e = e) (hF : ∀ x, x ∈ F ↔ e *ᵥ x = x) {D : Mat K N N}
    (hD : D * D = D) {b : GA K N} (ad : IsAdapted₃ (e.map (algebraMap K _)) D b) :
    ∃ κ : ArtinAllFields.Ch.par F →* parab hD, (∀ γ, rat γ.1 = b * κ γ * b⁻¹) ∧
      (∀ x, x ∈ closure (Set.range (κ.comp (rad F).subtype)) ↔ lev hD x = 1) ∧
      ∀ (u : K) (γ : ArtinAllFields.Ch.par F), (∀ x ∈ F, γ.1.1 *ᵥ x = u • x) → (∀ x, γ.1.1 *ᵥ x - x ∈ F) →
        (lev hD (κ γ)).1.1 = algebraMap K (Af K) u • D + 1 - D := by
  obtain ⟨κ, Δ, hΔ, conj, -, -, dense, -⟩ :=
    rational (p := p) (Γ := ArtinAllFields.Ch.par F) (fun γ h => h) (fun γ h => h F (.inl le_rfl)) he hF hD ad
  obtain ⟨φ, ad, inj, val, sm⟩ : ∃ φ : Matrix (Fin N) (Fin N) K →+* Mat K N N, IsAdapted₃ (φ e) D b ∧ Injective φ ∧
      (∀ γ, (rat γ).1 = φ γ.1) ∧ ∀ u : K, φ (u • e) = algebraMap K (Af K) u • φ e :=
    ⟨(algebraMap K _).mapMatrix, ad, fun x y h => Matrix.ext fun i j => let ⟨v, _⟩ := EpsilonCharacter.wild_nonempty p K
      (algebraMap K (v.adicCompletion K)).injective (congrArg (ev v) (congrFun₂ h i j)),
      fun _ => rfl, fun u => Matrix.ext fun _ _ => map_mul (algebraMap K (Af K)) _ _⟩
  have hκ (γ : ArtinAllFields.Ch.par F) : (κ γ).1 = b⁻¹ * rat γ.1 * b := by simp [conj, mul_assoc]
  have sc (u : K) (γ : ArtinAllFields.Ch.par F) : IsScalarOnImage D (algebraMap K (Af K) u) (κ γ).1.1 ↔ IsScalarOnImage e u γ.1.1 := by
    trans IsScalarOnImage (φ e) (algebraMap K (Af K) u) (rat γ.1).1
    · exact ⟨by rw [conj]; exact ad.sc, by rw [hκ]; exact ad.inv.sc⟩
    · simp only [IsScalarOnImage, ← inj.eq_iff, val, map_mul, map_add, map_sub, map_one, sm]
  obtain rfl : rad F = Δ := by
    ext γ
    rw [hΔ, MonoidHom.mem_ker, MonoidHom.comp_apply, lev_eq_one (Af K), ← map_one (algebraMap K (Af K)), sc, sc_iff' he hF]
    simp only [one_smul]
    rfl
  refine ⟨κ, conj, fun x => ⟨fun h => (isClosed_eq (continuous_lev hD) continuous_const).closure_subset_iff.2
    (Set.forall_mem_range.2 fun γ => hΔ.le γ.2) h, dense x⟩, fun u γ a c => (sc_iff hD _).1 ((sc u γ).2 ((sc_iff' he hF u _).2 ⟨a, c⟩))⟩

theorem blockScalarElement_eq_diagonal {k : ℕ} {u : Kˣ} {z : GeneralLinearOver K N} (h : IsBlockScalarElement k u z) :
    z.1 = Matrix.diagonal fun i : Fin N => if i.1 < k then (u : K) else 1 := by
  ext i j
  rw [h i j, Matrix.diagonal_apply]

theorem blockScalarElement_pow {k : ℕ} {u : Kˣ} {z z' : GeneralLinearOver K N} (h : IsBlockScalarElement k u z) {n : ℕ} (h' : IsBlockScalarElement k (u ^ n) z') : z' = z ^ n := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, blockScalarElement_eq_diagonal h, blockScalarElement_eq_diagonal h', Matrix.diagonal_pow]
  congr 1
  funext i
  simp only [Pi.pow_apply]
  split_ifs <;> simp

theorem blockScalarElement_mem_fixAll {k : ℕ} {u : Kˣ} {z : GeneralLinearOver K N} (h : IsBlockScalarElement k u z) : z ∈ fixAll (EndAndLeviPositions.stp N K k) := by
  obtain ⟨h1, h2⟩ := blockScalarElement_mulVec k u z h
  intro E hE
  refine Submodule.eq_of_le_of_finrank_eq ?_ (StratumShapiroLemma.finrank_move _ E)
  change Submodule.map z.1.mulVecLin E ≤ E
  rintro _ ⟨x, hx, rfl⟩
  rw [Matrix.mulVecLin_apply]
  rcases hE with l | l
  · rw [h1 x (l hx)]; exact E.smul_mem _ hx
  · simpa using E.add_mem (l (h2 x)) hx

end UnipotentRadicalQuotient
end ArtinAllFieldsProofs.StrataBlockAnnihilation
