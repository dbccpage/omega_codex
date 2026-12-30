import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.AnticyclotomicTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.MultiplicationSeries
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.EulerCycleRatio.WildLevelCharacter
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.L.Loc (Q2 algHom algHom_apply)
open ArtinSoluble.L.Blk (Unr)
open ArtinSoluble.C.Zeta (grp)
variable {p : ℕ} [hp : Fact p.Prime] {L : PField p} [FiniteDimensional ℚ_[p] L]

theorem teich_mem {x : PadicAlgCl p} (h : x ^ p ^ 2 = x) : x ∈ Q2 p := by
  rcases eq_or_ne x 0 with rfl | n; · exact zero_mem _
  exact IntermediateField.subset_adjoin _ _ ((Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)) 1).2
    (mul_right_cancel₀ n (by rw [pow_sub_one_mul (NeZero.ne _), h, one_mul])))

theorem prod_mem_Q2 {w : Emb p L → ℤ} (h : ∀ τ : PadicAbsoluteGaloisGroup₂ p, (∀ x ∈ Q2 p, ∀ y, τ y = x ↔ y = x) → ∀ σ, w (τ.toAlgHom.comp σ) = w σ) (x : L) : ∏ σ, σ x ^ w σ ∈ Q2 p := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (Q2 p), IntermediateField.mem_fixedField_iff]
  intro τ m
  rw [map_prod]
  exact Fintype.prod_bijective τ.toAlgHom.comp (Finite.injective_iff_bijective.1 fun a b e => AlgHom.ext fun x => τ.injective (AlgHom.congr_fun e x)) _ _ fun σ => by
    rw [h τ fun x k _ => τ.injective.eq_iff' (m ⟨x, k⟩), map_zpow₀]; rfl

set_option maxHeartbeats 600000 in
theorem mem_unr {a : Q2 p} (h : ‖a‖ ≤ 1) : a.1 ∈ Unr p := by
  have lt := Nat.one_lt_pow two_ne_zero hp.out.one_lt
  have int (R : Type) [CommRing R] [Nontrivial R] {A : Type} [CommRing A] [Algebra R A] {x : A} (h : x ^ p ^ 2 = x) : IsIntegral R x :=
    ⟨.X ^ p ^ 2 - .X, Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast lt), by simp [h]⟩
  let A := Algebra.adjoin ℤ_[p] {x : PadicAlgCl p | x ^ p ^ 2 = x}
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) := continuousSMul_of_algebraMap _ _ ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.isOpenEmbedding_coe.continuous)
  have c : IsCompact (A : Set (PadicAlgCl p)) := Submodule.isCompact_of_fg (N := A.toSubmodule) (fg_adjoin_of_finite
    ((Polynomial.finite_setOf_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (PadicAlgCl p) lt)).subset fun x h => by simp [h.out]) fun _ => int ℤ_[p])
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨b, m, e⟩ := ArtinSoluble.L.Op.EllipticFunctions.Ser.e2_mem (W := A.toSubring.map (algebraMap (PadicAlgCl p) ℂ_[p])) (c.image (continuous_algebraMap _ ℂ_[p])).isClosed (fun x h => by
    obtain ⟨x, rfl⟩ := Z.PadicHeckeCharacter.exists_coe (int _ h)
    exact ⟨x, Algebra.subset_adjoin (inj (by rwa [map_pow])), rfl⟩) true h
  rw [← @inj b a.1 e, Unr, Subalgebra.mem_toSubring]
  exact Algebra.adjoin_mono (s := {x : PadicAlgCl p | x ^ p ^ 2 = x}) (t := Blk.digits p) (fun x h => ⟨2, two_pos, h⟩) m

theorem exists_norm {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (ξ : G →* PadicAlgCl p) (c : Continuous ξ) (sm : ∀ g, ‖ξ g - 1‖ < 1) :
    ∃ d ≠ 0, ∃ ψ : G →* Unr p, (∀ g, (p : Unr p) ∣ ψ g - 1) ∧ ∀ g, ξ g ∈ Q2 p → (ψ g).1 = ξ g ^ d := by
  obtain ⟨s, ds⟩ := IsFiniteZpModule.fg (G := G)
  obtain ⟨L, _, m⟩ : ∃ (L : PField p) (_ : FiniteDimensional ℚ_[p] L), ∀ g, ξ g ∈ L := by
    let L : PField p := .adjoin _ (ξ '' s)
    have fd : FiniteDimensional ℚ_[p] L.toSubalgebra.toSubmodule := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
    refine ⟨L, fd, ds.induction (fun g m => ?_) (L.toSubalgebra.toSubmodule.closed_of_finiteDimensional.preimage c)⟩
    induction m using Subgroup.closure_induction with
    | mem g m => exact IntermediateField.subset_adjoin _ _ ⟨g, m, rfl⟩
    | one => rw [map_one]; exact one_mem _
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
    | inv _ _ a => rw [map_inv]; exact inv_mem a
  let T : Finset (Emb p L) := {σ | ∀ x : L, x.1 ∈ Q2 p → σ x = x}
  let ψ : G →* PadicAlgCl p := ∏ σ ∈ T, σ.toMonoidHom.comp (ξ.codRestrict L m)
  have e g : ψ g = ∏ σ ∈ T, σ ⟨_, m g⟩ := MonoidHom.finset_prod_apply ..
  have key g : ∃ a ∈ Unr p, ψ g - 1 = p * a := by
    have q : ψ g ∈ Q2 p := by
      simpa only [e, pow_ite, zpow_one, zpow_zero, Finset.prod_ite_mem, Finset.univ_inter] using prod_mem_Q2 (w := fun σ => if σ ∈ T then 1 else 0)
        (fun τ h σ => if_congr (by simp +contextual [T, h]) rfl rfl) ⟨_, m g⟩
    have lt : ‖ψ g - 1‖ < 1 := e g ▸ Finset.prod_induction _ (fun x : PadicAlgCl p => ‖x - 1‖ < 1) (fun a b h k => by
      rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1 + (b - 1)) by ring]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ((norm_mul ..).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h k.le))
        ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h k)))) (by simp) fun σ _ => by
      obtain ⟨τ, rfl⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_galois_extending_embedding σ
      have : ‖ξ g - 1‖ = ‖τ (ξ g - 1)‖ := spectralNorm_eq_of_equiv τ _
      simpa [this] using sm g
    have p1 : (1 : ℝ) ≤ p := mod_cast hp.out.one_le
    refine ⟨_, mem_unr (a := ((⟨_, q⟩ : Q2 p) - 1) / (p : Q2 p)) ((ArtinSoluble.L.Op.EllipticFunctions.Cv.levels _).resolve_right fun ⟨n, h⟩ => ?_), (mul_div_cancel₀ _ (NeZero.ne (p : PadicAlgCl p))).symm⟩
    rw [norm_div, ArtinSoluble.L.Op.EllipticFunctions.Ser.norm_p2, div_inv_eq_mul, pow_succ] at h
    exact lt.not_ge ((one_le_pow₀ p1).trans (mul_right_cancel₀ (by positivity) h).ge)
  choose a ma ha using key
  refine ⟨T.card, Finset.card_ne_zero_of_mem (a := L.val) (by simp [T]), ψ.codRestrict (Unr p) fun g =>
    eq_add_of_sub_eq (ha g) ▸ add_mem (mul_mem (natCast_mem _ p) (ma g)) (one_mem _), fun g => ⟨⟨_, ma g⟩, Subtype.ext (ha g)⟩,
    fun g q => (e g).trans (Finset.prod_eq_pow_card fun σ h => (Finset.mem_filter.1 h).2 _ q)⟩

variable (B : Base p) {E : ImagQuad p} (K : Fld E) [ov : B.Over K.G] (k : Bool → ℤ)

def HasSides (χ : K.G → PadicAlgCl p) : Prop := ∀ F ≤ K, ∀ v : B.PrimesAboveP F.K, ∀ᶠ u : v.Kˣ in 𝓝 1, ∀ g : K.G,
  toAbsoluteGalois p g = B.toZ.loc (toAbsoluteGalois p v.emb) (art v.K u) → χ g = ∏ σ : Emb p v.K, σ u.1 ^ k (side σ)

theorem exists_char : ∃ ξ : (Gal.wildLev K).LevelClassGroup →* PadicAlgCl p, Continuous ξ ∧ (∀ g, ‖ξ g - 1‖ < 1) ∧ HasSides B K k fun g => ξ ((Gal.wildLev K).toCl g) := by
  have o : IsOpen ((B.E.toSubgroup ⊓ grp B.F₀ : Subgroup GQ) : Set GQ) := B.E.isOpen.inter B.F₀.fixingSubgroup_isOpen
  have cj : Qb.conj ∉ grp B.F₀ := by rw [← Fam.RootNumber₂.ofAbsGaloisRat_mem, B.mem_E₀, toAbsGaloisRat_ofAbsGaloisRat]; exact B.conj_root_ne
  obtain ⟨α, ch, wt, nr⟩ := Z.PadicHeckeCharacter.exists_alg (B := B.toZ) (k := fun g => k (g ∈ grp B.F₀)) (w := k true + k false) o
    (fun g => by simp only [Subgroup.mem_inf, Fam.RootNumber₂.mul_mem_F₀, Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff]; tauto)
    (fun g x m => by simp only [(grp B.F₀).mul_mem_cancel_right m.2]) fun g => by
      by_cases m : g ∈ grp B.F₀ <;> simp only [Fam.RootNumber₂.mul_mem_F₀, cj, m] <;> simp [add_comm]
  let j : K.G →ₜ* ↥(B.E.toSubgroup ⊓ grp B.F₀) := ⟨.mk' (fun x => ⟨toAbsoluteGalois p x, ov.le_E x.2, ov.le_E₀ x.2⟩) fun _ _ => Subtype.ext (map_mul ..),
    ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ch' := Z.PadicHeckeCharacter.char_coe.2 ch
  obtain ⟨ξ, e⟩ := Fam.LimitFieldTwists.exists_cl (L := K.K) (S := pPlaces p) ((Fam.LimitFieldTwists.hom ch').comp j)
    (fun g => by have := nr (toAbsoluteGalois p g); rwa [← norm_algebraMap' ℂ_[p], map_sub, map_one] at this)
    (Fam.LimitFieldTwists.unr_of_lim (χ' := fun _ g => α g) (isLevel_pPlaces K.G).stable
      (fun s m => (ch'.cont.continuousAt (o.mem_nhds (j ⟨_, m⟩).2)).tendsto.comp (show Tendsto s _ (𝓝 (toAbsoluteGalois p _)) by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s))
      fun v s n m I => by
        filter_upwards [(Fam.Hecke.setSeq_p.not_mem v).1 n, (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, o⟩ s).1 (j ⟨_, m⟩).2] with m a b using ch'.unr _ a _ b (I m))
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  have : ∀ c, ∃ x, ‖x - 1‖ < 1 ∧ algebraMap (PadicAlgCl p) ℂ_[p] x = ξ c := (toCl_surjective _ _).forall.2 fun g => ⟨_, nr (toAbsoluteGalois p g), congrArg Units.val (e g).symm⟩
  choose f sm hf using this
  have f1 : f 1 = 1 := inj (by simp only [hf, map_one, Units.val_one])
  have fm a b : f (a * b) = f a * f b := inj (by simp only [map_mul, hf, Units.val_mul])
  refine ⟨⟨⟨f, f1⟩, fm⟩,
    (algebraMap_isometry (PadicAlgCl p) ℂ_[p]).comp_continuous_iff.1 ((Units.continuous_val.comp ξ.continuous).congr fun c => (hf c).symm), sm, fun F le v => ?_⟩
  have : B.Over F.K.toSubgroup := ⟨le_trans (α := Subgroup _) le ov.1, le_trans (α := Subgroup _) le ov.2⟩
  let χ : Fam.Ch F.K := ((Fam.LimitFieldTwists.hom ch').comp j).comp (Fld.res le)
  obtain ⟨al, w⟩ := (Fam.HasWt.isLift (B := B) (χ := χ) (α := fun g => α g) (Z.PadicHeckeCharacter.isAlg_iff.2 ⟨o, α, { ch with unr := by simp }, wt, fun _ _ => rfl⟩) inf_le_left
    fun g => ⟨(j (Fld.res le g)).2, rfl⟩).isAlg v.emb
  have w : Loc.integerWeights (B.comp v.emb χ) = fun σ => k (side σ) := funext fun σ => by
    obtain ⟨s, rfl⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_galois_extending_embedding σ
    rw [w, B.side_eq v.emb_mem]; exact congrArg k (decide_eq_decide.2 .rfl)
  filter_upwards [al.smooth.eventually_eq 1] with u h g hg
  have h : B.comp v.emb χ u = algHom (Loc.integerWeights _) u := div_eq_one.1 (h.trans (map_one _))
  rw [w, Base.comp, ClassFieldTheory₃.onUnits_eq _ (mk_art_eq_artin _ u).symm, Units.ext_iff, algHom_apply] at h
  refine inj ((hf _).trans ((congrArg Units.val (e g)).trans (.trans ?_ (h.trans ?_))))
  · exact congrArg (fun g => (α g : ℂ_[p])) (hg.trans (Fam.Hecke.toAbsoluteGalois_dec ..).symm)
  · simp only [map_prod, map_zpow₀]; rfl

theorem exists_psi : ∃ d : ℕ, d ≠ 0 ∧ ∃ ψ : K.G →* (Unr p)ˣ, (Gal.wildLev K).Has ψ ∧ (∀ g, (p : Unr p) ∣ ψ g - 1) ∧ HasSides B K (k · * d) fun g => (ψ g).1.1 := by
  obtain ⟨ξ, c, sm, w⟩ := exists_char B K k
  obtain ⟨d, d0, ψ, one, e⟩ := exists_norm ξ c sm
  refine ⟨d, d0, ψ.toHomUnits.comp (Gal.wildLev K).toCl.toMonoidHom, fun g m => (congrArg ψ.toHomUnits ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one _), fun _ => one _,
    fun F le v => (w F le v).mono fun u h g hg => ?_⟩
  have h : ξ _ = _ := h g hg
  refine (e ((Gal.wildLev K).toCl g) (h ▸ prod_mem_Q2 (fun τ h σ => congrArg k (decide_eq_decide.2 (forall₂_congr fun x e => h _ (teich_mem (congrArg Subtype.val e)) _))) _)).trans ?_
  simp only [h, zpow_mul, zpow_natCast, Finset.prod_pow]

end ArtinAllFields.EF.Op.EulerCycleRatio.WildLevelCharacter
