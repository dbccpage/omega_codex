import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Spherical
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicChebotarevSplit
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinAllFieldsProofs.EligibleFormCount ArtinAllFieldsProofs.EligibleFormCount.Count

theorem belAtt : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility :=
  have x2 : ArtinGalois.TopN2.X2 := ArtinSoluble.X.d8.X2_holds
  have l2 : ArtinGalois.LocalGlobalInputs.Lent2 := ArtinSoluble.X.d8.Lent2_holds
  ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfSphericalCusp_holds
    ⟨x2.1, ArtinGalois.TopN3.nLocEx2_holds x2 l2, ArtinGalois.TopN2.localComponentsUniqueOf_holds x2, ArtinGalois.TopN3.nSatRec2_holds x2 l2,
      ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds⟩
    (ArtinGalois.AutomorphyLiftingGlobalData.sphericalCuspFormOfToCusp_holds ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds)

theorem exists_anti (k : Fld) [NumberField k] [IsCMField k] :
    ∃ x : 𝓞 k, x ≠ 0 ∧ IsCMField.complexConj k (x : k) = -(x : k) := by
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 k, IsCMField.complexConj k (y : k) ≠ (y : k) := by
    by_contra h
    push Not at h
    refine IsCMField.complexConj_ne_one k (AlgEquiv.ext fun z => ?_)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) z
    rw [map_div₀, h a, h b]; rfl
  have hint : IsIntegral ℤ (IsCMField.complexConj k (y : k)) :=
    (y.2).map ((IsCMField.complexConj k).toRingEquiv.toRingHom.toIntAlgHom)
  refine ⟨y - ⟨_, hint⟩, fun h => hy ?_, ?_⟩
  · exact (congrArg ((↑) : 𝓞 k → k) (sub_eq_zero.1 h)).symm
  · show IsCMField.complexConj k ((y : k) - IsCMField.complexConj k (y : k)) = _
    rw [map_sub, IsCMField.complexConj_apply_apply, ← neg_sub]; rfl

theorem split_of {k : Fld} [NumberField k] [IsCMField k] {x₀ : 𝓞 k}
    (hanti : IsCMField.complexConj k (x₀ : k) = -(x₀ : k)) {P : Ideal Zb} (hP : P.IsMaximal)
    (h2 : (2 : Zb) ∉ P) (hx : algebraMap (𝓞 k) Zb x₀ ∉ P)
    (hres : ∀ x : 𝓞 k, ∃ z : 𝓞 (⊥ : Fld), algebraMap (𝓞 k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z ∈ P)
    {w : RamanujanSelberg.Pl k} (hw : w.asIdeal = P.under (𝓞 k)) : ArtinGalois.FieldTowers.IsSplitPlace k w := by
  intro w' h hw'
  rw [hw'] at h
  have := hP.isPrime
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  obtain ⟨h', hh', hd⟩ :=
    ArtinGaloisProofs.B3low.dec_of_same (F := k) ((ArtinGaloisProofs.B3low.conj_under hc h hw.symm).trans hw)
  obtain ⟨z, hz⟩ := hres x₀
  have hgx : (h' * c) • algebraMap (𝓞 k) Zb x₀ = -algebraMap (𝓞 k) Zb x₀ := by
    apply RingOfIntegers.ext
    show (h' * c) ((x₀ : k) : Qb) = -((x₀ : k) : Qb)
    rw [AlgEquiv.mul_apply, ← ArtinGaloisProofs.B3low.cc_coe hc (x₀ : k), hanti]
    push_cast
    rw [map_neg, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 hh' _ (x₀ : k).2]
  have hgz : (h' * c) • algebraMap (𝓞 (⊥ : Fld)) Zb z = algebraMap (𝓞 (⊥ : Fld)) Zb z := by
    apply RingOfIntegers.ext
    show (h' * c) (((z : (⊥ : Fld)) : Qb)) = (((z : (⊥ : Fld)) : Qb))
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (z : (⊥ : Fld)).2
    rw [← hr, AlgEquiv.commutes]
  have h1 : (h' * c) • (algebraMap (𝓞 k) Zb x₀ - algebraMap (𝓞 (⊥ : Fld)) Zb z) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul (h' * c) _ P hz
    rwa [show (h' * c) • P = P from hd] at this
  rw [smul_sub, hgx, hgz] at h1
  have h2x : (2 : Zb) * algebraMap (𝓞 k) Zb x₀ ∈ P := by
    have := P.sub_mem hz h1
    convert this using 1
    ring
  exact (this.mem_or_mem h2x).elim h2 hx

theorem finiteDimensional_adjoinPthRootsOfUnity {p : ℕ} (hp : 0 < p) (k : Fld) [NumberField k] : FiniteDimensional ℚ (adjoinPthRootsOfUnity p k) := by
  have hfin : {z : Qb | z ^ p = 1}.Finite :=
    ((Polynomial.nthRoots p (1 : Qb)).toFinset.finite_toSet).subset fun z hz => by
      simpa [Polynomial.mem_nthRoots hp] using hz
  have := hfin.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : Qb | z ^ p = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  exact IntermediateField.finiteDimensional_sup _ _

theorem norm_mod {p : ℕ} [hp : Fact p.Prime] {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∉ P) {φ : AbsGaloisRat} (hφ : IsFrob k P φ) (hμ : φ ∈ Gal (adjoinPthRootsOfUnity p k)) :
    qN k P % p = 1 := by
  have hpp := hp.out
  have : NeZero (p : Qb) := ⟨Nat.cast_ne_zero.2 hpp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Qb)
    (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hpp.pos).ne')
  have hprim : IsPrimitiveRoot ζ p := Polynomial.isRoot_cyclotomic_iff.1 hζ
  let ζ' : Zb := ⟨ζ, hprim.isIntegral hpp.pos⟩
  have hprim' : IsPrimitiveRoot ζ' p := IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) hprim
    RingOfIntegers.coe_injective
  have hfix : φ • ζ' = ζ' := by
    apply RingOfIntegers.ext
    exact ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 hμ ζ
      ((le_sup_right : _ ≤ adjoinPthRootsOfUnity p k) (IntermediateField.subset_adjoin ℚ _ hprim.pow_eq_one))
  have hd : ζ' - ζ' ^ qN k P ∈ P := by
    have := hφ.2 ζ'
    rwa [hfix] at this
  have hr : ζ' ^ qN k P = ζ' ^ (qN k P % p) := by
    conv_lhs => rw [← pow_mod_orderOf ζ' (qN k P), ← hprim'.eq_orderOf]
  rw [hr] at hd
  by_contra hne
  set r := qN k P % p with hrdef
  have hrp : r < p := Nat.mod_lt _ hpp.pos
  have := hP.isPrime
  have hq : (Ideal.Quotient.mk P ζ') ^ 1 = (Ideal.Quotient.mk P ζ') ^ r := by
    rw [pow_one, ← map_pow]; exact Ideal.Quotient.eq.2 hd
  have : NeZero (p : Zb ⧸ P) := ⟨by
    rw [← map_natCast (Ideal.Quotient.mk P)]; exact fun h => hpP (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩
  have hroot : IsPrimitiveRoot (Ideal.Quotient.mk P ζ') p :=
    Polynomial.isRoot_cyclotomic_iff.1 (by
      have h0 : (Polynomial.cyclotomic p Zb).IsRoot ζ' := hprim'.isRoot_cyclotomic hpp.pos
      simpa [Polynomial.map_cyclotomic] using h0.map (f := Ideal.Quotient.mk P))
  exact hne (hroot.pow_inj hpp.one_lt hrp hq).symm

variable {p : ℕ} [Fact p.Prime]

theorem int_norm (z : ℤ) : ‖(z : Ql p)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one (R := Ql p) z

theorem zpow_one {x : Ql p} (hx : ‖x - 1‖ < 1) : ∀ z : ℤ, ‖x ^ z - 1‖ < 1 := by
  have h1 : ‖x‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := (1 : Ql p)) (by simp [hx.ne])
    rw [sub_add_cancel, norm_one, max_eq_right hx.le] at h
    exact h
  have hn : ∀ n : ℕ, ‖x ^ n - 1‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
      exact ArtinGaloisProofs.B3low.ultra_lt (by rw [norm_mul, h1, mul_one]; exact ih) hx
  intro z
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using hn n
  · rw [zpow_neg, zpow_natCast]
    have hx0 : x ^ n ≠ 0 := pow_ne_zero _ (fun h => by simp [h] at h1)
    rw [show (x ^ n)⁻¹ - 1 = -(x ^ n - 1) * (x ^ n)⁻¹ by field_simp; ring, norm_mul, norm_neg, norm_inv,
      norm_pow, h1, one_pow, inv_one, mul_one]
    exact hn n

open Polynomial in
theorem prod_sub_one : ∀ t : Multiset (Ql p), (∀ x ∈ t, ‖x - 1‖ < 1) → ∀ i,
    ‖((t.map fun z => X - C z).prod).coeff i‖ ≤ 1 ∧
      ‖((t.map fun z => X - C z).prod - (X - 1) ^ t.card).coeff i‖ < 1 := by
  intro t
  induction t using Multiset.induction with
  | empty =>
    intro _ i
    refine ⟨?_, by simp⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split <;> simp
  | cons x t ih =>
    intro h i
    have ih := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hx : ‖x - 1‖ < 1 := h x (Multiset.mem_cons_self x t)
    set A := (t.map fun z => X - C z).prod
    have hxn : ‖x‖ ≤ 1 := by
      rw [show x = (x - 1) + 1 by ring]; exact ArtinGaloisProofs.B3low.ultra_le hx.le norm_one.le
    have hA : ∀ j, ‖(X * A).coeff j‖ ≤ 1 := by
      rintro (_ | j)
      · simp
      · rw [coeff_X_mul]; exact (ih j).1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨?_, ?_⟩
    · rw [sub_mul, coeff_sub, coeff_C_mul, sub_eq_add_neg]
      refine ArtinGaloisProofs.B3low.ultra_le (hA i) ?_
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ hxn (norm_nonneg _) (ih i).1
    · rw [show (X - C x) * A - (X - 1) ^ (t.card + 1) =
          X * (A - (X - 1) ^ t.card) + (-(A - (X - 1) ^ t.card) + C (-(x - 1)) * A) by
        simp only [map_neg, map_sub, map_one]; ring, coeff_add, coeff_add, coeff_neg, coeff_C_mul]
      refine ArtinGaloisProofs.B3low.ultra_lt ?_ (ArtinGaloisProofs.B3low.ultra_lt (by rw [norm_neg]; exact (ih i).2) ?_)
      · rcases i with _ | j
        · simp
        · rw [coeff_X_mul]; exact (ih j).2
      · rw [norm_mul, norm_neg]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ih i).1) hx

open Polynomial in
theorem red_of_split {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {r : Rep p N} (hr : IsRep k r)
    (S : Finset (RamanujanSelberg.Pl k))
    (h : ∀ (P : Ideal Zb) (φ : AbsGaloisRat) (w : RamanujanSelberg.Pl k), P.IsMaximal → (p : Zb) ∉ P → IsFrob k P φ →
      w.asIdeal = P.under (𝓞 k) → w ∉ S → ArtinGalois.FieldTowers.IsSplitPlace k w → qN k P % p = 1 →
      ∀ i, ‖((r φ⁻¹).val.charpoly - (X - 1) ^ N).coeff i‖ < 1) :
    ArtinGalois.Data.RedIs (adjoinPthRootsOfUnity p k) r fun _ => (X - 1) ^ N := by
  intro g hg i
  have : NumberField (⊥ : Fld) := {}
  have hp : p.Prime := Fact.out
  obtain ⟨x₀, hx0, hanti⟩ := exists_anti k
  let B : Finset ℕ := {2, p} ∪ (Ideal.absNorm (Ideal.span {x₀})).primeFactors ∪
    S.biUnion (fun w => (Ideal.absNorm w.asIdeal).primeFactors)
  have hBp : ∀ l ∈ B, l.Prime := by
    intro l hl
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hl
    rcases hl with ((rfl | rfl) | h) | ⟨w, -, h⟩
    · exact Nat.prime_two
    · exact hp
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hkF : k ≤ adjoinPthRootsOfUnity p k := le_sup_left
  have hc : ContinuousWithinAt (fun h => (r h).val.charpoly.coeff i) (Gal (adjoinPthRootsOfUnity p k)) g :=
    (UnitaryBaseChange.UnitaryGeometricSide.continuous_matrix_charpoly_coeff i).continuousAt.comp_continuousWithinAt
      ((hr.2 g (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le hkF hg)).mono (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le hkF))
  have hS := (hc.sub continuousWithinAt_const).norm.eventually (gt_mem_nhds (show
    ‖(r g).val.charpoly.coeff i - (r g).val.charpoly.coeff i‖ < 1 by simp))
  obtain ⟨U, hU, hgU, hUs⟩ := mem_nhdsWithin.1 hS
  have hV : IsOpen ((fun h => g * h) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  have hV1 : (1 : AbsGaloisRat) ∈ (fun h => g * h) ⁻¹' U := by simpa using hgU
  obtain ⟨E₀, hE₀, hE₀U⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (hV.mem_nhds hV1)
  have := hE₀
  have := finiteDimensional_adjoinPthRootsOfUnity hp.pos k
  let M : Fld := adjoinPthRootsOfUnity p k ⊔ E₀
  let L : Fld := IntermediateField.normalClosure ℚ M Qb
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup (adjoinPthRootsOfUnity p k) E₀
  have hML : M ≤ L := IntermediateField.le_normalClosure M
  have hL : CharactersWithLocalConditions.GalOver (⊥ : Fld) L := ⟨bot_le, fun g' _ h hh => ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.2 fun x hx => by
    show g' (h (g'⁻¹ x)) = x
    have : g'⁻¹ x ∈ L := (IntermediateField.normal_iff_forall_map_le'.1 inferInstance g'⁻¹) ⟨x, hx, rfl⟩
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 hh _ this]
    exact g'.apply_symm_apply x⟩
  have hgbot : g⁻¹ ∈ CharactersWithLocalConditions.Gal (⊥ : Fld) := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact AlgEquiv.commutes _ q
  obtain ⟨P, hPm, hPB, -, φ, hφ, hd⟩ := ArtinSoluble.X.d8.Chebotarev_holds ⊥ L inferInstance hL g⁻¹ hgbot B hBp
  have hh : g⁻¹ * φ⁻¹ ∈ Gal L := by
    have := hL.2 g⁻¹ hgbot _ hd
    rwa [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at this
  have hhk : g⁻¹ * φ⁻¹ ∈ Gal (adjoinPthRootsOfUnity p k) :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ((le_sup_left : adjoinPthRootsOfUnity p k ≤ M).trans hML) hh
  have hhE : g⁻¹ * φ⁻¹ ∈ E₀.fixingSubgroup :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ((le_sup_right : E₀ ≤ M).trans hML) hh
  have hφ' : φ⁻¹ = g * (g⁻¹ * φ⁻¹) := by group
  have hφk' : φ⁻¹ ∈ Gal (adjoinPthRootsOfUnity p k) := by rw [hφ']; exact mul_mem hg hhk
  have hφk : φ ∈ Gal (adjoinPthRootsOfUnity p k) := by simpa using inv_mem hφk'
  have hmemU : φ⁻¹ ∈ U := by
    have := hE₀U hhE
    simp only [Set.mem_preimage] at this
    rwa [← hφ'] at this
  have hnear : ‖(r φ⁻¹).val.charpoly.coeff i - (r g).val.charpoly.coeff i‖ < 1 := hUs ⟨hmemU, hφk'⟩
  obtain ⟨hfrob, hres⟩ := ArtinGaloisProofs.B3low.frob_bot hPm hφ (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le hkF hφk)
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal k hPm
  have hpP : (p : Zb) ∉ P := hPB p (by simp [B])
  have h2P : (2 : Zb) ∉ P := by exact_mod_cast hPB 2 (by simp [B])
  have hxP : algebraMap (𝓞 k) Zb x₀ ∉ P := by
    intro hx
    have hm : ((Ideal.absNorm (Ideal.span {x₀}) : ℕ) : Zb) ∈ P := by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x₀}))
      have := congrArg (algebraMap (𝓞 k) Zb) hy
      rw [map_natCast, map_mul] at this
      rw [this]; exact P.mul_mem_right _ hx
    have hne : Ideal.absNorm (Ideal.span {x₀}) ≠ 0 := fun h0 => hx0 (by simpa using Ideal.absNorm_eq_zero_iff.1 h0)
    obtain ⟨l, hl, hlP⟩ := ArtinGaloisProofs.B3low.prime_in_of_mem hPm.isPrime hne hm
    exact hPB l (Finset.mem_union_left _ (Finset.mem_union_right _ hl)) hlP
  have hwS : w ∉ S := by
    intro hwS
    have hm : ((Ideal.absNorm w.asIdeal : ℕ) : Zb) ∈ P := by
      have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ P.under (𝓞 k) := by
        rw [← hw]; exact Ideal.absNorm_mem _
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h1; exact h1
    have hne : Ideal.absNorm w.asIdeal ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
    obtain ⟨l, hl, hlP⟩ := ArtinGaloisProofs.B3low.prime_in_of_mem hPm.isPrime hne hm
    exact hPB l (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hwS, hl⟩)) hlP
  have hcg := h P φ w hPm hpP hfrob hw hwS (split_of hanti hPm h2P hxP hres hw) (norm_mod hPm hpP hfrob hφk) i
  have hQ : ‖((X - 1 : (Ql p)[X]) ^ N).coeff i‖ ≤ 1 := by
    have e : ((X - 1 : (Ql p)[X]) ^ N) = ((X - 1 : ℤ[X]) ^ N).map (Int.castRingHom (Ql p)) := by simp
    rw [e, coeff_map]; exact int_norm _
  rw [coeff_sub] at hcg
  have hdiff : ‖(r g).val.charpoly.coeff i - ((X - 1 : (Ql p)[X]) ^ N).coeff i‖ < 1 := by
    rw [show (r g).val.charpoly.coeff i - ((X - 1 : (Ql p)[X]) ^ N).coeff i =
        -((r φ⁻¹).val.charpoly.coeff i - (r g).val.charpoly.coeff i) +
        ((r φ⁻¹).val.charpoly.coeff i - ((X - 1 : (Ql p)[X]) ^ N).coeff i) by ring]
    exact ArtinGaloisProofs.B3low.ultra_lt (by rw [norm_neg]; exact hnear) hcg
  refine ⟨?_, by rw [coeff_sub]; exact hdiff⟩
  rw [show (r g).val.charpoly.coeff i = ((r g).val.charpoly.coeff i - ((X - 1 : (Ql p)[X]) ^ N).coeff i) +
    ((X - 1 : (Ql p)[X]) ^ N).coeff i by ring]
  exact ArtinGaloisProofs.B3low.ultra_le hdiff.le hQ

open Polynomial in
theorem charpoly_congr_unipotent_at_split_place (k : Fld) [NumberField k] [IsCMField k] (b : ℕ) (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form k) {r : Rep p f.n}
    (hn : f.n = 2 * b + 1) (hbel : ArtinGalois.Aut.Belongs ι f r) {P : Ideal Zb} {φ : AbsGaloisRat} {w : RamanujanSelberg.Pl k}
    (hPm : P.IsMaximal) (hpP : (p : Zb) ∉ P) (hφ : IsFrob k P φ) (hw : w.asIdeal = P.under (𝓞 k))
    (hq : qN k P % p = 1) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w f.φ a)
    (hc : ∀ i, ‖ι.symm (a.esymm i - (triv b w).esymm i)‖ < 1) :
    ∀ i, ‖((r φ⁻¹).val.charpoly - (X - 1) ^ f.n).coeff i‖ < 1 := by
  intro i
  obtain ⟨-, hm⟩ := (belAtt p k ι f r P w a hbel hPm hw (ArtinGaloisProofs.B3low.satOf_of_sat hbel.1 f.cusp ha)).1 hpP
  have e1 := hm φ hφ
  rw [sub_self, ArtinGaloisProofs.B3low.heckePoly_zero] at e1
  have hcard : a.card = (triv b w).card := by simp [ha.1, hn, triv]
  have hN : Ideal.absNorm w.asIdeal = qN k P := by
    rw [hw, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have hqn : ‖((qN k P : ℕ) : Ql p) - 1‖ < 1 := by
    have hd := Nat.div_add_mod (qN k P) p
    rw [hq] at hd
    rw [← hd]; push_cast; rw [add_sub_cancel_right, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one (R := Ql p) _)) ?_
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)) p, norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have ht : ∀ x ∈ (triv b w).map ι.symm, ‖x - 1‖ < 1 := by
    intro x hx
    simp only [triv, Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [map_zpow₀, show ((RamanujanSelberg.q w : ℝ) : ℂ) = ((qN k P : ℕ) : ℂ) by simp [RamanujanSelberg.q, hN], map_natCast]
    exact zpow_one hqn _
  have h2 := (prod_sub_one _ ht i).2
  rw [Multiset.card_map, ← hcard, ha.1] at h2
  have e2 : Polynomial.map ι.symm.toRingHom ((triv b w).map fun z => X - C z).prod =
      (((triv b w).map ι.symm).map fun z => X - C z).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
  have h1 := ArtinGaloisProofs.B3low.cong_coeff ι hcard hc i
  rw [e2] at h1
  rw [← e1] at h1
  rw [coeff_sub] at h1 h2 ⊢
  have := ArtinGaloisProofs.B3low.ultra_lt h1 h2
  rwa [sub_add_sub_cancel] at this

theorem red_of (C : ArtinAllFields.EF.Const p) (k : Fld) [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (b : ℕ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (hmem : Tw.Member e t f)
    (hcong : ∀ v : RamanujanSelberg.Pl k, v ∉ Tw.S → ArtinGalois.FieldTowers.IsSplitPlace k v → (p : 𝓞 k) ∉ v.asIdeal → ∀ a, RamanujanSelberg.Sat v f.φ a →
      ∀ i, ‖ι.symm (a.esymm i - (triv b v).esymm i)‖ < 1)
    (h : f.n = C.N) (hb : C.N = 2 * b + 1) (r : Rep p C.N) (hbel : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r)) :
    ArtinGalois.Data.RedIs (adjoinPthRootsOfUnity p k) r fun _ => (Polynomial.X - 1) ^ C.N := by
  obtain ⟨N, hN⟩ : ∃ N, C.N = N := ⟨_, rfl⟩
  revert r
  generalize C.N = N at h hb ⊢
  subst h
  intro r hbel
  refine red_of_split hbel.2.1 Tw.S fun P φ w hPm hpP hφ hw hwS hsp hq => ?_
  have hpw : (p : 𝓞 k) ∉ w.asIdeal := by
    rw [hw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
  have hsat := hmem.2.2.1 ⟨w, hwS⟩
  exact charpoly_congr_unipotent_at_split_place k b ι f hb hbel hPm hpP hφ hw hq hsat (hcong w hwS hsp hpw _ hsat)

end ArtinAllFieldsProofs.CyclotomicChebotarevSplit
end
