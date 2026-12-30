import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PowerSumsAndVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatPairing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.LefschetzFormula
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.FermatPointLifting
attribute [local instance] MvPolynomial.gradedAlgebra

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem lift_root (P : Ideal Zb) [P.IsMaximal] (n : ℕ) (p : Polynomial Zb) (hp : p.Monic) (hn : p.natDegree = n)
    (t : UnitarySimilitudeShimura.primeResidueField P) (ht : (p.map (piP P)).eval t = 0) : ∃ y, p.eval y = 0 ∧ piP P y = t := by
  induction n generalizing p with
  | zero =>
    obtain rfl := hp.natDegree_eq_zero.1 hn
    simp at ht
  | succ n ih =>
    have hdeg : (p.map (algebraMap Zb Qb)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (RingOfIntegers.coe_injective),
        Polynomial.degree_eq_natDegree hp.ne_zero, hn]
      exact_mod_cast n.succ_ne_zero
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    have hint : IsIntegral Zb r := ⟨p, hp, by simpa [Polynomial.IsRoot, Polynomial.eval_map] using hr⟩
    have hint' : IsIntegral ℤ r := isIntegral_trans r hint
    let z : Zb := (⟨r, hint'⟩ : integralClosure ℤ Qb)
    have hz : algebraMap Zb Qb z = r := rfl
    have hroot : p.IsRoot z := by
      apply RingOfIntegers.coe_injective (K := Qb)
      have := Polynomial.eval₂_at_apply (p := p) (algebraMap Zb Qb) z
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, this] at hr
      simpa using hr
    have hm := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
    set q := p /ₘ (Polynomial.X - Polynomial.C z) with hq
    have hqm : q.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C z) (hm ▸ hp)
    have hqd : q.natDegree = n := by
      have := congrArg Polynomial.natDegree hm
      rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C z) hqm, Polynomial.natDegree_X_sub_C, hn] at this
      omega
    rw [← hm, Polynomial.map_mul, Polynomial.eval_mul] at ht
    rcases mul_eq_zero.1 ht with h | h
    · refine ⟨z, hroot, ?_⟩
      have h' : t - piP P z = 0 := by simpa using h
      exact (sub_eq_zero.1 h').symm
    · obtain ⟨y, h1, h2⟩ := ih q hqm hqd h
      exact ⟨y, by rw [← hm, Polynomial.eval_mul, h1, mul_zero], h2⟩

theorem eval_fermatForm {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (M m : ℕ) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (fermatDiagonalForm M m (fun _ => (1 : R))) = ∑ k, a k ^ m := by
  simp [fermatDiagonalForm]

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M m : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem lift_pt (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (b : Fin (M + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P) (j : Fin (M + 1))
    (hj : IsUnit (b j)) (hb : ∑ k, b k ^ m = 0) :
    ∃ y : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toO, IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (y.1 ≫ i) b := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) b j hj
  obtain ⟨z, rfl⟩ := (h.2 _ f b (CommRingCat.ofHom v.toO) ⟨j, hf⟩ ef).2 (by
    rw [CommRingCat.hom_ofHom, eval_fermatForm]; exact hb)
  exact ⟨⟨z, by simpa using ef⟩, j, hf⟩

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem exists_lift (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (hm : 0 < m) (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) :
    ∃ x, v.Red x z := by
  obtain ⟨a, ha, ha0, hF⟩ := (pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).1 z
  rw [eval_fermatForm] at hF
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha0
  choose c hc using fun l => piP_surjective v.P (a l)
  set S : Zb := ∑ l ∈ Finset.univ.erase j, c l ^ m with hS
  have hS' : piP v.P S = ∑ l ∈ Finset.univ.erase j, a l ^ m := by
    rw [hS, map_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_pow, hc]
  obtain ⟨y, hy, hyj⟩ := lift_root v.P m (Polynomial.X ^ m + Polynomial.C S)
    (Polynomial.monic_X_pow_add_C _ hm.ne') (Polynomial.natDegree_X_pow_add_C) (a j) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hS']
      rw [Finset.add_sum_erase _ (fun l => a l ^ m) (Finset.mem_univ j)]
      exact hF)
  set b : Fin (M + 1) → Zb := Function.update c j y with hb
  have hbj : b j = y := Function.update_self ..
  have hbl : ∀ l, l ≠ j → b l = c l := fun l hl => Function.update_of_ne hl ..
  have hab : ∀ l, piP v.P (b l) = a l := fun l => by
    by_cases e : l = j
    · subst e; rw [hbj, hyj]
    · rw [hbl l e, hc]
  have hsum : ∑ l, b l ^ m = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hbj,
      Finset.sum_congr rfl fun l hl => by rw [hbl l (Finset.ne_of_mem_erase hl)]]
    have hy' : y ^ m + S = 0 := by simpa using hy
    exact hy'
  have hu : IsUnit (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j)) := by
    have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j)) ≠ 0 := by
      change piP v.P (b j) ≠ 0
      rw [hab]; exact hj
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  obtain ⟨t, ht⟩ := lift_pt v h (fun l => algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l)) j hu (by
    rw [← map_zero (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P)), ← hsum, map_sum]; simp)
  have hc1 := ht.nat (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)))
  refine ⟨⟨UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ t.1, ?_⟩, t, rfl, ?_⟩
  · rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toQ_eq_comp v]
  · have e : (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1) ≫ i ≫ ProjSpace.π _ M = UnitarySimilitudeShimura.spectrumMap₂ v.toRes := by
      rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toRes_eq_residue_comp_toO v]
    have ea : (fun l => (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))).hom
        (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l))) = a := funext hab
    rw [ea, ← Category.assoc] at hc1
    exact congrArg Subtype.val (((pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2
      ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1, e⟩ z a a hc1 ha).2 ⟨1, one_ne_zero, by simp⟩)

theorem jl : T.FermatPointLifting₂ := by
  intro k _ w v M m X i _ hm _ h
  exact ⟨fun z => (exists_lift v h hm z).choose, fun z => (exists_lift v h hm z).choose_spec⟩
end DworkFamily.DworkGeometryAllRanks.FermatPointLifting
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.FermatPointLifting
attribute [local instance] MvPolynomial.gradedAlgebra

section alg
variable {K : Type} [Field K]

theorem card_mu [IsAlgClosed K] (p Q : ℕ) [CharP K p] (hp : p ∣ Q) (hQ : 1 < Q) :
    Nat.card {u : K // u ^ Q = u ∧ u ≠ 0} = Q - 1 := by
  have hs := galois_poly_separable (K := K) p Q hp
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq K hQ
  have hne : (Polynomial.X ^ Q - Polynomial.X : Polynomial K) ≠ 0 := fun e => by
    rw [e, Polynomial.natDegree_zero] at hd; omega
  have hc := (IsAlgClosed.splits (Polynomial.X ^ Q - Polynomial.X : Polynomial K)).natDegree_eq_card_roots
  have hR : (Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset.card = Q := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs), ← hc, hd]
  have h0 : (0 : K) ∈ (Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, zero_pow (by omega : Q ≠ 0)]
  rw [Nat.subtype_card ((Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset.erase 0) fun u => by
    rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, sub_eq_zero, and_comm], Finset.card_erase_of_mem h0, hR]

theorem card_fib {ι Z : Type} (Q : ℕ) (η : ι → K) (C : (ι → K) → Prop)
    (hC : ∀ x, C x → x ≠ 0 ∧ ∀ i, x i ^ Q = η i * x i)
    (hS : ∀ x (u : K), C x → u ^ Q = u → u ≠ 0 → C fun k => u * x k)
    (g : {x // C x} → Z) (gs : Function.Surjective g)
    (ge : ∀ x y, g x = g y ↔ ∃ u : K, u ≠ 0 ∧ y.1 = fun k => u * x.1 k) :
    Nat.card {x // C x} = Nat.card Z * Nat.card {u : K // u ^ Q = u ∧ u ≠ 0} := by
  let t := Function.surjInv gs
  have ht : ∀ z, g (t z) = z := Function.surjInv_eq gs
  let Φ : Z × {u : K // u ^ Q = u ∧ u ≠ 0} → {x // C x} := fun p =>
    ⟨fun k => p.2.1 * (t p.1).1 k, hS _ _ (t p.1).2 p.2.2.1 p.2.2.2⟩
  have hg : ∀ p, g (Φ p) = p.1 := fun p => by
    rw [← (ge (t p.1) (Φ p)).2 ⟨p.2.1, p.2.2.2, rfl⟩, ht]
  have bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨z, u, hu⟩ ⟨z', u', hu'⟩ e
      have ez : z = z' := by
        have := congrArg g e
        rwa [hg, hg] at this
      subst ez
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (hC _ (t z).2).1
      have := congrFun (congrArg Subtype.val e) j
      have hu2 : u = u' := mul_right_cancel₀ hj this
      subst hu2
      rfl
    · intro y
      obtain ⟨u, hu, e⟩ := (ge (t (g y)) y).1 (ht _)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (hC _ (t (g y)).2).1
      have h1 := (hC _ y.2).2 j
      have h2 := (hC _ (t (g y)).2).2 j
      rw [e] at h1
      simp only at h1
      have hx : (t (g y)).1 j ^ Q ≠ 0 := pow_ne_zero _ hj
      have huQ : u ^ Q = u := by
        apply mul_right_cancel₀ hx
        rw [← mul_pow] 
        rw [h1, h2]; ring
      exact ⟨⟨g y, u, huQ, hu⟩, Subtype.ext e.symm⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective Φ bij)).symm
end alg

section geo
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)

theorem res_pow [FiniteDimensional ℚ k] (a : UnitarySimilitudeShimura.LocalizedIntegers w) :
    v.toRes a ^ Nat.card (𝓞 k ⧸ w.asIdeal) = v.toRes a := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  let ρ := v.toRes.comp (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w))
  have hk : ∀ x ∈ w.asIdeal, ρ x = 0 := fun x hx => UnitaryShimuraModels.AffineOrdinaryLocusAux.toRes_mem v hx
  have hb : ∀ b : 𝓞 k, ρ b ^ Nat.card (𝓞 k ⧸ w.asIdeal) = ρ b := fun b => by
    rw [← Ideal.Quotient.lift_mk w.asIdeal ρ hk, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl a
  have e : v.toRes (IsLocalization.mk' (UnitarySimilitudeShimura.LocalizedIntegers w) b s) * ρ s = ρ b := by
    change _ * v.toRes _ = v.toRes _
    rw [← map_mul, IsLocalization.mk'_spec]
  have hs : ρ s.1 ≠ 0 := ((IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) s).map v.toRes).ne_zero
  apply mul_right_cancel₀ hs
  calc _ = (v.toRes (IsLocalization.mk' (UnitarySimilitudeShimura.LocalizedIntegers w) b s) * ρ s) ^ Nat.card (𝓞 k ⧸ w.asIdeal) := by
        rw [mul_pow, hb]
    _ = _ := by rw [e, hb]

theorem frob_ex [FiniteDimensional ℚ k] (r : ℕ) : ∃ σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P,
    (∀ a, σ a = a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) ∧ σ.comp v.toRes = v.toRes := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : Fact p.Prime := ⟨hP⟩
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have : ExpChar (UnitarySimilitudeShimura.primeResidueField v.P) p := ExpChar.prime hP
  have h1 : ∀ a : UnitarySimilitudeShimura.primeResidueField v.P, iterateFrobenius (UnitarySimilitudeShimura.primeResidueField v.P) p (e * r) a = a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r := fun a => by
    rw [iterateFrobenius_def, hq, pow_mul]
  refine ⟨iterateFrobenius _ p (e * r), h1, RingHom.ext fun a => ?_⟩
  rw [RingHom.comp_apply, h1]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih (fun a => by rw [iterateFrobenius_def, hq, pow_mul]), res_pow]

variable {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}

theorem cnt_eq (hp : UnitarySimilitudeShimura.IsProj f) (α : X ⟶ X) (hα : α ≫ f = f) (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (z : UnitarySimilitudeShimura.Pts f v.toRes) (T : UnitarySimilitudeShimura.Pts f v.toRes → Prop) (hz : v.Red x z) :
    (gr f α hα).cnt v x T = if T (z.map α hα) then 1 else 0 := by
  have hr : v.Red (x.map α hα) (z.map α hα) := by
    obtain ⟨y, h1, h2⟩ := hz
    refine ⟨y.map α hα, ?_, ?_⟩
    · change _ ≫ y.1 ≫ α = x.1 ≫ α
      rw [← Category.assoc, h1]
    · change _ ≫ y.1 ≫ α = z.1 ≫ α
      rw [← Category.assoc, h2]
  have key : ∀ y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w), (y.map (𝟙 X) (Category.id_comp f) = x ∧
      ∃ t, v.Red (y.map α hα) t ∧ T t) ↔ (y = x ∧ T (z.map α hα)) := fun y => by
    have e : y.map (𝟙 X) (Category.id_comp f) = y := Subtype.ext (Category.comp_id _)
    rw [e]
    constructor
    · rintro ⟨rfl, t, ht, hT⟩
      exact ⟨rfl, UnitarySimilitudeShimura.ShimuraTowerCohomology.red_unique v hp hr ht ▸ hT⟩
    · rintro ⟨rfl, hT⟩
      exact ⟨rfl, _, hr, hT⟩
  change Nat.card {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y.map (𝟙 X) (Category.id_comp f) = x ∧
    ∃ t, v.Red (y.map α hα) t ∧ T t} = _
  simp only [key]
  split_ifs with e
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩, ⟨⟨x, rfl, e⟩⟩⟩
  · have : IsEmpty {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y = x ∧ T (z.map α hα)} := ⟨fun a => e a.2.2⟩
    exact Nat.card_of_isEmpty

variable {M : ℕ} {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem co_map {ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w} {α : X ⟶ X} (hE : Eff i i (RingHom.id _) ξ α)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes)
    {a : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P} (ha : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) a) :
    IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) ((z.map α hα).1 ≫ i) fun k => v.toRes (ξ k) * a k := by
  have := hE.2 (.of (UnitarySimilitudeShimura.primeResidueField v.P)) z.1 a (CommRingCat.ofHom v.toRes) ha z.2
  change IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) ((z.1 ≫ α) ≫ i) _
  rw [Category.assoc]
  exact this

theorem fr_iff [FiniteDimensional ℚ k] {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i) (r : ℕ)
    (z₁ z₂ : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) {a₁ a₂ : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P}
    (c₁ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₁.1 ≫ i) a₁) (c₂ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₂.1 ≫ i) a₂) :
    v.Fr r z₁ z₂ ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ ∀ l, a₁ l ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = u * a₂ l := by
  obtain ⟨σ, hσ, hc⟩ := frob_ex v r
  let z₃ : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes := ⟨UnitarySimilitudeShimura.spectrumMap₂ σ ≫ z₁.1, by
    rw [Category.assoc, z₁.2, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]⟩
  have c₃ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₃.1 ≫ i) fun k => σ (a₁ k) := by
    have := c₁.nat (CommRingCat.ofHom σ)
    rw [← Category.assoc] at this
    exact this
  have key := (pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2 z₂ z₃ a₂ _ c₂ c₃
  constructor
  · rintro ⟨σ', hσ', e⟩
    obtain rfl : σ' = σ := RingHom.ext fun a => by rw [hσ, hσ']
    obtain ⟨u, hu, e2⟩ := key.1 (Subtype.ext e)
    exact ⟨u, hu, fun l => by rw [← hσ]; exact congrFun e2 l⟩
  · rintro ⟨u, hu, e⟩
    exact ⟨σ, hσ, congrArg Subtype.val (key.2 ⟨u, hu, funext fun l => by rw [hσ, e]⟩)⟩
end geo
end DworkFamily.DworkGeometryAllRanks.FermatPointLifting
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatPointLifting

theorem finsum_ind {Y : Type} (p : Y → Prop) [Finite {y // p y}] (R : Type) [Semiring R] :
    ∑ᶠ y, (((if p y then 1 else 0 : ℕ)) : R) = (Nat.card {y // p y} : R) := by
  have hf : {y | p y}.Finite := (Set.finite_coe_iff (s := {y | p y})).1 (inferInstanceAs (Finite {y // p y}))
  have hc := Nat.subtype_card (p := p) hf.toFinset (by simp)
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ (fun y hy => by
    have : p y := by
      by_contra hn
      exact hy (by simp [hn])
    simpa using this), hc, Finset.sum_congr rfl (g := fun _ => (1 : R)) (fun y hy => by
    have : p y := by simpa using hy
    simp [this])]
  simp

theorem fin_pow {K : Type} [Field K] {Q : ℕ} (hQ : 1 < Q) (c : K) : Finite {a : K // a ^ Q = c * a} := by
  have hne : (Polynomial.X ^ Q - Polynomial.C c * Polynomial.X : Polynomial K) ≠ 0 := fun e => by
    have := congrArg (fun f => Polynomial.coeff f Q) e
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hQ.ne] at this
  have : {a : K | a ^ Q = c * a}.Finite :=
    Set.Finite.subset (Polynomial.X ^ Q - Polynomial.C c * Polynomial.X : Polynomial K).roots.toFinset.finite_toSet
      fun a ha => by
        have ha' : a ^ Q = c * a := ha
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, ha']
  exact this.to_subtype

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M m : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem toRes_pow_card_pow₂ [FiniteDimensional ℚ k] (r : ℕ) (a : UnitarySimilitudeShimura.LocalizedIntegers w) :
    v.toRes a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = v.toRes a := by
  obtain ⟨σ, h1, h2⟩ := frob_ex v r
  rw [← h1]; exact RingHom.congr_fun h2 a

theorem inv_res {x : UnitarySimilitudeShimura.LocalizedIntegers w} {y : Zb} (e : (y : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w x = 1) :
    v.toRes x * UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y = 1 := by
  have h1 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y) = (y : Qb) := IsLocalization.lift_eq _ _
  have h2 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (v.toO x) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w x := RingHom.congr_fun (EtaleCohomologyTheory.Van.toQ_comp v) x
  have h3 : v.toO x * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y = 1 := UnitarySimilitudeShimura.ShimuraTowerCohomology.closureValuationRing_toQ_injective v.P (by
    rw [map_mul, map_one, h1, h2, mul_comm]; exact e)
  have := congrArg (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) h3
  rwa [map_mul, map_one] at this

def FermatTwistedFrobeniusEquations (Q : ℕ) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (m : ℕ) (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) : Prop :=
  x ≠ 0 ∧ ∑ l, x l ^ m = 0 ∧ ∀ l, x l ^ Q = η l * x l

theorem card_quot (Q : ℕ) (η : Fin (M + 1) → Zb) :
    Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} =
    Nat.card {x // FermatTwistedFrobeniusEquations v Q (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l)) m x} := by
  let e : (Zb ⧸ v.P) ≃+* UnitarySimilitudeShimura.primeResidueField v.P := IsLocalization.AtPrime.equivQuotMaximalIdeal v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P)
  have he : ∀ y, e (Ideal.Quotient.mk v.P y) = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y := fun y =>
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P) y
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv) fun x => ?_)
  unfold FermatTwistedFrobeniusEquations DworkFamily.fer
  have h1 : (fun l => e (x l)) ≠ 0 ↔ x ≠ 0 := by
    refine not_congr ⟨fun h => funext fun l => e.injective ?_, fun h => funext fun l => ?_⟩
    · simpa using congrFun h l
    · simp [h]
  have h2 : ∑ l, e (x l) ^ m = 0 ↔ ∑ l, x l ^ m = 0 := by
    rw [← map_eq_zero_iff e e.injective, map_sum]
    simp
  have h3 : ∀ l, e (x l) ^ Q = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l) * e (x l) ↔ x l ^ Q = Ideal.Quotient.mk v.P (η l) * x l := fun l => by
    rw [← he, ← map_pow, ← map_mul]; exact e.injective.eq_iff
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  exact and_congr h1.symm (and_congr h2.symm (forall_congr' fun l => (h3 l).symm))

theorem smul_mem_fermatCone {K : Type} [Field K] {x : Fin (M + 1) → K} {u : K} (hu : u ≠ 0) (h0 : x ≠ 0) (h1 : ∑ l, x l ^ m = 0) :
    (fun l => u * x l) ≠ 0 ∧ ∑ l, (u * x l) ^ m = 0 := by
  refine ⟨fun e => h0 (funext fun l => ?_), ?_⟩
  · have := congrFun e l
    simpa [hu] using this
  · simp only [mul_pow]
    rw [← Finset.mul_sum, h1, mul_zero]

theorem main_card [FiniteDimensional ℚ k] (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w)
    (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (hξ : ∀ l, v.toRes (ξ l) * η l = 1) {α : X ⟶ X}
    (hE : Eff i i (RingHom.id _) ξ α) (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ) (hr : 1 ≤ r) :
    Finite {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} ∧
    Nat.card {x // FermatTwistedFrobeniusEquations v (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) η m x} =
      Nat.card {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} *
        (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r - 1) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have hQp : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  have hne : e * r ≠ 0 := Nat.mul_ne_zero he.ne' (by omega)
  generalize hQd : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = Q at hQp ⊢
  have hQ1 : 1 < Q := hQp ▸ Nat.one_lt_pow hne hP.one_lt
  have hdvd : p ∣ Q := hQp ▸ dvd_pow_self p hne
  have P := pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes
  have hres : ∀ a, v.toRes a ^ Q = v.toRes a := fun a => hQd ▸ toRes_pow_card_pow₂ v r a
  have hpt : ∀ x : {x // FermatTwistedFrobeniusEquations v Q η m x}, ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes,
      IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) x.1 := fun x =>
    P.2.1 x.1 x.2.1 (by rw [eval_fermatForm]; exact x.2.2.1)
  choose zf hzf using hpt
  have hmem : ∀ x, v.Fr r ((zf x).map α hα) (zf x) := fun x =>
    (fr_iff v h r _ _ (co_map v hE hα _ (hzf x)) (hzf x)).2 ⟨1, one_ne_zero, fun l => by
      rw [hQd, mul_pow, hres, x.2.2.2 l, one_mul, ← mul_assoc, hξ, one_mul]⟩
  let g : {x // FermatTwistedFrobeniusEquations v Q η m x} → {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} :=
    fun x => ⟨zf x, hmem x⟩
  have gs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, ha0, hF⟩ := P.1 z
    rw [eval_fermatForm] at hF
    obtain ⟨u, hu, e⟩ := (fr_iff v h r _ _ (co_map v hE hα _ ha) ha).1 hz
    have e1 : ∀ l, a l ^ Q = u * η l * a l := fun l => by
      have h1 := e l
      rw [hQd, mul_pow, hres] at h1
      calc a l ^ Q = η l * (v.toRes (ξ l) * a l ^ Q) := by
            rw [← mul_assoc, mul_comm (η l), hξ, one_mul]
        _ = _ := by rw [h1]; ring
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := Q - 1) (by omega)
    have c0 : c ≠ 0 := fun e0 => by
      rw [e0, zero_pow (by omega)] at hc
      exact inv_ne_zero hu hc.symm
    have hcu : c ^ Q * u = c := by
      obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      rw [pow_succ, hc]
      field_simp
    have pre := smul_mem_fermatCone (m := m) c0 ha0 hF
    have hC : FermatTwistedFrobeniusEquations v Q η m (fun l => c * a l) := ⟨pre.1, pre.2, fun l => by
      rw [mul_pow, e1]
      linear_combination (η l * a l) * hcu⟩
    refine ⟨⟨_, hC⟩, Subtype.ext ?_⟩
    exact (P.2.2 (zf ⟨_, hC⟩) z _ _ (hzf _) (ha.scale (isUnit_iff_ne_zero.2 c0))).2
      ⟨1, one_ne_zero, by simp⟩
  have ge : ∀ x y, g x = g y ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ y.1 = fun l => u * x.1 l := fun x y => by
    rw [Subtype.ext_iff]; exact P.2.2 _ _ _ _ (hzf x) (hzf y)
  have hS : ∀ x (u : UnitarySimilitudeShimura.primeResidueField v.P), FermatTwistedFrobeniusEquations v Q η m x → u ^ Q = u → u ≠ 0 → FermatTwistedFrobeniusEquations v Q η m fun l => u * x l :=
    fun x u hx h1 h2 => by
      have pre := smul_mem_fermatCone (m := m) h2 hx.1 hx.2.1
      exact ⟨pre.1, pre.2, fun l => by rw [mul_pow, h1, hx.2.2 l]; ring⟩
  have fS : Finite {x // FermatTwistedFrobeniusEquations v Q η m x} := by
    have := fun l => fin_pow hQ1 (η l)
    exact Finite.of_injective (β := ∀ l, {a : UnitarySimilitudeShimura.primeResidueField v.P // a ^ Q = η l * a}) (fun x l => ⟨x.1 l, x.2.2.2 l⟩)
      fun x y e => Subtype.ext (funext fun l => congrArg Subtype.val (congrFun e l))
  refine ⟨Finite.of_surjective g gs, ?_⟩
  rw [card_fib Q η (FermatTwistedFrobeniusEquations v Q η m) (fun x hx => ⟨hx.1, hx.2.2⟩) hS g gs ge, card_mu p Q hdvd hQ1]

include v in
theorem one_le_Q [FiniteDimensional ℚ k] (r : ℕ) : 1 ≤ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  rw [hq]
  exact Nat.one_le_pow _ _ (Nat.pow_pos hP.pos)
end FermatPointLifting

theorem jl : T.FermatPointLifting₂ := FermatPointLifting.jl

theorem jc : T.LefschetzNumberAffineCountAllRanks := by
  intro l _ k _ w v M m X i ξ η α hα s r Q _ _ _ h hE hη _ hs hr hQ _
  subst hQ
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  obtain ⟨hf, hc⟩ := FermatPointLifting.main_card v h (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointLifting.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointLifting.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointLifting.finsum_ind (fun z => v.Fr r (z.map α hα) z), FermatPointLifting.card_quot, hc, Nat.cast_mul,
    Nat.cast_sub (FermatPointLifting.one_le_Q v r), Nat.cast_one]
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkPointLifting
attribute [local instance] MvPolynomial.gradedAlgebra

theorem eval_dworkForm_eq_dw₂ {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (M : ℕ) (c τ : R) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (dwF M c τ) = DworkFamily.dw (M + 1) (φ c) (φ τ) a := by
  simp only [dwF, DworkFamily.dw, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = 0
  · simp [h]
  · have : k.val ≠ 0 := fun e => h (Fin.ext e)
    simp [h, this]

theorem map_dworkPolynomial {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (N : ℕ) (c τ : A) (x : Fin N → A) :
    φ (DworkFamily.dw N c τ x) = DworkFamily.dw N (φ c) (φ τ) fun k => φ (x k) := by
  simp only [DworkFamily.dw, map_sub, map_sum, map_mul, map_pow, map_prod, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem dworkPolynomial_homogeneous {B : Type} [CommRing B] (N : ℕ) (c τ u : B) (x : Fin N → B) :
    DworkFamily.dw N c τ (fun k => u * x k) = u ^ N * DworkFamily.dw N c τ x := by
  simp only [DworkFamily.dw, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

def ce {B : Type} [CommRing B] {N : ℕ} (c : B) (k : Fin N) : B := if k.val = 0 then c else 1

theorem dworkPolynomial_update {B : Type} [CommRing B] (N : ℕ) (c τ : B) (x : Fin N → B) (j : Fin N) (y : B) :
    DworkFamily.dw N c τ (Function.update x j y) = ce c j * y ^ N +
      (-((N : B) * τ) * ∏ l ∈ Finset.univ.erase j, x l) * y + ∑ l ∈ Finset.univ.erase j, ce c l * x l ^ N := by
  have e1 : ∑ l ∈ Finset.univ.erase j, (if l.val = 0 then c else 1) * Function.update x j y l ^ N =
      ∑ l ∈ Finset.univ.erase j, ce c l * x l ^ N :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; rfl
  have e2 : ∏ l ∈ Finset.univ.erase j, Function.update x j y l = ∏ l ∈ Finset.univ.erase j, x l :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  unfold DworkFamily.dw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), e1, e2,
    Function.update_self]
  change ce c j * y ^ N + _ - _ = _
  ring

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem lift_aff (P : Ideal Zb) [P.IsMaximal] (n : ℕ) (A B C : Zb) (hA : piP P A ≠ 0) (t : UnitarySimilitudeShimura.primeResidueField P)
    (ht : piP P A * t ^ (n + 2) + piP P B * t + piP P C = 0) :
    ∃ y : UnitarySimilitudeShimura.ClosureValuationRing P, algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A * y ^ (n + 2) + algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) B * y +
      algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) C = 0 ∧ IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) y = t := by
  set q : Polynomial Zb := Polynomial.X ^ (n + 2) +
    (Polynomial.C (B * A ^ n) * Polynomial.X + Polynomial.C (C * A ^ (n + 1))) with hq
  have hdeg : (Polynomial.C (B * A ^ n) * Polynomial.X + Polynomial.C (C * A ^ (n + 1))).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (by omega : 1 < n + 2))
  obtain ⟨Y, hY, hYt⟩ := FermatPointLifting.lift_root P (n + 2) q (Polynomial.monic_X_pow_add hdeg)
    (by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hdeg),
      Polynomial.natDegree_X_pow]) (piP P A * t) (by
      simp only [hq, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, map_mul, map_pow]
      linear_combination (piP P A) ^ (n + 1) * ht)
  have hY' : Y ^ (n + 2) + (B * A ^ n * Y + C * A ^ (n + 1)) = 0 := by simpa [hq] using hY
  have hu : IsUnit (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) := by
    have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) ≠ 0 := hA
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  obtain ⟨u, hu⟩ := hu
  have hy : (u : UnitarySimilitudeShimura.ClosureValuationRing P) * (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y * ((u⁻¹ : (UnitarySimilitudeShimura.ClosureValuationRing P)ˣ) : UnitarySimilitudeShimura.ClosureValuationRing P)) = algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y := by
    rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]
  set y := algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y * ((u⁻¹ : (UnitarySimilitudeShimura.ClosureValuationRing P)ˣ) : UnitarySimilitudeShimura.ClosureValuationRing P) with hyd
  have hz := congrArg (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P)) hY'
  simp only [map_add, map_mul, map_pow, map_zero, ← hu, ← hy] at hz
  refine ⟨y, ?_, ?_⟩
  · have hun : IsUnit ((u : UnitarySimilitudeShimura.ClosureValuationRing P) ^ (n + 1)) := u.isUnit.pow _
    apply hun.mul_right_injective
    simp only [← hu, mul_zero]
    linear_combination hz
  · have h1 := congrArg (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)) hy
    rw [map_mul, hu] at h1
    have h2 : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) = piP P A := rfl
    have h3 : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y) = piP P Y := rfl
    rw [h2, h3, hYt] at h1
    exact mul_left_cancel₀ hA h1

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem toO_eq_algebraMap₂ {x : UnitarySimilitudeShimura.LocalizedIntegers w} {y : Zb} (e : UnitarySimilitudeShimura.LocalizedIntegers.toQ w x = (y : Qb)) : v.toO x = algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y := by
  have h1 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y) = (y : Qb) := IsLocalization.lift_eq _ _
  have h2 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (v.toO x) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w x := RingHom.congr_fun (EtaleCohomologyTheory.Van.toQ_comp v) x
  exact UnitarySimilitudeShimura.ShimuraTowerCohomology.closureValuationRing_toQ_injective v.P (by rw [h1, h2, e])

theorem red_of {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i) (b : Fin (M + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P)
    (j : Fin (M + 1)) (hj : IsUnit (b j)) (hb : eval₂Hom v.toO b F = 0)
    (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) (a : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P)
    (ha : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) a) (hab : ∀ l, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l) = a l) :
    ∃ x, v.Red x z := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) b j hj
  obtain ⟨t₀, rfl⟩ := (h.2 _ f b (CommRingCat.ofHom v.toO) ⟨j, hf⟩ ef).2 (by
    rw [CommRingCat.hom_ofHom]; exact hb)
  let t : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toO := ⟨t₀, by simpa using ef⟩
  have ht : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (t.1 ≫ i) b := ⟨j, hf⟩
  have hc1 := ht.nat (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)))
  refine ⟨⟨UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ t.1, ?_⟩, t, rfl, ?_⟩
  · rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toQ_eq_comp v]
  · have e : (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1) ≫ i ≫ ProjSpace.π _ M = UnitarySimilitudeShimura.spectrumMap₂ v.toRes := by
      rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toRes_eq_residue_comp_toO v]
    have ea : (fun l => (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))).hom (b l)) = a := funext hab
    rw [ea, ← Category.assoc] at hc1
    exact congrArg Subtype.val (((pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2
      ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1, e⟩ z a a hc1 ha).2 ⟨1, one_ne_zero, by simp⟩)

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem exists_lift (hM : 1 ≤ M) {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} (h : Hyp M (dwF M c' τ') i) {c₀ τ₀ : Zb}
    (hc : UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = (c₀ : Qb)) (ht : UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = (τ₀ : Qb)) (hc0 : c₀ ∉ v.P)
    (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) : ∃ x, v.Red x z := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  obtain ⟨a, ha, ha0, hF⟩ := (pts _ _ _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).1 z
  have eO : ∀ x : Zb, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x) = piP v.P x := fun _ => rfl
  have rc : v.toRes c' = piP v.P c₀ := by
    change IsLocalRing.residue _ (v.toO c') = _
    rw [toO_eq_algebraMap₂ v hc]; rfl
  have rt : v.toRes τ' = piP v.P τ₀ := by
    change IsLocalRing.residue _ (v.toO τ') = _
    rw [toO_eq_algebraMap₂ v ht]; rfl
  rw [eval_dworkForm_eq_dw₂, rc, rt] at hF
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha0
  choose d hd using fun l => piP_surjective v.P (a l)
  have hpc : piP v.P c₀ ≠ 0 := by
    intro e
    apply hc0
    have := (IsLocalRing.residue_eq_zero_iff _).1 e
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
    by_contra hn
    exact this (IsLocalization.map_units (UnitarySimilitudeShimura.ClosureValuationRing v.P) (⟨c₀, hn⟩ : v.P.primeCompl))
  set Aa : Zb := ce c₀ j with hAa
  set Bb : Zb := -(((n + 1 + 1 : ℕ) : Zb) * τ₀) * ∏ l ∈ Finset.univ.erase j, d l with hBb
  set Cc : Zb := ∑ l ∈ Finset.univ.erase j, ce c₀ l * d l ^ (n + 1 + 1) with hCc
  have pce : ∀ l : Fin (n + 1 + 1), piP v.P (ce c₀ l) = ce (piP v.P c₀) l := fun l => by
    unfold ce; split_ifs <;> simp
  have hA : piP v.P Aa ≠ 0 := by
    rw [hAa, pce]; unfold ce; split_ifs
    · exact hpc
    · exact one_ne_zero
  have sp := dworkPolynomial_update (n + 1 + 1) (piP v.P c₀) (piP v.P τ₀) a j (a j)
  rw [Function.update_eq_self, hF] at sp
  have hB : piP v.P Bb = -(((n + 1 + 1 : ℕ) : UnitarySimilitudeShimura.primeResidueField v.P) * piP v.P τ₀) * ∏ l ∈ Finset.univ.erase j, a l := by
    simp only [hBb, map_mul, map_neg, map_natCast, map_prod, hd]
  have hC : piP v.P Cc = ∑ l ∈ Finset.univ.erase j, ce (piP v.P c₀) l * a l ^ (n + 1 + 1) := by
    simp only [hCc, map_sum, map_mul, map_pow, hd, pce]
  obtain ⟨y, hy, hyj⟩ := lift_aff v.P n Aa Bb Cc hA (a j) (by
    rw [hB, hC, hAa, pce]; exact sp.symm)
  set ι := algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) with hι
  set b : Fin (n + 1 + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P := Function.update (fun l => ι (d l)) j y with hb
  have hab : ∀ l, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l) = a l := fun l => by
    by_cases e : l = j
    · subst e; rw [hb, Function.update_self, hyj]
    · rw [hb, Function.update_of_ne e, eO, hd]
  refine red_of v h b j ?_ ?_ z a ha hab
  · have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j) ≠ 0 := by rw [hab]; exact hj
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  · rw [eval_dworkForm_eq_dw₂, toO_eq_algebraMap₂ v hc, toO_eq_algebraMap₂ v ht, hb, dworkPolynomial_update]
    have ice : ∀ l : Fin (n + 1 + 1), ι (ce c₀ l) = ce (ι c₀) l := fun l => by
      unfold ce; split_ifs <;> simp
    have e1 : ι Aa = ce (ι c₀) j := ice j
    have e2 : ι Bb = -(((n + 1 + 1 : ℕ) : UnitarySimilitudeShimura.ClosureValuationRing v.P) * ι τ₀) * ∏ l ∈ Finset.univ.erase j, ι (d l) := by
      simp only [hBb, map_mul, map_neg, map_natCast, map_prod]
    have e3 : ι Cc = ∑ l ∈ Finset.univ.erase j, ce (ι c₀) l * ι (d l) ^ (n + 1 + 1) := by
      simp only [hCc, map_sum, map_mul, map_pow, ice]
    rw [← e1, ← e2, ← e3]
    exact hy
end DworkFamily.DworkGeometryAllRanks.DworkPointLifting
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkPointLifting
attribute [local instance] MvPolynomial.gradedAlgebra
open FermatPointLifting

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

def TwistedFrobeniusEquations (F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)) (Q : ℕ) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P)
    (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) : Prop :=
  x ≠ 0 ∧ eval₂Hom v.toRes x F = 0 ∧ ∀ l, x l ^ Q = η l * x l

theorem ne_scale {K : Type} [Field K] {x : Fin (M + 1) → K} {u : K} (hu : u ≠ 0) (h0 : x ≠ 0) :
    (fun l => u * x l) ≠ 0 := fun e => h0 (funext fun l => by
  have := congrFun e l
  simpa [hu] using this)

theorem main_card [FiniteDimensional ℚ k] {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i)
    (hsc : ∀ (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (u : UnitarySimilitudeShimura.primeResidueField v.P), u ≠ 0 → eval₂Hom v.toRes x F = 0 →
      eval₂Hom v.toRes (fun l => u * x l) F = 0)
    (ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (hξ : ∀ l, v.toRes (ξ l) * η l = 1) {α : X ⟶ X}
    (hE : Eff i i (RingHom.id _) ξ α) (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ) (hr : 1 ≤ r) :
    Finite {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} ∧
    Nat.card {x // TwistedFrobeniusEquations v F (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) η x} =
      Nat.card {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} *
        (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r - 1) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have hQp : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  have hne : e * r ≠ 0 := Nat.mul_ne_zero he.ne' (by omega)
  generalize hQd : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = Q at hQp ⊢
  have hQ1 : 1 < Q := hQp ▸ Nat.one_lt_pow hne hP.one_lt
  have hdvd : p ∣ Q := hQp ▸ dvd_pow_self p hne
  have P := pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes
  have hres : ∀ a, v.toRes a ^ Q = v.toRes a := fun a => hQd ▸ toRes_pow_card_pow₂ v r a
  have hpt : ∀ x : {x // TwistedFrobeniusEquations v F Q η x}, ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes,
      IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) x.1 := fun x =>
    P.2.1 x.1 x.2.1 x.2.2.1
  choose zf hzf using hpt
  have hmem : ∀ x, v.Fr r ((zf x).map α hα) (zf x) := fun x =>
    (fr_iff v h r _ _ (co_map v hE hα _ (hzf x)) (hzf x)).2 ⟨1, one_ne_zero, fun l => by
      rw [hQd, mul_pow, hres, x.2.2.2 l, one_mul, ← mul_assoc, hξ, one_mul]⟩
  let g : {x // TwistedFrobeniusEquations v F Q η x} → {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} :=
    fun x => ⟨zf x, hmem x⟩
  have gs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, ha0, hF⟩ := P.1 z
    obtain ⟨u, hu, e⟩ := (fr_iff v h r _ _ (co_map v hE hα _ ha) ha).1 hz
    have e1 : ∀ l, a l ^ Q = u * η l * a l := fun l => by
      have h1 := e l
      rw [hQd, mul_pow, hres] at h1
      calc a l ^ Q = η l * (v.toRes (ξ l) * a l ^ Q) := by
            rw [← mul_assoc, mul_comm (η l), hξ, one_mul]
        _ = _ := by rw [h1]; ring
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := Q - 1) (by omega)
    have c0 : c ≠ 0 := fun e0 => by
      rw [e0, zero_pow (by omega)] at hc
      exact inv_ne_zero hu hc.symm
    have hcu : c ^ Q * u = c := by
      obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      rw [pow_succ, hc]
      field_simp
    have hC : TwistedFrobeniusEquations v F Q η (fun l => c * a l) := ⟨ne_scale c0 ha0, hsc a c c0 hF, fun l => by
      rw [mul_pow, e1]
      linear_combination (η l * a l) * hcu⟩
    refine ⟨⟨_, hC⟩, Subtype.ext ?_⟩
    exact (P.2.2 (zf ⟨_, hC⟩) z _ _ (hzf _) (ha.scale (isUnit_iff_ne_zero.2 c0))).2
      ⟨1, one_ne_zero, by simp⟩
  have ge : ∀ x y, g x = g y ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ y.1 = fun l => u * x.1 l := fun x y => by
    rw [Subtype.ext_iff]; exact P.2.2 _ _ _ _ (hzf x) (hzf y)
  have hS : ∀ x (u : UnitarySimilitudeShimura.primeResidueField v.P), TwistedFrobeniusEquations v F Q η x → u ^ Q = u → u ≠ 0 → TwistedFrobeniusEquations v F Q η fun l => u * x l :=
    fun x u hx h1 h2 => ⟨ne_scale h2 hx.1, hsc x u h2 hx.2.1, fun l => by rw [mul_pow, h1, hx.2.2 l]; ring⟩
  have fS : Finite {x // TwistedFrobeniusEquations v F Q η x} := by
    have := fun l => fin_pow hQ1 (η l)
    exact Finite.of_injective (β := ∀ l, {a : UnitarySimilitudeShimura.primeResidueField v.P // a ^ Q = η l * a}) (fun x l => ⟨x.1 l, x.2.2.2 l⟩)
      fun x y e => Subtype.ext (funext fun l => congrArg Subtype.val (congrFun e l))
  refine ⟨Finite.of_surjective g gs, ?_⟩
  rw [card_fib Q η (TwistedFrobeniusEquations v F Q η) (fun x hx => ⟨hx.1, hx.2.2⟩) hS g gs ge, card_mu p Q hdvd hQ1]

theorem card_quot {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} {c₀ τ₀ : Zb} (hc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀)
    (ht : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀) (Q : ℕ) (η : Fin (M + 1) → Zb) :
    Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} =
    Nat.card {x // TwistedFrobeniusEquations v (dwF M c' τ') Q (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l)) x} := by
  let e : (Zb ⧸ v.P) ≃+* UnitarySimilitudeShimura.primeResidueField v.P := IsLocalization.AtPrime.equivQuotMaximalIdeal v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P)
  have he : ∀ y, e (Ideal.Quotient.mk v.P y) = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y := fun y =>
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P) y
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv) fun x => ?_)
  unfold TwistedFrobeniusEquations
  have h1 : (fun l => e (x l)) ≠ 0 ↔ x ≠ 0 := by
    refine not_congr ⟨fun h => funext fun l => e.injective ?_, fun h => funext fun l => ?_⟩
    · simpa using congrFun h l
    · simp [h]
  have h2 : eval₂Hom v.toRes (fun l => e (x l)) (dwF M c' τ') = 0 ↔
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 := by
    rw [eval_dworkForm_eq_dw₂, hc, ht, ← he, ← he, ← map_eq_zero_iff e e.injective (x := DworkFamily.dw _ _ _ _)]
    exact iff_of_eq (congrArg (· = 0) (map_dworkPolynomial (e : (Zb ⧸ v.P) →+* UnitarySimilitudeShimura.primeResidueField v.P) _ _ _ x).symm)
  have h3 : ∀ l, e (x l) ^ Q = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l) * e (x l) ↔ x l ^ Q = Ideal.Quotient.mk v.P (η l) * x l := fun l => by
    rw [← he, ← map_pow, ← map_mul]; exact e.injective.eq_iff
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  exact and_congr h1.symm (and_congr h2.symm (forall_congr' fun l => (h3 l).symm))

variable {l : ℕ} [Fact l.Prime]

theorem dworkForm_point_count [FiniteDimensional ℚ k] {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} {c₀ τ₀ : Zb} (hc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀)
    (ht : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀) (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
    (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r : ℕ)
    (h : Hyp M (dwF M c' τ') i) (hE : Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α)
    (hη : ∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) (hs : ∀ z, v.Red (s z) z) (hr : 1 ≤ r) :
    (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) *
      (((Nat.card (𝓞 k ⧸ w.asIdeal) ^ r : ℕ) : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 ∧
      ∀ i, x i ^ (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l]) := by
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  have hsc : ∀ (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (u : UnitarySimilitudeShimura.primeResidueField v.P), u ≠ 0 → eval₂Hom v.toRes x (dwF M c' τ') = 0 →
      eval₂Hom v.toRes (fun l => u * x l) (dwF M c' τ') = 0 := fun x u _ e => by
    rw [eval_dworkForm_eq_dw₂] at e ⊢
    rw [dworkPolynomial_homogeneous, e, mul_zero]
  obtain ⟨hf, hc'⟩ := main_card v h hsc (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointLifting.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointLifting.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointLifting.finsum_ind (fun z => v.Fr r (z.map α hα) z), card_quot v hc ht, hc', Nat.cast_mul,
    Nat.cast_sub (FermatPointLifting.one_le_Q v r), Nat.cast_one]
end DworkFamily.DworkGeometryAllRanks.DworkPointLifting
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] {D : FermatVarietyData₂ m M}

section
variable {A : Type} [CommRing A] {toQ : A →+* Qb} (t : FermatModel D toQ)

theorem bcMap_fst {R B : Type} [CommRing R] [CommRing B] {X Y : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R}
    (φ : R →+* B) (c : X ⟶ Y) (h : c ≫ f' = f) : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c :=
  pullback.lift_fst _ _ _

theorem bcMap_snd {R B : Type} [CommRing R] [CommRing B] {X Y : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R}
    (φ : R →+* B) (c : X ⟶ Y) (h : c ≫ f' = f) : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem specMap_id₆ {R : Type} [CommRing R] : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]

theorem baseChangeMap_comp_eq_diagonal {u : Fin (M + 1) → A} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k, toQ (u k) = ((ξ k : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id A) u α) : UnitarySimilitudeShimura.bcMap toQ α ho ≫ t.τ = t.τ ≫ D.h ξ := by
  have e1 : Eff t.B.i₂ t.B.i₂ (RingHom.id Qb) (fun k => toQ (u k)) (UnitarySimilitudeShimura.bcMap toQ α ho) := by
    refine t.B.lift _ _ _ _ ?_ ?_
    · rw [bcMap_snd, specMap_id₆, Category.comp_id, t.B.snd]
    · rw [bcMap_fst]
      have := Eff.comp t.B.fst hE
      simpa using this
  have e2 := Eff.comp e1 (tau_eff toQ t.mA D.mQ t.B)
  have e3 := Eff.comp (tau_eff toQ t.mA D.mQ t.B) (D.eff ξ)
  refine Eff.uniq e2 ?_
  convert e3 using 2
  simp [hu]

variable (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W)

theorem pull_baseChangeMap_eq_conj {u : Fin (M + 1) → A} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k, toQ (u k) = ((ξ k : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id A) u α) (i : ℕ) :
    W.pull (UnitarySimilitudeShimura.bcMap toQ α ho) i = (t.Tq W hW i).conj (D.rho W hW i ξ) := by
  ext y
  obtain ⟨x, rfl⟩ := (t.Tq W hW i).surjective y
  have e := congrArg (fun f => W.pull f i x) (baseChangeMap_comp_eq_diagonal t hu α ho hE)
  simp only [hW.pull_comp] at e
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact e
end

theorem op_gr {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (t : FermatModel D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W)
    (hM : 1 ≤ M) (α) (ho : α ≫ t.fA = t.fA) (i : ℕ) :
    W.op (gr t.fA α ho) i = W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α ho) i := by
  have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp t.fA) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [bcMap_fst]; simp
    · rw [bcMap_snd]; simp
  have sp : UnitarySimilitudeShimura.SP (M - 1) (t.B.i₂ ≫ ProjSpace.π Qb M) := smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM
    (by simpa using (NeZero.ne m)) t.hB
  have tr1 := hW.tr_pull (t.B.i₂ ≫ ProjSpace.π Qb M) (𝟙 _) (M - 1) 1 sp ⟨inferInstance, inferInstance⟩
    (fun p _ => by
      have : Unique {x : UnitarySimilitudeShimura.Sp Qb ⟶ t.Y // x ≫ 𝟙 _ = p} :=
        ⟨⟨⟨p, Category.comp_id _⟩⟩, fun x => Subtype.ext (by simpa using x.2)⟩
      exact Nat.card_unique) i
  rw [hW.pull_id] at tr1
  have tr2 : W.tr (𝟙 t.Y) i = LinearMap.id := by simpa using tr1
  change W.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp t.fA)) i ∘ₗ _ = _
  rw [e, tr2]
  rfl

section lef
variable (D) in
theorem lefschetz_trace_eq_count {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
    (t : FermatModel D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hM : 1 ≤ M) (hl : (l : Zb) ∉ v.P) (hm : (m : Zb) ∉ v.P) {φ : G}
    (hφ : IsFrob k v.P φ) {u : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k', UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u k') = ((ξ k' : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id _) u α)
    (s : UnitarySimilitudeShimura.Pts t.fA v.toRes → UnitarySimilitudeShimura.Pts t.fA (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hs : ∀ z, v.Red (s z) z) (r : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1) ^ i * LinearMap.trace ℚ_[l] _
      (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i ξ * D.galoisActionOnCohomology (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i (φ⁻¹ ^ r)) =
    ∑ᶠ z, (((gr t.fA α ho).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l]) := by
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have iso : IsIso (gr t.fA α ho).c₂ := by change IsIso (𝟙 _); infer_instance
  have key := (ellAdicLefschetzFormula_holds₂ l k w v t.fA (M - 1) (gr t.fA α ho) s φ sp hl hφ hs iso r hr).2
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hg : φ⁻¹ ^ r ∈ Gal k := (Gal k).pow_mem ((Gal k).inv_mem hφ.1) r
  have e2 : ∀ A B : Module.End ℚ_[l] ((EtaleCohomologyTheory.W l).H D.FermatGeometricFibre i),
      (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj A * (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj B = (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj (A * B) :=
    fun A B => (LinearEquiv.conj_comp _ B A).symm
  rw [op_gr t _ (EtaleCohomologyTheory.weilCoh l) hM, pull_baseChangeMap_eq_conj t _ (EtaleCohomologyTheory.weilCoh l) hu α ho hE,
    FermatModel.gal_conj _ (EtaleCohomologyTheory.weilCoh l) t i _ (toQ_fix w hg), e2, LinearMap.trace_conj']
end lef
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m]

theorem fd_cyc' (N : ℕ) [NeZero N] : FiniteDimensional ℚ (cyc N) := inferInstance

theorem mu_lift {k : Fld} (w : HeightOneSpectrum (𝓞 k)) (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (z : Qb) (hz : z ^ m = 1) :
    ∃ u : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u : UnitarySimilitudeShimura.LocalizedIntegers w) = z ∧ u ^ m = 1 := by
  let x : k := ⟨z, hk z hz⟩
  have hx : x ^ m = 1 := Subtype.ext hz
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)
  let y : 𝓞 k := ⟨x, hi⟩
  have hy : y ^ m = 1 := by
    apply RingOfIntegers.coe_injective
    show algebraMap (𝓞 k) k (y ^ m) = algebraMap (𝓞 k) k 1
    rw [map_pow, map_one]
    exact hx
  let u₀ : UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap (𝓞 k) _ y
  have hu : u₀ ^ m = 1 := by rw [← map_pow, hy, map_one]
  refine ⟨Units.ofPowEqOne u₀ m hu (NeZero.ne m), ?_, Units.ext (by simpa using hu)⟩
  have e : UnitarySimilitudeShimura.LocalizedIntegers.toK w u₀ = x := by
    simp only [UnitarySimilitudeShimura.LocalizedIntegers.toK, u₀]
    rw [IsLocalization.lift_eq]
    rfl
  simp only [Units.val_ofPowEqOne, UnitarySimilitudeShimura.LocalizedIntegers.toQ, RingHom.comp_apply, e]
  rfl

theorem exists_integral_lift_of_pow_eq_one (z : Qb) (hz : z ^ m = 1) : ∃ y : Zb, (y : Qb) = z :=
  ⟨⟨z, IsIntegral.of_pow (NeZero.pos m) (by rw [hz]; exact isIntegral_one)⟩, rfl⟩

theorem jc' (k : Fld) [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)} (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
    (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r : ℕ)
    (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (hE : Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α)
    (hη : ∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) (hs : ∀ z, v.Red (s z) z) (hr : 1 ≤ r) :
    (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) *
      (((Nat.card (𝓞 k ⧸ w.asIdeal) ^ r : ℕ) : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l]) := by
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  obtain ⟨hf, hc⟩ := FermatPointLifting.main_card v h (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointLifting.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointLifting.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointLifting.finsum_ind (fun z => v.Fr r (z.map α hα) z), FermatPointLifting.card_quot, hc, Nat.cast_mul,
    Nat.cast_sub (FermatPointLifting.one_le_Q v r), Nat.cast_one]

theorem sum_van {Γ K : Type} [CommGroup Γ] [Fintype Γ] [Field K] (c t : Γ → K) (e : Γ)
    (hc : ∀ ξ, c (ξ * e) = c ξ * c e) (ht : ∀ ξ, t (ξ * e) = t ξ) (h1 : c e ≠ 1) : ∑ ξ, c ξ * t ξ = 0 := by
  have e0 : ∑ ξ, c (ξ * e) * t (ξ * e) = ∑ ξ, c ξ * t ξ := Equiv.sum_comp (Equiv.mulRight e) (fun ξ => c ξ * t ξ)
  have e1 : ∑ ξ, c ξ * t ξ = c e * ∑ ξ, c ξ * t ξ := by
    refine e0.symm.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hc, ht]
    ring
  have : (1 - c e) * ∑ ξ, c ξ * t ξ = 0 := by linear_combination e1
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))

variable (j : Qb →+* Ql l)

theorem chi_e (a : Fin (M + 1) → ZMod m) {j₀ : Fin (M + 1)} (ha : a j₀ ≠ 0) {ζ : rootsOfUnity m Qb}
    (hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m) : chi j a (Function.update 1 j₀ ζ) ≠ 1 := by
  have e : chi j a (Function.update 1 j₀ ζ) = j ((ζ : Qbˣ) : Qb) ^ (a j₀).val := by
    rw [chi, Finset.prod_eq_single j₀]
    · simp
    · intro b _ hb
      simp [Function.update_of_ne hb]
    · simp
  rw [e]
  have hp := hζ.map_of_injective j.injective
  exact hp.pow_ne_one_of_pos_of_lt (fun h => ha ((ZMod.val_eq_zero _).1 h)) (ZMod.val_lt _)

theorem rho_e (D : FermatVarietyData₂ m M) {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
    (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (hM : 2 ≤ M) (hl : (l : Zb) ∉ v.P) (hm : (m : Zb) ∉ v.P) (j₀ : Fin (M + 1))
    (ζ : rootsOfUnity m Qb) (r : ℕ) (hr : r ≠ M - 1) :
    D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) r (Function.update 1 j₀ ζ) = 1 := by
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hζ : ((ζ : Qbˣ) : Qb) ^ m = 1 := by
    have := ζ.2
    rw [mem_rootsOfUnity] at this
    simpa using congrArg Units.val this
  obtain ⟨u, hu, hum⟩ := mu_lift w hk _ hζ
  let U : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ := Function.update (fun _ => 1) j₀ u
  have hU : ∀ k, U k ^ m = 1 := fun k => by
    by_cases h : k = j₀
    · subst h; simpa [U] using hum
    · simp [U, Function.update_of_ne h]
  obtain ⟨α, -, hE⟩ := eff_aut t.hA U 1 (eval_fermatForm_substitution (m := m) U hU)
  have ho : α ≫ t.fA = t.fA := by
    have := hE.1
    rwa [specMap_id₆, Category.comp_id] at this
  have := diagonal_aut_trivial_off_middle l k w v M m (fun _ => 1) _ t.mA.i₂ α j₀ u hM (NeZero.pos m) (m_unit v hm) (fun _ => isUnit_one)
    hl t.hA hum hE.2 ho r hr
  have h2 := pull_baseChangeMap_eq_conj t (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (u := fun k => (U k : UnitarySimilitudeShimura.LocalizedIntegers w))
    (ξ := Function.update 1 j₀ ζ) (fun k => by
      by_cases h : k = j₀
      · subst h; simpa [U] using hu
      · simp [U, Function.update_of_ne h]) α ho hE r
  rw [this] at h2
  ext x
  have h3 := LinearMap.congr_fun h2 (t.Tq _ (EtaleCohomologyTheory.weilCoh l) r x)
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply] at h3
  exact ((t.Tq _ (EtaleCohomologyTheory.weilCoh l) r).injective h3).symm
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (j : Qb →+* Ql l)

theorem f_tr (D : FermatVarietyData₂ m M) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P) (hφ : IsFrob (cyc m) P φ) (hr : 1 ≤ r) (hne : ∃ i, a i ≠ 0) :
    (-1) ^ (M - 1) * ∑ ξ, chi j a ξ * algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] _
      (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ * D.galoisActionOnCohomology (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (M - 1) (φ⁻¹ ^ r))) =
    (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r)) := by
  haveI : FiniteDimensional ℚ (cyc m) := fd_cyc' m
  haveI : NumberField (cyc m) := { to_finiteDimensional := inferInstance }
  obtain ⟨w, v, rfl⟩ := over_ex (cyc m) P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hk : ∀ z : Qb, z ^ m = 1 → z ∈ cyc m := fun z hz => IntermediateField.subset_adjoin _ _ hz
  have hξ : ∀ (ξ : Fin (M + 1) → rootsOfUnity m Qb) k', ((ξ k' : Qbˣ) : Qb) ^ m = 1 := fun ξ k' => by
    have := (ξ k').2
    rw [mem_rootsOfUnity] at this
    simpa using congrArg Units.val this
  choose U hU hU1 using fun ξ k' => mu_lift w hk _ (hξ ξ k')
  choose α _ hE using fun ξ => eff_aut t.hA (U ξ) 1 (eval_fermatForm_substitution (m := m) (U ξ) (hU1 ξ))
  have ho : ∀ ξ, α ξ ≫ t.fA = t.fA := fun ξ => by
    have := (hE ξ).1
    rwa [specMap_id₆, Category.comp_id] at this
  obtain ⟨s, hs⟩ := jl (cyc m) w v M m _ t.mA.i₂ hM (NeZero.pos m) hm t.hA
  choose η hη using fun (ξ : Fin (M + 1) → rootsOfUnity m Qb) k' =>
    exists_integral_lift_of_pow_eq_one (m := m) (((ξ k' : Qbˣ) : Qb)⁻¹) (by rw [inv_pow, hξ, inv_one])
  have hη' : ∀ ξ k', ((η ξ k' : Zb) : Qb) * ((ξ k' : Qbˣ) : Qb) = 1 := fun ξ k' => by
    rw [hη]; exact inv_mul_cancel₀ (Units.ne_zero _)
  have hq : GaloisComparison.qq (cyc m) v.P = Nat.card (𝓞 (cyc m) ⧸ w.asIdeal) := by
    rw [GaloisComparison.qq, show v.P.under (𝓞 (cyc m)) = w.asIdeal from v.ov.symm]
  have hQ1 : 1 < GaloisComparison.qq (cyc m) v.P ^ r := Nat.one_lt_pow (by omega) (WeilDeligneTheory.one_lt_residueCard₁₃ _ _)
  have hQ0 : ((GaloisComparison.qq (cyc m) v.P ^ r : ℕ) : Ql l) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hQ1.ne'
  let T : ℕ → (Fin (M + 1) → rootsOfUnity m Qb) → Ql l := fun i ξ => algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] _
    (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i ξ * D.galoisActionOnCohomology (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i (φ⁻¹ ^ r)))
  have key : ∀ ξ, ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1) ^ i * T i ξ =
      (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
        ∀ i, x i ^ (GaloisComparison.qq (cyc m) v.P ^ r) = Ideal.Quotient.mk v.P (η ξ i) * x i} : Ql l) /
        (((GaloisComparison.qq (cyc m) v.P ^ r : ℕ) : Ql l) - 1) := fun ξ => by
    have e1 := lefschetz_trace_eq_count (l := l) D v t hM hl hm hφ (fun k' => hU ξ k') (α ξ) (ho ξ) (hE ξ) s hs r hr
    have e2 := jc' (l := l) (m := m) (cyc m) v (U ξ) (η ξ) (α ξ) (ho ξ) s r t.hA (hE ξ)
      (fun k' => by rw [hU]; exact hη' ξ k') hs hr
    rw [← e1, ← hq] at e2
    rw [eq_div_iff hQ0]
    have e3 := congrArg (algebraMap ℚ_[l] (Ql l)) e2
    simpa [T, map_sum, map_mul, map_pow, map_sub, map_natCast] using e3
  have van : ∀ i ∈ Finset.range (2 * (M - 1) + 1), i ≠ M - 1 → ∑ ξ, chi j a ξ * T i ξ = 0 := fun i hi hne' => by
    have hM2 : 2 ≤ M := by
      have := Finset.mem_range.1 hi
      omega
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨ζ₀, h₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
    let ζ : rootsOfUnity m Qb := rootsOfUnity.mkOfPowEq ζ₀ h₀.pow_eq_one
    have hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m := by simpa [ζ] using h₀
    have hρ := rho_e (l := l) D v hk hM2 hl hm j₀ ζ i hne'
    refine sum_van _ _ (Function.update 1 j₀ ζ) (fun ξ => JacobiEigenspaceCharacterAnyRank.chi_mul a ξ _) (fun ξ => ?_) (chi_e j a hj₀ hζ)
    simp only [T, map_mul, hρ, mul_one]
  have js' := js l j m M a v.P (GaloisComparison.qq (cyc m) v.P ^ r) η hP hm hQ1 hη'
  rw [← js']
  simp only [← key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (M - 1)]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [T]
    ring
  · intro i hi hne'
    have := van i hi hne'
    calc ∑ ξ, chi j a ξ * ((-1) ^ i * T i ξ) = (-1) ^ i * ∑ ξ, chi j a ξ * T i ξ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ => by ring
      _ = 0 := by rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem m_notin {P : Ideal Zb} (hP : P.IsMaximal) (hl : ¬ l ∣ m) (hlP : (l : Zb) ∈ P) : (m : Zb) ∉ P := fun hm => by
  have hc : IsCoprime (l : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hl)
  obtain ⟨x, y, e⟩ := hc
  have e' := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e'
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ hlP) (P.mul_mem_left _ hm)))

def fermatCohomologyDataOfVariety (D : FermatVarietyData₂ m M) (hM : 1 ≤ M) (hl : ¬ l ∣ m) : FermatCohomologyData₂ l j m M :=
  haveI : FiniteDimensional ℚ (cyc m) := fd_cyc' m
  { V := (EtaleCohomologyTheory.W l).H D.FermatGeometricFibre (M - 1)
    fin := ((EtaleCohomologyTheory.weilCoh l).fin D.fQ (M - 1) (D.smoothProper_fermatVariety hM)).1 _
    ρ := D.rho _ (EtaleCohomologyTheory.weilCoh l) _
    gal := D.galoisActionOnCohomology _ (EtaleCohomologyTheory.weilCoh l) _
    gal_ρ := fun g ξ ξ' h => D.galoisActionOnCohomology_mul_rho _ _ _ g h
    cont := fun x u => D.f_cont hM (cyc m) _ x u
    unr := fun P hP hl' hm g hg => D.f_unr hM P (cyc m) hP hl' hm _ g hg
    tr := fun a P φ r hP hl' hm hφ hr hne _ => f_tr j D hM a P φ r hP hl' hm hφ hr hne
    b := (D.f_b hM).choose
    b_nondegenerate := (D.f_b hM).choose_spec.1
    b_ρ := (D.f_b hM).choose_spec.2.1
    b_gal := (D.f_b hM).choose_spec.2.2
    cris := fun P r hP hlP hr hs => D.f_cris hM P (cyc m) hP hlP (m_notin hP hl hlP) r hr hs }

def thK (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData₂ l j m M) (m : ℕ) :
    (s : ℕ) → (Fin s → ZMod m) → G → (Ol l)ˣ
  | 0, _, _ => 1
  | M + 1, a, g =>
    if h : 0 < m ∧ ¬ l ∣ m ∧ 1 ≤ M then
      haveI : NeZero m := ⟨h.1.ne'⟩
      JacobiEigenspaceCharacterAnyRank.thU (pk m M h.2.1 h.2.2) a g
    else 1

theorem thK_eq (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData₂ l j m M) {m M : ℕ} [NeZero m]
    (hl : ¬ l ∣ m) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m) :
    thK j pk m (M + 1) a = JacobiEigenspaceCharacterAnyRank.thU (pk m M hl hM) a := by
  funext g
  rw [thK, dif_pos ⟨NeZero.pos m, hl, hM⟩]

open JacobiEigenspaceCharacterAnyRank in
theorem exists_jacobi_character_family (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData₂ l j m M) :
    ∃ J : DworkFamily.Jac l j, ∀ m s, J.th m s = thK j pk m s := by
  refine ⟨{ th := fun m s => thK j pk m s, rep := ?_, unr := ?_, frob := ?_, cris := ?_, dual := ?_, conj := ?_ }, fun _ _ => rfl⟩
  · intro m s a hm hl hs ha hsum
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq j pk hl hM]
    exact rep_p _ ⟨hM, ha, hsum⟩
  · intro m s a P hm hl hs ha hsum hP hlP hmP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq j pk hl hM]
    exact unr_p _ ⟨hM, ha, hsum⟩ P hP hlP hmP
  · intro m s a P φ hm hl hs ha hsum hP hlP hmP hφ
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq j pk hl hM]
    exact frob_p _ ⟨hM, ha, hsum⟩ P φ hP hlP hmP hφ
  · intro m s a P hm hl hs ha hsum hP hlP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq j pk hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e]
    exact cris_p _ ⟨hM, ha, hsum⟩ P hP hlP
  · intro m s a hm hl hs ha hsum g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [thK_eq j pk hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e, coe_unitEigenvalue_eq_galoisEigenvalue _ h hg, coe_unitEigenvalue_eq_galoisEigenvalue _ h.neg hg]
    exact galoisEigenvalue_mul_neg_mul_cyclotomic_pow _ h hg
  · intro m s a hm hl hs ha hsum c hc g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [thK_eq j pk hl hM]
    refine Units.ext (Subtype.ext ?_)
    rw [coe_unitEigenvalue_eq_galoisEigenvalue _ h.neg hg, coe_unitEigenvalue_eq_galoisEigenvalue _ h (conj_mem hg)]
    exact galoisEigenvalue_neg_eq_conj₂ _ h hc hg

def pk0 (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] (hl : ¬ l ∣ m) (hM : 1 ≤ M) : FermatCohomologyData₂ l j m M :=
  fermatCohomologyDataOfVariety j (fd_ne m M hM).some hM hl

def J0 (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : DworkFamily.Jac l j := (exists_jacobi_character_family j (pk0 l j)).choose

theorem J0_th (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m s : ℕ) : (J0 l j).th m s = thK j (pk0 l j) m s :=
  (exists_jacobi_character_family j (pk0 l j)).choose_spec m s
end FermatCohomologyPairing

theorem jac : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Nonempty (DworkFamily.Jac l j) :=
  fun l _ j => ⟨FermatCohomologyPairing.J0 l j⟩
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkPointLifting

theorem tr_eq {l : ℕ} [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) {Y Y' : Scheme.{0}} (e : Y ⟶ Y') [IsIso e]
    (a b : Y ⟶ Y) (a' b' : Y' ⟶ Y') (ha : a ≫ e = e ≫ a') (hb : b ≫ e = e ≫ b') (i : ℕ) :
    LinearMap.trace ℚ_[l] _ (W.pull a i * W.pull b i) = LinearMap.trace ℚ_[l] _ (W.pull a' i * W.pull b' i) := by
  let E : W.H Y' i ≃ₗ[ℚ_[l]] W.H Y i := LinearEquiv.ofLinear (W.pull e i) (W.pull (inv e) i)
    (by rw [← hW.pull_comp, IsIso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, IsIso.inv_hom_id, hW.pull_id])
  have cj : ∀ (p : Y ⟶ Y) (p' : Y' ⟶ Y'), p ≫ e = e ≫ p' → W.pull p i = E.conj (W.pull p' i) := fun p p' h => by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    have h2 := congrArg (fun f => W.pull f i x) h
    simp only [hW.pull_comp] at h2
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact h2
  have cm : E.conj (W.pull a' i) * E.conj (W.pull b' i) = E.conj (W.pull a' i * W.pull b' i) := by
    ext y
    simp [LinearEquiv.conj_apply, Module.End.mul_apply]
  rw [cj a a' ha, cj b b' hb, cm, LinearMap.trace_conj']

theorem op_gr {l : ℕ} [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) {k : Fld} {w : HeightOneSpectrum (𝓞 k)}
    {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (hf : UnitarySimilitudeShimura.SP d f) (α : X ⟶ X) (ho : α ≫ f = f) (i : ℕ) :
    W.op (gr f α ho) i = W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α ho) i := by
  have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp f) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [FermatCohomologyPairing.bcMap_fst]; simp
    · rw [FermatCohomologyPairing.bcMap_snd]; simp
  have tr2 := DiagonalVanishingAnyRank.tr_id hW _ d (EtaleCohomologyTheory.sp_pullback_snd_spm hf (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i
  change W.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp f)) i ∘ₗ _ = _
  rw [e, tr2]
  rfl

theorem mu_lift {m : ℕ} [NeZero m] {k : Fld} (w : HeightOneSpectrum (𝓞 k)) (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (z : Qb)
    (hz : z ^ m = 1) : ∃ u : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u : UnitarySimilitudeShimura.LocalizedIntegers w) = z ∧ u ^ m = 1 := by
  let x : k := ⟨z, hk z hz⟩
  have hx : x ^ m = 1 := Subtype.ext hz
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)
  let y : 𝓞 k := ⟨x, hi⟩
  have hy : y ^ m = 1 := by
    apply RingOfIntegers.coe_injective (K := k)
    rw [map_pow, map_one]
    exact hx
  let u₀ : UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap (𝓞 k) _ y
  have hu : u₀ ^ m = 1 := by rw [← map_pow, hy, map_one]
  refine ⟨Units.ofPowEqOne u₀ m hu (NeZero.ne m), ?_, Units.ext (by simpa using hu)⟩
  have e : UnitarySimilitudeShimura.LocalizedIntegers.toK w u₀ = x := by
    simp only [UnitarySimilitudeShimura.LocalizedIntegers.toK, u₀]
    rw [IsLocalization.lift_eq]
    rfl
  simp only [Units.val_ofPowEqOne, UnitarySimilitudeShimura.LocalizedIntegers.toQ, RingHom.comp_apply, e]
  rfl

theorem toQ_inj {k : Fld} [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) :
    Function.Injective (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  exact (algebraMap k Qb).injective.comp EllipticTateModule.Cr.toK_injective₂
end DworkPointLifting

theorem dwork_lefschetz_number : T.DworkLefschetzNumber := by
  intro l _ M hM n u k c τ P cb τb φ r ξ η hfd hK0 hcyc hc ht hP hlP hNP hG hφ hr hQ hξ hτ hη
  have := hfd
  obtain ⟨w, v, X', i', c', τ', e, rfl, hc', ht', hH, -, -, -, hSP, hiso, hgal, hsm⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK0 hc ht hP hNP hG
  obtain ⟨c₀, τ₀, ec, et, hc0, -, rfl, rfl⟩ := hG
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero _⟩
  have hk : ∀ z : Qb, z ^ (M + 1) = 1 → z ∈ k := fun z hz =>
    hcyc (IntermediateField.subset_adjoin _ _ hz)
  choose ξ' h1 h2 using fun i => DworkPointLifting.mu_lift w hk (ξ i) (hξ i)
  have eξ : (fun i => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ' i : UnitarySimilitudeShimura.LocalizedIntegers w)) = ξ := funext h1
  have hτ' : τ' * ∏ i, (ξ' i : UnitarySimilitudeShimura.LocalizedIntegers w) = τ' := DworkPointLifting.toQ_inj w (by
    rw [map_mul, map_prod, ht']
    simpa only [h1] using hτ)
  obtain ⟨α, a1, a2, a3⟩ := aut (UnitarySimilitudeShimura.LocalizedIntegers w) M _ X' i' ξ' 1 1 hH
    (fun B _ φ a => SymmetrisedCharLattice.eval_dworkForm_substitution₂ ξ' 1 rfl h2 hτ' B φ a)
  have hE := (SymmetrisedCharLattice.isSub_iff.1 ⟨a1, a2, a3⟩).2
  have hbc := hsm ξ' α a2 hE (fun i => by rw [h1]; exact hξ i) (by simpa only [h1] using hτ)
  rw [eξ] at hbc
  have rc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀ := by
    change IsLocalRing.residue _ (v.toO c') = _
    rw [DworkPointLifting.toO_eq_algebraMap₂ v (hc'.trans ec.symm)]; rfl
  have rt : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀ := by
    change IsLocalRing.residue _ (v.toO τ') = _
    rw [DworkPointLifting.toO_eq_algebraMap₂ v (ht'.trans et.symm)]; rfl
  choose s hs using DworkPointLifting.exists_lift v hM hH (hc'.trans ec.symm) (ht'.trans et.symm) hc0
  have iso : IsIso (gr (i' ≫ ProjSpace.π _ M) α a2).c₂ := by change IsIso (𝟙 _); infer_instance
  have key := (ellAdicLefschetzFormula_holds₂ l k w v (i' ≫ ProjSpace.π _ M) (M - 1) (gr _ α a2) s φ hSP hlP hφ hs iso r hr).2
  have hg : φ⁻¹ ^ r ∈ Gal k := (Gal k).pow_mem ((Gal k).inv_mem hφ.1) r
  have hq : GaloisComparison.qq k v.P = Nat.card (𝓞 k ⧸ w.asIdeal) := congrArg (fun I => Nat.card (𝓞 k ⧸ I)) v.ov.symm
  have hsum : ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : ℚ_[l]) ^ i * LinearMap.trace ℚ_[l] _
      ((EtaleCohomologyTheory.W l).pull (SymmetrisedCharLattice.sm (SymmetrisedCharLattice.iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (SymmetrisedCharLattice.gm hM n u c τ (φ⁻¹ ^ r)) i) =
      ∑ᶠ z, (((gr _ α a2).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l]) := by
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [DworkPointLifting.op_gr _ (EtaleCohomologyTheory.weilCoh l) _ (M - 1) hSP]
    exact (DworkPointLifting.tr_eq _ (EtaleCohomologyTheory.weilCoh l) e _ _ _ _ hbc (hgal _ hg) i).symm
  rw [hsum, hq]
  exact DworkPointLifting.dworkForm_point_count v rc rt ξ' η α a2 s r hH hE (fun i => by rw [h1]; exact hη i) hs hr
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] EtaleCohomologyTheory.W
namespace FermatCohomologyPairing
open SymmetrisedCharLattice JacobiEigenspaceCharacterAnyRank
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (j : Qb →+* Ql l)

theorem rank_zero (p : FermatCohomologyData₂ l j m M) (hM : 1 ≤ M) {a : Fin (M + 1) → ZMod m} (h0 : ∃ k, a k = 0) (h1 : ∃ k, a k ≠ 0)
    (hs : ∑ k, a k = 0) : L p a = ⊥ := by
  haveI : NumberField (cyc m) := NumberField.mk
  have l0 : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨P, hP, hl, hm⟩ := exists_P l m l0 (NeZero.pos m)
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob (cyc m) P
  have hin : φ⁻¹ ∈ Gal (cyc m) := inv_mem hφ.1
  have S : (gb p φ⁻¹).restrict (L_stable p a hin) * (gb p φ).restrict (L_stable p a hφ.1) = 1 := by
    ext v
    show gb p φ⁻¹ (gb p φ v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  obtain ⟨A, hc, hA, ht⟩ := exists_eig _ _ S
  obtain ⟨p0, f, pp, pP, fpos, qe⟩ := exists_residueCard_eq_prime_pow₂ (cyc m) P
  have hq1 := residueCard_cyclotomic_modEq_one₂ hm hφ
  have e0 : A = 0 := (exp_repaired (Ql l) A 0).1 (fun r hr => by
    rw [← ht, tr_L p a P φ r hP hl hm hφ hr h1 hs]
    have := (DworkFamily.DworkGeometryAllRanks.jg m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r) (NeZero.pos m) (by omega) hP hm
      ⟨p0, f * r, pp, pP, Nat.mul_pos fpos (by omega), by rw [qe, pow_mul]⟩
      (by simpa using hq1.pow r) hs).2 h0 h1
    simp [this]) hA (by simp)
  rw [e0] at hc
  exact Submodule.finrank_eq_zero.1 (by simpa using hc.symm)

section tr
variable {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)} (D : FermatVarietyData₂ m M)

theorem sig_ex (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) : ∃ (σ : X ⟶ D.FermatGeometricFibre) (σ' : D.FermatGeometricFibre ⟶ X),
    ActsByPermSubstitution i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ ∧ ActsByPermSubstitution D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ' ∧
    σ ≫ σ' = 𝟙 _ ∧ σ' ≫ σ = 𝟙 _ := by
  have := h.1
  obtain ⟨σ, h1⟩ := DworkGenericFibre.exists_substitution_map_perm_scaling (RingHom.id Qb) D.hQ h (fun _ => 1) 1 (fun B _ φ a e => by simpa using e)
  obtain ⟨σ', h2⟩ := DworkGenericFibre.exists_substitution_map_perm_scaling (RingHom.id Qb) h D.hQ (fun _ => 1) 1 (fun B _ φ a e => by simpa using e)
  have u1 := ActsByPermSubstitution.comp h1 h2
  have u2 := ActsByPermSubstitution.comp h2 h1
  refine ⟨σ, σ', by simpa using h1, by simpa using h2, ?_, ?_⟩
  · exact ActsByPermSubstitution.uniq (by simpa using u1) ActsByPermSubstitution.id'
  · exact ActsByPermSubstitution.uniq (by simpa using u2) ActsByPermSubstitution.id'

theorem pbc {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) : pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r := by
  simp only [pb, (EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.baseChange_comp]

theorem cohomologyPullback_id_allRanks (X : Scheme.{0}) (r : ℕ) : pb l (𝟙 X) r = LinearMap.id := by
  simp only [pb, (EtaleCohomologyTheory.weilCoh l).pull_id, LinearMap.baseChange_id]

theorem pullback_comp_apply {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) (x) : pb l (a ≫ b) r x = pb l a r (pb l b r x) := by
  rw [pbc]
  rfl

variable {D}
variable {σ : X ⟶ D.FermatGeometricFibre} {σ' : D.FermatGeometricFibre ⟶ X}

theorem substitution_eq_conj_diagonal₂ (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (h1 : ActsByPermSubstitution i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ)
    (h2 : ActsByPermSubstitution D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ') (e1 : σ ≫ σ' = 𝟙 _) (e2 : σ' ≫ σ = 𝟙 _)
    (ξ : Fin (M + 1) → rootsOfUnity m Qb) :
    sm i (fun k => ((ξ k : Qbˣ) : Qb)) 1 = σ ≫ D.h ξ ≫ σ' := by
  have := h.1
  have u := ActsByPermSubstitution.comp h1 (ActsByPermSubstitution.comp (ActsByPermSubstitution.of_eff (D.eff ξ)) h2)
  have hi : IsIso (σ ≫ D.h ξ ≫ σ') := by
    haveI : IsIso σ := ⟨σ', e1, e2⟩
    haveI : IsIso σ' := ⟨σ, e2, e1⟩
    infer_instance
  exact substitution_unique (by simpa using u) hi

theorem back (e1 : σ ≫ σ' = 𝟙 _) (r : ℕ) (v) : pb l σ r (pb l σ' r v) = v := by
  have := congrArg (fun f => f v) (pbc (l := l) σ σ' r)
  simp only [e1, cohomologyPullback_id_allRanks] at this
  exact this.symm

theorem fwd (e2 : σ' ≫ σ = 𝟙 _) (r : ℕ) (x) : pb l σ' r (pb l σ r x) = x := by
  have := congrArg (fun f => f x) (pbc (l := l) σ' σ r)
  simp only [e2, cohomologyPullback_id_allRanks] at this
  exact this.symm

theorem mem_eigenspace_iff_model₂ (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (h1 : ActsByPermSubstitution i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ)
    (h2 : ActsByPermSubstitution D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ') (e1 : σ ≫ σ' = 𝟙 _) (e2 : σ' ≫ σ = 𝟙 _)
    (a : Fin (M + 1) → ZMod m) (r : ℕ) (v : V l X r) : v ∈ DiagonalEigenspace₂ l j i a r ↔
      ∀ ξ, pb l (D.h ξ) r (pb l σ' r v) = (chi j a ξ)⁻¹ • pb l σ' r v := by
  have key : ∀ ξ : Fin (M + 1) → rootsOfUnity m Qb, pb l (sm i (fun k => ((ξ k : Qbˣ) : Qb)) 1) r v =
      pb l σ r (pb l (D.h ξ) r (pb l σ' r v)) := fun ξ => by
    rw [substitution_eq_conj_diagonal₂ h h1 h2 e1 e2 ξ, pullback_comp_apply, pullback_comp_apply]
  constructor
  · intro hv ξ
    have := hv (fun k => ((ξ k : Qbˣ) : Qb)) (fun k => by
      have := (ξ k).2
      rw [mem_rootsOfUnity] at this
      simpa using congrArg Units.val this)
    rw [key] at this
    have e3 := congrArg (pb l σ' r) this
    rw [fwd e2, map_smul] at e3
    exact e3
  · intro hv ξ hξ
    let ξ' : Fin (M + 1) → rootsOfUnity m Qb := fun k => rootsOfUnity.mkOfPowEq (ξ k) (hξ k)
    have e := key ξ'
    have c : (fun k => ((ξ' k : Qbˣ) : Qb)) = ξ := by funext k; simp [ξ']
    rw [c, hv ξ', map_smul, back e1] at e
    rw [e]
    congr 2
end tr

section fin
variable {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem mk_T (D : FermatVarietyData₂ m M) (hM : 1 ≤ M) (hl : ¬ l ∣ m) :
    ∃ T : (fermatCohomologyDataOfVariety j D hM hl).V ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H D.FermatGeometricFibre (M - 1),
      (∀ ξ x, T ((fermatCohomologyDataOfVariety j D hM hl).ρ ξ x) = (EtaleCohomologyTheory.W l).pull (D.h ξ) (M - 1) (T x)) ∧
      ∀ g x, T ((fermatCohomologyDataOfVariety j D hM hl).gal g x) = (EtaleCohomologyTheory.W l).pull (D.gm g) (M - 1) (T x) :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩

section abs
variable {j} (p : FermatCohomologyData₂ l j m M) {H : Type} [AddCommGroup H] [Module ℚ_[l] H] (T : p.V ≃ₗ[ℚ_[l]] H)

def PadicClosureBaseChangeEquivAllRanks : FermatCohomologyBaseChange p ≃ₗ[Ql l] (Ql l ⊗[ℚ_[l]] H) := LinearEquiv.baseChange ℚ_[l] (Ql l) p.V H T

theorem baseChangeEquiv_comm (A : Module.End ℚ_[l] p.V) (A' : Module.End ℚ_[l] H) (h : ∀ x, T (A x) = A' (T x)) (y : FermatCohomologyBaseChange p) :
    PadicClosureBaseChangeEquivAllRanks p T (A.baseChange (Ql l) y) = A'.baseChange (Ql l) (PadicClosureBaseChangeEquivAllRanks p T y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicClosureBaseChangeEquivAllRanks, LinearEquiv.baseChange, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem symm_mem_eigenspace_iff₂ (R : (Fin (M + 1) → rootsOfUnity m Qb) → Module.End ℚ_[l] H) (hR : ∀ ξ x, T (p.ρ ξ x) = R ξ (T x))
    (a : Fin (M + 1) → ZMod m) (x : Ql l ⊗[ℚ_[l]] H) :
    (PadicClosureBaseChangeEquivAllRanks p T).symm x ∈ L p a ↔ ∀ ξ, (R ξ).baseChange (Ql l) x = (chi j a ξ)⁻¹ • x := by
  refine forall_congr' fun ξ => ?_
  rw [← (PadicClosureBaseChangeEquivAllRanks p T).injective.eq_iff, rootActionBaseChange_apply, baseChangeEquiv_comm p T _ _ (hR ξ), map_smul]
  simp only [LinearEquiv.apply_symm_apply]
end abs

theorem exists_equiv_eigenspace_eq_map₂ (D : FermatVarietyData₂ m M) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (p : FermatCohomologyData₂ l j m M)
    (T : p.V ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H D.FermatGeometricFibre (M - 1))
    (hT : ∀ ξ x, T (p.ρ ξ x) = (EtaleCohomologyTheory.W l).pull (D.h ξ) (M - 1) (T x))
    (a : Fin (M + 1) → ZMod m) : ∃ E : FermatCohomologyBaseChange p ≃ₗ[Ql l] V l X (M - 1), DiagonalEigenspace₂ l j i a (M - 1) = (L p a).map E.toLinearMap := by
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  let E₀ : V l D.FermatGeometricFibre (M - 1) ≃ₗ[Ql l] V l X (M - 1) :=
    LinearEquiv.ofLinearMap (pb l σ _) (pb l σ' _) (LinearMap.ext fun v => back e1 _ v)
      (LinearMap.ext fun x => fwd e2 _ x)
  refine ⟨(PadicClosureBaseChangeEquivAllRanks p T).trans E₀, ?_⟩
  ext v
  have hz : v ∈ DiagonalEigenspace₂ l j i a (M - 1) ↔ (PadicClosureBaseChangeEquivAllRanks p T).symm (E₀.symm v) ∈ L p a :=
    (mem_eigenspace_iff_model₂ j h h1 h2 e1 e2 a _ v).trans (symm_mem_eigenspace_iff₂ p T _ hT a _).symm
  rw [hz]
  constructor
  · intro hv
    exact ⟨_, hv, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
end fin
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] EtaleCohomologyTheory.W

open FermatCohomologyPairing SymmetrisedCharLattice JacobiEigenspaceCharacterAnyRank in
theorem finrank_fermat_eigenspace_middle (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) (hm : 0 < m) (hl : ¬ l ∣ m) (hM : 1 ≤ M)
    {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (a : Fin (M + 1) → ZMod m)
    (hs : ∑ k, a k = 0) (hn : ∃ k, a k ≠ 0) :
    ((∀ k, a k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace₂ l j i a (M - 1)) = 1) ∧
    ((∃ k, a k = 0) → DiagonalEigenspace₂ l j i a (M - 1) = ⊥) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨D⟩ := fd_ne m M hM
  obtain ⟨T, hT, -⟩ := mk_T j D hM hl
  obtain ⟨E, e⟩ := exists_equiv_eigenspace_eq_map₂ j D h _ T hT a
  constructor
  · intro ha
    rw [e, LinearEquiv.finrank_map_eq]
    exact rank_L _ ⟨hM, ha, hs⟩
  · intro ha
    rw [e, rank_zero j _ hM ha hn hs]
    simp

open FermatCohomologyPairing SymmetrisedCharLattice JacobiEigenspaceCharacterAnyRank in
theorem fermat_eigenspace_eq_bot_of_ne_middle (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (a : Fin (M + 1) → ZMod m)
    (hn : ∃ k, a k ≠ 0) (r : ℕ) (hr : r ≠ M - 1) : DiagonalEigenspace₂ l j i a r = ⊥ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NumberField (cyc m) := NumberField.mk
  obtain ⟨D⟩ := fd_ne m M hM
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have hv' := (mem_eigenspace_iff_model₂ j h h1 h2 e1 e2 a r v).1 hv
  suffices hx : pb l σ' r v = 0 by
    rw [← back (l := l) e1 r v, hx, map_zero]
  by_cases hM2 : 2 ≤ M
  · obtain ⟨j₀, hj₀⟩ := hn
    obtain ⟨ζ₀, h₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
    let ζ : rootsOfUnity m Qb := rootsOfUnity.mkOfPowEq ζ₀ h₀.pow_eq_one
    have hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m := by simpa [ζ] using h₀
    obtain ⟨P, hP, hl, hmP⟩ := exists_P l m (Fact.out : l.Prime).pos (NeZero.pos m)
    obtain ⟨w, u, rfl⟩ := over_ex (cyc m) P hP
    have hρ := rho_e (l := l) D u (fun z hz => IntermediateField.subset_adjoin _ _ hz) hM2 hl hmP j₀ ζ r hr
    have hc := chi_e j a hj₀ hζ
    have e := hv' (Function.update 1 j₀ ζ)
    have hp : pb l (D.h (Function.update 1 j₀ ζ)) r = LinearMap.id := by
      have : (EtaleCohomologyTheory.W l).pull (D.h (Function.update 1 j₀ ζ)) r = LinearMap.id := hρ
      rw [pb, this, LinearMap.baseChange_id]
    rw [hp, LinearMap.id_apply] at e
    have c0 : chi j a (Function.update 1 j₀ ζ) ≠ 0 := chi_ne a _
    by_contra hne
    have : (1 - (chi j a (Function.update 1 j₀ ζ))⁻¹) • pb l σ' r v = 0 := by
      rw [sub_smul, one_smul, ← e, sub_self]
    rcases smul_eq_zero.1 this with h3 | h3
    · exact hc (inv_eq_one.1 (sub_eq_zero.1 h3).symm)
    · exact hne h3
  · have hM1 : M = 1 := by omega
    subst hM1
    have hr0 : 2 * (1 - 1) < r := by omega
    have hss := ((EtaleCohomologyTheory.weilCoh l).fin D.fQ _ (D.smoothProper_fermatVariety hM)).2 r hr0
    induction (pb l σ' r v) using TensorProduct.induction_on with
    | zero => rfl
    | tmul c y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

theorem fermat_hypersurface_eigenspaces_allRanks (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : T.FermatEigenspaceRanks₂ l j := fun m M hm hl hM _ i h a hs hn =>
  ⟨(finrank_fermat_eigenspace_middle l j m M hm hl hM i h a hs hn).1, (finrank_fermat_eigenspace_middle l j m M hm hl hM i h a hs hn).2,
    fun r hr => fermat_eigenspace_eq_bot_of_ne_middle l j m M hm hM i h a hn r hr⟩

open FermatCohomologyPairing SymmetrisedCharLattice JacobiEigenspaceCharacterAnyRank in
theorem jacobi_character_on_eigenlines (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : T.JacobiCharacterOnEigenlines l j (J0 l j) := by
  intro m M hm hl hM X i a g Γ h hs ha hg hΓ v hv
  haveI : NeZero m := ⟨hm.ne'⟩
  have := h.1
  have := (fd_ne m M hM).some.mQ.mono
  let D := (fd_ne m M hM).some
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  have u1 := ActsByPermSubstitution.comp hΓ h1
  have u2 := ActsByPermSubstitution.comp h1 (ActsByPermSubstitution.of_eff (D.gm_eff g))
  have comm : Γ ≫ σ = σ ≫ D.gm g := ActsByPermSubstitution.uniq (by simpa using u1) (by simpa using u2)
  have hGd : Gd a := ⟨hM, ha, hs⟩
  obtain ⟨T, hT, hT2⟩ := mk_T j D hM hl
  have hx := (symm_mem_eigenspace_iff₂ _ T _ hT a (pb l σ' _ v)).2 ((mem_eigenspace_iff_model₂ j h h1 h2 e1 e2 a _ v).1 hv)
  have ht := galois_apply_eq_galoisEigenvalue_smul (fermatCohomologyDataOfVariety j D hM hl) hGd hg hx
  have hth : ((J0 l j).th m (M + 1) a g : Ql l) = tq (fermatCohomologyDataOfVariety j D hM hl) a g := by
    rw [J0_th, thK_eq j (pk0 l j) hl hM, coe_unitEigenvalue_eq_galoisEigenvalue _ hGd hg]
    rfl
  have e3 := congrArg (PadicClosureBaseChangeEquivAllRanks _ T) ht
  rw [galoisBaseChange_apply, baseChangeEquiv_comm _ T _ _ (hT2 g), map_smul, LinearEquiv.apply_symm_apply] at e3
  have e4 : pb l (D.gm g) (M - 1) (pb l σ' _ v) = tq (fermatCohomologyDataOfVariety j D hM hl) a g • pb l σ' _ v := e3
  rw [hth]
  conv_lhs => rw [← back (l := l) e1 (M - 1) v]
  rw [← pullback_comp_apply, comm, pullback_comp_apply, e4, map_smul, back e1]
end DworkFamily.DworkGeometryAllRanks
end
end
