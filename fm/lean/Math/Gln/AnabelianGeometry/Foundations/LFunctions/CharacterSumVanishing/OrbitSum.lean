import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorSum

open B V Function FrobeniusOrbitSums KummerReductionSourceData HE

attribute [local instance] Classical.propDecidable

variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (S : Set (ValuationSubring K))
  (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)

def PlaceOrbitRel : Off (k := k) ι S → Off (k := k) ι S → Prop :=
  fun V W => ∃ i : ℕ, (B.HPlace.push s)^[i] V.1 = W.1

def mkO (V : Off (k := k) ι S) : Orb (k := k) ι S s := Quot.mk _ V

variable {ι S s}
variable (hper : ∀ V : HPlace (AlgebraicClosure k) F, V ∈ periodicPts (HPlace.push s))
include hper

theorem orbitRel_Rr_equivalence : Equivalence (PlaceOrbitRel ι S s) := by
  refine ⟨fun V => ⟨0, rfl⟩, ?_, ?_⟩
  · rintro V W ⟨i, hi⟩
    obtain ⟨p, hp, hpV⟩ := hper V.1
    refine ⟨(p - 1) * i, ?_⟩
    rw [← hi, ← iterate_add_apply, show (p - 1) * i + i = p * i by
      rcases p with _ | p
      · omega
      · simp [Nat.succ_sub_one, Nat.succ_mul]]
    exact (hpV.mul_const i).eq
  · rintro U V W ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩

theorem mk_eq_iff (V W : Off (k := k) ι S) :
    mkO ι S s V = mkO ι S s W ↔ PlaceOrbitRel ι S s V W :=
  ⟨fun h => ((orbitRel_Rr_equivalence hper).eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

def placeOrbitFinset (V : HPlace (AlgebraicClosure k) F) : Finset (HPlace (AlgebraicClosure k) F) :=
  (Finset.range (minimalPeriod (HPlace.push s) V)).image fun i => (HPlace.push s)^[i] V

omit hper in
theorem mem_placeOrbitFinset_of_iterate {V W : HPlace (AlgebraicClosure k) F}
    (h : ∃ i, (HPlace.push s)^[i] V = W) (hV : V ∈ periodicPts (HPlace.push s)) :
    W ∈ placeOrbitFinset (s := s) V := by
  obtain ⟨i, rfl⟩ := h
  rw [placeOrbitFinset, Finset.mem_image]
  exact ⟨i % minimalPeriod (HPlace.push s) V, Finset.mem_range.2
    (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hV)), iterate_mod_minimalPeriod_eq⟩

theorem mem_placeOrbitFinset {V W : HPlace (AlgebraicClosure k) F} :
    W ∈ placeOrbitFinset (s := s) V ↔ ∃ i, (HPlace.push s)^[i] V = W := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, rfl⟩
  · intro h; exact mem_placeOrbitFinset_of_iterate h (hper V)

omit hper in
theorem card_placeOrbitFinset (V : HPlace (AlgebraicClosure k) F) :
    (placeOrbitFinset (s := s) V).card = minimalPeriod (HPlace.push s) V := by
  rw [placeOrbitFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h

omit hper in
theorem off_iter (hcom : ∀ V : HPlace (AlgebraicClosure k) F,
    (HPlace.push s V).1.comap ι = V.1.comap ι) (i : ℕ) (V : HPlace (AlgebraicClosure k) F) :
    ((HPlace.push s)^[i] V).1.comap ι = V.1.comap ι := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', hcom, ih]

variable (ι S s) in
def orbDiv (O : Orb (k := k) ι S s) : HDiv (AlgebraicClosure k) F :=
  ∑ W ∈ placeOrbitFinset (s := s) (Quot.out O).1, Finsupp.single W 1

omit hper in
theorem orbDiv_apply (O : Orb (k := k) ι S s) (W : HPlace (AlgebraicClosure k) F) :
    orbDiv ι S s O W = if W ∈ placeOrbitFinset (s := s) (Quot.out O).1 then 1 else 0 := by
  rw [orbDiv, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

variable (ι S s) in
def Phi (D : Orb (k := k) ι S s →₀ ℕ) : HDiv (AlgebraicClosure k) F :=
  D.sum fun O e => (e : ℤ) • orbDiv ι S s O

theorem inOrb_iff (W : HPlace (AlgebraicClosure k) F) (hW : W.1.comap ι ∉ S)
    (O : Orb (k := k) ι S s) :
    W ∈ placeOrbitFinset (s := s) (Quot.out O).1 ↔ O = mkO ι S s ⟨W, hW⟩ := by
  rw [mem_placeOrbitFinset hper]
  constructor
  · intro h
    have h1 : mkO ι S s (Quot.out O) = mkO ι S s ⟨W, hW⟩ := (mk_eq_iff hper _ _).2 h
    exact (Quot.out_eq O).symm.trans h1
  · intro h
    have h1 : mkO ι S s (Quot.out O) = mkO ι S s ⟨W, hW⟩ :=
      (Quot.out_eq O).trans h
    exact (mk_eq_iff hper _ _).1 h1

theorem notInOrb (hcom : ∀ V : HPlace (AlgebraicClosure k) F,
    (HPlace.push s V).1.comap ι = V.1.comap ι) (W : HPlace (AlgebraicClosure k) F)
    (hW : W.1.comap ι ∈ S) (O : Orb (k := k) ι S s) : W ∉ placeOrbitFinset (s := s) (Quot.out O).1 := by
  rw [mem_placeOrbitFinset hper]
  rintro ⟨i, rfl⟩
  rw [off_iter hcom] at hW
  exact (Quot.out O).2 hW

omit hper in
theorem phi_apply (D : Orb (k := k) ι S s →₀ ℕ) (W : HPlace (AlgebraicClosure k) F) :
    Phi ι S s D W = D.sum fun O e => (e : ℤ) * orbDiv ι S s O W := by
  rw [Phi, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.sum]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem phi_off (D : Orb (k := k) ι S s →₀ ℕ) (W : HPlace (AlgebraicClosure k) F)
    (hW : W.1.comap ι ∉ S) : Phi ι S s D W = D (mkO ι S s ⟨W, hW⟩) := by
  rw [phi_apply, Finsupp.sum]
  refine (Finset.sum_eq_single (mkO ι S s ⟨W, hW⟩) ?_ ?_).trans ?_
  · intro O _ hO
    rw [orbDiv_apply, if_neg (fun h => hO ((inOrb_iff hper W hW O).1 h)), mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]; simp
  · rw [orbDiv_apply, if_pos ((inOrb_iff hper W hW _).2 rfl), mul_one]

theorem phi_S (hcom : ∀ V : HPlace (AlgebraicClosure k) F,
    (HPlace.push s V).1.comap ι = V.1.comap ι) (D : Orb (k := k) ι S s →₀ ℕ)
    (W : HPlace (AlgebraicClosure k) F) (hW : W.1.comap ι ∈ S) : Phi ι S s D W = 0 := by
  rw [phi_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro O _
  rw [orbDiv_apply, if_neg (notInOrb hper hcom W hW O), mul_zero]

variable (hcom : ∀ V : HPlace (AlgebraicClosure k) F, (HPlace.push s V).1.comap ι = V.1.comap ι)
include hcom

variable (ι S s) in
def InvariantEffectiveDivisorsOffPlacesOver (N : ℕ) : Set (HDiv (AlgebraicClosure k) F) :=
  {Δ | 0 ≤ Δ ∧ HDiv.push s Δ = Δ ∧ (∀ V : HPlace (AlgebraicClosure k) F, V.1.comap ι ∈ S → Δ V = 0) ∧
    HDiv.deg Δ = N}

omit hcom in
theorem mkO_push (V : HPlace (AlgebraicClosure k) F) (hV : V.1.comap ι ∉ S)
    (hV' : (HPlace.push s V).1.comap ι ∉ S) :
    mkO ι S s ⟨HPlace.push s V, hV'⟩ = mkO ι S s ⟨V, hV⟩ :=
  ((mk_eq_iff hper _ _).2 ⟨1, rfl⟩).symm

theorem phi_push (D : Orb (k := k) ι S s →₀ ℕ) : HDiv.push s (Phi ι S s D) = Phi ι S s D := by
  ext W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply]
  by_cases hV : V.1.comap ι ∈ S
  · rw [phi_S hper hcom D V hV, phi_S hper hcom D _ (by rw [hcom]; exact hV)]
  · have hV' : (HPlace.push s V).1.comap ι ∉ S := by rw [hcom]; exact hV
    rw [phi_off hper D V hV, phi_off hper D _ hV', mkO_push hper V hV hV']

theorem deg_phi (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1)
    (D : Orb (k := k) ι S s →₀ ℕ) :
    HDiv.deg (Phi ι S s D) = ((D.sum fun x e => e * dO x : ℕ) : ℤ) := by
  have h1 : ∀ O : Orb (k := k) ι S s, HDiv.deg (orbDiv ι S s O) = dO O := by
    intro O
    have : HDiv.deg (orbDiv ι S s O) = RiemannRochInterpolation.degHom (orbDiv ι S s O) := rfl
    rw [this, orbDiv, map_sum]
    have h2 : ∀ x : HPlace (AlgebraicClosure k) F,
        RiemannRochInterpolation.degHom (Finsupp.single x (1 : ℤ)) = 1 := fun x => by
      show HDiv.deg _ = _; rw [RiemannRochInterpolation.deg_single, hdeg]; simp
    simp only [h2, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [card_placeOrbitFinset]; rfl
  have : HDiv.deg (Phi ι S s D) = RiemannRochInterpolation.degHom (Phi ι S s D) := rfl
  rw [this, Phi, map_finsuppSum]
  simp only [map_zsmul, smul_eq_mul]
  show (D.sum fun O e => (e : ℤ) * HDiv.deg (orbDiv ι S s O)) = _
  simp only [h1]
  unfold Finsupp.sum
  push_cast
  rfl

theorem phi_mem (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1) {N : ℕ}
    {D : Orb (k := k) ι S s →₀ ℕ} (hD : (D.sum fun x e => e * dO x) = N) :
    Phi ι S s D ∈ InvariantEffectiveDivisorsOffPlacesOver ι S s N := by
  refine ⟨fun W => ?_, phi_push hper hcom D, fun V hV => phi_S hper hcom D V hV, ?_⟩
  · by_cases hW : W.1.comap ι ∈ S
    · rw [phi_S hper hcom D W hW]; rfl
    · rw [phi_off hper D W hW]; simp
  · rw [deg_phi hper hcom hdeg, hD]

omit hcom in
theorem phi_inj {D D' : Orb (k := k) ι S s →₀ ℕ} (h : Phi ι S s D = Phi ι S s D') : D = D' := by
  ext O
  have h1 := congrArg (fun Δ => Δ (Quot.out O).1) h
  rw [phi_off hper D _ (Quot.out O).2, phi_off hper D' _ (Quot.out O).2] at h1
  have e : mkO ι S s ⟨(Quot.out O).1, (Quot.out O).2⟩ = O := Quot.out_eq O
  rw [e] at h1
  exact_mod_cast h1

omit hper hcom in
theorem out_inj : Function.Injective fun O : Orb (k := k) ι S s => (Quot.out O).1 := by
  intro O O' h
  have h1 : Quot.out O = Quot.out O' := Subtype.ext h
  rw [← Quot.out_eq O, ← Quot.out_eq O', h1]

omit hper hcom in
theorem inv_iter {Δ : HDiv (AlgebraicClosure k) F} (hΔ : HDiv.push s Δ = Δ) (i : ℕ)
    (V : HPlace (AlgebraicClosure k) F) : Δ ((HPlace.push s)^[i] V) = Δ V := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ← ih]
    conv_lhs => rw [← hΔ]
    exact HDiv.push_apply s Δ _

theorem phi_surj (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1) {N : ℕ}
    {Δ : HDiv (AlgebraicClosure k) F} (hΔ : Δ ∈ InvariantEffectiveDivisorsOffPlacesOver ι S s N) :
    ∃ D : Orb (k := k) ι S s →₀ ℕ, (D.sum fun x e => e * dO x) = N ∧ Phi ι S s D = Δ := by
  obtain ⟨h0, hp, hS, hd⟩ := hΔ
  let f : Orb (k := k) ι S s → ℕ := fun O => (Δ (Quot.out O).1).toNat
  have hfin : (Function.support f).Finite := by
    apply ((Δ.support.finite_toSet).preimage (out_inj.injOn)).subset
    intro O hO
    simp only [Function.mem_support, ne_eq, f] at hO
    simp only [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff]
    intro h; rw [h] at hO; exact hO rfl
  let D := Finsupp.ofSupportFinite f hfin
  have hDΔ : Phi ι S s D = Δ := by
    ext W
    by_cases hW : W.1.comap ι ∈ S
    · rw [phi_S hper hcom D W hW, hS W hW]
    · rw [phi_off hper D W hW]
      show ((Δ (Quot.out (mkO ι S s ⟨W, hW⟩)).1).toNat : ℤ) = Δ W
      have hr : mkO ι S s (Quot.out (mkO ι S s ⟨W, hW⟩)) = mkO ι S s ⟨W, hW⟩ := Quot.out_eq _
      obtain ⟨i, hi⟩ := (mk_eq_iff hper _ _).1 hr
      have : Δ W = Δ (Quot.out (mkO ι S s ⟨W, hW⟩)).1 :=
        (congrArg Δ hi).symm.trans (inv_iter hp i _)
      rw [← this, Int.toNat_of_nonneg (h0 W)]
  refine ⟨D, ?_, hDΔ⟩
  have := deg_phi hper hcom hdeg D
  rw [hDΔ, hd] at this
  exact_mod_cast this.symm

omit hper hcom in
theorem teichmuller_om_one₂ {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h := om.mul 1 1
  rw [one_mul] at h
  have h0 : om.om 1 ≠ 0 := by
    intro h0
    have := om.sep 1 0 (by rw [h0, om.zero, sub_zero, norm_zero]; exact one_pos)
    exact one_ne_zero this
  exact (mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm))

def omH {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) : AlgebraicClosure k →* PadicAlgCl p :=
  ⟨⟨om.om, teichmuller_om_one₂ om⟩, om.mul⟩

omit hper hcom in
theorem P_sum {α : Type*} (f : F) (T : Finset α) (H : α → HDiv (AlgebraicClosure k) F) :
    ValueProdOnDivisor f (∑ i ∈ T, H i) = ∏ i ∈ T, ValueProdOnDivisor f (H i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [valueProdOnDivisor_zero]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, valueProdOnDivisor_add, ih]

omit hper hcom in
theorem P_single (f : F) (W : HPlace (AlgebraicClosure k) F) :
    ValueProdOnDivisor f (Finsupp.single W (1 : ℤ)) = UnitValueAtPlace W f := by
  unfold ValueProdOnDivisor
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]

theorem P_orb {Q : ℕ} (hQ2 : 2 ≤ Q) (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1)
    (hfrob : ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q)
    {y : F} (hfix : s.σ y = y)
    (hoff1 : ∀ V : HPlace (AlgebraicClosure k) F, V.1.comap ι ∉ S → V.1.valuation y = 1)
    (O : Orb (k := k) ι S s) :
    ValueProdOnDivisor y (orbDiv ι S s O) = UnitValueAtPlace (Quot.out O).1 y ^ ((Q ^ dO O - 1) / (Q - 1)) := by
  have hu := isValue_unitValueAtPlace _ (hdeg _) (hoff1 _ (Quot.out O).2)
  rw [orbDiv, P_sum]
  simp only [P_single]
  rw [placeOrbitFinset, Finset.prod_image (fun i hi j hj h =>
    iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (Finset.mem_range.1 hi))
      (Set.mem_Iio.2 (Finset.mem_range.1 hj)) h)]
  have e : ∀ i ∈ Finset.range (minimalPeriod (HPlace.push s) (Quot.out O).1),
      UnitValueAtPlace ((HPlace.push s)^[i] (Quot.out O).1) y = UnitValueAtPlace (Quot.out O).1 y ^ (Q ^ i) := by
    intro i _
    have h1 := ResidueValueDivisor.isVal_push_iterate_pow s hfrob i hu
    rw [iterate_fixed hfix] at h1
    exact unitValueAtPlace_eq_of_value h1 (pow_ne_zero _ (unitValueAtPlace_ne_zero _ _))
  rw [Finset.prod_congr rfl e, Finset.prod_pow_eq_pow_sum, Nat.geomSum_eq hQ2]
  rfl

theorem summand {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) {Q : ℕ} (hQ2 : 2 ≤ Q)
    (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1)
    (hfrob : ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q)
    {b : K} (hfix : s.σ (ι b) = ι b)
    (hoff1 : ∀ V : HPlace (AlgebraicClosure k) F, V.1.comap ι ∉ S → V.1.valuation (ι b) = 1)
    (D : Orb (k := k) ι S s →₀ ℕ) :
    D.prod (fun O e => cO om Q ι S s b O ^ e) = om.om (ValueProdOnDivisor (ι b) (Phi ι S s D)) := by
  have hc : ∀ O, cO om Q ι S s b O = omH om (ValueProdOnDivisor (ι b) (orbDiv ι S s O)) := by
    intro O
    rw [P_orb hper hcom hQ2 hdeg hfrob hfix hoff1 O]
    unfold cO
    rw [ResidueValueDivisor.resV_eq_of_isVal (isValue_unitValueAtPlace _ (hdeg _) (hoff1 _ (Quot.out O).2))]
    rfl
  have hP : ValueProdOnDivisor (ι b) (Phi ι S s D) =
      D.prod (fun O e => ValueProdOnDivisor (ι b) (orbDiv ι S s O) ^ e) := by
    rw [Phi, Finsupp.sum, P_sum, Finsupp.prod]
    apply Finset.prod_congr rfl; intro O _
    rw [natCast_zsmul, valueProdOnDivisor_nsmul]
  rw [hP]
  show _ = omH om _
  rw [map_finsuppProd]
  simp only [map_pow, hc]

theorem effSum_eq {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) {Q : ℕ} (hQ2 : 2 ≤ Q)
    (hdeg : ∀ V : HPlace (AlgebraicClosure k) F, V.deg = 1)
    (hfrob : ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q)
    {b : K} (hfix : s.σ (ι b) = ι b)
    (hoff1 : ∀ V : HPlace (AlgebraicClosure k) F, V.1.comap ι ∉ S → V.1.valuation (ι b) = 1)
    (N : ℕ) :
    EffectiveDivisorNewtonIdentity.effSum dO (cO om Q ι S s b) N = ∑ᶠ Δ ∈ InvariantEffectiveDivisorsOffPlacesOver ι S s N, om.om (ValueProdOnDivisor (ι b) Δ) := by
  unfold EffectiveDivisorNewtonIdentity.effSum
  have himg : Phi ι S s '' {D : Orb (k := k) ι S s →₀ ℕ | (D.sum fun x e => e * dO x) = N} =
      InvariantEffectiveDivisorsOffPlacesOver ι S s N :=
    Set.Subset.antisymm (Set.image_subset_iff.2 fun D hD => phi_mem hper hcom hdeg hD)
      (fun Δ hΔ => by
        obtain ⟨D, hD, h⟩ := phi_surj hper hcom hdeg hΔ
        exact ⟨D, hD, h⟩)
  rw [← himg, finsum_mem_image (fun D _ D' _ h => phi_inj hper h)]
  exact finsum_mem_congr rfl fun D _ => summand hper hcom om hQ2 hdeg hfrob hfix hoff1 D

end EffectiveDivisorSum
end G
end PadicSections
