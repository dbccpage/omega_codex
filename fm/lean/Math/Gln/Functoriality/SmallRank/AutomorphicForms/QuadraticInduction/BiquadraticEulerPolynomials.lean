import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Quartering
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem eA (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem eul_one (T : Multiset ℂ) : eulerPolynomial₂ (doubledMultiset 1 T) = eulerPolynomial₂ T ^ 2 := by
  simp only [doubledMultiset, one_mul, Multiset.map_id']; rw [eA, sq]
theorem eul_neg (T : Multiset ℂ) : expand ℂ 2 (eulerPolynomial₂ (T.map (· ^ 2))) = eulerPolynomial₂ (doubledMultiset (-1) T) := by
  induction T using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂, doubledMultiset]
  | cons a T ih =>
    have e1 : eulerPolynomial₂ ((a ::ₘ T).map (· ^ 2)) = (1 - C (a ^ 2) * X) * eulerPolynomial₂ (T.map (· ^ 2)) := by simp [eulerPolynomial₂]
    have e2 : eulerPolynomial₂ (doubledMultiset (-1) (a ::ₘ T)) = ((1 - C a * X) * (1 - C (-1 * a) * X)) * eulerPolynomial₂ (doubledMultiset (-1) T) := by
      simp [eulerPolynomial₂, doubledMultiset, Multiset.map_add, Multiset.prod_add]; ring
    rw [e1, map_mul, ih, e2]
    congr 1
    simp only [map_sub, map_one, map_mul, expand_C, expand_X, map_pow, map_neg]
    ring
theorem map_pow_dM (b : ℂ) (T : Multiset ℂ) (f : ℕ) : (doubledMultiset b T).map (· ^ f) = doubledMultiset (b ^ f) (T.map (· ^ f)) := by
  simp only [doubledMultiset, Multiset.map_add, Multiset.map_map, Function.comp_def, mul_pow]
section step
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem sgn (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} (hu : η.Unr v) {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) :
    (fd C.le w = 1 ∧ SplitIn C.le v ∧ (lch η v (SymplecticTransfer.unif v) : ℂ) = 1) ∨
    (fd C.le w = 2 ∧ ov C.le v = {w} ∧ (lch η v (SymplecticTransfer.unif v) : ℂ) = -1) := by
  by_cases sp : SplitIn C.le v
  · left
    refine ⟨fd_split AutomorphicTensorProduct.places C Nat.prime_two hw sp, sp, ?_⟩
    rw [(V4.triv_iff C v).2 sp]; simp
  · right
    obtain ⟨w', hw'⟩ := (AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v).2.2.1.1 sp
    have : w = w' := by
      have := BaseChangeAndInduction.mem_placesOver₆.2 hw
      rw [hw'] at this
      simpa using this
    subst this
    have un := (V4.unr_iff C v).1 hu
    have f2 : fd C.le w = 2 := by
      unfold UnrIn at un
      rw [setOf_placeUnder_eq_placesOver₂, hw', Finset.coe_singleton, finsum_mem_singleton, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at un
      exact un
    have a2 : (lch η v (SymplecticTransfer.unif v) : ℂ) ^ 2 = 1 := by
      have := (AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v).2.2.2.2.1
      have e2 : (η.loc v (SymplecticTransfer.unif v)) ^ 2 = 1 := by rw [← MonoidHom.pow_apply, this]; rfl
      show ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ 2 = 1
      rw [← Units.val_pow_eq_pow_val, e2]; rfl
    refine ⟨f2, hw', (sq_one a2).resolve_left fun e => sp ?_⟩
    exact (V4.triv_iff C v).1 (LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext hu (fun _ _ => rfl) (Units.ext (show ((lch η v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = _ from by simpa using e)))
theorem step (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} (hu : η.Unr v) (T : Multiset ℂ) :
    ∏ w ∈ ov C.le v, expand ℂ (fd C.le w) (eulerPolynomial₂ (T.map (· ^ fd C.le w))) = eulerPolynomial₂ (doubledMultiset (lch η v (SymplecticTransfer.unif v) : ℂ) T) := by
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ C.le v
  rcases sgn C hu hw with ⟨f1, sp, a⟩ | ⟨f2, o, a⟩
  · rw [a, eul_one, Finset.prod_congr rfl (g := fun _ => eulerPolynomial₂ T) fun w' h' => by
      rw [fd_split AutomorphicTensorProduct.places C Nat.prime_two (BaseChangeAndInduction.mem_placesOver₆.1 h') sp]; simp, Finset.prod_const,
      BaseChangeAndInduction.CompositumBaseChange.card_placesOver_of_split AutomorphicTensorProduct.places C Nat.prime_two sp]
  · rw [o, Finset.prod_singleton, f2, a, eul_neg]
theorem heckeCharCompNorm_unramified_and_value (C : CycExt k k' 2 s σ η) (χ : Hecke k) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) (hu : χ.Unr v) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ).Unr w ∧ (lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) w (SymplecticTransfer.unif w) : ℂ) = (lch χ v (SymplecticTransfer.unif v) : ℂ) ^ fd C.le w := by
  obtain ⟨z, hz⟩ := Ai.unr_nu (v := v) (χ := lch χ v) hu
  have e : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) w = nu (ptV k' w) z := by
    rw [localCharacter_nmH_eq_characterCompNorm hw, hz]
    exact ((AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v).2.2.2.2.2.1 w hw).2.2.1 z
  constructor
  · intro u hu'
    have := (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff (φ := lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) w)).1 ⟨z, e⟩ u
      (F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k' w) (k := 0) (by rw [neg_zero, zpow_zero]; exact hu')))
    exact this
  · have n1 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k' w) z
    have n2 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k v) z
    have q : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ fd C.le w := by rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w, hw]
    rw [e, hz]
    refine n1.trans (Eq.trans ?_ (congrArg (· ^ fd C.le w) n2.symm))
    show ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) = (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)) ^ fd C.le w
    rw [q]
    exact AutomorphicTensorProduct.cpow_pow (SymplecticTransfer.residueCard_pos₃ _) _ _
end step
section tower
variable {F : Fld} [NumberField F]
theorem prod_placesOver_trans {E K : Fld} [NumberField E] [NumberField K] (h : F ≤ E) (h' : E ≤ K) {M : Type} [CommMonoid M] (v : AutomorphicTensorProduct.Pl F) (g : AutomorphicTensorProduct.Pl K → M) :
    ∏ x ∈ ov (h.trans h') v, g x = ∏ w ∈ ov h v, ∏ x ∈ ov h' w, g x := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := ov (h.trans h') v) (t := ov h v) (g := und h') (fun x hx => BaseChangeAndInduction.mem_placesOver₆.2 (by
    rw [← BaseChangeAndInduction.placeUnder_trans₂ h h' x]; exact BaseChangeAndInduction.mem_placesOver₆.1 hx))]
  refine Finset.prod_congr rfl fun w hw => Finset.prod_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, BaseChangeAndInduction.mem_placesOver₆]
  constructor
  · exact fun a => a.2
  · exact fun a => ⟨by rw [BaseChangeAndInduction.placeUnder_trans₂ h h' x, a]; exact BaseChangeAndInduction.mem_placesOver₆.1 hw, a⟩
theorem tower_eul (Q : QuadraticTowerSquare F) {v : AutomorphicTensorProduct.Pl F} (u1 : Q.χ₁.Unr v) (u2 : Q.χ₂.Unr v) (T : Multiset ℂ) :
    ∏ x ∈ ov Q.le v, expand ℂ (fd Q.le x) (eulerPolynomial₂ (T.map (· ^ fd Q.le x))) = eulerPolynomial₂ (doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v T)) := by
  have e0 : ∀ w ∈ ov Q.C₁.le v, ∏ x ∈ ov Q.C₂.le w, expand ℂ (fd Q.le x) (eulerPolynomial₂ (T.map (· ^ fd Q.le x))) =
      expand ℂ (fd Q.C₁.le w) (eulerPolynomial₂ ((doubleByTwist Q.χ₂ v T).map (· ^ fd Q.C₁.le w))) := fun w hw => by
    have hw' := BaseChangeAndInduction.mem_placesOver₆.1 hw
    obtain ⟨n1, n2⟩ := heckeCharCompNorm_unramified_and_value Q.C₁ Q.χ₂ hw' u2
    have st := step Q.C₂ n1 (T.map (· ^ fd Q.C₁.le w))
    rw [n2] at st
    show _ = expand ℂ _ (eulerPolynomial₂ ((doubledMultiset _ T).map _))
    rw [map_pow_dM, ← st, map_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    have fx : fd Q.le x = fd Q.C₁.le w * fd Q.C₂.le x := by
      have := BaseChangeAndInduction.fd_trans Q.C₁.le Q.C₂.le x
      rw [BaseChangeAndInduction.mem_placesOver₆.1 hx] at this
      exact this
    rw [fx, expand_mul, Multiset.map_map]
    simp only [Function.comp_def, pow_mul]
  show ∏ x ∈ ov (Q.C₁.le.trans Q.C₂.le) v, _ = _
  rw [prod_placesOver_trans Q.C₁.le Q.C₂.le]
  exact (Finset.prod_congr rfl e0).trans (step Q.C₁ u1 _)
theorem pow_one_of (Q : QuadraticTowerSquare F) (q : ∀ a, Q.χ₂.χ a ^ 2 = 1) {v : AutomorphicTensorProduct.Pl F} (u1 : Q.χ₁.Unr v) (u2 : Q.χ₂.Unr v) {x : AutomorphicTensorProduct.Pl Q.k}
    (hx : und Q.le x = v) : (lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) ^ fd Q.le x = 1 ∧ (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ) ^ fd Q.le x = 1 := by
  have hw : und Q.C₁.le (und Q.C₂.le x) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le Q.C₂.le x]; exact hx
  have fx : fd Q.le x = fd Q.C₁.le (und Q.C₂.le x) * fd Q.C₂.le x := BaseChangeAndInduction.fd_trans Q.C₁.le Q.C₂.le x
  obtain ⟨n1, n2⟩ := heckeCharCompNorm_unramified_and_value Q.C₁ Q.χ₂ hw u2
  have b2 : (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ) ^ 2 = 1 :=
    loc_sq (fun a => by simpa using congrArg Units.val (q a)) v _
  rw [fx]
  rcases sgn Q.C₁ u1 hw with ⟨f1, -, a⟩ | ⟨f2, -, a⟩
  · rw [a, f1, one_mul, one_pow]
    refine ⟨rfl, ?_⟩
    rcases sgn Q.C₂ n1 rfl with ⟨g1, -, a'⟩ | ⟨g2, -, -⟩
    · rw [g1, pow_one]
      rw [n2, f1, pow_one] at a'
      exact a'
    · rw [g2]; exact b2
  · rw [a, f2, pow_mul, pow_mul, b2]
    simp
theorem sat_nz (I : In) {K : Fld} [NumberField K] (A : Isob K) : ∀ᶠ v in cofinite, ∀ a ∈ satI A v, a ≠ 0 := by
  filter_upwards [AutomorphicTensorProduct.sph_ev I A] with v hv a ha
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 ha
  obtain ⟨-, Z, e, -⟩ := (I.glob K _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (hv π hπ)
  rw [e] at m
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
  have : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  simp [Complex.cpow_eq_zero_iff, this]
theorem sat_four (I : In) (Q : QuadraticTowerSquare F) {A : Isob Q.k} {X : Isob F} {t : AutomorphicTensorProduct.Pl F → Multiset ℂ}
    (s1 : ∀ᶠ x in cofinite, satI A x = (t (und Q.le x)).map (· ^ fd Q.le x)) (wa : IsWeakAutomorphicInduction Q.le A X) :
    ∀ᶠ v in cofinite, satI X v = doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v (t v)) := by
  have ev := (eventually_iff_forall_placesOver (h := Q.le)).1 (s1.and (sat_nz I A))
  filter_upwards [wa, sat_nz I X, ev, LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₁, LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₂] with v w0 nX hv u1 u2
  obtain ⟨x, hx⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.le v
  have tz : ∀ a ∈ t v, a ≠ 0 := fun a ha e => by
    obtain ⟨f1, f2⟩ := hv x (BaseChangeAndInduction.mem_placesOver₆.2 hx)
    refine f2 0 ?_ rfl
    rw [f1, hx]
    refine Multiset.mem_map.2 ⟨a, ha, ?_⟩
    rw [e]; exact zero_pow (BaseChangeAndInduction.fd_pos Q.le x).ne'
  have dz : ∀ (c : ℂˣ) (T : Multiset ℂ), (∀ a ∈ T, a ≠ 0) → ∀ a ∈ T + T.map ((c : ℂ) * ·), a ≠ 0 := fun c T h a m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact h a m
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      exact mul_ne_zero c.ne_zero (h b hb)
  refine eq_of_eulerPoly_eq nX (dz _ _ (dz _ _ tz)) ?_
  refine (w0.trans (Ai.finprod_places_over_eq_prod (h := Q.le) v _)).trans ?_
  rw [← tower_eul Q u1 u2]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [(hv y hy).1, BaseChangeAndInduction.mem_placesOver₆.1 hy]
end tower
end TotallyRealFunctoriality
