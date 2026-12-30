import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k : Fld} [NumberField k] (η1 η2 : Hecke k)
def hk (g : G4) : Hecke k := (η1.pow (g.1.val : ℤ)).mul (η2.pow (g.2.val : ℤ))
def biquadraticTwistAction (g : G4) (x : CF k) : CF k := cf (x.f.tw (hk η1 η2 g)) x.2
theorem heckeCharProduct_val (g : G4) (x) : ((hk η1 η2 g).χ x : ℂ) = (η1.χ x : ℂ) ^ g.1.val * (η2.χ x : ℂ) ^ g.2.val := by
  show (((η1.pow (g.1.val : ℤ)).χ * (η2.pow (g.2.val : ℤ)).χ) x : ℂ) = _
  rw [MonoidHom.mul_apply, Units.val_mul, hecke_val_pow, hecke_val_pow]
theorem pow_mod2 {ε : ℂ} (h : ε ^ 2 = 1) (n : ℕ) : ε ^ n = ε ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, h, one_pow, mul_one]
theorem heckeCharProduct_loc (g : G4) (v : AutomorphicTensorProduct.Pl k) (x) : ((hk η1 η2 g).loc v x : ℂ) =
    (η1.loc v x : ℂ) ^ g.1.val * (η2.loc v x : ℂ) ^ g.2.val := by
  rw [Hecke.loc_apply, heckeCharProduct_val, Hecke.loc_apply, Hecke.loc_apply]
variable {η1 η2} (h1 : ∀ x, (η1.χ x : ℂ) ^ 2 = 1) (h2 : ∀ x, (η2.χ x : ℂ) ^ 2 = 1)
include h1 h2
theorem heckeCharProduct_mul (g h : G4) : (hk η1 η2 g).mul (hk η1 η2 h) = hk η1 η2 (g + h) := Hecke.ext' fun x => by
  show (((hk η1 η2 g).χ * (hk η1 η2 h).χ) x : ℂ) = _
  rw [MonoidHom.mul_apply, Units.val_mul, heckeCharProduct_val, heckeCharProduct_val, heckeCharProduct_val, Prod.fst_add, Prod.snd_add, ZMod.val_add,
    ZMod.val_add, ← pow_mod2 (h1 x), ← pow_mod2 (h2 x)]
  ring
omit h1 h2 in
theorem biquadraticTwistAction_zero (x : CF k) : biquadraticTwistAction η1 η2 0 x = x := by
  show cf (x.f.tw (hk η1 η2 0)) x.2 = x
  rw [PotentialAutomorphyCyclicTowers.tw_one]; · rfl
  intro y; apply Units.ext; rw [heckeCharProduct_val]; simp
theorem biquadraticTwistAction_add (g h : G4) (x : CF k) : biquadraticTwistAction η1 η2 h (biquadraticTwistAction η1 η2 g x) = biquadraticTwistAction η1 η2 (g + h) x := by
  show cf ((x.f.tw (hk η1 η2 g)).tw (hk η1 η2 h)) x.2 = cf (x.f.tw (hk η1 η2 (g + h))) x.2
  rw [PotentialAutomorphyCyclicTowers.tw_tw, heckeCharProduct_mul h1 h2]
omit h1 h2 in
theorem biquadraticTwistAction_injective (g : G4) : Function.Injective (biquadraticTwistAction η1 η2 g) := by
  rintro ⟨⟨n, π⟩, h⟩ ⟨⟨n', π'⟩, h'⟩ e
  obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val e)
  have := tw_inj _ (eq_of_heq e2)
  subst this; rfl
theorem norm_heckeCharProduct_eq_one (g : G4) (x) : ‖((hk η1 η2 g).χ x : ℂ)‖ = 1 := by
  rw [heckeCharProduct_val, norm_mul, norm_pow, norm_pow, eta_norm two_pos h1, eta_norm two_pos h2, one_pow, one_pow, one_mul]
theorem biquadraticTwistAction_unitary (g : G4) {x : CF k} (u : x.f.Unitary) : (biquadraticTwistAction η1 η2 g x).f.Unitary :=
  u.tw (hecke_cusp_unitary_of_norm_eq_one (norm_heckeCharProduct_eq_one h1 h2 g))
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k : Fld} [NumberField k] {η1 η2 : Hecke k}
variable (η1 η2) in
def WW (Y : Isob k) : Isob k := (OrbitSum₃ (biquadraticTwistAction η1 η2) Y).map UnitarityOfLifts.D
theorem isobaricSatake_add₄ (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := by
  simp [satI, Multiset.add_bind]
theorem satake_finset_sum (s : Finset G4) (F : G4 → Isob k) (v : AutomorphicTensorProduct.Pl k) :
    satI (∑ g ∈ s, F g) v = ∑ g ∈ s, satI (F g) v := by
  induction s using Finset.induction_on with
  | empty => simp [satI]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, isobaricSatake_add₄, ih]
theorem NN_eq (X Y : Isob k) : NN (biquadraticTwistAction η1 η2) X Y = UnitarityOfLifts.N X (WW η1 η2 Y) := by
  rw [WW, UnitarityOfLifts.N_dual]; unfold NN OrbitSum₃
  exact (multisetInner_sum_right _ _ _).symm
theorem card_filter_sum {I J : Type} [Fintype I] [Fintype J] (P : I ⊕ J → Prop) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun i => P (Sum.inl i)).card +
      (Finset.univ.filter fun j => P (Sum.inr j)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]
variable (h1 : ∀ x, (η1.χ x : ℂ) ^ 2 = 1) (h2 : ∀ x, (η2.χ x : ℂ) ^ 2 = 1)
include h1 h2
theorem unitary_twistOrbitDuals {Y : Isob k} (uY : AutomorphicTensorProduct.Unit Y) : AutomorphicTensorProduct.Unit (WW η1 η2 Y) := fun π hπ => by
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hπ
  obtain ⟨g, -, hg⟩ := Multiset.mem_sum.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hg
  exact (biquadraticTwistAction_unitary h1 h2 g (uY y hy)).dual
theorem eventually_isobaricSatake_twistOrbitDuals (hG : Glob) (hE : LocalExponentBounds) {Y : Isob k} (uY : AutomorphicTensorProduct.Unit Y) : ∀ᶠ v in cofinite,
    satI (WW η1 η2 Y) v = ∑ g : G4, ((satI Y v).map (· * ((hk η1 η2 g).loc v (SymplecticTransfer.unif v) : ℂ))).map (·⁻¹) := by
  have ev : ∀ᶠ v in cofinite, ∀ y ∈ Y.toFinset, ∀ g : G4, (y.f.loc v).Sph ∧ ((y.f.tw (hk η1 η2 g)).loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun y _ => Filter.eventually_all.2 fun g =>
      (UnitarityOfLifts.glob_sph hG y).and (UnitarityOfLifts.glob_sph hG (biquadraticTwistAction η1 η2 g y))
  filter_upwards [ev] with v hv
  unfold WW OrbitSum₃
  rw [show (∑ g : G4, Y.map (biquadraticTwistAction η1 η2 g)).map UnitarityOfLifts.D = ∑ g : G4, (Y.map (biquadraticTwistAction η1 η2 g)).map UnitarityOfLifts.D from
    map_sum (Multiset.mapAddMonoidHom UnitarityOfLifts.D) _ _, satake_finset_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold satI
  rw [Multiset.map_map, Multiset.bind_map, Multiset.map_bind, Multiset.map_bind]
  refine Multiset.bind_congr fun y hy => ?_
  have hs := hv y (Multiset.mem_toFinset.2 hy) g
  have u := uY y hy
  show sat ((y.f.tw (hk η1 η2 g)).dual.loc v) = _
  rw [(UnitarityOfLifts.sat_dual hG hE (y.f.tw (hk η1 η2 g)) y.2 (biquadraticTwistAction_unitary h1 h2 g u) v hs.2).2,
    SupportCharacterSeparation.sat_tw hG y.f y.2 (hk η1 η2 g) hs.1 hs.2]
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
def RR (ε1 ε2 : ℂ) (S : Multiset ℂ) : Multiset ℂ := ∑ g : G4, (S.map (· * (ε1 ^ g.1.val * ε2 ^ g.2.val))).map (·⁻¹)
def tm (S : Multiset ℂ) (c : ℂ) : Multiset ℂ := (S.map (· * c)).map (·⁻¹)
theorem twistedInverse_one_eq_map_inv (S : Multiset ℂ) : tm S 1 = S.map (·⁻¹) := by simp [tm]
theorem tm_neg_one_eq_map_inv_neg (S : Multiset ℂ) : tm S (-1) = (S.map (·⁻¹)).map Neg.neg := by
  simp [tm, Multiset.map_map, inv_neg]
theorem sum_kleinFour {M : Type} [AddCommMonoid M] (f : G4 → M) :
    ∑ g : G4, f g = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  show ∑ a : Fin 2, ∑ b : Fin 2, f (a, b) = _
  simp only [Fin.sum_univ_two]; rfl
theorem RR_eq_two_smul_of_signs_ne_one {ε1 ε2 : ℂ} (e1 : ε1 = 1 ∨ ε1 = -1) (e2 : ε2 = 1 ∨ ε2 = -1) (h : ¬ (ε1 = 1 ∧ ε2 = 1))
    (S : Multiset ℂ) : RR ε1 ε2 S = 2 • (S.map (·⁻¹) + (S.map (·⁻¹)).map Neg.neg) := by
  have e : RR ε1 ε2 S = tm S 1 + tm S ε2 + (tm S ε1 + tm S (ε1 * ε2)) := by
    unfold RR tm; rw [sum_kleinFour]
    simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one]
  rw [e]
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ h
  · rw [one_mul, twistedInverse_one_eq_map_inv, tm_neg_one_eq_map_inv_neg]; abel
  · rw [mul_one, twistedInverse_one_eq_map_inv, tm_neg_one_eq_map_inv_neg]; abel
  · rw [show (-1 : ℂ) * -1 = 1 by ring, twistedInverse_one_eq_map_inv, tm_neg_one_eq_map_inv_neg]; abel
theorem four_eq {ε1 ε2 : ℂ} (e1 : ε1 = 1 ∨ ε1 = -1) (e2 : ε2 = 1 ∨ ε2 = -1) {SX SY T : Multiset ℂ}
    (hX : (ε1 = 1 → SX = T) ∧ SX.map (· ^ 2) = T.map (· ^ 2)) (hY : (ε2 = 1 → SY = T) ∧ SY.map (· ^ 2) = T.map (· ^ 2)) :
    eulerPolynomial₂ (tens SX (RR ε1 ε2 SX)) * eulerPolynomial₂ (tens SY (RR ε1 ε2 SY)) =
      eulerPolynomial₂ (tens SX (RR ε1 ε2 SY)) * eulerPolynomial₂ (tens SY (RR ε1 ε2 SX)) := by
  by_cases h : ε1 = 1 ∧ ε2 = 1
  · rw [hX.1 h.1, hY.1 h.2]
  · simp only [RR_eq_two_smul_of_signs_ne_one e1 e2 h, tens_nsmul]
    have key : ∀ S S' : Multiset ℂ, S.map (· ^ 2) = T.map (· ^ 2) → S'.map (· ^ 2) = T.map (· ^ 2) →
        tens S (S'.map (·⁻¹) + (S'.map (·⁻¹)).map Neg.neg) = tens T (T.map (·⁻¹) + (T.map (·⁻¹)).map Neg.neg) :=
      fun S S' hS hS' => tensor_add_map_neg_eq_of_sq hS (by rw [sq_inv, sq_inv, hS'])
    rw [key SX SX hX.2 hX.2, key SY SY hY.2 hY.2, key SX SY hX.2 hY.2, key SY SX hY.2 hX.2]
theorem fam_card' {k : Fld} [NumberField k] (X Y : Isob k) (hX hY) [DecidablePred fun i => (UnitarityOfLifts.fam X Y hX hY i).Pole] :
    (Finset.univ.filter fun i => (UnitarityOfLifts.fam X Y hX hY i).Pole).card = UnitarityOfLifts.N X Y := by
  convert UnitarityOfLifts.fam_card X Y hX hY
theorem sq_one {ε : ℂ} (h : ε ^ 2 = 1) : ε = 1 ∨ ε = -1 := by
  have : ε * ε = 1 := by rw [← sq]; exact h
  exact mul_self_eq_one_iff.1 this
variable {k : Fld} [NumberField k] {η1 η2 : Hecke k}
theorem loc_sq {η : Hecke k} (h : ∀ x, (η.χ x : ℂ) ^ 2 = 1) (v : AutomorphicTensorProduct.Pl k) (x) : (η.loc v x : ℂ) ^ 2 = 1 := by
  rw [Hecke.loc_apply]; exact h _
variable (h1 : ∀ x, (η1.χ x : ℂ) ^ 2 = 1) (h2 : ∀ x, (η2.χ x : ℂ) ^ 2 = 1)
include h1 h2
theorem Gs_twist_action_eq_of_satake (hPX : PoleOrderAtOneComparison) (hG : Glob) (hE : LocalExponentBounds) {X Y : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y)
    (t : AutomorphicTensorProduct.Pl k → Multiset ℂ)
    (hX : ∀ᶠ v in cofinite, ((η1.loc v (SymplecticTransfer.unif v) : ℂ) = 1 → satI X v = t v) ∧ (satI X v).map (· ^ 2) = (t v).map (· ^ 2))
    (hY : ∀ᶠ v in cofinite, ((η2.loc v (SymplecticTransfer.unif v) : ℂ) = 1 → satI Y v = t v) ∧ (satI Y v).map (· ^ 2) = (t v).map (· ^ 2)) :
    OrbitSum₃ (biquadraticTwistAction η1 η2) X = OrbitSum₃ (biquadraticTwistAction η1 η2) Y := by
  refine orbitSum_eq_of_inner _ (biquadraticTwistAction_add h1 h2) (biquadraticTwistAction_injective) ?_
  rw [NN_eq, NN_eq, NN_eq, NN_eq]
  have wX := unitary_twistOrbitDuals h1 h2 uX
  have wY := unitary_twistOrbitDuals h1 h2 uY
  let p := Sum.elim (UnitarityOfLifts.fam X _ uX wX) (UnitarityOfLifts.fam Y _ uY wY)
  let q := Sum.elim (UnitarityOfLifts.fam X _ uX wY) (UnitarityOfLifts.fam Y _ uY wX)
  have H : (Finset.univ.filter fun i => (p i).Pole).card = (Finset.univ.filter fun j => (q j).Pole).card :=
    hPX k _ _ p q (by
    filter_upwards [hX, hY, eventually_isobaricSatake_twistOrbitDuals h1 h2 hG hE uX, eventually_isobaricSatake_twistOrbitDuals h1 h2 hG hE uY] with v hx hy sx sy
    simp only [p, q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, UnitarityOfLifts.fam_eul, sx, sy]
    have c : ∀ g : G4, ((hk η1 η2 g).loc v (SymplecticTransfer.unif v) : ℂ) =
        (η1.loc v (SymplecticTransfer.unif v) : ℂ) ^ g.1.val * (η2.loc v (SymplecticTransfer.unif v) : ℂ) ^ g.2.val := fun g => heckeCharProduct_loc η1 η2 g v _
    simp only [c]
    exact four_eq (sq_one (loc_sq h1 v _)) (sq_one (loc_sq h2 v _)) hx hy)
  rw [card_filter_sum, card_filter_sum] at H
  have c1 : (Finset.univ.filter fun i => (p (Sum.inl i)).Pole).card = UnitarityOfLifts.N X (WW η1 η2 X) := by
    exact UnitarityOfLifts.fam_card X _ uX wX
  have c2 : (Finset.univ.filter fun i => (p (Sum.inr i)).Pole).card = UnitarityOfLifts.N Y (WW η1 η2 Y) := by
    exact UnitarityOfLifts.fam_card Y _ uY wY
  have c3 : (Finset.univ.filter fun i => (q (Sum.inl i)).Pole).card = UnitarityOfLifts.N X (WW η1 η2 Y) := by
    exact UnitarityOfLifts.fam_card X _ uX wY
  have c4 : (Finset.univ.filter fun i => (q (Sum.inr i)).Pole).card = UnitarityOfLifts.N Y (WW η1 η2 X) := by
    exact UnitarityOfLifts.fam_card Y _ uY wX
  omega
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp dm)
theorem satake_conj_loc (hG : Glob) (hE : LocalExponentBounds) {K : Fld} [NumberField K] (σ : K ≃+* K) {n : ℕ} (π : Cusp K (Fin n))
    (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K) (hs : (π.loc v).Sph) :
    sat ((π.cj σ).loc (plE σ v)) = sat (π.loc v) := by
  obtain ⟨Z, h1, h2, h3⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half hG hE π hn hu v hs
  have gl := hG K n π v hn
  have e1 : localComponentClass (π.cj σ) (plE σ v) = pull (completionTransportEquiv σ v).toRingHom (localComponentClass π v) :=
    (gl.2.2.2.2.2.2.2.2.1 σ).2 _ _ ⟨continuous_completionTransportEquiv v, fun a => completionTransportEquiv_toV v a⟩
  let c : (ptV K (plE σ v)).K ≃+* (ptV K v).K := completionTransportEquiv σ v
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨norm_completionTransportEquiv v, (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have dm0 : 0 < dm (localComponentClass π v) := by rw [gl.2.2.2.1]; exact hn
  have e2 : supp (localComponentClass (π.cj σ) (plE σ v)) = Z.map fun z => ch (nu _ z) := by
    have sp1 := supp_pull (x := ptV K v) (y := ptV K (plE σ v)) (c := c) tp dm0
    rw [e1]; refine sp1.trans ?_
    rw [h2, Multiset.map_map]; refine Multiset.map_congr rfl fun z _ => ?_
    show pull c.toRingHom (ch (nu _ z)) = ch (nu _ z)
    rw [pull_character_class, nu_pull tp]
  have gl' := hG K n (π.cj σ) (plE σ v) hn
  have sp : ∀ z ∈ Z, ∀ z' ∈ Z, |(z - z').re| < 1 := fun z hz z' hz' =>
    UnitarityOfLifts.spread Z h3 id (fun _ _ => Or.inl rfl) z (by simpa using hz) z' (by simpa using hz')
  obtain ⟨-, hsat⟩ := gl'.2.2.2.2.2.2.2.2.2.2.1 Z e2 sp
  rw [hsat, h1, show SymplecticTransfer.qv (plE σ v) = SymplecticTransfer.qv v from (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm]
theorem below_eq_placeEquiv₂ {K : Fld} [NumberField K] (σ : K ≃+* K) (v : AutomorphicTensorProduct.Pl K) : below σ.toRingHom v = plE σ v :=
  below_eq.2 (Ideal.ext fun a => (over_placeTransport σ v a))
theorem absNorm_placeEquiv₃ {K : Fld} [NumberField K] (σ : K ≃+* K) (v : AutomorphicTensorProduct.Pl K) :
    Ideal.absNorm (plE σ v).asIdeal = Ideal.absNorm v.asIdeal := by
  have := Over.residue_card_eq_of_over (over_placeTransport σ v)
  unfold SymplecticTransfer.qv at this
  exact_mod_cast this.symm
variable {k k1 : Fld} [NumberField k] [NumberField k1] {d : ℕ} {s : G} {σ : k1 ≃+* k1} {η : Hecke k}
theorem placeUnder_placeEquiv (C : CycExt k k1 d s σ η) (v : AutomorphicTensorProduct.Pl k1) : und C.le (plE σ v) = und C.le v := by
  rw [← below_eq_placeEquiv₂, placeUnder_below_generator C]
theorem residueDegree_placeEquiv (C : CycExt k k1 d s σ η) (v : AutomorphicTensorProduct.Pl k1) : fd C.le (plE σ v) = fd C.le v := by
  unfold fd; rw [placeUnder_placeEquiv C, absNorm_placeEquiv₃]
theorem gal_stab (hS : UnitaryIsobaricStrongMultiplicityOne) (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k1 d s σ η) {A1 : Isob k1} (uA1 : AutomorphicTensorProduct.Unit A1)
    (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (sat1 : ∀ᶠ w in cofinite, satI A1 w = (t (und C.le w)).map (· ^ fd C.le w)) :
    cjI σ A1 = A1 := by
  refine hS k1 _ _ (unitary_isobaricConj₃ σ uA1) uA1 ?_
  have ev1 : ∀ᶠ v in cofinite, ∀ π ∈ A1.toFinset, (π.f.loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun π _ => UnitarityOfLifts.glob_sph hG π
  have ev3 := (plE σ).injective.tendsto_cofinite.eventually sat1
  have key : ∀ᶠ v in cofinite, satI (cjI σ A1) (plE σ v) = satI A1 (plE σ v) := by
    filter_upwards [ev1, sat1, ev3] with v h1 h2 h3
    rw [h3, placeUnder_placeEquiv C, residueDegree_placeEquiv C, ← h2]
    unfold satI cjI
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun π hπ =>
      satake_conj_loc hG hE σ π.f π.2 (uA1 π hπ) v (h1 π (Multiset.mem_toFinset.2 hπ))
  have := (plE σ).symm.injective.tendsto_cofinite.eventually key
  simpa using this
end BaseChangeAndInduction.TwistActionPoleCount
end
end
