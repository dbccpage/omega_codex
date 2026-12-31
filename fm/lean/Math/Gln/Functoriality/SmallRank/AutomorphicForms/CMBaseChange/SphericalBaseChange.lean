import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SplitPlaceInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K}
theorem exists_exponents_satake_support {E : Fld} [NumberField E] (B : Isob E) (u : AutomorphicTensorProduct.Pl E) (P : ℂ → Prop)
    (hB : ∀ π ∈ B, ∃ Z : Multiset ℂ, sat (π.f.loc u) = Z.map (fun z => (SymplecticTransfer.qv u : ℂ) ^ (-z)) ∧
      supp (localComponentClass π.f u) = Z.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, P z) :
    ∃ Z : Multiset ℂ, satI B u = Z.map (fun z => (SymplecticTransfer.qv u : ℂ) ^ (-z)) ∧
      isobaricSupport B u = Z.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, P z := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, by simp [satI], by simp [isobaricSupport], by simp⟩
  | cons π B ih =>
    obtain ⟨Z, a, b, c⟩ := ih fun p m => hB p (Multiset.mem_cons_of_mem m)
    obtain ⟨Z', a', b', c'⟩ := hB π (Multiset.mem_cons_self _ _)
    have e1 : satI (π ::ₘ B) u = sat (π.f.loc u) + satI B u := Multiset.cons_bind _ _ _
    have e2 : isobaricSupport (π ::ₘ B) u = supp (localComponentClass π.f u) + isobaricSupport B u := Multiset.cons_bind _ _ _
    refine ⟨Z' + Z, ?_, ?_, fun z m => ?_⟩
    · rw [e1, a, a', Multiset.map_add]
    · rw [e2, b, b', Multiset.map_add]
    · rcases Multiset.mem_add.1 m with m | m
      · exact c' z m
      · exact c z m
theorem exists_multiset_eq_map_of_mem_map {α β : Type*} (f : β → α) (Z : Multiset β) (M : Multiset α) (hM : ∀ a ∈ M, a ∈ Z.map f) :
    ∃ Z' : Multiset β, M = Z'.map f ∧ ∀ z ∈ Z', z ∈ Z := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a M ih =>
    obtain ⟨Z', e, c⟩ := ih fun b m => hM b (Multiset.mem_cons_of_mem m)
    obtain ⟨z, m, rfl⟩ := Multiset.mem_map.1 (hM a (Multiset.mem_cons_self _ _))
    refine ⟨z ::ₘ Z', by simp [e], fun y my => ?_⟩
    rcases Multiset.mem_cons.1 my with rfl | my
    · exact m
    · exact c y my
theorem unitary_spherical_exponent_re_lt_half (I : In) (π : CF k) (u : π.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (s : (π.f.loc v).Sph) :
    ∃ Z : Multiset ℂ, sat (π.f.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
      supp (localComponentClass π.f v) = Z.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := by
  have G := I.glob k π.rk π.f v π.2
  obtain ⟨Z, a, b⟩ := (G.2.2.2.2.2.2.2.2.2.1 s).2
  refine ⟨Z, a, b, fun z m => ?_⟩
  have E := ((I.exp k π.rk π.f v π.2 u).1 s).1 ((SymplecticTransfer.qv v : ℂ) ^ (-z)) (by rw [a]; exact Multiset.mem_map_of_mem _ m)
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : 0 < SymplecticTransfer.qv v := by linarith
  have n1 : ‖(SymplecticTransfer.qv v : ℂ) ^ (-z)‖ = SymplecticTransfer.qv v ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re]
  have n2 : ‖((SymplecticTransfer.qv v : ℂ) ^ (-z))⁻¹‖ = SymplecticTransfer.qv v ^ z.re := by
    rw [norm_inv, n1, Real.rpow_neg q0.le, inv_inv]
  have sq : ∀ t : ℝ, (SymplecticTransfer.qv v ^ t) ^ 2 < SymplecticTransfer.qv v → 2 * t < 1 := fun t l => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le] at l
    have := (Real.rpow_lt_rpow_left_iff q1).1 (l.trans_eq (Real.rpow_one _).symm)
    push_cast at this
    linarith
  have a1 := sq _ (n1 ▸ E.1)
  have a2 := sq _ (n2 ▸ E.2)
  rw [abs_lt]
  constructor <;> linarith
theorem resC_multiset_sum₂ {α : Type*} (H : Subgroup G) (s : G) (M : Multiset α) (f : α → G → ℂ) :
    restrictConjCharacter H s (M.map f).sum = (M.map fun a => restrictConjCharacter H s (f a)).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    funext g
    by_cases hg : g ∈ H
    · simp [restrictConjCharacter_of_mem hg]
    · simp [restrictConjCharacter_of_not_mem hg]
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]
    funext g
    by_cases hg : g ∈ H
    · simp [restrictConjCharacter_of_mem hg]
    · simp [restrictConjCharacter_of_not_mem hg]
theorem baseChange_spherical_satake_pow (H : Hy) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
    (m : w ∈ ov h v) (B : BCw A A' v w) (s : SphI A v) :
    SphI A' w ∧ satI A' w = (satI A v).map (· ^ fd h w) := by
  obtain ⟨Z, a, b, c⟩ := exists_exponents_satake_support A v (fun z => |z.re| < 1 / 2) fun π m => unitary_spherical_exponent_re_lt_half H.I π (uA π m) v (s π m)
  have hwv : und h w = v := AutomorphicTensorProduct.mem_placesOver₅.1 m
  obtain ⟨t, ht⟩ := H.Z (ptV K w)
  obtain ⟨t', ht'⟩ := H.Z (ptV k v)
  have e1 : wV A v = (Z.map fun z => chQ (ptV k v) (nu _ z)).sum := by
    rw [wV_eq_Wc_supI H, b, continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => continuous_galois_character_reciprocity.wc_ch_eq_chQ H.Z ht' (nu_cont z))
  have e2 : wV A' w = continuous_galois_character_reciprocity.SupportCharacterSum (ptV K w) (Z.map fun z => ch (nu _ z)) := by
    have B' : wV A' w = restrictConjCharacter (ptV K w).W (sw v w) (wV A v) := B
    rw [B', e1, resC_multiset_sum₂, continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
    rw [mg.resC_chQ (pointOver_placeConjugator m)]
    have := BaseChangeAndInduction.characterCompNorm_nu (h := h) (w := w) hwv z
    simp only [Function.comp_apply]
    rw [continuous_galois_character_reciprocity.wc_ch_eq_chQ H.Z ht (nu_cont z)]
    exact congrArg _ this
  have e3 : isobaricSupport A' w = Z.map fun z => ch (nu _ z) :=
    weilCharacter_injective H.A H.Z (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob A' w) (fun a m => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      exact cuspidal_charClass (nu_cont z)) ((wV_eq_Wc_supI H A' w).symm.trans e2)
  have each : ∀ π ∈ A', (π.f.loc w).Sph ∧ ∃ Z' : Multiset ℂ, sat (π.f.loc w) = Z'.map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧
      supp (localComponentClass π.f w) = Z'.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z', True := fun π hπ => by
    obtain ⟨Z', e, r⟩ := exists_multiset_eq_map_of_mem_map (fun z => (ch (nu (ptV K w) z) : Cl (ptV K w))) Z (supp (localComponentClass π.f w)) fun x hx => by
      rw [← e3]
      exact Multiset.mem_bind.2 ⟨π, hπ, hx⟩
    have G := (H.I.glob K π.rk π.f w π.2).2.2.2.2.2.2.2.2.2.2.1 Z' e fun z mz z' mz' => by
      have b1 := abs_lt.1 (c z (r z mz))
      have b2 := abs_lt.1 (c z' (r z' mz'))
      rw [Complex.sub_re, abs_lt]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    exact ⟨G.1, Z', G.2, e, fun _ _ => trivial⟩
  refine ⟨fun π m => (each π m).1, ?_⟩
  obtain ⟨Z₂, a₂, b₂, -⟩ := exists_exponents_satake_support A' w (fun _ => True) fun π m => (each π m).2
  have e4 : Z₂.map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) = Z.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) :=
    BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (x := ptV K w) (b₂.symm.trans e3)
  rw [a₂, e4, a, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, hwv, BaseChangeAndInduction.Ai.cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ v), Complex.cpow_nat_mul]
theorem exB (H : LocalLanglandsInputs₂) (X : WeakBaseChangeExactness) : ExB := fun k _ _ b K _ _ h A A' uA uA' W => by
  have x := X k b K h A A' uA uA' W
  exact ⟨exact_baseChange_of_restriction (hy_of_LH H) H.rt x.2, fun w s => baseChange_spherical_satake_pow (hy_of_LH H) uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl) (x.2 _ w (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) s⟩
end CMBaseChange
