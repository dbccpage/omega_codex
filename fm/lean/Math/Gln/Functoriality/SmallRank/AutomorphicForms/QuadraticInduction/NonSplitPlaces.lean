import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.QuadraticCharacterSign
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open Polynomial
variable {x y : Pt}
theorem cont_mul {φ φ' : Chr x} (h : Continuous φ) (h' : Continuous φ') : Continuous (φ * φ') :=
  (h.mul h').congr fun a => rfl
theorem residueCard_cpow_eq_pow {f : ℕ} (hq : SymplecticTransfer.qv y.v = SymplecticTransfer.qv x.v ^ f) (w : ℂ) :
    ((SymplecticTransfer.qv y.v : ℝ) : ℂ) ^ w = (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ w) ^ f := by
  have h0 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := qc_ne x
  have h1 : ((SymplecticTransfer.qv y.v : ℝ) : ℂ) ≠ 0 := qc_ne y
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_nat_mul, hq,
    ← Complex.ofReal_log (pow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le _), Real.log_pow,
    ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]
  push_cast; ring_nf
theorem evalq_characterLPolynomial_normPow (z s : ℂ) : evq x.v (Lc (nu x z)) s =
    1 - ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) * ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-s) := by
  rw [lc_unr ⟨z, rfl⟩]; simp [evq, nu_unif]
theorem evalAtResidueCard_one (s : ℂ) : evq x.v (1 : ℂ[X]) s = 1 := by simp [evq]
theorem pow_two_cases {η : Chr x} (h2 : η ^ 2 = 1) (i : ℕ) : η ^ i = 1 ∨ η ^ i = η := by
  rw [← Nat.mod_add_div i 2, pow_add η (i % 2) (2 * (i / 2)), pow_mul η 2 (i / 2), h2, one_pow (M := Chr x) (i / 2), mul_one (η ^ (i % 2))]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
  · exact Or.inl (pow_zero η)
  · exact Or.inr (pow_one η)
theorem characterLPolynomial_norm_nonSplit (N : Chr x →* Chr y) {η : Chr x} {f : ℕ} (hq : SymplecticTransfer.qv y.v = SymplecticTransfer.qv x.v ^ f)
    (h2 : η ^ 2 = 1) (h1 : η ≠ 1) (hηc : Continuous η)
    (hker : ∀ φ : Chr x, Continuous φ → (N φ = 1 ↔ ∃ i : ℕ, φ = η ^ i))
    (hnu : ∀ z, N (nu x z) = nu y z) (hf : Unr η → f = 2) (hf' : ¬ Unr η → f = 1)
    {φ : Chr x} (hφ : Continuous φ) (s : ℂ) :
    evq y.v (Lc (N φ)) s = evq x.v (Lc φ) s * evq x.v (Lc (φ * η)) s := by
  have hq0 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := qc_ne x
  have Nη : N η = 1 := (hker η hηc).2 ⟨1, (pow_one η).symm⟩
  have back : Unr (N φ) → Unr φ ∨ Unr (φ * η) := by
    rintro ⟨z, hz⟩
    obtain ⟨i, hi⟩ := (hker (φ * nu x (-z)) (cont_mul hφ (nu_cont _))).1 (by
      rw [map_mul, hz, hnu, ← nu_add, add_neg_cancel, nu_zero])
    have e : φ = η ^ i * nu x z := by
      rw [← hi, mul_assoc φ (nu x (-z)) (nu x z), ← nu_add, neg_add_cancel, nu_zero, mul_one φ]
    rcases pow_two_cases h2 i with e' | e'
    · left; rw [e, e', one_mul (nu x z)]; exact ⟨z, rfl⟩
    · right; rw [e, e', mul_comm η (nu x z), mul_assoc (nu x z) η η, ← sq η, h2, mul_one (nu x z)]; exact ⟨z, rfl⟩
  by_cases hu : Unr η
  · have f2 := hf hu
    obtain ⟨zη, hzη⟩ := hu
    have m1 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη) = -1 := by
      have e2 : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη)) ^ 2 = 1 := by
        have := congrArg (fun χ : Chr x => ((χ (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)) h2
        simpa [hzη, nu_unif] using this
      have e1 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη) ≠ 1 := fun e => h1 (hzη.trans (nu_eq_one.2 e))
      have : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη) - 1) * (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη) + 1) = 0 := by
        linear_combination e2
      rcases mul_eq_zero.1 this with e | e
      · exact absurd (sub_eq_zero.1 e) e1
      · linear_combination e
    by_cases hφu : Unr φ
    · obtain ⟨z, hz⟩ := hφu
      have e1 : N φ = nu y z := by rw [hz, hnu]
      have e2 : φ * η = nu x (z + zη) := by rw [hz, hzη, nu_add]
      have e3 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-(z + zη)) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) * ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-zη) := by
        rw [neg_add, Complex.cpow_add _ _ hq0]
      rw [e1, e2, hz, evalq_characterLPolynomial_normPow, evalq_characterLPolynomial_normPow, evalq_characterLPolynomial_normPow, residueCard_cpow_eq_pow hq, residueCard_cpow_eq_pow hq, f2, e3, m1]; ring
    · have h3 : ¬ Unr (φ * η) := fun ⟨z, hz⟩ => hφu ⟨z + zη, by
        rw [nu_add, ← hz, ← hzη, mul_assoc φ η η, ← sq η, h2, mul_one φ]⟩
      have h4 : ¬ Unr (N φ) := fun h => (back h).elim hφu h3
      rw [lc_ram h4, lc_ram hφu, lc_ram h3]; simp [evq]
  · have f1 := hf' hu
    by_cases hφu : Unr φ
    · obtain ⟨z, hz⟩ := hφu
      have h3 : ¬ Unr (φ * η) := fun h => hu (by
        have := unr_mul (unr_inv ⟨z, hz⟩) h
        rwa [inv_mul_cancel_left φ η] at this)
      rw [show N φ = nu y z by rw [hz, hnu], lc_ram h3, hz, evalq_characterLPolynomial_normPow, evalq_characterLPolynomial_normPow, evalAtResidueCard_one, mul_one,
        residueCard_cpow_eq_pow hq, residueCard_cpow_eq_pow hq, f1, pow_one, pow_one]
    · by_cases h3 : Unr (φ * η)
      · obtain ⟨z, hz⟩ := h3
        have e1 : N φ = nu y z := by
          have : N (φ * η) = N φ := by rw [map_mul, Nη, mul_one (N φ)]
          rw [← this, hz, hnu]
        rw [e1, lc_ram hφu, hz, evalq_characterLPolynomial_normPow, evalq_characterLPolynomial_normPow, evalAtResidueCard_one, one_mul, residueCard_cpow_eq_pow hq, residueCard_cpow_eq_pow hq, f1, pow_one, pow_one]
      · have h4 : ¬ Unr (N φ) := fun h => (back h).elim hφu h3
        rw [lc_ram h4, lc_ram hφu, lc_ram h3]; simp [evq]
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
section dat
variable (C : CycExt k k' 2 s σ η) (χ : Hecke k')
def dS (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Cl (ptV k v) :=
  if h : ∃ e, IsSplitCompletionIso (incl C.le) v w e then ch ((lch χ w).comp (Units.map h.choose.toRingHom.toMonoidHom)) else ch 1
def φN (v : AutomorphicTensorProduct.Pl k) : Chr (ptV k v) :=
  Classical.epsilon fun φ : Chr (ptV k v) => Continuous φ ∧ ∀ w ∈ ov C.le v, cN C.le w φ = lch χ w
def Dat (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v)) :=
  if SplitIn C.le v then (ov C.le v).val.map (dS C χ v) else {ch (φN C χ v), ch (φN C χ v * lch η v)}
def Bad (v : AutomorphicTensorProduct.Pl k) : Prop := ¬ SplitIn C.le v ∧ ∃ w ∈ ov C.le v, ¬ Unr (lch χ w)
end dat
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem cont_comp {x y : Pt} (e : y.K ≃+* x.K) (he : Continuous e) {φ : Chr x} (hφ : Continuous φ) :
    Continuous (φ.comp (Units.map e.toRingHom.toMonoidHom)) :=
  hφ.comp (Continuous.units_map _ he)
theorem exists_SplE_dS_eq_of_splitIn (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : SplitIn C.le v) (hw : w ∈ ov C.le v) :
    ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ dS C χ v w = ch ((lch χ w).comp (Units.map e.toRingHom.toMonoidHom)) := by
  have ex : ∃ e, IsSplitCompletionIso (incl C.le) v w e :=
    (((P k k' 2 s σ η C Nat.prime_two v).2.2.2.2.2.1 w (mem_placesOver₆.1 hw)).2.2.2 hv).2
  exact ⟨ex.choose, ex.choose_spec, dif_pos ex⟩
theorem splitDatum_eq_continuous_character (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : SplitIn C.le v) (hw : w ∈ ov C.le v) :
    ∃ φ : Chr (ptV k v), Continuous φ ∧ dS C χ v w = ch φ := by
  obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
  exact ⟨_, cont_comp e he.1 (continuous_heckeChar_localChar χ w), h⟩
section pl
theorem splitIn_iff_loc_eq_one (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : SplitIn C.le v ↔ η.loc v = 1 := (P k k' 2 s σ η C Nat.prime_two v).2.1
theorem not_splitIn_iff_exists_ov_eq_singleton (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : ¬ SplitIn C.le v ↔ ∃ w, ov C.le v = {w} := (P k k' 2 s σ η C Nat.prime_two v).2.2.1
theorem unramifiedIn_iff_conductor_eq_zero (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : UnrIn C.le v ↔ WeilDeligneTheory.cond (ptV k v) (η.loc v) = 0 := (P k k' 2 s σ η C Nat.prime_two v).2.2.2.1
theorem quadraticCharacter_loc_sq (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : η.loc v ^ 2 = 1 := (P k k' 2 s σ η C Nat.prime_two v).2.2.2.2.1
theorem quadratic_place_above_properties (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ fd C.le w ∧
    (∀ χ : Chr (ptV k v), Continuous χ → (cN C.le w χ = 1 ↔ ∃ i : ℕ, χ = η.loc v ^ i)) ∧
    (∀ z, cN C.le w (nu (ptV k v) z) = nu (ptV k' w) z) ∧
    (SplitIn C.le v → fd C.le w = 1 ∧ ∃ e, IsSplitCompletionIso (incl C.le) v w e) :=
  (P k k' 2 s σ η C Nat.prime_two v).2.2.2.2.2.1 w hw
end pl
theorem φN_spec (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} (hv : ¬ SplitIn C.le v) (hb : ¬ Bad C χ v) :
    Continuous (φN C χ v) ∧ ∀ w ∈ ov C.le v, cN C.le w (φN C χ v) = lch χ w := by
  refine Classical.epsilon_spec (p := fun φ : Chr (ptV k v) => Continuous φ ∧ ∀ w ∈ ov C.le v, cN C.le w φ = lch χ w) ?_
  obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
  have hu : Unr (lch χ w) := by
    by_contra h; exact hb ⟨hv, w, by rw [hw]; exact Finset.mem_singleton_self w, h⟩
  obtain ⟨z, hz⟩ := hu
  refine ⟨nu _ z, nu_cont z, fun w' hw' => ?_⟩
  rw [hw, Finset.mem_singleton] at hw'; subst hw'
  have hm : w' ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w'
  rw [hz]; exact (quadratic_place_above_properties P C (mem_placesOver₆.1 hm)).2.2.1 z
theorem generic_chr {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {φ : Chr x} (k : Continuous φ) : IsGenericClass ψ (ch φ) := by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  exact (generic_class_iff_generic (good_chr k)).2 (LocalCoefficients.PrincipalSeriesSegments.gen_seg G (LocalCoefficients.PrincipalSeriesSegments.seg_chr k Lc.RIso.refl))
theorem card_placesAbove_of_split (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) : (ov C.le v).card = 2 := by
  have e : ((ov C.le v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) = {w | und C.le w = v} := by
    ext w; simp [mem_placesOver₆]
  rw [← Set.ncard_coe_finset, e, hv, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two]
theorem datum_mem_continuous_character (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} (hb : ¬ Bad C χ v) :
    ∀ a ∈ Dat C χ v, ∃ φ : Chr (ptV k v), Continuous φ ∧ a = ch φ := by
  intro a ha
  unfold Dat at ha
  split_ifs at ha with hv
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨φ, hφ, e⟩ := splitDatum_eq_continuous_character (χ := χ) P hv hw
    exact ⟨φ, hφ, e⟩
  · have h1 := (φN_spec P hv hb).1
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, h1, rfl⟩
    · exact ⟨_, cont_mul h1 (Hecke.loc_cont η v), rfl⟩
theorem dat_card {v : AutomorphicTensorProduct.Pl k} : Multiset.card (Dat C χ v) = 2 := by
  unfold Dat; split_ifs with hv
  · rw [Multiset.card_map, Finset.card_val, card_placesAbove_of_split C hv]
  · rfl
theorem dat_gen (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} (hb : ¬ Bad C χ v) :
    (∀ a ∈ Dat C χ v, 0 < dm a ∧ IsGenericClass (ψv v) a) ∧ rk (Dat C χ v) = 2 := by
  have h1 : ∀ a ∈ Dat C χ v, dm a = 1 := fun a ha => by
    obtain ⟨φ, hφ, rfl⟩ := datum_mem_continuous_character P hb a ha; exact dim_charClass hφ
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := datum_mem_continuous_character P hb a ha
    exact ⟨by rw [dim_charClass hφ]; exact one_pos, generic_chr (WeilDeligneTheory.F.psi_good _) hφ⟩
  · rw [rk, Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, dat_card, smul_eq_mul, mul_one]
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem val_spl {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (hw : und h w = v)
    (x : (ptV k v).K) : Valued.v (e x) = Valued.v x := by
  obtain ⟨r, r0, hr⟩ := WeilDeligneTheory.F.Ex.val hs (placeUnder_eq_iff_comap₂.1 hw).symm
  obtain ⟨π, hπ⟩ := E.F.ex_pi (K := k') w
  obtain ⟨y, hy⟩ := e.surjective π.val
  have y0 : y ≠ 0 := fun h0 => π.ne_zero (by rw [← hy, h0]; exact map_zero e)
  have e1 : Valued.v (e y) = Valued.v y ^ r := hr y
  have e2 : Valued.v (e y) = WithZero.exp (-1) := by rw [hy]; exact (E.F.valued_eq_exp_neg_ord₂ π).trans (by rw [hπ])
  have e3 : Valued.v y = WithZero.exp (-E.F.od (Units.mk0 y y0)) := E.F.valued_eq_exp_neg_ord₂ (Units.mk0 y y0)
  rw [e2, e3, ← WithZero.exp_nsmul, WithZero.exp_inj] at e1
  have r1 : r = 1 := by
    have : (r : ℤ) * E.F.od (Units.mk0 y y0) = 1 := by simp at e1; linarith
    have := Int.eq_one_or_neg_one_of_mul_eq_one this
    omega
  have hx : Valued.v (e x) = Valued.v x ^ r := hr x
  rw [r1, pow_one] at hx; exact hx
theorem od_map_eq_of_SplE {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (hw : und h w = v)
    (b : (ptV k v).Kˣ) : E.F.od (Units.map e.toRingHom.toMonoidHom b) = E.F.od b := by
  exact E.F.ord_eq_iff_valued_eq.2 (by rw [Units.coe_map]; exact (val_spl hs hw b).trans (E.F.valued_eq_exp_neg_ord₂ b))
theorem nu_spl {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (hw : und h w = v)
    (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v) (z : ℂ) :
    (nu (ptV k' w) z).comp (Units.map e.toRingHom.toMonoidHom) = nu (ptV k v) z := by
  refine MonoidHom.ext fun a => Units.ext ?_
  have hq' : SymplecticTransfer.qv (ptV k' w).v = SymplecticTransfer.qv (ptV k v).v := hq
  rw [MonoidHom.comp_apply, nu_apply, nu_apply, od_map_eq_of_SplE hs hw, hq']
theorem unr_spl {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (hw : und h w = v)
    (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v) {φ : Chr (ptV k' w)} : Unr (φ.comp (Units.map e.toRingHom.toMonoidHom)) ↔ Unr φ := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, MonoidHom.ext fun a => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, Units.map e.toRingHom.toMonoidHom b = a :=
      ⟨Units.map e.symm.toRingHom.toMonoidHom a, Units.ext (by simp)⟩
    rw [← MonoidHom.comp_apply, hz, ← nu_spl hs hw hq z]; rfl
  · rintro ⟨z, rfl⟩; exact ⟨z, nu_spl hs hw hq z⟩
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [Fact CharCusp]
theorem localComponentClass_hecke₂ (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass χ.cusp v = ch (lch χ v) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep (χ.cusp.loc v) (LocalCoefficients.chr (ptV k v) (lch χ v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (χ.isLoc v))
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i
theorem supp_hecke (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : supp (localComponentClass χ.cusp v) = {ch (lch χ v)} := by
  rw [localComponentClass_hecke₂]; exact (cuspidal_charClass (continuous_heckeChar_localChar χ v)).supp
def gq {x : Pt} (a : Cl x) : ℂ :=
  if h : ∃ z, a = ch (nu x z) then ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-h.choose) else 0
theorem satakeValue_normPow {x : Pt} (z : ℂ) : gq (ch (nu x z)) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) := by
  have h : ∃ z', ch (nu x z) = ch (nu x z') := ⟨z, rfl⟩
  have e : nu x h.choose = nu x z := (charClass_injective h.choose_spec).symm
  simp only [gq, dif_pos h]
  calc ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-h.choose) = (nu x h.choose (SymplecticTransfer.unif x.v) : ℂ) := (nu_unif _).symm
    _ = (nu x z (SymplecticTransfer.unif x.v) : ℂ) := by rw [e]
    _ = _ := nu_unif z
theorem sat_hecke (G : Glob) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) {z : ℂ} (h : lch χ v = nu _ z) :
    (χ.cusp.loc v).Sph ∧ sat (χ.cusp.loc v) = {((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)} := by
  have hz := (G k 1 χ.cusp v one_pos).2.2.2.2.2.2.2.2.2.2.1
  have e : supp (localComponentClass χ.cusp v) = ({z} : Multiset ℂ).map fun z => ch (nu _ z) := by
    rw [supp_hecke, h]; rfl
  obtain ⟨s, e'⟩ := hz _ e (by simp)
  exact ⟨s, e'.trans (by simp)⟩
theorem sat_of_sph (G : Glob) (π : CF k) (v : AutomorphicTensorProduct.Pl k) (h : (π.f.loc v).Sph) :
    sat (π.f.loc v) = (supp (localComponentClass π.f v)).map gq := by
  have hs := (G k π.rk π.f v π.2).2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, Z, hZ, hp⟩ := hs h
  rw [hZ, hp, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [Function.comp_apply, satakeValue_normPow]; rfl
theorem satake_eq_map_support_of_spherical (G : Glob) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (h : SphI A v) : satI A v = (isobaricSupport A v).map gq := by
  rw [satI, isobaricSupport, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => sat_of_sph G π v (h π m)
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Polynomial
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem unr_of_hecke {K : Fld} [NumberField K] {ψ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (h : ψ.Unr v) :
    Unr (lch ψ v) := unr_iff.2 fun u hu => h u (by
  have := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV K v) u
  rw [F.mem_completionUnits_iff_ord.1 hu, neg_zero, zpow_zero] at this; exact this)
theorem nu_of_order_two {x : Pt} {η : Chr x} (hu : Unr η) (h2 : η ^ 2 = 1) (h1 : η ≠ 1) :
    ∃ z, η = nu x z ∧ ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = -1 := by
  obtain ⟨z, rfl⟩ := hu
  refine ⟨z, rfl, ?_⟩
  have e2 : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) ^ 2 = 1 := by
    have := congrArg (fun χ : Chr x => ((χ (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)) h2
    simpa [nu_unif] using this
  have e1 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) ≠ 1 := fun e => h1 (nu_eq_one.2 e)
  have : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) - 1) * (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) + 1) = 0 := by
    linear_combination e2
  rcases mul_eq_zero.1 this with e | e
  · exact absurd (sub_eq_zero.1 e) e1
  · linear_combination e
def Good (S : Finset (AutomorphicTensorProduct.Pl k)) (v : AutomorphicTensorProduct.Pl k) : Prop :=
  v ∉ S ∧ (∀ w ∈ ov C.le v, χ.Unr w) ∧ η.Unr v
theorem good_ae (C : CycExt k k' 2 s σ η) (χ : Hecke k') (S : Finset (AutomorphicTensorProduct.Pl k)) :
    ∀ᶠ v in cofinite, Good (C := C) (χ := χ) S v := by
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem, eventually_iff_forall_placesOver.1 (eta_unr_ae χ), eta_unr_ae η] with v h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem eulerPolynomial_singleton (a : ℂ) : eulerPolynomial₂ {a} = 1 - Polynomial.C a * X := by simp [eulerPolynomial₂]
theorem eulerPolynomial_pair (a b : ℂ) : eulerPolynomial₂ {a, b} = (1 - Polynomial.C a * X) * (1 - Polynomial.C b * X) := by
  simp [eulerPolynomial₂, Multiset.insert_eq_cons]
theorem satake_isobaric_singleton₃ (π : CF k') (w : AutomorphicTensorProduct.Pl k') : satI {π} w = sat (π.f.loc w) := by simp [satI]
theorem support_isobaric_singleton₂ (π : CF k') (w : AutomorphicTensorProduct.Pl k') : isobaricSupport {π} w = supp (localComponentClass π.f w) := by simp [isobaricSupport]
theorem bind_support_of_characters {x : Pt} {D : Multiset (Cl x)} (h : ∀ a ∈ D, ∃ φ : Chr x, Continuous φ ∧ a = ch φ) :
    D.bind supp = D := by
  calc D.bind supp = D.bind (fun a => ({a} : Multiset (Cl x))) := Multiset.bind_congr fun a ha => by
        obtain ⟨φ, hφ, rfl⟩ := h a ha; exact (cuspidal_charClass hφ).supp
    _ = D := by rw [Multiset.bind_singleton, Multiset.map_id']
theorem finprod_placesAbove (v : AutomorphicTensorProduct.Pl k) (f : AutomorphicTensorProduct.Pl k' → ℂ[X]) :
    (∏ᶠ (w : AutomorphicTensorProduct.Pl k') (_ : und C.le w = v), f w) = ∏ w ∈ ov C.le v, f w := by
  rw [← finprod_mem_coe_finset]
  refine finprod_congr fun w => ?_
  rw [Finset.mem_coe, mem_placesOver₆]

theorem isWeakInduction_of_support_eq (P : AutomorphicTensorProduct.Places) (G : Glob) (S : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ v, Bad C χ v → v ∈ S) (A : Isob k)
    (hA : ∀ v ∉ S, isobaricSupport A v = (Dat C χ v).bind supp ∧ (UnrS (Dat C χ v) → SphI A v)) :
    IsWeakAutomorphicInduction C.le {cf χ.cusp one_pos} A := by
  filter_upwards [good_ae C χ S] with v ⟨hvS, hχ, hη⟩
  have hb : ¬ Bad C χ v := fun h => hvS (hS v h)
  obtain ⟨hsup, hsph⟩ := hA v hvS
  rw [bind_support_of_characters (datum_mem_continuous_character P hb)] at hsup
  rw [finprod_placesAbove (C := C)]
  have zw : ∀ w ∈ ov C.le v, ∃ z, lch χ w = nu _ z := fun w hw => unr_of_hecke (hχ w hw)
  choose! Z hZ using zw
  have rhs : ∀ w ∈ ov C.le v, eulerPolynomial₂ (satI {cf χ.cusp one_pos} w) = 1 - Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-Z w)) * X := fun w hw => by
    rw [satake_isobaric_singleton₃, (sat_hecke G χ w (hZ w hw)).2, eulerPolynomial_singleton]
  by_cases hv : SplitIn C.le v
  · have dS_nu : ∀ w ∈ ov C.le v, dS C χ v w = ch (nu _ (Z w)) := fun w hw => by
      obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
      have hw' := mem_placesOver₆.1 hw
      obtain ⟨hq, -, -, hsp⟩ := quadratic_place_above_properties P C hw'
      have hq1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by rw [hq, (hsp hv).1, pow_one]
      rw [h, hZ w hw, nu_spl he hw' hq1]
    have hD : Dat C χ v = (ov C.le v).val.map fun w => ch (nu _ (Z w)) := by
      rw [Dat, if_pos hv]; exact Multiset.map_congr rfl dS_nu
    have hs := hsph (by rw [hD]; intro a ha; obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 ha; exact ⟨_, rfl⟩)
    rw [satake_eq_map_support_of_spherical G A v hs, hsup, hD, Multiset.map_map, eulerPolynomial₂, Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun w hw => ?_
    obtain ⟨hq, -, -, hsp⟩ := quadratic_place_above_properties P C (mem_placesOver₆.1 hw)
    have hq1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by rw [hq, (hsp hv).1, pow_one]
    simp only [Function.comp_apply, satakeValue_normPow]
    rw [rhs w hw, (hsp hv).1, Polynomial.expand_one, hq1]; rfl
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    have hw' := mem_placesOver₆.1 wm
    obtain ⟨hq, hker, hnu, -⟩ := quadratic_place_above_properties P C hw'
    have η1 : lch η v ≠ 1 := fun e => hv ((splitIn_iff_loc_eq_one P C v).2 e)
    obtain ⟨zη, hzη, mη⟩ := nu_of_order_two (unr_of_hecke hη) (quadraticCharacter_loc_sq P C v) η1
    have f2 : fd C.le w = 2 := by
      have hu : UnrIn C.le v := (unramifiedIn_iff_conductor_eq_zero P C v).2 ((ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)).2 fun u hu => by
        show lch η v u = 1
        rw [hzη]; exact nu_unit zη hu)
      have e : ({w' | und C.le w' = v} : Set (AutomorphicTensorProduct.Pl k')) = ↑({w} : Finset (AutomorphicTensorProduct.Pl k')) := by
        ext w'; simp only [Set.mem_setOf_eq, Finset.coe_singleton, Set.mem_singleton_iff, ← mem_placesOver₆, hw,
          Finset.mem_singleton]
      have := hu
      rw [UnrIn, e, finsum_mem_coe_finset, Finset.sum_singleton, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at this
      exact this
    obtain ⟨hφc, hφN⟩ := φN_spec (χ := χ) P hv hb
    have hN : cN C.le w (φN C χ v) = nu _ (Z w) := (hφN w wm).trans (hZ w wm)
    obtain ⟨i, hi0⟩ := (hker (φN C χ v * nu _ (-Z w)) (cont_mul hφc (nu_cont _))).1 (by
      rw [compNorm_mul₂, hN, hnu, ← nu_add, add_neg_cancel, nu_zero])
    have hi : φN C χ v * nu _ (-Z w) = lch η v ^ i := hi0
    have hφ : φN C χ v = lch η v ^ i * nu _ (Z w) := by
      rw [← hi, mul_assoc (φN C χ v) (nu _ (-Z w)) (nu _ (Z w)), ← nu_add, neg_add_cancel, nu_zero, mul_one (φN C χ v)]
    set a := ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-Z w)
    have qZ : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-Z w) = a ^ 2 := by
      have := residueCard_cpow_eq_pow (x := ptV k v) (y := ptV k' w) (f := fd C.le w) hq (-Z w); rw [f2] at this; exact this
    have key : ∃ b c : ℂ, Dat C χ v = {ch (nu _ b), ch (nu _ c)} ∧
        ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-b) * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-c) = -a ^ 2 ∧
        ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-b) + ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-c) = 0 := by
      have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := qc_ne (ptV k v)
      have ez : ∀ x y : ℂ, ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(x + y)) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-x) * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-y) :=
        fun x y => by rw [neg_add, Complex.cpow_add _ _ q0]
      rcases pow_two_cases (show lch η v ^ 2 = 1 from quadraticCharacter_loc_sq P C v) i with e | e
      · refine ⟨Z w, Z w + zη, ?_, ?_, ?_⟩
        · rw [Dat, if_neg hv, hφ, e, one_mul (nu _ (Z w)), hzη, ← nu_add]
        · rw [ez]; change a * (a * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη)) = _; rw [show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) = -1 from mη]; ring
        · rw [ez]; change a + a * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) = _; rw [show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) = -1 from mη]; ring
      · refine ⟨zη + Z w, Z w, ?_, ?_, ?_⟩
        · have c1 : lch η v * nu _ (Z w) = nu _ (zη + Z w) := by rw [hzη, ← nu_add]
          have c2 : lch η v * nu _ (Z w) * lch η v = nu _ (Z w) := by
            rw [mul_comm (lch η v) (nu _ (Z w)), mul_assoc (nu _ (Z w)) (lch η v) (lch η v), ← sq (lch η v),
              show lch η v ^ 2 = 1 from quadraticCharacter_loc_sq P C v, mul_one (nu _ (Z w))]
          rw [Dat, if_neg hv, hφ, e, c2, c1]
        · rw [ez]; change ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) * a * a = _; rw [show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) = -1 from mη]; ring
        · rw [ez]; change ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) * a + a = _; rw [show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-zη) = -1 from mη]; ring
    obtain ⟨b, c, hD, h1, h2⟩ := key
    have hs := hsph (by rw [hD]; intro x hx; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩)
    rw [satake_eq_map_support_of_spherical G A v hs, hsup, hD, hw, Finset.prod_singleton, rhs w wm, f2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, satakeValue_normPow]
    rw [← Multiset.insert_eq_cons, eulerPolynomial_pair]
    change (1 - Polynomial.C (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-b)) * X) * (1 - Polynomial.C (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-c)) * X) =
      Polynomial.expand ℂ 2 (1 - Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-Z w)) * X)
    rw [qZ]
    simp only [map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X]
    have hc : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-c) = -((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-b) := by linear_combination h2
    rw [hc] at h1 ⊢
    have hb2 : a ^ 2 = (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-b)) ^ 2 := by linear_combination h1
    rw [hb2]; simp only [map_neg, map_pow]; ring
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso)
section pull
variable {x y : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]
def pR' (f : y.K →+* x.K) (ρ : Rp (GLv ι x.v)) : Rp (GLv ι y.v) := ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map f)⟩
theorem pR'_iso (f : y.K →+* x.K) {ρ ρ' : Rp (GLv ι x.v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep (pR' f ρ) (pR' f ρ') :=
  let ⟨e, he⟩ := h; ⟨e, fun _ y => he _ y⟩
theorem pullback_reindex_iso (f : y.K →+* x.K) {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (pR' f (reidx e ρ)) (reidx e (pR' f ρ)) := ⟨LinearEquiv.refl ℂ _, fun g u => rfl⟩
theorem pull_cl' (f : y.K →+* x.K) (ρ : Rp (GLv ι x.v)) : pull f (cl ρ) = cl (pR' f ρ) := by
  show cl (pR' f (cl ρ).out.2) = _
  obtain ⟨e, he⟩ := cl_eq.1 (cl_out (cl ρ))
  exact cl_eq.2 ⟨e, tr (sy (pullback_reindex_iso f e _)) (pR'_iso f he)⟩
theorem pull_ch_eq_ch_comp (c : y.K ≃+* x.K) (χ : Chr x) :
    pull c.toRingHom (ch χ) = ch (χ.comp (Units.map c.toRingHom.toMonoidHom)) := by
  show pull c.toRingHom (cl (LocalCoefficients.chr x χ)) = cl (LocalCoefficients.chr y (χ.comp (Units.map c.toRingHom.toMonoidHom)))
  rw [pull_cl']
  refine cl_eq.2 ⟨Equiv.refl _, tr (reidx_perm_iso _ _) ⟨LinearEquiv.refl ℂ _, fun g u => ?_⟩⟩
  have hd : GeneralLinearGroup.det (GeneralLinearGroup.map c.toRingHom g) =
      Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g) := Units.ext (AutomorphicRepresentationsGL.Ld.gm_det g)
  show ((LocalCoefficients.chr x χ).π (GeneralLinearGroup.map c.toRingHom g)) u = ((LocalCoefficients.chr y _).π g) u
  simp only [LocalCoefficients.chr, twC, MonoidHom.comp_apply]
  change ((χ (GeneralLinearGroup.det (GeneralLinearGroup.map c.toRingHom g)) : ℂ) • (AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)).π _) u =
    ((χ (Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g)) : ℂ) • (AutomorphicRepresentationsGL.triv (GLv (Fin 1) y.v)).π g) u
  rw [hd]; rfl
end pull
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem not_completion_equiv_of_nonSplit (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : ¬ SplitIn C.le v) (hw : und C.le w = v)
    {e : (ptV k v).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) v w e) : False := by
  have hd := AutomorphicTensorProduct.local_degree_eq_index_ker C Nat.prime_two v w hw e.toRingHom he
  have h1 : (letI := e.toRingHom.toAlgebra; Module.finrank (ptV k v).K (ptV k' w).K) = 1 := by
    letI := e.toRingHom.toAlgebra
    have l : (ptV k v).K ≃ₗ[(ptV k v).K] (ptV k' w).K :=
      LinearEquiv.ofBijective (Algebra.linearMap (ptV k v).K (ptV k' w).K) e.bijective
    rw [← l.finrank_eq, Module.finrank_self]
  rw [h1] at hd
  have htop := Subgroup.index_eq_one.1 hd.symm
  exact hv ((splitIn_iff_loc_eq_one P C v).2 (MonoidHom.ext fun b => by
    have : b ∈ (η.loc v).ker := htop ▸ Subgroup.mem_top b
    exact this))
theorem sum_single {α β : Type*} [DecidableEq α] (t : Finset α) (f : α → β) :
    ∑ a ∈ t, ({f a} : Multiset β) = t.val.map f := by
  rw [Finset.sum_eq_multiset_sum, show (fun a => ({f a} : Multiset β)) = (fun b => {b}) ∘ f from rfl, ← Multiset.map_map,
    Multiset.sum_map_singleton]
theorem exactInductionAtSplit_of_support_eq [Fact CharCusp] (P : AutomorphicTensorProduct.Places) (S : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ v ∈ S, ¬ SplitIn C.le v) (A : Isob k)
    (hA : ∀ v ∉ S, isobaricSupport A v = (Dat C χ v).bind supp ∧ (UnrS (Dat C χ v) → SphI A v)) :
    ExactInductionAtSplit C.le {cf χ.cusp one_pos} A := by
  intro v p hp
  by_cases hv : SplitIn C.le v
  · have hvS : v ∉ S := fun m => hS v m hv
    have hb : ¬ Bad C χ v := fun h => h.1 hv
    rw [(hA v hvS).1, bind_support_of_characters (datum_mem_continuous_character P hb), Dat, if_pos hv]
    simp only [support_isobaric_singleton₂]
    rw [Finset.sum_congr rfl fun w _ => by
      rw [show supp (localComponentClass (cf χ.cusp one_pos).f w) = {ch (lch χ w)} from supp_hecke χ w, Multiset.map_singleton], sum_single]
    refine Multiset.map_congr rfl fun w hw => ?_
    obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
    obtain ⟨e', he', h'⟩ := hp w hw
    have ee : e'.toRingHom = e.toRingHom := WeilDeligneTheory.F.Ex.uniq he' he
    rw [h, h', ee, pull_ch_eq_ch_comp]
  · exfalso
    obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    obtain ⟨e, he, -⟩ := hp w wm
    exact not_completion_equiv_of_nonSplit (C := C) P hv (mem_placesOver₆.1 wm) he
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
