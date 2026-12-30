import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.AuxiliaryCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.GroupRingCancellation

def tz {α : Type} : Multiset α →+ (α →₀ ℤ) where
  toFun m := (m.map fun a => Finsupp.single a (1:ℤ)).sum
  map_zero' := by simp
  map_add' a b := by simp

lemma tz_cons_eq_single_add {α : Type} (a : α) (m : Multiset α) : tz (a ::ₘ m) = Finsupp.single a 1 + tz m := by
  change ((a ::ₘ m).map fun a => Finsupp.single a (1:ℤ)).sum = _ + (m.map fun a => Finsupp.single a (1:ℤ)).sum
  simp

lemma multisetToFinsuppInt_apply {α : Type} (m : Multiset α) (x : α) : tz m x = (m.count x : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [tz_cons_eq_single_add, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = x
    · subst h; simp; ring
    · simp [h, Ne.symm h]

lemma multisetToFinsuppInt_inj {α : Type} {a b : Multiset α} (h : tz a = tz b) : a = b := by
  ext x
  have := DFunLike.congr_fun h x
  simpa [multisetToFinsuppInt_apply] using this

lemma exists_tz_eq_of_nonneg {α : Type} (f : α →₀ ℤ) (h : ∀ x, 0 ≤ f x) : ∃ m, tz m = f := by
  refine ⟨Finsupp.toMultiset (f.mapRange Int.toNat rfl), ?_⟩
  ext x
  rw [multisetToFinsuppInt_apply, Finsupp.count_toMultiset, Finsupp.mapRange_apply]
  exact Int.toNat_of_nonneg (h x)

lemma exists_eq_tz_sub_tz {α : Type} (f : α →₀ ℤ) : ∃ a b, f = tz a - tz b := by
  refine ⟨Finsupp.toMultiset (f.mapRange Int.toNat rfl),
    Finsupp.toMultiset ((-f).mapRange Int.toNat rfl), ?_⟩
  ext x
  simp only [Finsupp.coe_sub, Pi.sub_apply, multisetToFinsuppInt_apply, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
    Finsupp.coe_neg, Pi.neg_apply]
  omega

abbrev B := MonoidAlgebra ℤ ℂ

def sg : ℂ →* B where
  toFun c := MonoidAlgebra.single c 1
  map_one' := rfl
  map_mul' a b := by simp [MonoidAlgebra.single_mul_single]

def tb : Multiset ℂ →+ B where
  toFun m := MonoidAlgebra.ofCoeff (tz m)
  map_zero' := by simp
  map_add' a b := by simp [MonoidAlgebra.ofCoeff_add]

lemma coeff_tb_eq_count (m : Multiset ℂ) (x : ℂ) : (tb m).coeff x = (m.count x : ℤ) := multisetToFinsuppInt_apply m x

lemma multisetToGroupRing_inj {a b : Multiset ℂ} (h : tb a = tb b) : a = b :=
  multisetToFinsuppInt_inj (MonoidAlgebra.ofCoeff_injective h)

lemma tb_cons_eq_sg_add (a : ℂ) (m : Multiset ℂ) : tb (a ::ₘ m) = sg a + tb m := by
  change MonoidAlgebra.ofCoeff (tz _) = _
  rw [tz_cons_eq_single_add, MonoidAlgebra.ofCoeff_add]
  rfl

lemma sg_mul_tb_eq_tb_map (c : ℂ) (m : Multiset ℂ) : sg c * tb m = tb (m.map (c * ·)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [tb_cons_eq_sg_add, Multiset.map_cons, tb_cons_eq_sg_add, mul_add, ih, map_mul]

lemma coeff_single_mul₂ {c : ℂ} (hc : c ≠ 0) (v : B) (y : ℂ) : (sg c * v).coeff y = v.coeff (c⁻¹ * y) := by
  have := MonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := v) (m := c) (m₁ := y) (r := (1:ℤ)) (c⁻¹ * y)
    (fun m' _ => by
      constructor
      · rintro rfl; field_simp
      · rintro rfl; field_simp)
  simpa [sg] using this

lemma eq_zero_of_one_sub_single_mul_eq_zero (ζ : ℂˣ) (v : B) (h0 : v.coeff 0 = 0) (hN : v.coeff.support.card < orderOf ζ)
    (h : (1 - sg ζ) * v = 0) : v = 0 := by
  have e : sg ζ * v = v := by linear_combination -h
  have hz : (ζ : ℂ) ≠ 0 := ζ.ne_zero
  by_contra hv
  have hv' : v.coeff ≠ 0 := fun h' => hv (MonoidAlgebra.coeff_eq_zero.1 h')
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hv'
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact (Finsupp.mem_support_iff.1 hx) h0
  have step : ∀ y, v.coeff ((ζ : ℂ) * y) = v.coeff y := fun y => by
    conv_lhs => rw [← e]
    rw [coeff_single_mul₂ hz, inv_mul_cancel_left₀ hz]
  have inv : ∀ k : ℕ, v.coeff (((ζ ^ k : ℂˣ) : ℂ) * x) = v.coeff x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Units.val_mul, mul_assoc, step, ih]
  have hc : (Finset.range (orderOf ζ)).card ≤ v.coeff.support.card := by
    refine Finset.card_le_card_of_injOn (fun k => ((ζ ^ k : ℂˣ) : ℂ) * x) ?_ ?_
    · intro k _
      have : v.coeff (((ζ ^ k : ℂˣ) : ℂ) * x) ≠ 0 := by rw [inv]; exact Finsupp.mem_support_iff.1 hx
      exact Finsupp.mem_support_iff.2 this
    · intro a ha b hb hab
      have h1 : ((ζ ^ a : ℂˣ) : ℂ) = ((ζ ^ b : ℂˣ) : ℂ) := mul_right_cancel₀ hx0 hab
      exact pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb) (Units.ext h1)
  rw [Finset.card_range] at hc
  omega

lemma step1 {c : ℂ} (hc : c ≠ 0) (v : B) : ((1 - sg c) * v).coeff 0 = 0 ∧
    ((1 - sg c) * v).coeff.support.card ≤ 2 * v.coeff.support.card := by
  have e : ∀ y, ((1 - sg c) * v).coeff y = v.coeff y - v.coeff (c⁻¹ * y) := fun y => by
    rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_single_mul₂ hc]
  refine ⟨by rw [e]; simp, ?_⟩
  have hs : ((1 - sg c) * v).coeff.support ⊆ v.coeff.support ∪ v.coeff.support.image (c * ·) := by
    intro y hy
    rw [Finsupp.mem_support_iff, e] at hy
    by_cases h : v.coeff y = 0
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨c⁻¹ * y, ?_, by field_simp⟩)
      rw [Finsupp.mem_support_iff]
      intro h'
      exact hy (by rw [h, h']; simp)
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h)
  calc _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by have := Finset.card_image_le (s := v.coeff.support) (f := (c * ·)); omega

lemma aux {ι : Type} (s : Finset ι) (ζ : ι → ℂˣ) (u : B) (h0 : u.coeff 0 = 0) :
    ((∏ i ∈ s, (1 - sg (ζ i))) * u).coeff 0 = 0 ∧
    ((∏ i ∈ s, (1 - sg (ζ i))) * u).coeff.support.card ≤ 2 ^ s.card * u.coeff.support.card := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, Finset.card_insert_of_notMem ha]
    have := step1 (ζ a).ne_zero ((∏ i ∈ s, (1 - sg (ζ i))) * u)
    refine ⟨this.1, this.2.trans ?_⟩
    rw [pow_succ, mul_comm _ 2, mul_assoc]
    omega

lemma eq_zero_of_prod_one_sub_mul_eq_zero {ι : Type} (s : Finset ι) (ζ : ι → ℂˣ) (u : B) (h0 : u.coeff 0 = 0)
    (hN : ∀ i ∈ s, 2 ^ s.card * u.coeff.support.card < orderOf (ζ i))
    (h : (∏ i ∈ s, (1 - sg (ζ i))) * u = 0) : u = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc] at h
    rw [Finset.card_insert_of_notMem ha] at hN
    have hp : 2 ^ s.card * u.coeff.support.card ≤ 2 ^ (s.card + 1) * u.coeff.support.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hv := eq_zero_of_one_sub_single_mul_eq_zero (ζ a) _ (aux s ζ u h0).1
      (lt_of_le_of_lt ((aux s ζ u h0).2.trans hp) (hN a (Finset.mem_insert_self _ _))) h
    exact ih (fun i hi => lt_of_le_of_lt hp (hN i (Finset.mem_insert_of_mem hi))) hv

lemma lag {R ι : Type} [CommRing R] (s : Finset ι) (l : ι → R) (x : R) :
    ∏ i ∈ s, (x - l i) = ∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card • ((∏ i ∈ J, l i) * x ^ (s.card - J.card)) := by
  have := Finset.prod_add (fun i => - l i) (fun _ => x) s
  simp only [neg_add_eq_sub] at this
  rw [this]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.prod_neg, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hJ)]
  simp [zsmul_eq_mul, mul_assoc]

lemma sum_powerset_eq_prod_one_sub_mul {R ι : Type} [CommRing R] [Fintype ι] (i₀ : ι) (l y : ι → R) (b : R) (hb : b * l i₀ = 1) :
    ∑ J ∈ (Finset.univ.erase i₀).powerset, (-1 : ℤ) ^ J.card •
      ((∏ i ∈ J, l i) * b ^ (Finset.univ.erase i₀).card *
        ∑ i, l i ^ ((Finset.univ.erase i₀).card - J.card) * y i) =
    (∏ j ∈ Finset.univ.erase i₀, (1 - l j * b)) * y i₀ := by
  set s := Finset.univ.erase i₀ with hs
  have h1 : ∀ i, b ^ s.card * (∏ j ∈ s, (l i - l j)) * y i =
      ∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card • ((∏ i ∈ J, l i) * b ^ s.card * (l i ^ (s.card - J.card) * y i)) := by
    intro i
    rw [lag, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [zsmul_eq_mul]
    ring
  have h2 : ∑ i, b ^ s.card * (∏ j ∈ s, (l i - l j)) * y i =
      (∏ j ∈ s, (1 - l j * b)) * y i₀ := by
    rw [Finset.sum_eq_single i₀]
    · congr 1
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      linear_combination hb
    · intro i _ hi
      rw [Finset.prod_eq_zero (i := i) (by simp [hs, hi]) (sub_self _)]
      simp
    · simp
  rw [← h2, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.smul_sum, Finset.mul_sum]

end SolubleTowers.GroupRingCancellation
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.GroupRingCancellation

def act {Ψ 𝒞 : Type} [CommGroup Ψ] [MulAction Ψ 𝒞] (χ : Ψ) : (𝒞 →₀ ℤ) →+ (𝒞 →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (χ • ·)

section
variable {Ψ 𝒞 : Type} [CommGroup Ψ] [MulAction Ψ 𝒞]

lemma act_single (χ : Ψ) (ρ : 𝒞) (n : ℤ) : act χ (Finsupp.single ρ n) = Finsupp.single (χ • ρ) n := by
  simp [act, Finsupp.mapDomain_single]

lemma act_one (f : 𝒞 →₀ ℤ) : act (1 : Ψ) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single ρ n => rw [act_single, one_smul]

lemma act_mul (a b : Ψ) (f : 𝒞 →₀ ℤ) : act (a * b) f = act a (act b f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single ρ n => rw [act_single, act_single, act_single, mul_smul]

lemma act_multisetToFinsuppInt (χ : Ψ) (M : Multiset 𝒞) : act χ (tz M) = tz (M.map (χ • ·)) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [tz_cons_eq_single_add, Multiset.map_cons, tz_cons_eq_single_add, map_add, ih, act_single]
end

structure SeparationHypotheses₂ (Ψ Ψ' 𝒞 W I : Type) [CommGroup Ψ] [CommGroup Ψ'] [MulAction Ψ 𝒞] [Fintype I] where
  lam : I → Ψ' →* Ψ
  Un : W → Subgroup Ψ
  U : W → Subgroup Ψ'
  val : W → Ψ →* ℂˣ
  Sp : W → 𝒞 → Prop
  ev : W → 𝒞 → Multiset ℂ
  Y : I → W → Multiset ℂ
  S : Ψ' → Multiset 𝒞
  h1 : ∀ w ψ i, ψ ∈ U w → lam i ψ ∈ Un w
  h2 : ∀ ψ, ∀ᶠ w in cofinite, ψ ∈ U w
  h3 : ∀ ρ, ∀ᶠ w in cofinite, Sp w ρ
  h4 : ∀ w ρ χ, Sp w ρ → (Sp w (χ • ρ) ↔ χ ∈ Un w) ∧
    (χ ∈ Un w → ev w (χ • ρ) = (ev w ρ).map ((val w χ : ℂ) * ·))
  h5 : ∀ w ρ, Sp w ρ → 0 ∉ ev w ρ
  h6 : ∀ i w, 0 ∉ Y i w
  h7 : ∀ A B : Multiset 𝒞, (∀ᶠ w in cofinite, A.bind (ev w) = B.bind (ev w)) → A = B
  h8 : ∀ ψ w, ψ ∈ U w → (∀ ρ ∈ S ψ, Sp w ρ) ∧
    (S ψ).bind (ev w) = ∑ i, (Y i w).map ((val w (lam i ψ) : ℂ) * ·)
  h9 : ∀ i₀ (T : Finset W), ∃ w₀ ∉ T, ∃ ψ, (∀ w ∈ T, ψ ∈ U w) ∧
    ∀ J : Finset I, J.Nonempty → i₀ ∉ J → ∏ i ∈ J, (lam i ψ / lam i₀ ψ) ∉ Un w₀
  h10 : ∀ i₀ w w₀ (N : ℕ), ∃ ψ ∈ U w ⊓ U w₀, ∀ i, i ≠ i₀ → N < orderOf (val w (lam i ψ / lam i₀ ψ))

namespace SeparationHypotheses₂
variable {Ψ Ψ' 𝒞 W I : Type} [CommGroup Ψ] [CommGroup Ψ'] [MulAction Ψ 𝒞] [Fintype I]
  (d : SeparationHypotheses₂ Ψ Ψ' 𝒞 W I)

def fl (w : W) : (𝒞 →₀ ℤ) →+ (𝒞 →₀ ℤ) := Finsupp.filterAddHom (d.Sp w)

lemma sphericalPart_apply (w : W) (f : 𝒞 →₀ ℤ) : d.fl w f = f.filter (d.Sp w) := rfl

def e (w : W) : (𝒞 →₀ ℤ) →+ B := Finsupp.liftAddHom fun ρ => zmultiplesHom B (tb (d.ev w ρ))

def sv (w : W) : Ψ →* B := sg.comp ((Units.coeHom ℂ).comp (d.val w))

lemma sv_eq_sg_val (w : W) (χ : Ψ) : d.sv w χ = sg (d.val w χ : ℂ) := rfl

lemma tb_map_val_mul_eq_sv_mul (w : W) (χ : Ψ) (m : Multiset ℂ) :
    tb (m.map ((d.val w χ : ℂ) * ·)) = d.sv w χ * tb m := (sg_mul_tb_eq_tb_map _ _).symm

lemma e_single (w : W) (ρ : 𝒞) (n : ℤ) : d.e w (Finsupp.single ρ n) = n • tb (d.ev w ρ) := by
  simp [e]

lemma eval_ofMultiset (w : W) (M : Multiset 𝒞) : d.e w (tz M) = tb (M.bind (d.ev w)) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [tz_cons_eq_single_add, map_add, ih, e_single, Multiset.cons_bind, map_add, one_smul]

def sph (w : W) (f : 𝒞 →₀ ℤ) : Prop := d.fl w f = f

lemma sphericalPart_eq_self_of_spherical {w : W} {f : 𝒞 →₀ ℤ} (h : d.sph w f) : d.fl w f = f := h

lemma sph_iff {w : W} {f : 𝒞 →₀ ℤ} : d.sph w f ↔ ∀ x, f x ≠ 0 → d.Sp w x :=
  Finsupp.filter_eq_self_iff _ _

lemma spherical_sphericalPart (w : W) (f : 𝒞 →₀ ℤ) : d.sph w (d.fl w f) := by
  rw [sph_iff]
  intro x hx
  by_contra h
  exact hx (Finsupp.filter_apply_neg _ _ h)

lemma spherical_ofMultiset_iff {w : W} {M : Multiset 𝒞} : d.sph w (tz M) ↔ ∀ ρ ∈ M, d.Sp w ρ := by
  rw [sph_iff]
  simp only [multisetToFinsuppInt_apply, ne_eq, Nat.cast_eq_zero, Multiset.count_eq_zero, not_not]

lemma sph_sum {w : W} {ι : Type} (s : Finset ι) (g : ι → 𝒞 →₀ ℤ) (h : ∀ i ∈ s, d.sph w (g i)) :
    d.sph w (∑ i ∈ s, g i) := by
  unfold sph
  rw [map_sum]
  exact Finset.sum_congr rfl h

lemma sph_zsmul {w : W} (n : ℤ) {f : 𝒞 →₀ ℤ} (h : d.sph w f) : d.sph w (n • f) := by
  unfold sph at *
  rw [map_zsmul, h]

lemma spherical_smul_iff {w : W} {χ : Ψ} (h : χ ∈ d.Un w) (ρ : 𝒞) : d.Sp w (χ • ρ) ↔ d.Sp w ρ := by
  constructor
  · intro hs
    have := ((d.h4 w (χ • ρ) χ⁻¹ hs).1).2 (inv_mem h)
    rwa [inv_smul_smul] at this
  · intro hs
    exact ((d.h4 w ρ χ hs).1).2 h

lemma fl_act_comm_of_mem {w : W} {χ : Ψ} (h : χ ∈ d.Un w) (f : 𝒞 →₀ ℤ) :
    d.fl w (act χ f) = act χ (d.fl w f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single ρ n =>
    rw [act_single, sphericalPart_apply, sphericalPart_apply]
    by_cases hs : d.Sp w ρ
    · rw [Finsupp.filter_single_of_pos _ hs, Finsupp.filter_single_of_pos _ ((d.spherical_smul_iff h ρ).2 hs),
        act_single]
    · rw [Finsupp.filter_single_of_neg _ hs,
        Finsupp.filter_single_of_neg _ (fun h' => hs ((d.spherical_smul_iff h ρ).1 h')), map_zero]

lemma sph_act {w : W} {χ : Ψ} (h : χ ∈ d.Un w) {f : 𝒞 →₀ ℤ} (hf : d.sph w f) : d.sph w (act χ f) := by
  unfold sph at *
  rw [d.fl_act_comm_of_mem h, hf]

lemma fl_act_fl_eq_zero_of_notMem {w : W} {χ : Ψ} (h : χ ∉ d.Un w) (f : 𝒞 →₀ ℤ) : d.fl w (act χ (d.fl w f)) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single ρ n =>
    rw [sphericalPart_apply d w (Finsupp.single ρ n)]
    by_cases hs : d.Sp w ρ
    · rw [Finsupp.filter_single_of_pos _ hs, act_single, sphericalPart_apply,
        Finsupp.filter_single_of_neg _ (fun h' => h (((d.h4 w ρ χ hs).1).1 h'))]
    · rw [Finsupp.filter_single_of_neg _ hs]; simp

lemma fl_act_eq_zero_of_notMem_of_sph {w : W} {χ : Ψ} (h : χ ∉ d.Un w) {f : 𝒞 →₀ ℤ} (hf : d.sph w f) : d.fl w (act χ f) = 0 := by
  have := d.fl_act_fl_eq_zero_of_notMem h f
  rwa [hf] at this

lemma eval_twist_sphericalPart {w : W} {χ : Ψ} (h : χ ∈ d.Un w) (f : 𝒞 →₀ ℤ) :
    d.e w (act χ (d.fl w f)) = d.sv w χ * d.e w (d.fl w f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mul_add]
  | single ρ n =>
    rw [sphericalPart_apply d w (Finsupp.single ρ n)]
    by_cases hs : d.Sp w ρ
    · rw [Finsupp.filter_single_of_pos _ hs, act_single, e_single, e_single, ((d.h4 w ρ χ hs).2 h),
        tb_map_val_mul_eq_sv_mul, mul_smul_comm]
    · rw [Finsupp.filter_single_of_neg _ hs]; simp

lemma e_act {w : W} {χ : Ψ} (h : χ ∈ d.Un w) {f : 𝒞 →₀ ℤ} (hf : d.sph w f) :
    d.e w (act χ f) = d.sv w χ * d.e w f := by
  have := d.eval_twist_sphericalPart h f
  rwa [hf] at this

lemma coeff_zero_eval_sphericalPart (w : W) (f : 𝒞 →₀ ℤ) : (d.e w (d.fl w f)).coeff 0 = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, add_zero]
  | single ρ n =>
    rw [sphericalPart_apply d w (Finsupp.single ρ n)]
    by_cases hs : d.Sp w ρ
    · rw [Finsupp.filter_single_of_pos _ hs, e_single, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        coeff_tb_eq_count, Multiset.count_eq_zero_of_notMem (d.h5 w ρ hs)]
      simp
    · rw [Finsupp.filter_single_of_neg _ hs]; simp

lemma e_zero {w : W} {f : 𝒞 →₀ ℤ} (hf : d.sph w f) : (d.e w f).coeff 0 = 0 := by
  have := d.coeff_zero_eval_sphericalPart w f
  rwa [hf] at this

lemma eq_zero_of_eventually_satake_eq_zero (f : 𝒞 →₀ ℤ) (h : ∀ᶠ w in cofinite, d.e w f = 0) : f = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_tz_sub_tz f
  have := d.h7 a b (h.mono fun w hw => multisetToGroupRing_inj (by
    rw [← eval_ofMultiset, ← eval_ofMultiset]
    rw [map_sub, sub_eq_zero] at hw
    exact hw))
  subst this
  simp

lemma e_S {ψ : Ψ'} {w : W} (h : ψ ∈ d.U w) :
    d.e w (tz (d.S ψ)) = ∑ i, d.sv w (d.lam i ψ) * tb (d.Y i w) := by
  rw [eval_ofMultiset, (d.h8 ψ w h).2, map_sum]
  exact Finset.sum_congr rfl fun i _ => d.tb_map_val_mul_eq_sv_mul w _ _

end SeparationHypotheses₂
end SolubleTowers.GroupRingCancellation
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.GroupRingCancellation.SeparationHypotheses₂
variable {Ψ Ψ' 𝒞 W I : Type} [CommGroup Ψ] [CommGroup Ψ'] [MulAction Ψ 𝒞] [Fintype I]
  (d : SeparationHypotheses₂ Ψ Ψ' 𝒞 W I) (i₀ : I)

def muJ (J : Finset I) (ψ : Ψ') : Ψ := ∏ i ∈ J, (d.lam i ψ / d.lam i₀ ψ)

def AlternatingTwistOperator (ψ : Ψ') (f : 𝒞 →₀ ℤ) : 𝒞 →₀ ℤ :=
  ∑ J ∈ (Finset.univ.erase i₀).powerset, (-1 : ℤ) ^ J.card • act (d.muJ i₀ J ψ) f

def Pw (w : W) (ψ : Ψ') : B :=
  ∏ i ∈ Finset.univ.erase i₀, (1 - sg (d.val w (d.lam i ψ / d.lam i₀ ψ) : ℂ))

def ch (J : Finset I) (ψ : Ψ') : Ψ :=
  (∏ i ∈ J, d.lam i ψ) * (d.lam i₀ ψ)⁻¹ ^ (Finset.univ.erase i₀).card

def AlternatingTwistElement (ψ : Ψ') : 𝒞 →₀ ℤ :=
  ∑ J ∈ (Finset.univ.erase i₀).powerset, (-1 : ℤ) ^ J.card •
    act (d.ch i₀ J ψ) (tz (d.S (ψ ^ ((Finset.univ.erase i₀).card - J.card))))

variable {d i₀}

lemma muJ_mem {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) (J : Finset I) : d.muJ i₀ J ψ ∈ d.Un w :=
  Subgroup.prod_mem _ fun i _ => div_mem (d.h1 w ψ i h) (d.h1 w ψ i₀ h)

lemma character_mem_of_mem_local {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) (J : Finset I) : d.ch i₀ J ψ ∈ d.Un w :=
  mul_mem (Subgroup.prod_mem _ fun i _ => d.h1 w ψ i h) (pow_mem (inv_mem (d.h1 w ψ i₀ h)) _)

lemma fl_Pa_comm_of_mem {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) (f : 𝒞 →₀ ℤ) :
    d.fl w (d.AlternatingTwistOperator i₀ ψ f) = d.AlternatingTwistOperator i₀ ψ (d.fl w f) := by
  simp only [AlternatingTwistOperator, map_sum, map_zsmul, d.fl_act_comm_of_mem (muJ_mem h _)]

lemma Pa_map_sub (ψ : Ψ') (f g : 𝒞 →₀ ℤ) : d.AlternatingTwistOperator i₀ ψ (f - g) = d.AlternatingTwistOperator i₀ ψ f - d.AlternatingTwistOperator i₀ ψ g := by
  simp only [AlternatingTwistOperator, map_sub, smul_sub, Finset.sum_sub_distrib]

lemma spherical_alternatingTwistOperator {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) {f : 𝒞 →₀ ℤ} (hf : d.sph w f) :
    d.sph w (d.AlternatingTwistOperator i₀ ψ f) := by
  unfold sph at *
  rw [fl_Pa_comm_of_mem h, hf]

lemma Pw_eq_alternating_sum_powerset (w : W) (ψ : Ψ') : d.Pw i₀ w ψ =
    ∑ J ∈ (Finset.univ.erase i₀).powerset, (-1 : ℤ) ^ J.card • d.sv w (d.muJ i₀ J ψ) := by
  have := lag (Finset.univ.erase i₀) (fun i => d.sv w (d.lam i ψ / d.lam i₀ ψ)) (1 : B)
  simp only [one_pow, mul_one] at this
  simp only [muJ, map_prod]
  exact this

lemma Pw_eq_prod_one_sub (w : W) (ψ : Ψ') : d.Pw i₀ w ψ =
    ∏ j ∈ Finset.univ.erase i₀, (1 - d.sv w (d.lam j ψ) * d.sv w (d.lam i₀ ψ)⁻¹) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_mul, ← div_eq_mul_inv]
  rfl

lemma eval_alternatingTwistOperator {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) {f : 𝒞 →₀ ℤ} (hf : d.sph w f) :
    d.e w (d.AlternatingTwistOperator i₀ ψ f) = d.Pw i₀ w ψ * d.e w f := by
  rw [AlternatingTwistOperator, map_sum, Pw_eq_alternating_sum_powerset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_zsmul, d.e_act (muJ_mem h J) hf, smul_mul_assoc]

lemma spherical_alternatingTwistElement {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) : d.sph w (d.AlternatingTwistElement i₀ ψ) :=
  d.sph_sum _ _ fun J _ => d.sph_zsmul _ (d.sph_act (character_mem_of_mem_local h J)
    (d.spherical_ofMultiset_iff.2 (d.h8 _ w (pow_mem h _)).1))

lemma eval_alternatingTwistElement {w : W} {ψ : Ψ'} (h : ψ ∈ d.U w) :
    d.e w (d.AlternatingTwistElement i₀ ψ) = d.Pw i₀ w ψ * tb (d.Y i₀ w) := by
  have := sum_powerset_eq_prod_one_sub_mul i₀ (fun i => d.sv w (d.lam i ψ)) (fun i => tb (d.Y i w)) (d.sv w (d.lam i₀ ψ)⁻¹)
    (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [Pw_eq_prod_one_sub, ← this, AlternatingTwistElement, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_zsmul]
  congr 1
  rw [d.e_act (character_mem_of_mem_local h J) (d.spherical_ofMultiset_iff.2 (d.h8 _ w (pow_mem h _)).1), d.e_S (pow_mem h _)]
  simp only [ch, map_mul, map_prod, map_pow]

lemma Pa_Dd_symm (ψ ψ' : Ψ') : d.AlternatingTwistOperator i₀ ψ' (d.AlternatingTwistElement i₀ ψ) = d.AlternatingTwistOperator i₀ ψ (d.AlternatingTwistElement i₀ ψ') := by
  refine sub_eq_zero.1 (d.eq_zero_of_eventually_satake_eq_zero _ (((d.h2 ψ).and (d.h2 ψ')).mono fun w hw => ?_))
  rw [map_sub, eval_alternatingTwistOperator hw.2 (spherical_alternatingTwistElement hw.1), eval_alternatingTwistOperator hw.1 (spherical_alternatingTwistElement hw.2), eval_alternatingTwistElement hw.1, eval_alternatingTwistElement hw.2]
  ring

lemma fl_Pa_eq_self_of_prod_notMem {w : W} {ψ : Ψ'} {f : 𝒞 →₀ ℤ} (hf : d.sph w f)
    (hm : ∀ J : Finset I, J.Nonempty → i₀ ∉ J → ∏ i ∈ J, (d.lam i ψ / d.lam i₀ ψ) ∉ d.Un w) :
    d.fl w (d.AlternatingTwistOperator i₀ ψ f) = f := by
  rw [AlternatingTwistOperator, map_sum, Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_smul, muJ, Finset.prod_empty, act_one]
    exact hf
  · intro J hJ hne
    have hi : i₀ ∉ J := fun h => by
      have := Finset.mem_powerset.1 hJ h
      simp at this
    rw [map_zsmul, d.fl_act_eq_zero_of_notMem_of_sph (χ := d.muJ i₀ J ψ) (hm J (Finset.nonempty_iff_ne_empty.2 hne) hi) hf, smul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

lemma sph_cof (f : 𝒞 →₀ ℤ) : ∀ᶠ w in cofinite, d.sph w f :=
  ((Filter.eventually_all_finset f.support).2 fun ρ _ => d.h3 ρ).mono fun w hw =>
    d.sph_iff.2 fun x hx => hw x (Finsupp.mem_support_iff.2 hx)

variable (d i₀)

theorem key : ∃ X : 𝒞 →₀ ℤ, (∀ w, d.sph w X) ∧ ∀ w, d.e w X = tb (d.Y i₀ w) := by
  obtain ⟨w0, -, ψ', -, hm⟩ := d.h9 i₀ ∅
  set X := d.fl w0 (d.AlternatingTwistElement i₀ ψ') with hX
  have hD : ∀ ψ ∈ d.U w0, d.AlternatingTwistElement i₀ ψ = d.AlternatingTwistOperator i₀ ψ X := fun ψ h => by
    rw [hX, ← fl_Pa_comm_of_mem h, ← Pa_Dd_symm, fl_Pa_eq_self_of_prod_notMem (spherical_alternatingTwistElement h) hm]
  have hs : ∀ w, d.sph w X := by
    intro w
    have hb : {w | ¬ d.sph w X}.Finite := sph_cof X
    obtain ⟨w1, hw1, ψ, hT, hm1⟩ := d.h9 i₀ (insert w (insert w0 hb.toFinset))
    have hw : ψ ∈ d.U w := hT w (by simp)
    have hw0 : ψ ∈ d.U w0 := hT w0 (by simp)
    have hX1 : d.sph w1 X := by
      by_contra h
      exact hw1 (by simp [h])
    have hr : d.sph w1 (X - d.fl w X) := by
      rw [sph_iff] at hX1 ⊢
      intro x hx
      refine hX1 x fun h0 => hx ?_
      simp [sphericalPart_apply, Finsupp.filter_apply, h0]
    have h0 : d.AlternatingTwistOperator i₀ ψ (X - d.fl w X) = 0 := by
      rw [Pa_map_sub, ← fl_Pa_comm_of_mem hw, ← hD ψ hw0, d.sphericalPart_eq_self_of_spherical (spherical_alternatingTwistElement hw), sub_self]
    have := fl_Pa_eq_self_of_prod_notMem hr hm1
    rw [h0, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine ⟨X, hs, fun w => ?_⟩
  have hu0 : (d.e w X - tb (d.Y i₀ w)).coeff 0 = 0 := by
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, d.e_zero (hs w), coeff_tb_eq_count,
      Multiset.count_eq_zero_of_notMem (d.h6 i₀ w)]
    simp
  obtain ⟨ψ, hψ, ho⟩ := d.h10 i₀ w w0
    (2 ^ (Finset.univ.erase i₀).card * (d.e w X - tb (d.Y i₀ w)).coeff.support.card)
  obtain ⟨hw, hw0⟩ := Subgroup.mem_inf.1 hψ
  have hz : d.Pw i₀ w ψ * (d.e w X - tb (d.Y i₀ w)) = 0 := by
    have : d.Pw i₀ w ψ * d.e w X = d.Pw i₀ w ψ * tb (d.Y i₀ w) := by
      rw [← eval_alternatingTwistOperator hw (hs w), ← hD ψ hw0, eval_alternatingTwistElement hw]
    rw [mul_sub, this, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_prod_one_sub_mul_eq_zero (Finset.univ.erase i₀) (fun i => d.val w (d.lam i ψ / d.lam i₀ ψ)) _ hu0
    (fun i hi => ho i (Finset.ne_of_mem_erase hi)) hz)

variable {i₀}

theorem sum_eq (X : I → 𝒞 →₀ ℤ) (hs : ∀ i w, d.sph w (X i)) (he : ∀ i w, d.e w (X i) = tb (d.Y i w))
    (ψ : Ψ') : tz (d.S ψ) = ∑ i, act (d.lam i ψ) (X i) := by
  refine sub_eq_zero.1 (d.eq_zero_of_eventually_satake_eq_zero _ ((d.h2 ψ).mono fun w h => ?_))
  rw [map_sub, d.e_S h, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [d.e_act (d.h1 w ψ i h) (hs i w), he]

theorem eff (X : I → 𝒞 →₀ ℤ) (hs : ∀ i w, d.sph w (X i)) (he : ∀ i w, d.e w (X i) = tb (d.Y i w))
    (i : I) (x : 𝒞) : 0 ≤ X i x := by
  obtain ⟨w1, -, ψ, -, hm⟩ := d.h9 i ∅
  have h : d.fl w1 (act (d.lam i ψ)⁻¹ (tz (d.S ψ))) = X i := by
    rw [d.sum_eq X hs he ψ, map_sum, map_sum, Finset.sum_eq_single i]
    · rw [← act_mul, inv_mul_cancel, act_one, d.sphericalPart_eq_self_of_spherical (hs i w1)]
    · intro j _ hj
      rw [← act_mul]
      refine d.fl_act_eq_zero_of_notMem_of_sph ?_ (hs j w1)
      have := hm {j} (by simp) (by simpa using hj.symm)
      rwa [Finset.prod_singleton, div_eq_mul_inv, mul_comm] at this
    · simp
  rw [← h, act_multisetToFinsuppInt, sphericalPart_apply, Finsupp.filter_apply]
  split_ifs
  · rw [multisetToFinsuppInt_apply]; exact Int.natCast_nonneg _
  · exact le_rfl

end SolubleTowers.GroupRingCancellation.SeparationHypotheses₂
end
end
section
open MeasureTheory WeakDual InnerProductSpace
noncomputable section
namespace SolubleTowers.CharacterNonvanishing

lemma exists_character_apply_ne_zero {B : Type} [CommCStarAlgebra B] {T : B} (hT : T ≠ 0) : ∃ φ : characterSpace ℂ B, φ T ≠ 0 := by
  by_contra h
  push Not at h
  apply hT
  apply (gelfandTransform_isometry B).injective
  rw [map_zero]
  ext φ
  exact h φ

lemma comm1 {A B : Type} [CommGroup A] [TopologicalSpace A] [CommCStarAlgebra B] (u : A → B) (h1 : u 1 = 1)
    (hm : ∀ a b, u (a * b) = u a * u b) (hs : ∀ a, star (u a) = u a⁻¹) (T : B) (hT : T ≠ 0)
    (hc : Continuous fun a => u a * T) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ (a : A) (c : ℂ), u a * T = c • T → (χ a : ℂ) = c := by
  obtain ⟨φ, hφ⟩ := exists_character_apply_ne_zero hT
  have hn : ∀ a, ‖φ (u a)‖ = 1 := fun a => by
    have h : φ (u a) * star (φ (u a)) = 1 := by
      rw [← map_star, ← map_mul, hs, ← hm, mul_inv_cancel, h1, map_one]
    have h2 := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at h2
    nlinarith [norm_nonneg (φ (u a))]
  refine ⟨⟨⟨fun a => ⟨φ (u a), by simpa [Submonoid.unitSphere] using hn a⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · ext; simp [h1]
  · intro a b; ext; exact (congrArg φ (hm a b)).trans (map_mul φ _ _)
  · apply Continuous.subtype_mk
    have : (fun a => φ (u a)) = fun a => φ (u a * T) / φ T := by
      ext a; rw [map_mul]; field_simp
    rw [this]
    exact ((map_continuous φ).comp hc).div_const _
  · intro a c h
    have := congrArg φ h
    rw [map_mul, map_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ hφ this

lemma comm2 {A B : Type} [CommGroup A] [TopologicalSpace A] [CStarAlgebra B] (u : A → B) (h1 : u 1 = 1)
    (hm : ∀ a b, u (a * b) = u a * u b) (hs : ∀ a, star (u a) = u a⁻¹) (T : B) (hT : T ≠ 0) (hT' : star T = T)
    (hu : ∀ a, u a * T = T * u a) (hc : Continuous fun a => u a * T) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ (a : A) (c : ℂ), u a * T = c • T → (χ a : ℂ) = c := by
  let s : Set B := insert T (Set.range u)
  let C := StarSubalgebra.centralizer ℂ s
  let S := StarSubalgebra.centralizer ℂ (C : Set B)
  have hsC : s ⊆ C := by
    rintro x hx
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro y (rfl | ⟨b, rfl⟩) <;> rcases hx with (rfl | ⟨a, rfl⟩) <;> simp [hs, hT', hu, ← hm, mul_comm]
  have hsS : s ⊆ S := by
    intro x hx
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro y hy
    exact ⟨(((StarSubalgebra.mem_centralizer_iff ℂ).1 hy x hx).1).symm,
      (((StarSubalgebra.mem_centralizer_iff ℂ).1 (star_mem hy) x hx).1).symm⟩
  have hSC : ∀ x ∈ S, x ∈ C := fun x hx => by
    rw [StarSubalgebra.mem_centralizer_iff]
    intro y hy
    exact (StarSubalgebra.mem_centralizer_iff ℂ).1 hx y (hsC hy)
  have hcl : IsClosed (S : Set B) := by
    rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _
  let _ : CommCStarAlgebra S :=
    { StarSubalgebra.cstarAlgebra S with
      mul_comm := fun x y => Subtype.ext ((StarSubalgebra.mem_centralizer_iff ℂ).1 y.2 x (hSC _ x.2)).1 }
  obtain ⟨χ, h, h'⟩ := comm1 (B := S) (fun a => ⟨u a, hsS (Or.inr ⟨a, rfl⟩)⟩) (Subtype.ext h1)
    (fun a b => Subtype.ext (hm a b)) (fun a => Subtype.ext (hs a)) ⟨T, hsS (Or.inl rfl)⟩
    (fun h => hT (congrArg Subtype.val h)) (continuous_induced_rng.2 hc)
  exact ⟨χ, h, fun a c hh => h' a c (Subtype.ext hh)⟩

lemma hilb {A E : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (u : A → E →L[ℂ] E) (h1 : u 1 = 1)
    (hm : ∀ a b, u (a * b) = u a * u b) (hi : ∀ a x, ‖u a x‖ = ‖x‖) (f : E) (hf : f ≠ 0) (hc : Continuous fun a => u a f) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ (a : A) (c : ℂ), u a f = c • f → (χ a : ℂ) = c := by
  borelize A
  let m : Measure A := Measure.haar
  have hm' : ∀ a b x, u (a * b) x = u a (u b x) := fun a b x => by rw [hm]; rfl
  have hin : ∀ a x y, inner ℂ (u a x) (u a y) = inner ℂ x y := fun a x y =>
    LinearIsometry.inner_map_map ⟨(u a : E →ₗ[ℂ] E), hi a⟩ x y
  have hs : ∀ a, star (u a) = u a⁻¹ := fun a => by
    symm
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [← hin a, ← hm', mul_inv_cancel, h1]; rfl
  let R : A → A → E →L[ℂ] E := fun a g => rankOne ℂ (u (a * g) f) (u g f)
  have hR : ∀ a, Continuous (R a) := fun a =>
    ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp ((innerSL ℂ).continuous.comp hc)).clm_apply
      (hc.comp (continuous_const_mul a))
  have hI : ∀ a, Integrable (R a) m := fun a => (hR a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : E →L[ℂ] E := ∫ g, R 1 g ∂m
  have hl : ∀ a, u a * T = ∫ g, R a g ∂m := fun a => by
    have := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) (u a)).integral_comp_comm (hI 1)
    refine this.symm.trans (integral_congr_ae (.of_forall fun g => ?_))
    ext x
    simp [R, hm', h1]
  have hr : ∀ a, T * u a = ∫ g, R a g ∂m := fun a => by
    have := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (u a)).integral_comp_comm (hI 1)
    refine this.symm.trans ?_
    rw [← integral_mul_left_eq_self _ a]
    refine integral_congr_ae (.of_forall fun g => ?_)
    ext x
    simp [R, hm', hin, h1]
  have hT' : star T = T := by
    have := (starL' ℝ (A := E →L[ℂ] E)).integral_comp_comm (μ := m) (R 1)
    refine this.symm.trans (integral_congr_ae (.of_forall fun g => ?_))
    simp [R, ContinuousLinearMap.star_eq_adjoint]
  have hT : T ≠ 0 := fun h0 => by
    have e1 : T f = ∫ g, R 1 g f ∂m := ContinuousLinearMap.integral_apply (hI 1) f
    have hI' : Integrable (fun g => R 1 g f) m :=
      ((hR 1).clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e2 : inner ℂ f (T f) = ((∫ g, ‖inner ℂ (u g f) f‖ ^ 2 ∂m : ℝ) : ℂ) := by
      rw [e1, ← integral_inner hI', ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [R, one_mul, rankOne_apply, inner_smul_right]
      rw [← inner_conj_symm f (u g f), Complex.mul_conj']; simp
    have e3 : 0 < ∫ g, ‖inner ℂ (u g f) f‖ ^ 2 ∂m :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
        ((hc.inner continuous_const).norm.pow 2) (HasCompactSupport.of_compactSpace _) (fun g => by positivity)
        (by simp [h1, hf])
    rw [h0] at e2
    simp only [zero_apply, inner_zero_right] at e2
    exact e3.ne (by exact_mod_cast e2)
  have hb : ∀ a b, ‖u a * T - u b * T‖ ≤ ‖u a f - u b f‖ * ‖f‖ * m.real Set.univ := fun a b => by
    rw [hl, hl, ← integral_sub (hI a) (hI b)]
    refine norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)
    have : R a g - R b g = rankOne ℂ (u g (u a f - u b f)) (u g f) := by
      simp only [R, mul_comm a g, mul_comm b g]
      simp only [hm', map_sub, sub_apply]
    rw [this, norm_rankOne, hi, hi]
  have hcT : Continuous fun a => u a * T := by
    refine continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun a => hb a b) ?_
    have : Continuous fun a => ‖u a f - u b f‖ * ‖f‖ * m.real Set.univ := by fun_prop
    simpa using this.tendsto b
  obtain ⟨χ, h, h'⟩ := comm2 u h1 hm hs T hT hT' (fun a => (hl a).trans (hr a).symm) hcT
  refine ⟨χ, h, fun a c hh => h' a c ?_⟩
  rw [hl, ← integral_smul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [R, mul_comm a g, one_mul]
  simp only [hm', hh, map_smul, smul_apply]

end SolubleTowers.CharacterNonvanishing
end
end
section
open MeasureTheory
noncomputable section
namespace SolubleTowers.CharacterNonvanishing
variable {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]

def tr (F : C(A, ℂ)) : C(A, C(A, ℂ)) := ContinuousMap.curry ⟨fun p : A × A => F (p.1 * p.2), by fun_prop⟩

lemma reg (F : C(A, ℂ)) (hF : F ≠ 0) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ (a : A) (c : ℂ), (∀ x, F (a * x) = c * F x) → (χ a : ℂ) = c := by
  borelize A
  let m : Measure A := Measure.haar
  let u : A → Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m := fun a =>
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x => a * x) (measurePreserving_mul_left m a)).toContinuousLinearMap
  have hu : ∀ a (v : Lp ℂ 2 m), u a v =ᵐ[m] fun x => v (a * x) := fun a v =>
    Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left m a)
  have ht : ∀ a, u a (ContinuousMap.toLp 2 m ℂ F) = ContinuousMap.toLp 2 m ℂ (tr F a) := fun a => by
    apply Lp.ext
    refine (hu a _).trans (.trans ?_ (ContinuousMap.coeFn_toLp m (tr F a)).symm)
    exact (measurePreserving_mul_left m a).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m F)
  have h1 : u 1 = 1 := by
    ext1 v
    apply Lp.ext
    simpa using hu 1 v
  have h2 : ∀ a b, u (a * b) = u a * u b := by
    intro a b
    ext1 v
    apply Lp.ext
    refine (hu _ v).trans (.trans ?_ (hu a (u b v)).symm)
    have := (measurePreserving_mul_left m a).quasiMeasurePreserving.ae_eq_comp (hu b v)
    refine .trans (.of_forall fun x => ?_) this.symm
    simp [mul_comm a b, mul_assoc]
  have h3 : Continuous fun a => u a (ContinuousMap.toLp 2 m ℂ F) := by
    simp only [ht]
    exact (ContinuousMap.toLp 2 m ℂ).continuous.comp (tr F).continuous
  obtain ⟨χ, h, h'⟩ := hilb u h1 h2 (fun a v => Lp.norm_compMeasurePreserving v (measurePreserving_mul_left m a))
    (ContinuousMap.toLp 2 m ℂ F) (fun h0 => hF (ContinuousMap.toLp_injective m (h0.trans (map_zero _).symm))) h3
  refine ⟨χ, h, fun a c hh => h' a c ?_⟩
  rw [ht, ← map_smul]
  congr 1
  ext x
  exact hh x

lemma exists_continuous_equivariant_ne_zero (H : Subgroup A) (μ : H →* Circle) (hH : IsClosed (H : Set A)) (hμ : Continuous μ) :
    ∃ F : C(A, ℂ), F ≠ 0 ∧ ∀ (h : H) (x : A), F (h * x) = μ h * F x := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let m : Measure H := Measure.haar
  obtain ⟨F0, h0⟩ := ContinuousMap.exists_restrict_eq hH
    (⟨fun h : H => (μ h : ℂ), continuous_subtype_val.comp hμ⟩ : C(H, ℂ))
  have h0' : ∀ h : H, F0 h = μ h := fun h => DFunLike.congr_fun h0 h
  let P : H → C(A, ℂ) := fun h => ((μ h⁻¹ : Circle) : ℂ) • tr F0 h
  have hP : Continuous P :=
    (continuous_subtype_val.comp (hμ.comp continuous_inv)).smul ((tr F0).continuous.comp continuous_subtype_val)
  have hI : Integrable P m := hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∀ x, (∫ h, P h ∂m) x = ∫ h : H, ((μ h⁻¹ : Circle) : ℂ) * F0 (h * x) ∂m := fun x =>
    ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hI).symm
  refine ⟨∫ h, P h ∂m, fun hz => ?_, fun k x => ?_⟩
  · have := he 1
    rw [hz] at this
    simp [h0'] at this
    have h2 : 0 < m.real Set.univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos m Set.univ_nonempty).ne' (measure_ne_top _ _)
    exact h2.ne (by exact_mod_cast this)
  · rw [he, he, ← integral_mul_left_eq_self (fun h : H => ((μ h⁻¹ : Circle) : ℂ) * F0 (h * x)) k, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp [mul_comm, mul_left_comm, mul_assoc]

theorem ext (H : Subgroup A) (μ : H →* Circle) (hH : IsClosed (H : Set A)) (hμ : Continuous μ) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ h : H, χ h = μ h := by
  obtain ⟨F, hF, h⟩ := exists_continuous_equivariant_ne_zero H μ hH hμ
  obtain ⟨χ, hc, h'⟩ := reg F hF
  exact ⟨χ, hc, fun k => Circle.ext (h' k _ (h k))⟩

end SolubleTowers.CharacterNonvanishing
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
section defs
variable {k K : Fld} [NumberField k] [NumberField K]
def fQ (w : AutomorphicTensorProduct.Pl K) : ℕ := fd (rationals_le K) w
def HasFiniteLevel₅ {H : Subgroup G} {A : Type} [Monoid A] (χ : H →* A) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : H, (g : G) ∈ Gal N → χ g = 1
def Chf (k : Fld) (θ : G → ℂ) : Prop := ∃ (n : ℕ) (ρ : Gal k →* Mat n ℂ), HasFiniteLevel₅ ρ ∧ ∀ g : Gal k, θ g = (ρ g).trace
def Irr (k : Fld) (θ : G → ℂ) : Prop := ∃ (n : ℕ) (ρ : Gal k →* Mat n ℂ), HasFiniteLevel₅ ρ ∧ Irred ρ ∧ ∀ g : Gal k, θ g = (ρ g).trace
def MatchesSatakeAt (A : Isob k) (θ : G → ℂ) (P : Ideal Zb) (hP : P.IsMaximal) : Prop :=
  ∀ g ∈ WW k P, θ g = ((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum
def MatchesAlmostEverywhere₂ (A : Isob k) (θ : G → ℂ) : Prop := AutomorphicTensorProduct.Unit A ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → MatchesSatakeAt A θ P hP
def IsVirtuallyAutomorphic (k : Fld) [NumberField k] (θ : G → ℂ) : Prop := ∃ (X Y : Isob k) (θ₁ θ₂ : G → ℂ), Chf k θ₁ ∧ Chf k θ₂ ∧ MatchesAlmostEverywhere₂ X θ₁ ∧ MatchesAlmostEverywhere₂ Y θ₂ ∧
  ∀ g ∈ Gal k, θ g = θ₁ g - θ₂ g
end defs
def SplitSMO : Prop := ∀ (K : Fld) [NumberField K] (l : ℕ), l.Prime → ∀ A B : Isob K,
  (∀ᶠ w in cofinite, ¬ l ∣ fQ w → satI A w = satI B w) → A = B
def SplitC : Prop := Cyc fun k k' _ _ _ _ _ _ C => ∀ A B : Isob k',
  (∀ᶠ w in cofinite, SplitIn C.le (und C.le w) → satI A w = satI B w) → A = B
def FiniteOrderCharactersWithComponents : Prop := ∀ (K : Fld) [NumberField K] (T : Finset (AutomorphicTensorProduct.Pl K)) (χ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w)),
  (∀ w ∈ T, Continuous (χ w) ∧ IsOfFinOrder (χ w)) → ∃ ξ : Hecke K, Fin0 ξ ∧ UH ξ ∧ ∀ w ∈ T, lch ξ w = χ w
def GaloisCharactersWithGivenValues : Prop := ∀ (K : Fld) [NumberField K] (T : Finset (AutomorphicTensorProduct.Pl K)) (z : AutomorphicTensorProduct.Pl K → ℂˣ) (u : AutomorphicTensorProduct.Pl K) (l : ℕ),
  (∀ v ∈ T, IsOfFinOrder (z v)) → u ∉ T → 0 < l → l ∣ Ideal.absNorm u.asIdeal - 1 →
  ∃ χ : Gal K →* ℂˣ, HasFiniteLevel₅ χ ∧ RealTrivial χ ∧
    (∀ P hP, (PolarisedDeformation.pt K P hP).v ∈ T → ∀ g : Gal K, (g : G) ∈ WW K P → χ g = z (PolarisedDeformation.pt K P hP).v ^ (-deg K P g)) ∧
    ∀ P hP, (PolarisedDeformation.pt K P hP).v = u → ∃ i : Gal K, (i : G) ∈ Ine P ∧ orderOf (χ i) = l
def CompactAbelianCharacterExtension : Prop := ∀ (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
  (H : Subgroup A) (μ : H →* Circle), IsClosed (H : Set A) → Continuous μ → ∃ χ : A →* Circle, Continuous χ ∧ ∀ h : H, χ h = μ h
def IdeleClassUnitaryCharacterExtension : Prop := ∀ (K : Fld) [NumberField K] (H : Subgroup (IdeleGroup₃ K)) (μ : H →* ℂˣ), IsClosed (H : Set (IdeleGroup₃ K)) → Continuous μ →
  (∀ h, ‖(μ h : ℂ)‖ = 1) → (∀ a, ∃ h : principalIdele₂ K a ∈ H, μ ⟨_, h⟩ = 1) → ∃ χ : Hecke K, UH χ ∧ ∀ h : H, χ.χ h = μ h
def RtH : Prop := ∀ (K : Fld) [NumberField K] (p : ℕ) (ω : Hecke K), p.Prime → Fin0 ω →
  (∀ v (ζ : (ptV K v).Kˣ), ζ ^ p = 1 → lch ω v ζ = 1) → IsTotallyComplex K → ∃ φ : Hecke K, Fin0 φ ∧ ∀ a, φ.χ a ^ p = ω.χ a
def RtG : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K') (p : ℕ) (ψ : Gal K →* ℂˣ), p.Prime → HasFiniteLevel₅ ψ →
  IsTotallyComplex K' → (∀ P : Ideal Zb, P.IsMaximal → (∀ g : Gal K, (g : G) ∈ Ine P → ψ g = 1) ∨
    ∃ b, 0 < b ∧ (Dec P ⊓ Gal K').relIndex (Dec P ⊓ Gal K) = p ^ b) →
  ∃ φ : Gal K' →* ℂˣ, HasFiniteLevel₅ φ ∧ ∀ (g : Gal K') (g' : Gal K), (g : G) = g' → φ g ^ p = ψ g'
def WXa : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (B : Isob K) (A : Isob k) (v : AutomorphicTensorProduct.Pl k),
  AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h B A → UnrIn h v → (∀ w, und h w = v → SphI B w) → SphI A v ∧ eulerPolynomial₂ (satI A v) = CMBaseChange.inducedEulerFactor h B v
def WXb : Prop := Cyc fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k') (w : AutomorphicTensorProduct.Pl k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' →
  (SphI A (und C.le w) → SphI A' w ∧ satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w)) ∧
  (UnrIn C.le (und C.le w) → SphI A' w → SphI A (und C.le w))
def WXt : Prop := ∀ (k : Fld) [NumberField k] (X Z B : Isob k) (v : AutomorphicTensorProduct.Pl k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit B → IsWeakTensorProduct₂ X Z B →
  CMBaseChange.Tp X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)
def MtA : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k) (θ θ' : G → ℂ), MatchesAlmostEverywhere₂ A θ →
  ((∀ g ∈ Gal k, θ' g = θ g) → MatchesAlmostEverywhere₂ A θ') ∧ (rank A : ℂ) = θ 1 ∧ (MatchesAlmostEverywhere₂ B θ → A = B) ∧ (MatchesAlmostEverywhere₂ B θ' → MatchesAlmostEverywhere₂ (A + B) (θ + θ')) ∧
  (MatchesAlmostEverywhere₂ (A + B) (θ + θ') → MatchesAlmostEverywhere₂ B θ') ∧ MatchesAlmostEverywhere₂ (dualI A) (fun g => θ g⁻¹) ∧ (Chf k θ → CMBaseChange.IsTemperedAlmostEverywhere₃ A) ∧
  (∀ Z, MatchesAlmostEverywhere₂ B θ' → AutomorphicTensorProduct.Unit Z → (IsWeakTensorProduct₂ A B Z ↔ MatchesAlmostEverywhere₂ Z (θ * θ'))) ∧
  (∀ (χ : Gal k →* ℂˣ) (η : Hecke k), HasFiniteLevel₅ χ → AutomorphicRepresentationsGL.IsArt χ η → UH η ∧ MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) ∧
    MatchesAlmostEverywhere₂ (twI η A) (θ * subgroupExtendByZero₃ fun g => (χ g : ℂ))) ∧
  (∀ (s : G) (σ : k ≃+* k), (∀ a : k, (σ a : Qb) = s a) → MatchesAlmostEverywhere₂ (cjI σ A) fun g => θ (s * g * s⁻¹)) ∧
  (Chf k θ → Chf k θ' → MatchesAlmostEverywhere₂ A θ' → ∀ g ∈ Gal k, θ g = θ' g) ∧ MatchesAlmostEverywhere₂ (0 : Isob k) 0
def MtB : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K) (θ : G → ℂ),
  (MatchesAlmostEverywhere₂ A θ → AutomorphicTensorProduct.Unit A' → (WBC h A A' ↔ MatchesAlmostEverywhere₂ A' θ)) ∧
  (Chf K θ → MatchesAlmostEverywhere₂ A' θ → AutomorphicTensorProduct.Unit A → (IsWeakAutomorphicInduction h A' A ↔ MatchesAlmostEverywhere₂ A (induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ))))
def ArtinReciprocityForCharacters : Prop := ∀ (k : Fld) [NumberField k], (∀ χ : Gal k →* ℂˣ, HasFiniteLevel₅ χ → ∃ η : Hecke k, AutomorphicRepresentationsGL.IsArt χ η ∧ IsOfFinOrder η.χ) ∧
  (∀ η : Hecke k, IsOfFinOrder η.χ → ∃ χ : Gal k →* ℂˣ, HasFiniteLevel₅ χ ∧ AutomorphicRepresentationsGL.IsArt χ η) ∧
  ∀ (χ : Gal k →* ℂˣ) (η : Hecke k), HasFiniteLevel₅ χ → AutomorphicRepresentationsGL.IsArt χ η → (RealTrivial χ ↔ Fin0 η) ∧ ∀ P hP (g : Gal k) (w : (PolarisedDeformation.pt k P hP).W),
    (g : G) = w → χ g = η.loc (PolarisedDeformation.pt k P hP).v (weilReciprocityMap (PolarisedDeformation.pt k P hP) w)
def VirtualIrreducibleCuspidal : Prop := ∀ (k : Fld) [NumberField k] (θ : G → ℂ), Irr k θ → IsVirtuallyAutomorphic k θ → ∃ π : CF k, MatchesAlmostEverywhere₂ {π} θ
def ExU : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) (θ : G → ℂ) P hP, Chf k θ → MatchesAlmostEverywhere₂ A θ → (∀ g ∈ LocalInertiaGroup k P, θ g = θ 1) →
  CMBaseChange.Tp A (PolarisedDeformation.pt k P hP).v ∧ MatchesSatakeAt A θ P hP
def LFactorsAtAllFinitePlaces : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ) (π : CF k), HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) →
  ∀ (v : AutomorphicTensorProduct.Pl k) (V : WeilDeligneRep₂ k (ptV k v).P ℂ N), V.N = 0 → (∀ w (g : Gal k), (g : G) = w.1 → V.ρ w = ρ g) →
  ∀ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (π.f.par (ptV k v)) s = V.InverseLFactor₂ s
end SolubleTowers
end
end
section
open Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Xc
open AutomorphicRepresentationsGL

theorem exists_character_extension_compact_quotient (hA : CompactAbelianCharacterExtension) {X : Type} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] (Λ : Subgroup X)
    [CompactSpace (X ⧸ Λ)] [T2Space (X ⧸ Λ)] (S : Subgroup X) (hS : IsClosed (S : Set X)) (hΛ : Λ ≤ S)
    (m : S →* Circle) (hm : Continuous m) (ht : ∀ s : S, (s : X) ∈ Λ → m s = 1) :
    ∃ χ : X ⧸ Λ →* Circle, Continuous χ ∧ ∀ s : S, χ ((s : X) : X ⧸ Λ) = m s := by
  have hsat : ∀ x y : X, (x : X ⧸ Λ) = y → y ∈ S → x ∈ S := by
    intro x y e hy
    have h1 : x⁻¹ * y ∈ Λ := QuotientGroup.eq.1 e
    have h2 := S.mul_mem hy (S.inv_mem (hΛ h1))
    simpa using h2
  let q : X →* X ⧸ Λ := QuotientGroup.mk' Λ
  let T : Subgroup (X ⧸ Λ) := S.map q
  have hpre : q ⁻¹' (T : Set (X ⧸ Λ)) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      exact hsat x y e.symm hy
    · exact fun h => ⟨x, h, rfl⟩
  have hT : IsClosed (T : Set (X ⧸ Λ)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (N := Λ)).isClosed_preimage]
    change IsClosed (q ⁻¹' (T : Set (X ⧸ Λ)))
    rw [hpre]; exact hS
  let f : S →* T := q.subgroupMap S
  have fs : Function.Surjective f := q.subgroupMap_surjective S
  have fc : Continuous f :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have fo : IsOpenMap f := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have : f '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' ((QuotientGroup.mk : X → X ⧸ Λ) '' V) := by
      ext ⟨p, hp⟩
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨x.1, hx, congrArg Subtype.val e⟩
      · rintro ⟨y, hy, e⟩
        obtain ⟨z, hz, e'⟩ := hp
        have hyS : y ∈ S := hsat y z (e.trans e'.symm) hz
        exact ⟨⟨y, hyS⟩, hy, Subtype.ext e⟩
    rw [this]
    exact (QuotientGroup.isOpenMap_coe V hV).preimage continuous_subtype_val
  have fk : f.ker ≤ m.ker := by
    intro s hs
    refine ht s ?_
    have : f s = 1 := hs
    exact (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val this)
  let ν : T →* Circle := f.liftOfSurjective fs ⟨m, fk⟩
  have hν : ∀ s, ν (f s) = m s := fun s => f.liftOfRightInverse_comp_apply (Function.surjInv fs) (Function.rightInverse_surjInv fs) ⟨m, fk⟩ s
  have νc : Continuous ν := (fo.isQuotientMap fc fs).continuous_iff.2 (by
    have : (ν ∘ f) = m := funext hν
    rw [this]; exact hm)
  obtain ⟨χ, c, e⟩ := hA (X ⧸ Λ) T ν hT νc
  exact ⟨χ, c, fun s => (e (f s)).trans (hν s)⟩

theorem charR {H : Type} [CommGroup H] [TopologicalSpace H] (l : H → ℝ) (lc : Continuous l)
    (lm : ∀ x y, l (x * y) = l x + l y) (ν : H →* ℂˣ) (νc : Continuous ν) (h1 : ∀ h, ‖(ν h : ℂ)‖ = 1)
    (hk : ∀ h, l h = 0 → ν h = 1) (D : Set H) (hD : IsCompact D)
    (hDc : ∀ h, |l h| ≤ 1 → ∃ h' ∈ D, l h' = l h) :
    ∃ t : ℝ, ∀ h, (ν h : ℂ) = Complex.exp (t * Complex.I * l h) := by
  let la : Additive H →+ ℝ := AddMonoidHom.mk' (fun x => l x.toMul) fun x y => lm _ _
  have lz : ∀ (h : H) (n : ℤ), l (h ^ n) = n * l h := fun h n => by
    have := map_zsmul la n (Additive.ofMul h)
    simpa [la] using this
  have inj : ∀ x y, l x = l y → ν x = ν y := fun x y e => by
    have h0 : l (x * y⁻¹) = 0 := by
      have := lz y (-1)
      rw [zpow_neg_one] at this
      rw [lm, this, e]; simp
    have := hk _ h0
    rw [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this
  rcases (la.range).dense_or_cyclic with hd | ⟨a, ha⟩
  ·
    have hcl : IsClosed (l '' D) := (hD.image lc).isClosed
    have hI : Set.Ioo (-1 : ℝ) 1 ⊆ l '' D := by
      refine (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal ?_ hcl)
      rintro y ⟨hy, z, rfl⟩
      obtain ⟨h', m', e⟩ := hDc z.toMul (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
      exact ⟨h', m', e⟩
    have hs : Function.Surjective l := fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have n0 : (0 : ℝ) < n := (abs_nonneg x).trans_lt hn
      have : x / n ∈ Set.Ioo (-1 : ℝ) 1 := by
        refine (abs_lt (a := x / n) (b := 1)).1 ?_
        rw [abs_div, Nat.abs_cast, div_lt_one n0]; exact hn
      obtain ⟨h, -, e⟩ := hI this
      refine ⟨h ^ (n : ℤ), ?_⟩
      rw [lz, e]; push_cast; field_simp
    let σ := Function.surjInv hs
    have σs : ∀ x, l (σ x) = x := Function.surjInv_eq hs
    let g : ℝ → ℂ := fun x => ν (σ x)
    have gl : ∀ h, g (l h) = ν h := fun h => by
      show ((ν (σ (l h)) : ℂˣ) : ℂ) = _
      rw [inj _ _ (σs (l h))]
    have g0 : g 0 = 1 := by
      have := gl 1
      have l1 : l 1 = 0 := by simpa using lm 1 1
      rw [l1] at this; simpa using this
    have gm : ∀ s t, g (s + t) = g s * g t := fun s t => by
      have := gl (σ s * σ t)
      rw [lm, σs, σs] at this
      rw [this]; simp [g]
    have gon : ContinuousOn g (l '' D) := by
      rw [continuousOn_iff_isClosed]
      intro Z hZ
      refine ⟨l '' (D ∩ (fun h => (ν h : ℂ)) ⁻¹' Z),
        ((hD.inter_right (hZ.preimage (Units.continuous_val.comp νc))).image lc).isClosed, ?_⟩
      ext x
      constructor
      · rintro ⟨hx, h, m', rfl⟩
        refine ⟨⟨h, ⟨m', ?_⟩, rfl⟩, h, m', rfl⟩
        have : g (l h) ∈ Z := hx
        rwa [gl] at this
      · rintro ⟨⟨h, ⟨m', hz⟩, rfl⟩, hx⟩
        refine ⟨?_, hx⟩
        show g (l h) ∈ Z
        rw [gl]; exact hz
    have g0c : ContinuousAt g 0 := gon.continuousAt
      (mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) hI)
    have gc : Continuous g := continuous_iff_continuousAt.2 fun x => by
      have e : g = fun y => g x * g (y - x) := funext fun y => by rw [← gm]; simp
      rw [e]
      refine continuousAt_const.mul ?_
      have : ContinuousAt (fun y : ℝ => y - x) x := by fun_prop
      have c1 : ContinuousAt g ((fun y : ℝ => y - x) x) := by simpa using g0c
      exact ContinuousAt.comp (g := g) (f := fun y : ℝ => y - x) c1 this
    obtain ⟨s, hsx⟩ := exists_exp gc g0 gm
    have sre : s.re = 0 := by
      have := h1 (σ 1)
      have e : g 1 = ν (σ 1) := rfl
      rw [← e, hsx 1, Complex.norm_exp] at this
      simpa using this
    refine ⟨s.im, fun h => ?_⟩
    rw [← gl, hsx]
    congr 2
    apply Complex.ext <;> simp [sre]
  · have am : a ∈ la.range := ha ▸ AddSubgroup.mem_closure_singleton_self a
    obtain ⟨z, hz⟩ := am
    obtain ⟨h0, rfl⟩ : ∃ h0 : H, Additive.ofMul h0 = z := ⟨z.toMul, rfl⟩
    have hz' : l h0 = a := hz
    have hall : ∀ h, ∃ n : ℤ, l h = n * a := fun h => by
      have : l h ∈ la.range := ⟨Additive.ofMul h, rfl⟩
      rw [ha] at this
      obtain ⟨n, e⟩ := AddSubgroup.mem_closure_singleton.1 this
      exact ⟨n, by rw [← e]; simp⟩
    by_cases a0 : a = 0
    · refine ⟨0, fun h => ?_⟩
      obtain ⟨n, e⟩ := hall h
      rw [hk h (by rw [e, a0, mul_zero])]; simp
    refine ⟨Complex.arg (ν h0) / a, fun h => ?_⟩
    obtain ⟨n, e⟩ := hall h
    have e1 : ν h = ν (h0 ^ n) := inj _ _ (by rw [lz, hz', e])
    have e2 : (ν h0 : ℂ) = Complex.exp (Complex.arg (ν h0) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (ν h0 : ℂ)
      rw [h1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [e1, map_zpow, Units.val_zpow_eq_zpow_val, e2, ← Complex.exp_int_mul, e]
    have a0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a0
    congr 1
    simp only [← e2]
    push_cast
    field_simp
end SolubleTowers.Xc
end
end
section
open NumberField Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicTensorProduct BaseChangeAndInduction
namespace Xc
variable {K : Type} [Field K] [NumberField K]
def lg (x : IdeleGroup₃ K) : ℝ := Real.log (abI x)
theorem logIdeleNorm_mul₂ (x y : IdeleGroup₃ K) : lg (x * y) = lg x + lg y := by
  rw [lg, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne']; rfl
theorem continuous_logIdeleNorm : Continuous (lg : IdeleGroup₃ K → ℝ) := continuous_ideleNorm₃.log fun _ => (ideleNorm_pos₂ _).ne'
theorem lg_aI_eq_dK_mul (t : ℝ) : lg (aI t : IdeleGroup₃ K) = dK K * t := by rw [lg, ideleNorm_archimedeanScalar, Real.log_exp]
theorem logIdeleNorm_principal (a : Kˣ) : lg (principalIdele₂ K a) = 0 := by rw [lg, ideleNorm_principal_eq_one, Real.log_one]
theorem dK0 : (0 : ℝ) < dK K := by exact_mod_cast dK_pos (K := K)
theorem lg_eq {x : IdeleGroup₃ K} (h : lg x = 0) : abI x = 1 := by
  have := Real.exp_log (ideleNorm_pos₂ x)
  rw [← this]; show Real.exp (lg x) = 1; rw [h, Real.exp_zero]
def nI : IdeleGroup₃ K →* I1 K where
  toFun x := ⟨aI (-(lg x / dK K)) * x, lg_eq (by
    rw [logIdeleNorm_mul₂, lg_aI_eq_dK_mul, mul_neg, mul_div_cancel₀ _ (dK0 (K := K)).ne']; simp)⟩
  map_one' := Subtype.ext (by simp [lg, ideleNorm_one₂, archimedeanScalarIdele_zero])
  map_mul' x y := Subtype.ext (by
    have : (aI (-(lg (x * y) / dK K)) : IdeleGroup₃ K) = aI (-(lg x / dK K)) * aI (-(lg y / dK K)) := by
      rw [← archimedeanScalarIdele_add, logIdeleNorm_mul₂]; congr 1; ring
    show aI _ * (x * y) = (aI _ * x) * (aI _ * y)
    rw [this]; exact mul_mul_mul_comm _ _ _ _)
theorem continuous_normOneProjection₄ : Continuous (nI : IdeleGroup₃ K →* I1 K) :=
  ((continuous_archimedeanScalarIdele.comp (continuous_logIdeleNorm.div_const _).neg).mul continuous_id).subtype_mk _
theorem normOneProjection_of_mem₂ {x : IdeleGroup₃ K} (h : x ∈ I1 K) : nI x = ⟨x, h⟩ := Subtype.ext (by
  have : lg x = 0 := by
    have h' : abI x = 1 := h
    rw [lg, h', Real.log_one]
  show aI _ * x = x
  simp [this, archimedeanScalarIdele_zero])
theorem nI_ratI_mem_Lambda1 (a : Kˣ) : nI (principalIdele₂ K a) ∈ Λ1 K :=
  ⟨a, by rw [normOneProjection_of_mem₂ (ideleNorm_principal_eq_one a)]; rfl⟩
def toC {G : Type} [Monoid G] (μ : G →* ℂˣ) (h : ∀ g, ‖(μ g : ℂ)‖ = 1) : G →* Circle where
  toFun g := ⟨(μ g : ℂ), mem_sphere_zero_iff_norm.2 (h g)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by simp only [map_mul, Units.val_mul]; rfl)
theorem coe_toCircle_apply {G : Type} [Monoid G] (μ : G →* ℂˣ) (h) (g : G) : (toC μ h g : ℂ) = μ g := rfl
theorem continuous_toCircle_character {G : Type} [Monoid G] [TopologicalSpace G] (μ : G →* ℂˣ) (h) (c : Continuous μ) :
    Continuous (toC μ h) :=
  (Units.continuous_val.comp c).subtype_mk _
theorem coe_cont : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
theorem extC' (hA : CompactAbelianCharacterExtension) (H : Subgroup (IdeleGroup₃ K)) (μ : H →* ℂˣ) (hH : IsClosed (H : Set (IdeleGroup₃ K))) (hμ : Continuous μ)
    (hn : ∀ h, ‖(μ h : ℂ)‖ = 1) (hr : ∀ a, ∃ h : principalIdele₂ K a ∈ H, μ ⟨_, h⟩ = 1) :
    ∃ χ : Hecke K, (∀ a, ‖(χ.χ a : ℂ)‖ = 1) ∧ ∀ h : H, χ.χ h = μ h := by
  let S : Subgroup (I1 K) := H.comap (I1 K).subtype
  have hS : IsClosed (S : Set (I1 K)) := hH.preimage continuous_subtype_val
  have hΛ : Λ1 K ≤ S := by
    rintro x ⟨a, e⟩
    show x.1 ∈ H
    have : principalIdele₂ K a = x.1 := e
    rw [← this]; exact (hr a).1
  let j : S →* H := { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have jc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let m : S →* Circle := toC (μ.comp j) fun g => hn _
  have mc : Continuous m := continuous_toCircle_character _ _ (hμ.comp jc)
  have ht : ∀ s : S, (s : I1 K) ∈ Λ1 K → m s = 1 := by
    rintro ⟨⟨x, hx⟩, hs⟩ ⟨a, e⟩
    have e' : principalIdele₂ K a = x := e
    subst e'
    exact Circle.ext (by
      rw [coe_toCircle_apply]
      have := (hr a).2
      exact congrArg Units.val this)
  obtain ⟨χ₁, c₁, e₁⟩ := exists_character_extension_compact_quotient hA (Λ1 K) S hS hΛ m mc ht
  let ξ : Hecke K := Hecke.mk' (fun x => (χ₁ (nI x : I1 K ⧸ Λ1 K) : ℂ))
    (coe_cont.comp (c₁.comp (QuotientGroup.continuous_mk.comp continuous_normOneProjection₄)))
    (fun x y => by rw [map_mul, QuotientGroup.mk_mul, map_mul, Circle.coe_mul])
    (fun a => by
      rw [(QuotientGroup.eq_one_iff _).2 (nI_ratI_mem_Lambda1 a), map_one, Circle.coe_one])
  have ξv : ∀ x, (ξ.χ x : ℂ) = χ₁ (nI x : I1 K ⧸ Λ1 K) := fun x => rfl
  have ξn : ∀ x, ‖(ξ.χ x : ℂ)‖ = 1 := fun x => by rw [ξv]; exact Circle.norm_coe _
  have ξS : ∀ s : S, ξ.χ s.1.1 = μ (j s) := fun s => Units.ext (by
    rw [ξv, normOneProjection_of_mem₂ s.1.2]
    exact congrArg (fun z : Circle => (z : ℂ)) (e₁ s))
  let ν : H →* ℂˣ := μ * (ξ.χ.comp H.subtype)⁻¹
  have νv : ∀ h : H, ν h = μ h * (ξ.χ h)⁻¹ := fun h => rfl
  have νc : Continuous ν := hμ.mul ((ξ.cont.comp continuous_subtype_val).inv)
  have νn : ∀ h, ‖(ν h : ℂ)‖ = 1 := fun h => by
    rw [νv, Units.val_mul, norm_mul, hn, Units.val_inv_eq_inv_val, norm_inv, ξn]; simp
  have νk : ∀ h : H, lg h.1 = 0 → ν h = 1 := fun h e => by
    have hI : h.1 ∈ I1 K := lg_eq e
    have := ξS ⟨⟨h.1, hI⟩, h.2⟩
    rw [νv]
    exact mul_inv_eq_one.2 this.symm
  obtain ⟨C, hC, -, hCx⟩ := idele1_cpt (K := K)
  have d0 := dK0 (K := K)
  let C' : Set (IdeleGroup₃ K) := (fun p : ℝ × IdeleGroup₃ K => aI p.1 * p.2) '' (Set.Icc ((-1 : ℝ) / dK K) ((1 : ℝ) / dK K) ×ˢ C)
  have hC' : IsCompact C' := (isCompact_Icc.prod hC).image (f := fun p : ℝ × IdeleGroup₃ K => aI p.1 * p.2) ((continuous_archimedeanScalarIdele.comp continuous_fst).mul continuous_snd)
  obtain ⟨t, htv⟩ := charR (fun h : H => lg h.1) (continuous_logIdeleNorm.comp continuous_subtype_val)
    (fun x y => logIdeleNorm_mul₂ _ _) ν νc νn νk (Subtype.val ⁻¹' C')
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC') (fun h hl => by
      obtain ⟨q, hq⟩ := hCx (nI h.1).1 (nI h.1).2
      have hqH : principalIdele₂ K q ∈ H := (hr q).1
      have hl' := abs_le.1 hl
      refine ⟨⟨principalIdele₂ K q, hqH⟩ * h, ⟨(lg h.1 / dK K, principalIdele₂ K q * (nI h.1).1), ⟨⟨?_, ?_⟩, hq⟩, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right hl'.1 d0.le
      · exact div_le_div_of_nonneg_right hl'.2 d0.le
      · show aI _ * (principalIdele₂ K q * (aI _ * h.1)) = principalIdele₂ K q * h.1
        rw [aI_neg_eq_inv, mul_left_comm, mul_inv_cancel_left]
      · show lg (principalIdele₂ K q * h.1) = lg h.1
        rw [logIdeleNorm_mul₂, logIdeleNorm_principal, zero_add])
  have av : ∀ x : IdeleGroup₃ K, ((Hecke.abs K (t * Complex.I)).χ x : ℂ) = Complex.exp (t * Complex.I * lg x) := fun x => by
    show (abI x : ℂ) ^ (t * Complex.I) = _
    rw [Complex.cpow_def_of_ne_zero (idelicNorm_ne_zero x), ← Complex.ofReal_log (ideleNorm_pos₂ x).le, mul_comm]; rfl
  refine ⟨ξ.hmul (Hecke.abs K (t * Complex.I)), fun a => ?_, fun h => ?_⟩
  · show ‖((ξ.χ a * (Hecke.abs K (t * Complex.I)).χ a : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, ξn, av, one_mul,
      show (t : ℂ) * Complex.I * lg a = ((t * lg a : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · have e : μ h = ν h * ξ.χ h := by rw [νv]; simp
    rw [e]
    show ξ.χ h * (Hecke.abs K (t * Complex.I)).χ h = _
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, av, htv, mul_comm]
end Xc
theorem extC (h : CompactAbelianCharacterExtension) : IdeleClassUnitaryCharacterExtension := fun K _ H μ hH hμ hn hr => by
  obtain ⟨χ, a, b⟩ := Xc.extC' h H μ hH hμ hn hr
  exact ⟨χ, a, b⟩
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
def Adm (K : Fld) : Prop := ∃ (F L : Fld) (_ : NumberField F), IsTotallyReal F ∧ F ≤ K ∧ K ≤ L ∧ SolStep F L
inductive PrimeCyclicTowerLe : ℕ → Fld → Fld → Prop
  | refl (n : ℕ) (k : Fld) : PrimeCyclicTowerLe n k k
  | step (n : ℕ) (k k' k'' : Fld) [NumberField k'] [NumberField k''] (d : ℕ) (s σ η) (C : CycExt k' k'' d s σ η) :
      PrimeCyclicTowerLe n k k' → d.Prime → PrimeCyclicTowerLe (n + 1) k k''
def Tow (K : Fld) : Prop := ∃ (F : Fld) (_ : NumberField F) (n : ℕ), IsTotallyReal F ∧ PrimeCyclicTowerLe n F K
def IsTowerOverCMField (K : Fld) : Prop := ∃ (k : Fld) (_ : NumberField k) (n : ℕ), IsCMField k ∧ PrimeCyclicTowerLe n k K
def ForallAdmissibleCyclicExtensions (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → Prop) : Prop :=
  Cyc fun k k' _ _ d s σ η C => Adm k → P k k' d s σ η C
section
variable {F K : Fld} [NumberField F] [NumberField K]
def Gd (h : F ≤ K) (A : Isob K) (w : AutomorphicTensorProduct.Pl K) : Prop := ∀ P hP, (PolarisedDeformation.pt F P hP).v = und h w →
  Ine P ⊓ Gal F ≤ Gal K ∧ SphI A (PolarisedDeformation.pt K P hP).v
def IsTensorAt (h : F ≤ K) (R : AutomorphicTensorProduct.Pl K → Prop) (X Z B : Isob K) : Prop :=
  ∀ w, R w → Gd h (X + Z) w → SphI B w ∧ satI B w = tens (satI X w) (satI Z w)
def HasTensorProducts (h : F ≤ K) : Prop := ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, IsTensorAt h (fun _ => True) X Z B
end
def Cmp : Prop := Cyc fun k k' _ _ d s σ η C => ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : k ≤ K), K' = K ⊔ k' →
  k' ≤ K ∨ ∃ (t : G) (τ : _), t⁻¹ * s ∈ Gal k' ∧ CycExt K K' d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)
def TwF : Prop := (∀ n k K, PrimeCyclicTowerLe n k K → k ≤ K ∧ (FiniteDimensional ℚ k → FiniteDimensional ℚ K) ∧ (∀ m, n ≤ m → PrimeCyclicTowerLe m k K) ∧
    (∀ m K', PrimeCyclicTowerLe m K K' → PrimeCyclicTowerLe (n + m) k K') ∧ (∀ X : Fld, FiniteDimensional ℚ X → FiniteDimensional ℚ k → PrimeCyclicTowerLe n (k ⊔ X) (K ⊔ X)) ∧
    (FiniteDimensional ℚ k → Adm k → Adm K)) ∧
  (∀ k K : Fld, FiniteDimensional ℚ k → SolStep k K → ∃ n, PrimeCyclicTowerLe n k K) ∧
  (∀ (k K : Fld) [NumberField k] [NumberField K], SolStep k K → k ≠ K → ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s σ η : _),
    d.Prime ∧ CycExt k k₁ d s σ η ∧ SolStep k₁ K ∧ k₁.relfinrank K < k.relfinrank K) ∧
  (∀ k K X : Fld, FiniteDimensional ℚ X → k ≤ X → SolStep k K → SolStep X (K ⊔ X) ∧ X.relfinrank (K ⊔ X) ≤ k.relfinrank K) ∧
  (∀ (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ), HasFiniteLevel₅ χ → ∃ K : Fld, SolStep k K ∧ ∀ g : Gal k, (g : G) ∈ Gal K ↔ χ g = 1) ∧
  (∀ (k : Fld) [NumberField k], (IsTotallyReal k ∨ IsCMField k → Adm k) ∧ (Tow k ∨ IsTowerOverCMField k → Adm k) ∧ (IsTowerOverCMField k → IsTotallyComplex k)) ∧
  ∀ (k X : Fld) [NumberField k] [NumberField X], ∃ _ : NumberField (k ⊔ X : Fld),
    (IsTotallyReal X → IsCMField k → IsCMField (k ⊔ X : Fld)) ∧ (IsTotallyReal X → IsTotallyReal k → IsTotallyReal (k ⊔ X : Fld))
def SplitImaginaryQuadraticExists₂ : Prop := ∀ (N : Fld) [NumberField N] (R : Finset (AutomorphicTensorProduct.Pl Q0)), ∃ (E : Fld) (_ : NumberField E) (s σ : _) (χ : Hecke Q0),
  IsCMField E ∧ CycExt Q0 E 2 s σ χ ∧ (∀ r ∈ R, lch χ r = 1) ∧ ∀ (K : Fld) [NumberField K], K ≤ N → ¬ E ≤ K ∧
    ∃ p : AutomorphicTensorProduct.Pl K, und (rationals_le K) p ∉ R ∧ ¬ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ).Unr p
def TemperedOverAdmissible : Prop := ∀ (K : Fld) [NumberField K], Adm K → TemperedAtInfinityOfSupercuspidal K
def CyclicInductionAndBaseChange : Prop := ForallAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def ComplexCyclicInductionAndBaseChange : Prop := ForallAdmissibleCyclicExtensions fun k k' _ _ d _ _ _ C => IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k') → AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def AIm : Prop := ForallAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => AllAutomorphicInduction C.le
def BCm : Prop := ForallAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => AllUnitaryCuspFormsHaveBaseChange C.le
def NonUnitaryIsobaricCyclicTransfer : Prop := Cyc fun k k' _ _ _ _ _ _ C =>
  (AllUnitaryCuspFormsHaveBaseChange C.le → ∀ A : Isob k, ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A') ∧ ∀ w, SphI A (und C.le w) →
    SphI A' w ∧ satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w)) ∧
  (AllAutomorphicInduction C.le → ∀ B : Isob k', ∃ A, (AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A) ∧ ∀ v, UnrIn C.le v → (∀ w, und C.le w = v → SphI B w) →
    SphI A v ∧ eulerPolynomial₂ (satI A v) = CMBaseChange.inducedEulerFactor C.le B v)
def CyclicTransferInfinitesimalCharacters : Prop := ForallAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le))) ∧ (IsWeakAutomorphicInduction C.le A' A →
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ')
def InfCharTensorTotallyComplex : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (X Z A : Isob k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit A →
  IsWeakTensorProduct₂ X Z A → ∀ φ, isobaricInfinitesimalCharacter A φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·)
def InfCharTensorAdmissible : Prop := ∀ (k : Fld) [NumberField k] (X Z A : Isob k), Adm k → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit A →
  IsWeakTensorProduct₂ X Z A → ∀ φ, isobaricInfinitesimalCharacter A φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·)
def AlgebraicTwistSeparation : Prop := ∀ (Ψ Ψ' 𝒞 W I : Type) [CommGroup Ψ] [CommGroup Ψ'] [MulAction Ψ 𝒞] [Fintype I] (lam : I → Ψ' →* Ψ)
  (Un : W → Subgroup Ψ) (U : W → Subgroup Ψ') (val : W → Ψ →* ℂˣ) (Sp : W → 𝒞 → Prop) (ev : W → 𝒞 → Multiset ℂ)
  (Y : I → W → Multiset ℂ) (S : Ψ' → Multiset 𝒞),
  (∀ w ψ i, ψ ∈ U w → lam i ψ ∈ Un w) → (∀ ψ, ∀ᶠ w in cofinite, ψ ∈ U w) → (∀ ρ, ∀ᶠ w in cofinite, Sp w ρ) →
  (∀ w ρ χ, Sp w ρ → (Sp w (χ • ρ) ↔ χ ∈ Un w) ∧ (χ ∈ Un w → ev w (χ • ρ) = (ev w ρ).map ((val w χ : ℂ) * ·))) →
  (∀ w ρ, Sp w ρ → 0 ∉ ev w ρ) → (∀ i w, 0 ∉ Y i w) →
  (∀ A B : Multiset 𝒞, (∀ᶠ w in cofinite, A.bind (ev w) = B.bind (ev w)) → A = B) →
  (∀ ψ w, ψ ∈ U w → (∀ ρ ∈ S ψ, Sp w ρ) ∧ (S ψ).bind (ev w) = ∑ i, (Y i w).map ((val w (lam i ψ) : ℂ) * ·)) →
  (∀ i₀ (T : Finset W), ∃ w₀ ∉ T, ∃ ψ, (∀ w ∈ T, ψ ∈ U w) ∧
    ∀ J : Finset I, J.Nonempty → i₀ ∉ J → ∏ i ∈ J, (lam i ψ / lam i₀ ψ) ∉ Un w₀) →
  (∀ i₀ w w₀ (N : ℕ), ∃ ψ ∈ U w ⊓ U w₀, ∀ i, i ≠ i₀ → N < orderOf (val w (lam i ψ / lam i₀ ψ))) →
  ∃ X : I → Multiset 𝒞, S 1 = ∑ i, X i ∧ ∀ i w, (∀ ρ ∈ X i, Sp w ρ) ∧ (X i).bind (ev w) = Y i w
def Mark : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (T : Finset (AutomorphicTensorProduct.Pl K)) (w : AutomorphicTensorProduct.Pl K) (N : ℕ),
  (∃ ψ : Hecke K, Fin0 ψ ∧ UH ψ ∧ (∀ x, und h x = und h w ∨ (∃ t ∈ T, und h x = und h t) → ψ.Unr x) ∧
    N < orderOf (lch ψ w (SymplecticTransfer.unif w)) ∧ ∀ x, x ≠ w → und h x = und h w → lch ψ x = 1) ∧
  ((∀ t ∈ T, und h w ≠ und h t) → ∃ ψ : Hecke K, Fin0 ψ ∧ UH ψ ∧ (∀ x, (∃ t ∈ T, und h x = und h t) → ψ.Unr x) ∧
    (∀ x, x ≠ w → und h x = und h w → lch ψ x = 1) ∧
    ∃ u : (ptV K w).Kˣ, ‖(u : (ptV K w).K)‖ = 1 ∧ N < orderOf (lch ψ w u))
def Step1 : Prop := ForallAdmissibleCyclicExtensions fun k K _ _ _ _ _ _ C => ∀ (F : Fld) [NumberField F] (h : F ≤ k), HasTensorProducts h →
  ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, IsTensorAt (h.trans C.le) (fun w => SplitIn C.le (und C.le w)) X Z B ∧
    ∀ w, Gd (h.trans C.le) (X + Z) w → SphI B w
def AuxiliaryFieldAtInertPlace : Prop := Cyc fun k K _ _ d _ _ _ C => ∀ w : AutomorphicTensorProduct.Pl K, UnrIn C.le (und C.le w) → ¬ SplitIn C.le (und C.le w) →
  ∃ (X M K' : Fld) (_ : NumberField X) (_ : NumberField M) (_ : NumberField K') (n : ℕ) (a : K ≤ K') (b : M ≤ K'),
    M = k ⊔ X ∧ K' = K ⊔ X ∧ IsTotallyReal X ∧ PrimeCyclicTowerLe n K K' ∧
    (∀ P hP, (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w → Ine P ≤ Gal X) ∧
    (∃ x, und a x = w ∧ fd a x = 1 ∧ SplitIn b (und b x)) ∧
    ∀ᶠ x in cofinite, ¬ d ∣ fQ x → SplitIn C.le (und C.le (und a x)) ∧ fd a x = 1 ∧ SplitIn b (und b x)
def BCt : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), Adm k → PrimeCyclicTowerLe n k K → ∀ A : Isob k,
  ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def TPc : Prop := ∀ (n : ℕ) (F k K : Fld) [NumberField F] [NumberField k] [NumberField K] (h : F ≤ k) (h' : k ≤ K),
  IsTotallyReal F → IsCMField k → PrimeCyclicTowerLe n k K → HasTensorProducts (h.trans h')
def TensorProductsOverTowers : Prop := ∀ (n : ℕ) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyReal F → PrimeCyclicTowerLe n F K → HasTensorProducts h
def TPw (K : Fld) [NumberField K] : Prop := ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → CMBaseChange.IsTemperedAlmostEverywhere₃ X → ∃ B, AutomorphicTensorProduct.Unit B ∧ IsWeakTensorProduct₂ X Z B
def TPu : Prop := ∀ (K : Fld) [NumberField K], Tow K ∨ IsTowerOverCMField K → TPw K
def TemperedAtSphericalPlaces₂ : Prop := ∀ (K : Fld) [NumberField K] (X : Isob K), Adm K → AutomorphicTensorProduct.Unit X → CMBaseChange.IsTemperedAlmostEverywhere₃ X → ∀ v, SphI X v → CMBaseChange.Tp X v
def C4g : Prop := ∀ (K : Fld) [NumberField K] (π : Cusp K (Fin 2)), TPw K → π.Unitary →
  (∀ v, (π.loc v).Sph → CMBaseChange.Tp {cf π two_pos} v) → ∃ S : ℕ → Isob K, S 0 = CMBaseChange.heckeCharIsobaric (Hecke.one K) ∧ S 1 = {cf π two_pos} ∧ ∀ j, AutomorphicTensorProduct.Unit (S j) ∧
    rank (S j) = j + 1 ∧ ∀ v a b, (π.loc v).Sph → sat (π.loc v) = {a, b} → SphI (S j) v ∧ satI (S j) v = TensorProductLocalParameters.hsym a b j
end SolubleTowers
end
end
section
open NumberField Filter Topology WithZero
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.CharacterRoots
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
theorem root {K : Fld} [NumberField K] {p : ℕ} (hp : p.Prime) (ω : Hecke K) {n : ℕ} (n0 : 0 < n) (hn : ∀ a, ω.χ a ^ n = 1)
    (h0 : ∀ x, ω.χ (x, 1) = 1) (h : ∀ v (ζ : (F.FinitePlaceCompletion v)ˣ), ζ ^ p = 1 → ω.loc v ζ = 1) :
    ∃ φ : Hecke K, (∀ x, φ.χ (x, 1) = 1) ∧ ∀ a, φ.χ a ^ p = ω.χ a := by
  have hS := LocalCoefficients.BaseChangeRankOne.unr_ae ω
  let S := (eventually_cofinite.1 hS).toFinset
  have hS' : ∀ v ∉ S, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ω.loc v) := fun v hv => by simpa [S] using hv
  obtain ⟨T, hd, hT⟩ := B.exists_pow_eq_of_local_pow (chebotarev ClassFieldsTheory.chebotarev_holds₂) K S hp
  let U : Subgroup (IdeleGroup₄ K) := IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ S ∪ T, (powMonoidHom (n * p)).range.comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ S ∪ T, ∃ y, y ^ (n * p) = evI t a := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  let f : IdeleGroup₄ K × Kˣ × U →* IdeleGroup₄ K := (powMonoidHom p).coprod ((principalIdele₄ K).coprod U.subtype)
  have fa : ∀ x u y, f (x, u, y) = x ^ p * (principalIdele₄ K u * y) := fun _ _ _ => rfl
  obtain ⟨μ, hμ⟩ := B.extend_div (A := ℂˣ) (fun m hm a => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hm)
      exact ⟨Units.mk0 z (by rintro rfl; simp [hm, eq_comm] at hz), Units.ext hz⟩) f
      (ω.χ.comp (MonoidHom.fst _ _)) (by
    rintro ⟨x, u, y, hy⟩ hx
    have hz : x ^ p * (principalIdele₄ K u * y) = 1 := hx
    obtain ⟨y1, y2⟩ := (mU y).1 hy
    have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ K u) := fun v => (ideleComponent_principalIdele₂ v u).symm
    have ev : ∀ v, evI v x ^ p * (evI v (principalIdele₄ K u) * evI v y) = 1 := fun v => by
      simpa using congrArg (evI v) hz
    obtain ⟨b, rfl⟩ := hT u (fun v hv => by
      have := congrArg (fun a : (F.FinitePlaceCompletion v)ˣ => Valued.v (a : F.FinitePlaceCompletion v)) (ev v)
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        mem_idelesUnitOutside₂.1 y1 v hv, mul_one, Units.val_one, map_one] at this
      rw [ord_eq, dvd_neg, e, eq_inv_of_mul_eq_one_right this, log_inv, dvd_neg, log_pow]
      exact Dvd.intro _ rfl) fun t ht => by
      obtain ⟨z, hz⟩ := y2 t (Finset.mem_union_right _ ht)
      refine ⟨(evI t x * z ^ n)⁻¹, ?_⟩
      rw [inv_pow, mul_pow, ← pow_mul, hz, e, eq_inv_iff_mul_eq_one, mul_left_comm, ev]
    have ev' : ∀ v, evI v (x * principalIdele₄ K b) ^ p * evI v y = 1 := fun v => by
      rw [← ev v, map_mul, mul_pow, map_pow, map_pow, mul_assoc]
    have key : ω.χ (x * principalIdele₄ K b) = 1 := by
      rw [LocalCoefficients.BaseChangeRankOne.split, h0, one_mul, LocalCoefficients.BaseChangeRankOne.fin_prod ω ∅ _ fun v _ => ?_, Finset.prod_empty]
      by_cases hv : v ∈ S
      · obtain ⟨z, hz⟩ := y2 v (Finset.mem_union_left _ hv)
        have := h v (evI v (x * principalIdele₄ K b) * z ^ n) (by rw [mul_pow, ← pow_mul, hz, ev'])
        rwa [map_mul, map_pow, ω.loc_apply v z, hn, mul_one] at this
      · have := congrArg (fun a : (F.FinitePlaceCompletion v)ˣ => Valued.v (a : F.FinitePlaceCompletion v)) (ev' v)
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Valuation.map_mul, Valuation.map_pow,
          mem_idelesUnitOutside₂.1 y1 v hv, mul_one, Units.val_one, map_one] at this
        refine hS' v hv _ ?_
        have h1 := (pow_eq_one_iff_left hp.ne_zero).1 this
        generalize evI v (x * principalIdele₄ K b) = c at h1
        have h2 : Valued.v ((c⁻¹ : (F.FinitePlaceCompletion v)ˣ) : F.FinitePlaceCompletion v) = 1 := by simp [h1]
        have h3 := Valued.toNormedField.norm_le_one_iff.2 h1.le
        have h4 := Valued.toNormedField.one_le_norm_iff.2 h1.ge
        exact le_antisymm h3 h4
    rwa [map_mul, show ω.χ (principalIdele₄ K b) = 1 from ω.triv b, mul_one] at key)
  have hU : ∀ y ∈ U, μ y = 1 := fun y hy => by simpa [fa] using hμ (1, 1, ⟨y, hy⟩)
  refine ⟨⟨μ, cont_of_ker μ (s := U) ?_ hU, fun u => show μ (principalIdele₄ K u) = 1 by simpa [fa] using hμ (1, u, 1)⟩,
    fun x => hU _ ((mU _).2 ⟨mem_idelesUnitOutside₂.2 fun v _ => by rw [ideleComponent_infinite_eq_one₂]; simp, fun t _ => ⟨1, by rw [ideleComponent_infinite_eq_one₂, one_pow]⟩⟩),
    fun a => by simpa [fa] using hμ (a, 1, 1)⟩
  have : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ v ∈ S ∪ T, ∃ y, evI v a = y ^ (n * p) := (eventually_all_finset _).2 fun v _ =>
    (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v (mul_pos n0 hp.pos).ne')
  filter_upwards [this, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h ha
  exact (mU a).2 ⟨ha, fun t ht => (h t ht).imp fun _ => Eq.symm⟩
theorem norm_root {F L : Type} [Field F] [Field L] [Algebra F L] {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (d : Module.finrank F L = p ^ b) {ζ : L} (h : ζ ^ p = 1) : Algebra.norm F ζ = 1 := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (d ▸ pow_pos hp.pos b)
  by_cases e : ζ = 1
  · simp [e]
  have i : IsIntegral F ζ := .of_finite _ _
  have := Fact.mk hp
  have h1 : (minpoly F ζ).natDegree < p := by
    have z : Polynomial.aeval ζ (Polynomial.cyclotomic p F) = 0 := by
      have := geom_sum_mul ζ p
      rw [h, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 e)] at this
      simpa [Polynomial.cyclotomic_prime] using this
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ z) (Polynomial.cyclotomic_ne_zero _ _)
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at this
    have := hp.pos
    omega
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (d ▸ minpoly.degree_dvd i)
  have : j = 0 := by
    by_contra c
    exact h1.not_ge (hj ▸ Nat.le_self_pow c p)
  obtain ⟨a, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (by rw [hj, this, pow_zero])
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Algebra.norm_algebraMap, d, pow_succ', pow_mul, (algebraMap F L).injective (by rw [map_pow, h, map_one] : algebraMap F L (a ^ p) = algebraMap F L 1), one_pow]
end SolubleTowers.CharacterRoots
namespace SolubleTowers
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement CharacterRoots
theorem rtH : RtH := fun K _ p ω hp ⟨h1, h0⟩ h _ => by
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
  have hn' : ∀ a, ω.χ a ^ n = 1 := fun a => DFunLike.congr_fun hn a
  obtain ⟨φ, a, b⟩ := root hp ω n0 hn' h0 h
  exact ⟨φ, ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨p * n, mul_pos hp.pos n0, MonoidHom.ext fun x => by
    rw [MonoidHom.pow_apply, pow_mul, b, hn']; rfl⟩, a⟩, b⟩
theorem rtG (hR : RtH) (hA : ArtinReciprocityForCharacters) : RtG := fun K K' _ _ h p ψ hp hψ tc H => by
  have le : Gal K' ≤ Gal K := fun g hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)
  let ψ' := ψ.comp (Subgroup.inclusion le)
  have hψ' : HasFiniteLevel₅ ψ' := ClassFieldsTheory.D.HasFiniteLevel₄.res hψ le
  obtain ⟨η, a1, a2⟩ := (hA K').1 ψ' hψ'
  obtain ⟨ξ, b1, b2⟩ := hR K' p η hp (((hA K').2.2 ψ' η hψ' a1).1.1 fun φ c hc => by
      exfalso
      refine IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K' Qb)) ?_
      refine ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_)
      exact (hc x).symm.trans (congrArg φ (mem_Gal.1 c.2 x x.2))) (fun v ζ hζ => by
      let y := ptV K' v
      let x := ptP K inferInstance y.P y.max
      have l : x.IsLocalExtension y := ⟨h, rfl⟩
      obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity y ζ
      have e : BaseChangeAndInduction.lch η v (weilReciprocityMap y w) = ψ ⟨w, le (ClassFieldsTheory.D.weilGroup_le_galoisGroup₂ y w.2)⟩ :=
        (η.loc_apply v _).trans ((a1 _).trans ((congrArg _ (LocalCoefficients.BaseChangeRankOne.atI_eq_jI v _).symm).trans
          (ClassFieldsTheory.D.lc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity y hψ' w)))
      rw [e]
      rcases H y.P y.max with H | ⟨b, b0, H⟩
      · refine H _ (((weil.ker y w w.2).1.1 ?_).1)
        have := completion_ord_zpow (weilReciprocityMap y w) p
        rw [zpow_natCast, hζ, ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity] at this
        simpa [od, hp.ne_zero] using this
      · have wx : (w : G) ∈ x.W := ((weil.sub x y l).1.le w.2).1
        have n := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y l ⟨w, wx⟩ w rfl
        have ex : ∃ f, x.IsExt y f := (F.ext x y l).exists
        rw [Pt.nm, dif_pos ex, @norm_root _ _ _ _ ex.choose.toAlgebra p b hp b0
          ((locDeg l ex.choose_spec).trans H) _ (by rw [← Units.val_pow_eq_pow_val, hζ]; rfl)] at n
        refine (ClassFieldsTheory.D.lc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity x (χ := ψ) hψ ⟨w, wx⟩).symm.trans ?_
        rw [Units.val_eq_one.1 n, map_one]) tc
  obtain ⟨φ, c1, c2⟩ := (hA K').2.1 ξ b1.1
  refine ⟨φ, c1, fun g g' e => ?_⟩
  obtain ⟨F1, d1, d2, d3⟩ := hecke_lift (ClassFieldsTheory.D.HasFiniteLevel₄.cont c1)
  obtain ⟨F2, e1, e2, e3⟩ := hecke_lift (ClassFieldsTheory.D.HasFiniteLevel₄.cont hψ')
  have := A.dense_phi ClassFieldsTheory.classFieldTheory_of_reciprocity (Z := {z | F1 z ^ p = F2 z}) (isClosed_eq (d1.pow p) e1) (fun a => by
    have := b2 a
    rw [c2, a1, d3, e3, inv_pow, inv_inj] at this
    exact this) g
  rw [Set.mem_setOf_eq, d2, e2] at this
  exact this.trans (congrArg ψ (Subtype.ext e))
end SolubleTowers
end
end
section
open NumberField Filter WithZero
open scoped Classical Pointwise
open scoped Valued
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
namespace ImaginaryQuadraticFields
open WeilDeligneTheory.F (od completion_ord_mul CompletionUnits mem_completionUnits_iff_ord mem_completionUnits_iff_valued completion_ord_eq_iff)

def un (x : Pt) (z : ℂˣ) : Chr x := MonoidHom.mk' (fun a => z ^ od a) fun a b => by rw [completion_ord_mul, zpow_add]
theorem unramifiedChar_apply (x : Pt) (z : ℂˣ) (a : x.Kˣ) : un x z a = z ^ od a := rfl
theorem cont_ker {x : Pt} (l : Chr x) (h : IsOpen (l.ker : Set x.Kˣ)) : Continuous l :=
  continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
    filter_upwards [h.mem_nhds (one_mem _)] with a ha
    exact (MonoidHom.mem_ker.1 ha).symm))
theorem continuous_unramifiedChar₃ (x : Pt) (z : ℂˣ) : Continuous (un x z) :=
  cont_ker _ (Subgroup.isOpen_mono (H₁ := CompletionUnits x.v) (fun a ha => by
    rw [MonoidHom.mem_ker, unramifiedChar_apply, mem_completionUnits_iff_ord.1 ha, zpow_zero]) (WeilDeligneTheory.F.isOpen_completionUnits x.v))
theorem isOfFinOrder_unramifiedChar (x : Pt) {z : ℂˣ} (h : IsOfFinOrder z) : IsOfFinOrder (un x z) := by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => ?_⟩
  rw [MonoidHom.pow_apply, unramifiedChar_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, e, one_zpow,
    MonoidHom.one_apply]
theorem unramifiedChar_uniformizer (x : Pt) (z : ℂˣ) : un x z (SymplecticTransfer.unif x.v) = z := by
  rw [unramifiedChar_apply, show od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x, zpow_one]
theorem od_eq_zero_of_norm_eq_one {x : Pt} {u : x.Kˣ} (h : ‖(u : x.K)‖ = 1) : od u = 0 :=
  LocalCoefficients.Loc.od_eq_of_norm_eq₂ (k := 0) (by rw [neg_zero, zpow_zero]; exact h)

theorem ex_root (N : ℕ) : ∃ z : ℂˣ, IsOfFinOrder z ∧ N < orderOf z := by
  have hp := Complex.isPrimitiveRoot_exp (N + 1) (by omega)
  refine ⟨Units.mk0 _ (hp.ne_zero (by omega)), ?_⟩
  have o : orderOf (Units.mk0 _ (hp.ne_zero (by omega))) = N + 1 := by
    rw [← orderOf_units]; exact hp.eq_orderOf.symm
  exact ⟨orderOf_pos_iff.1 (by omega), by omega⟩

theorem ram_ex (x : Pt) (N : ℕ) : ∃ τ : Chr x, Continuous τ ∧ IsOfFinOrder τ ∧ ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ N < orderOf (τ u) := by
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  obtain ⟨n₀, p0, hn₀⟩ : ∃ n₀ : ℕ, 0 < n₀ ∧ Valued.v ((n₀ : ℕ) : x.K) < 1 := by
    refine ⟨Ideal.absNorm x.v.asIdeal, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 x.v.ne_bot), ?_⟩
    have h1 : ((Ideal.absNorm x.v.asIdeal : ℕ) : 𝓞 x.k) ∈ x.v.asIdeal := Ideal.absNorm_mem _
    have h2 := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := x.k) x.v _).2 h1
    have h3 := WeilDeligneTheory.F.val_alg x.v (algebraMap (𝓞 x.k) x.k ((Ideal.absNorm x.v.asIdeal : ℕ) : 𝓞 x.k))
    simp only [map_natCast] at h3 h2
    rw [h3]
    exact h2
  have va : Valued.v (1 + (n₀ : x.K)) = 1 := Valuation.map_one_add_of_lt _ hn₀
  obtain ⟨a, ha⟩ : ∃ a : x.Kˣ, (a : x.K) = 1 + (n₀ : x.K) :=
    ⟨Units.mk0 (1 + (n₀ : x.K)) fun e => by simp [e] at va, rfl⟩
  have aU : a ∈ CompletionUnits x.v := mem_completionUnits_iff_valued.2 (by rw [ha]; exact va)
  obtain ⟨b, hb⟩ : ∃ b : x.Kˣ, b = a ^ N.factorial := ⟨_, rfl⟩
  have bU : b ∈ CompletionUnits x.v := hb ▸ pow_mem aU _
  have b1 : (b : x.K) - 1 ≠ 0 := fun e => by
    have e1 : ((1 + n₀ : ℕ) : x.K) ^ N.factorial = 1 := by
      have : (b : x.K) = 1 := sub_eq_zero.1 e
      rw [hb, Units.val_pow_eq_pow_val, ha] at this
      exact_mod_cast this
    have e2 : (1 + n₀) ^ N.factorial = 1 := by exact_mod_cast e1
    have e3 := (Nat.pow_eq_one.1 e2)
    have := N.factorial_ne_zero
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, exp (-(n : ℤ)) < Valued.v ((b : x.K) - 1) := by
    have v0 : Valued.v ((b : x.K) - 1) ≠ 0 := (Valuation.ne_zero_iff _).2 b1
    refine ⟨(-(log (Valued.v ((b : x.K) - 1))) + 1).toNat, ?_⟩
    conv_rhs => rw [← exp_log v0]
    rw [exp_lt_exp]
    have := Int.self_le_toNat (-(log (Valued.v ((b : x.K) - 1))) + 1)
    omega
  obtain ⟨U, o, fi, hU⟩ := WeilDeligneTheory.F.exists_isOpen_finiteIndex_inf_units_le (WeilDeligneTheory.F.isOpen_principalUnits₃ x.v (-(n : ℤ)))
  have nb : b ∉ U := fun h => absurd (hU b h bU).2 (not_le.2 hn)
  have ne1 : (b : x.Kˣ ⧸ U) ≠ 1 := fun h => nb ((QuotientGroup.eq_one_iff b).1 h)
  have _ : NeZero (Monoid.exponent (x.Kˣ ⧸ U) : ℂ) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite (G := x.Kˣ ⧸ U))⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (x.Kˣ ⧸ U) ℂ ne1
  obtain ⟨l, hl⟩ : ∃ l : Chr x, l = φ.comp (QuotientGroup.mk' U) := ⟨_, rfl⟩
  have lU : ∀ a ∈ U, l a = 1 := fun a ha => by
    rw [hl]
    show φ a = 1
    rw [(QuotientGroup.eq_one_iff a).2 ha, map_one]
  have lb : l b ≠ 1 := by rw [hl]; exact hφ
  have ln : ∀ a, l a ^ U.index = 1 := fun a => by
    rw [← map_pow]; exact lU _ (U.pow_index_mem a)
  have i0 : 0 < U.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨l, cont_ker _ (Subgroup.isOpen_mono (fun a ha => MonoidHom.mem_ker.2 (lU a ha)) o),
    isOfFinOrder_iff_pow_eq_one.2 ⟨U.index, i0, MonoidHom.ext fun a => by
      rw [MonoidHom.pow_apply, ln, MonoidHom.one_apply]⟩, a, ?_, ?_⟩
  · have h0 : od a = 0 := mem_completionUnits_iff_ord.1 aU
    refine (LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od a).trans ?_
    rw [h0]
    simp
  · by_contra hc
    have p0 : 0 < orderOf (l a) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, i0, ln a⟩)
    have d : orderOf (l a) ∣ N.factorial := Nat.dvd_factorial p0 (not_lt.1 hc)
    exact lb (by rw [hb, map_pow]; exact orderOf_dvd_iff_pow_eq_one.1 d)

theorem mark_aux (hX : FiniteOrderCharactersWithComponents) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (T : Finset (AutomorphicTensorProduct.Pl K)) (w : AutomorphicTensorProduct.Pl K)
    (τ : Chr (ptV K w)) (c : Continuous τ) (o : IsOfFinOrder τ) :
    ∃ ψ : Hecke K, Fin0 ψ ∧ UH ψ ∧ lch ψ w = τ ∧
      ∀ x, x ≠ w → (und h x = und h w ∨ ∃ t ∈ T, und h x = und h t) → lch ψ x = 1 := by
  obtain ⟨ξ, ξw, ξx⟩ : ∃ ξ : ∀ x : AutomorphicTensorProduct.Pl K, Chr (ptV K x), ξ w = τ ∧ ∀ x, x ≠ w → ξ x = 1 :=
    ⟨fun x => if e : x = w then e ▸ τ else 1, by simp, fun x e => by simp [e]⟩
  obtain ⟨ψ, f, u, e⟩ := hX K (insert w (BaseChangeAndInduction.ov h (und h w) ∪ T.biUnion fun t => BaseChangeAndInduction.ov h (und h t))) ξ (fun x hx => by
    by_cases ex : x = w
    · subst ex; rw [ξw]; exact ⟨c, o⟩
    · rw [ξx x ex]; exact ⟨continuous_const, orderOf_pos_iff.1 (by rw [orderOf_one]; omega)⟩)
  refine ⟨ψ, f, u, (e w (Finset.mem_insert_self _ _)).trans ξw, fun x ex hx => ?_⟩
  refine (e x (Finset.mem_insert_of_mem ?_)).trans (ξx x ex)
  rcases hx with hx | ⟨t, ht, hx⟩
  · exact Finset.mem_union_left _ (AutomorphicTensorProduct.mem_placesOver₅.2 hx)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, AutomorphicTensorProduct.mem_placesOver₅.2 hx⟩)

theorem unramified_of_localChar_eq_unramifiedChar {K : Fld} [NumberField K] {ψ : Hecke K} {x : AutomorphicTensorProduct.Pl K} {z : ℂˣ} (e : lch ψ x = un (ptV K x) z) : ψ.Unr x := by
  intro u hu
  have h0 : od (v := x) u = 0 := od_eq_zero_of_norm_eq_one (x := ptV K x) hu
  have e1 : lch ψ x u = z ^ od (v := x) u := by rw [e]; rfl
  show lch ψ x u = 1
  rw [e1, h0, zpow_zero]
theorem unr_one {K : Fld} [NumberField K] {ψ : Hecke K} {x : AutomorphicTensorProduct.Pl K} (e : lch ψ x = 1) : ψ.Unr x := by
  intro u hu
  have : lch ψ x u = 1 := by rw [e]; rfl
  exact this

theorem mark (hX : FiniteOrderCharactersWithComponents) : Mark := fun F K _ _ h T w N => by
  refine ⟨?_, fun hT => ?_⟩
  · obtain ⟨z, zf, zo⟩ := ex_root N
    obtain ⟨ψ, f, u, e, e'⟩ := mark_aux hX h T w (un _ z) (continuous_unramifiedChar₃ _ z) (isOfFinOrder_unramifiedChar _ zf)
    refine ⟨ψ, f, u, fun x hx => ?_, ?_, fun x ex hx => e' x ex (Or.inl hx)⟩
    · by_cases ex : x = w
      · exact ex ▸ unramified_of_localChar_eq_unramifiedChar e
      · exact unr_one (e' x ex hx)
    · have e2 : lch ψ w (SymplecticTransfer.unif w) = z := by rw [e]; exact unramifiedChar_uniformizer (ptV K w) z
      rw [e2]; exact zo
  · obtain ⟨τ, c, o, b, hb, ob⟩ := ram_ex (ptV K w) N
    obtain ⟨ψ, f, u, e, e'⟩ := mark_aux hX h T w τ c o
    refine ⟨ψ, f, u, fun x ⟨t, ht, hx⟩ => ?_, fun x ex hx => e' x ex (Or.inl hx), b, hb, by rw [e]; exact ob⟩
    have ex : x ≠ w := fun ex => hT t ht (ex ▸ hx)
    exact unr_one (e' x ex (Or.inr ⟨t, ht, hx⟩))
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
namespace SolubleTowers
theorem extA : CompactAbelianCharacterExtension := fun _ _ _ _ _ _ H μ hH hμ => CharacterNonvanishing.ext H μ hH hμ
end SolubleTowers
end
section
open Filter
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers

theorem algebraicTwistSeparation_holds : AlgebraicTwistSeparation := by
  intro Ψ Ψ' 𝒞 W I _ _ _ _ lam Un U val Sp ev Y S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  let d : GroupRingCancellation.SeparationHypotheses₂ Ψ Ψ' 𝒞 W I := ⟨lam, Un, U, val, Sp, ev, Y, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  choose X hs he using d.key
  choose M hM using fun i => GroupRingCancellation.exists_tz_eq_of_nonneg (X i) (d.eff X hs he i)
  refine ⟨M, GroupRingCancellation.multisetToFinsuppInt_inj ?_, fun i w => ⟨d.spherical_ofMultiset_iff.1 (by rw [hM]; exact hs i w), GroupRingCancellation.multisetToGroupRing_inj ?_⟩⟩
  · have := d.sum_eq X hs he 1
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM, map_one, GroupRingCancellation.act_one]
  · change GroupRingCancellation.tb ((M i).bind (d.ev w)) = GroupRingCancellation.tb (d.Y i w)
    rw [← d.eval_ofMultiset, hM, he]

end SolubleTowers
end
end
