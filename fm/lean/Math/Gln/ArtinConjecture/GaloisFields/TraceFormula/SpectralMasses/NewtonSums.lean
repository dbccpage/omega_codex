import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.Masses
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMassNewtonSums
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AW.Places

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AsaiFamilyMasses ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mem_floor (Tw : Tower2 k) (i : Fam Tw) (τ : Mem Tw i) : τ.1 ∈ Tw.Floor i.1 := by
  obtain ⟨t₀, -, hF⟩ := i.2.2
  exact ((Set.ext_iff.1 hF τ.1).1 τ.2.1).1

theorem trp_W0_eq_powerSum (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i)
    (p : (places k).P) (hp : wOf p ∉ Tw.S) :
    (W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2 =
      ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum := by
  have ht : τ.1 ∈ Tw.Floor i.1 := mem_floor Tw i τ
  obtain ⟨⟨v, b, m⟩, hbm⟩ := p
  have hv : v.1 ∉ Tw.S := by
    intro h
    apply hp
    simp only [wOf]
    split_ifs
    · exact (ArtinGaloisProofs.g1true.conjOf_mem_iff Tw _).2 h
    · exact h
  obtain ⟨hnorm, hconj, hshape⟩ := hM k Tw n i.1 hk hN τ.1 ht v.1 hv
  have hcard : (satAt Tw τ.1 v.1).card = 2 * n + 1 := (ArtinGaloisProofs.g1true.satAt_card Tw ht _ hv).trans hN
  show (if (places k).split v then
      (if b = true then (starRingEnd ℂ) (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace
        else (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace)
    else ((pointAt Tw n i τ.1 v).val.val ^ (m : ℕ)).trace) = _
  by_cases hs : (places k).split v
  · rw [if_pos hs]
    have hz0 : (zeta Tw i v : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hd : ∀ a : Fin (2 * n + 1), ‖(satAt Tw τ.1 v.1).toList.getD a.val 1‖ = 1 := by
      intro a
      have hl : a.val < (satAt Tw τ.1 v.1).toList.length := by rw [Multiset.length_toList, hcard]; exact a.isLt
      rw [List.getD_eq_getElem _ _ hl]
      exact hnorm _ (Multiset.mem_toList.1 (List.getElem_mem hl))
    have hU : Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
      refine ArtinGaloisProofs.g1true.diagonal_mem_UN _ fun a => ?_
      rw [norm_mul, hd a, norm_inv, Circle.norm_coe, inv_one, one_mul]
    have hG : (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n ((places k).split v) := by
      show if (places k).split v then _ else _
      rw [if_pos hs]
      show Matrix.det (Matrix.diagonal _) = 1
      rw [Matrix.det_diagonal, Finset.prod_mul_distrib, ArtinGaloisProofs.g1true.prod_getD _ hcard, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ArtinGaloisProofs.g1true.zeta_spec hM hk Tw n hN i v hv τ.1 τ.2.1, hN, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hz0)]
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) := by
      rw [pointAt, if_pos hs]
      exact ArtinGaloisProofs.g1true.mkG_val _ _ hU hG
    rw [hval, ArtinGaloisProofs.g1true.smul_diag_pow_trace]
    simp only [mul_inv_cancel_left₀ hz0]
    rw [ArtinGaloisProofs.g1true.sum_getD _ hcard]
    cases b
    · rfl
    · rw [if_pos rfl, ArtinGaloisProofs.g1true.conj_sum hnorm, ← hconj]
      rfl
  · rw [if_neg hs]
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd (hbm rfl) hs
    subst hb
    have hfix : conjOf v.1 = v.1 := not_not.1 hs
    have hex := hshape hfix
    have hl : ∀ j, ‖hex.choose j‖ = 1 := by
      intro j
      apply hnorm
      refine (congrArg (hex.choose j ∈ ·) hex.choose_spec).mpr ?_
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by simp⟩))
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (ArtinGaloisProofs.g1true.dfun hex.choose) := by
      rw [pointAt, if_neg hs, dif_pos hex]
      obtain ⟨hU, hG⟩ := ArtinGaloisProofs.g1true.diagonal_dfun_mem_grp ((places k).split v) hs hex.choose hl
      exact ArtinGaloisProofs.g1true.mkG_val _ _ hU hG
    rw [hval, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
    rw [ArtinGaloisProofs.g1true.sum_dfun_pow, ← ArtinGaloisProofs.g1true.pair_sum]
    exact (congrArg (fun s : Multiset ℂ => (s.map (· ^ (m : ℕ))).sum) hex.choose_spec).symm


section B


theorem indep_chars {G ι : Type} [Monoid G] [Fintype ι] (χ : ι → G →* ℂ) (hχ : Function.Injective χ)
    (c : ι → ℂ) (h : ∀ g, ∑ a, c a * χ a g = 0) : c = 0 := by
  have hli : LinearIndependent ℂ (fun a => (χ a : G → ℂ)) :=
    (linearIndependent_monoidHom G ℂ).comp χ hχ
  funext a
  refine Fintype.linearIndependent_iff.1 hli c ?_ a
  funext g
  simpa [Finset.sum_apply] using h g

def powHom (a : ℂ) : Multiplicative ℕ →* ℂ where
  toFun m := a ^ (Multiplicative.toAdd m)
  map_one' := by simp
  map_mul' x y := by simp [pow_add]

theorem sum_map_count_sub (s : Multiset ℂ) (U : Finset ℂ) (hU : s.toFinset ⊆ U) (f : ℂ → ℂ) :
    (s.map f).sum = ∑ a ∈ U, (s.count a : ℂ) * f a := by
  rw [Finset.sum_multiset_map_count s f]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset hU fun a _ ha => ?_
  rw [Multiset.count_eq_zero_of_notMem (fun h => ha (Multiset.mem_toFinset.2 h))]
  simp

theorem multiset_eq_of_powerSum_eq (s t : Multiset ℂ) (hc : s.card = t.card)
    (h : ∀ m : ℕ, 0 < m → (s.map (· ^ m)).sum = (t.map (· ^ m)).sum) : s = t := by
  set U := s.toFinset ∪ t.toFinset with hU
  have hs : s.toFinset ⊆ U := Finset.subset_union_left
  have ht : t.toFinset ⊆ U := Finset.subset_union_right
  have hall : ∀ m : ℕ, (s.map (· ^ m)).sum = (t.map (· ^ m)).sum := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hc]
    · exact h m hm
  have key := indep_chars (G := Multiplicative ℕ) (ι := U) (fun a => powHom a.1)
    (fun a b hab => Subtype.ext (by
      have := DFunLike.congr_fun hab (Multiplicative.ofAdd 1)
      simpa [powHom] using this))
    (fun a => (s.count a.1 : ℂ) - t.count a.1) (fun g => by
      have e := hall (Multiplicative.toAdd g)
      rw [sum_map_count_sub s U hs, sum_map_count_sub t U ht] at e
      simp only [powHom, MonoidHom.coe_mk, OneHom.coe_mk, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_coe_sort U (fun a => (s.count a : ℂ) * a ^ Multiplicative.toAdd g),
        Finset.sum_coe_sort U (fun a => (t.count a : ℂ) * a ^ Multiplicative.toAdd g), e, sub_self])
  ext a
  by_cases ha : a ∈ U
  · have := congrFun key ⟨a, ha⟩
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · have h1 : a ∉ s := fun h' => ha (hs (Multiset.mem_toFinset.2 h'))
    have h2 : a ∉ t := fun h' => ha (ht (Multiset.mem_toFinset.2 h'))
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]


end B



theorem trp_eq_of_x_eq {B : ArtinGalois.AW.Base} (W : ArtinGalois.AW.TowerWithFamilies B) (i : W.Fam) (p : B.P) (g g' : W.K)
    (h : W.x i p g = W.x i p g') : W.tracePowerAtPrime i p g = W.tracePowerAtPrime i p g' := by
  have hsq : (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast p.1.2.2.pos
  unfold ArtinGalois.AW.TowerWithFamilies.x at h
  have e2 := congrArg (· * (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) h
  simp only [div_mul_cancel₀ _ hsq] at e2
  exact sub_left_injective e2

theorem x_sep (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ τ' : Mem Tw i) (hne : τ ≠ τ') :
    ∃ p : (places k).P, pl p ∉ (W0 T Tw n gc).S ∧
      (W0 T Tw n gc).x i p ((W0 T Tw n gc).ev i τ).2 ≠ (W0 T Tw n gc).x i p ((W0 T Tw n gc).ev i τ').2 := by
  have h1 : τ.1 ≠ τ'.1 := fun h => hne (Subtype.ext h)
  obtain ⟨w, hw⟩ : ∃ w, τ.1 w ≠ τ'.1 w := by
    by_contra hc
    push Not at hc
    exact h1 (funext hc)
  have ea : satAt Tw τ.1 w.1 = τ.1 w := by rw [satAt, dif_pos w.2]
  have eb : satAt Tw τ'.1 w.1 = τ'.1 w := by rw [satAt, dif_pos w.2]
  have hca : (satAt Tw τ.1 w.1).card = (satAt Tw τ'.1 w.1).card := by
    rw [ArtinGaloisProofs.g1true.satAt_card Tw (mem_floor Tw i τ) _ w.2, ArtinGaloisProofs.g1true.satAt_card Tw (mem_floor Tw i τ') _ w.2]
  obtain ⟨m, hm, hpm⟩ : ∃ m : ℕ, 0 < m ∧
      ((satAt Tw τ.1 w.1).map (· ^ m)).sum ≠ ((satAt Tw τ'.1 w.1).map (· ^ m)).sum := by
    by_contra hc
    push Not at hc
    exact hw (ea ▸ eb ▸ multiset_eq_of_powerSum_eq _ _ hca hc)
  obtain ⟨p, hp⟩ := (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k)).2 (w.1, m - 1)
  have hwp : wOf p = w.1 := congrArg Prod.fst hp
  have hdp : ArtinGalois.AW.Places.deg p = m := by
    have e := congrArg Prod.snd hp
    simp only [ArtinGaloisProofs.g1true.toPlaceNat] at e
    have : 0 < ArtinGalois.AW.Places.deg p := p.1.2.2.pos
    omega
  have hpS : wOf p ∉ Tw.S := hwp ▸ w.2
  refine ⟨p, fun h => hpS ((ArtinGaloisProofs.g1true.wOf_mem_iff Tw p).1 h), fun hx => hpm ?_⟩
  have htr := trp_eq_of_x_eq (W0 T Tw n gc) i p _ _ hx
  rw [trp_W0_eq_powerSum hM hk T Tw n gc hN i τ p hpS, trp_W0_eq_powerSum hM hk T Tw n gc hN i τ' p hpS, hwp, hdp] at htr
  exact htr

theorem mono_single {B : ArtinGalois.AW.Places} (a : B.P → ℂ) (p : B.P) : mono a (Finsupp.single p 1) = a p := by
  unfold mono
  rw [Finsupp.prod_single_index] <;> simp

def monomialsOffBadPlaces (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) :
    AddSubmonoid ((places k).P →₀ ℕ) where
  carrier := {μ | IsSupportedOffS T Tw n gc μ}
  zero_mem' := fun p hp => by simp at hp
  add_mem' := fun {a b} ha hb p hp => by
    rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
    · exact ha p h
    · exact hb p h

def chi (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : Fam Tw) (τ : Mem Tw i) :
    Multiplicative (monomialsOffBadPlaces T Tw n gc) →* ℂ where
  toFun μ := mon T Tw n gc i (Multiplicative.toAdd μ).1 ((W0 T Tw n gc).ev i τ).2
  map_one' := by
    show mono _ (0 : (places k).P →₀ ℕ) = 1
    unfold mono
    exact Finsupp.prod_zero_index
  map_mul' x y := by
    show mono _ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) = mono _ _ * mono _ _
    unfold mono
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem masses_unique (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (m m' : Mem Tw i → ℂ)
    (h : ∀ μ, IsSupportedOffS T Tw n gc μ → ∑ᶠ τ : Mem Tw i, m τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 =
      ∑ᶠ τ : Mem Tw i, m' τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2) : m = m' := by
  have : Fintype (Mem Tw i) := Fintype.ofFinite _
  have hinj : Function.Injective (chi T Tw n gc i) := by
    intro τ τ' he
    by_contra hne
    obtain ⟨p, hp, hx⟩ := x_sep hM hk T Tw n gc hN i τ τ' hne
    have hmem : Finsupp.single p 1 ∈ monomialsOffBadPlaces T Tw n gc := fun q hq => by
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
      exact hq ▸ hp
    have e := DFunLike.congr_fun he (Multiplicative.ofAdd ⟨Finsupp.single p 1, hmem⟩)
    change mono _ (Finsupp.single p 1) = mono _ (Finsupp.single p 1) at e
    exact hx ((mono_single _ p).symm.trans (e.trans (mono_single _ p)))
  have key := indep_chars (chi T Tw n gc i) hinj (fun τ => m τ - m' τ) (fun g => by
    have e := h (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 e)
  funext τ
  exact sub_eq_zero.1 (congrFun key τ)


end ArtinGaloisProofs.SpectralMassNewtonSums
