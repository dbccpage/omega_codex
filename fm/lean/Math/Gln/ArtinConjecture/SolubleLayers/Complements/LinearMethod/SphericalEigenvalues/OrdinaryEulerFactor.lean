import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerOrdinary
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.OrdinaryValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

set_option synthInstance.maxHeartbeats 200000
namespace OrdinaryEulerFactors

open ArtinGalois.Fam in
theorem exists_coeffs (hF : Main.FamilyTheorems) {D : Datum J} {𝔊 : Loci D c} {φ} (𝓕 : FamilyThroughAnchor 𝔊 φ) {w} (hw : D.LiesAbovePlaceSet₂ D.P w) (hp : (J.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal) :
    ∃ A : ℕ → Arith D → _ → Multiset ℂ, (∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ᶠ n in ArtinSoluble.NatHyperfilter, Ord.Roots (D := D) (Fs n) w (A n χ (Fs n))) ∧
    ∀ i < J.p, ∃ (t : 𝓕.TT) (r : ℚ_[J.p]), r ≠ 0 ∧ (i = 0 ∨ i = J.p - 1 → IsUnit t) ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs →
      Tendsto (fun n => J.iC.symm ((Z.ofRoots (A n χ (Fs n))).coeff i)) ArtinSoluble.NatHyperfilter (𝓝 (algebraMap _ _ r * x t)) := by
  have hM := Fam.Partner.moreF
  obtain ⟨χ₀, x₀, F₀, ap₀, un⟩ : ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ ∀ t, ‖x t‖ = 1 → IsUnit t := by
    obtain ⟨H, Cx, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
    obtain ⟨-, -, -, -, -, -, -, -, -, de, sm, -⟩ := (hM.fake J D c H Cx 𝓕.can h).2 φ 𝓕
    obtain ⟨χ, x, Fs, ap, -⟩ := de 1 one_ne_zero
    exact ⟨χ, x, Fs, ap, fun t e => by_contra fun n => ((sm χ x t ap.1).2.1 n).ne e⟩
  obtain ⟨W0, Cx, spec, rfl⟩ := 𝓕.can
  obtain ⟨ϖ, hϖ⟩ : ∃ π : w.adicCompletion D.K, IsUnif π := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective D.K w _
  obtain ⟨m, hm⟩ := ArtinGaloisProofs.F8_blocks.beta_succ (D := D)
  choose! A rt val using fun n (χ : Arith D) φ (fin : IsOfFinOrder χ.μ) (hφ : ArtinGalois.Fam.IsForm n χ φ) => Ord.value (c := c) (W0 := W0) 𝓕.ok.1 fin hφ hw hp hϖ
  have form {χ x Fs} (ap : 𝓕.Appr χ x Fs) : ∀ᶠ n in ArtinSoluble.NatHyperfilter, ArtinGalois.Fam.IsForm n χ (Fs n) := ap.2.1.elim fun _ h => h.1.mono fun _ => And.left
  refine ⟨A, fun χ x Fs ap => (form ap).mono fun n => rt n χ _ ap.1.2.1, fun i lt => ?_⟩
  obtain rfl | pos := i.eq_zero_or_pos
  · exact ⟨1, 1, one_ne_zero, fun _ => isUnit_one, fun _ x _ _ => by simp [Fam.Tr.coeff_roots, Multiset.esymm]⟩
  obtain ⟨l, l0, hl⟩ := Ord.lowestWeightEigenvalueAt_padic hp hϖ i
  obtain ⟨r, r0, hr⟩ : ∃ r : ℚ_[J.p], r ≠ 0 ∧ algebraMap _ _ r = (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ * Ideal.absNorm w.asIdeal ^ (i * (D.N - i) / 2) :=
    ⟨l⁻¹ * Ideal.absNorm w.asIdeal ^ (i * (D.N - i) / 2), by simp [l0, Ideal.absNorm_eq_zero_iff, w.ne_bot], by rw [map_mul, map_inv₀, map_pow, map_natCast, hl]⟩
  let z (n χ φ) := algebraMap _ _ r * J.iC.symm ((A n χ φ).esymm i)
  replace val (n χ φ fin hφ) (f : AbstractLevelHeckeAlgebra D c n →+* _) (hf : EvF n χ φ f) : ∀ᶠ cc in atTop, OrdVal cc f W0 (m + 1) w hp ϖ i (z n χ φ) :=
    (val n χ φ fin hφ f hf).mono fun cc h => by simp only [← hm, z, hr]; exact fun U a x b T ψ => h U a x b T i ψ pos lt
  choose u mid act using fun n => exists_op Cx hM.weights 𝓕.ok.1.2 (eventually_summand Cx 𝓕.ok.1.2 𝓕.ok.1.1 spec n n) hw hp hϖ m i
  obtain ⟨⟨_, ht, -⟩, ov⟩ := hF.f8_1 J D c _ φ 𝓕 m hm (fun n => (u n).map (toBreveLevelRing D c n)) (.of_forall fun n => ⟨mid n, fun χ φ h e _ =>
    have fin := isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, e⟩
    ⟨_, act n χ φ _ h.2.1 fin (val n χ φ fin h)⟩⟩)
  obtain ⟨t, rfl⟩ := ov (.of_forall fun _ => ⟨_, rfl⟩) _ ht
  have lim {χ x Fs} (ap : 𝓕.Appr χ x Fs) (s : ℕ → _) (h : ∀ n, ArtinGalois.Fam.IsForm n χ (Fs n) → ∀ f : AbstractLevelHeckeAlgebra D c n →+* _, EvF n χ (Fs n) f →
      ∀ᶠ cc in atTop, OrdVal cc f W0 (m + 1) w hp ϖ i (s n)) : Tendsto s ArtinSoluble.NatHyperfilter (𝓝 (x t)) := by
    obtain ⟨X, hX, -⟩ := (hF.f8_0 J D c _ φ 𝓕).2.2.2.2.1 χ x ap.1
    have := ht χ x Fs X _ ap hX ((form ap).mono fun n k => act n χ _ _ k.2.1 ap.1.2.1 (h n k))
    rw [hX.1] at this
    exact ArtinGaloisProofs.F8_blocks.tendsto_algebraMap_padicComplex_iff.1 (Ultra.hasLim_const_iff.1 this)
  refine ⟨t, (-1) ^ i / r, by simpa, fun e => ?_, fun χ x Fs ap => ((lim ap _ fun n => val n χ _ ap.1.2.1).const_mul _).congr fun n => ?_⟩
  · obtain rfl := e.resolve_left pos.ne'
    choose s one hs using fun n => exists_unit (n := n) (c := c) (W0 := W0) (ϖ := ϖ) hp (z n χ₀ (F₀ n))
    refine un t (tendsto_nhds_unique ((lim ap₀ s fun n h f hf => ?_).norm.congr one) tendsto_const_nhds)
    filter_upwards [val n _ _ ap₀.1.2.1 h f hf, eventually_ne_atTop 0] with cc a using (hs n _ _ _ a).resolve_right
  · rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ r0, Fam.Tr.coeff_roots]
    simp only [map_mul, map_pow, map_neg, map_one]

theorem exists_lims (hF : Main.FamilyTheorems) (hv : v.char = J.p) (h : IsHida G v) :
    (∀ χ x π, HasAppr G χ x π → (∀ᶠ n in NatHyperfilter, ¬ (π n).Unr v) → ∀ᶠ n in NatHyperfilter, ((π n).euler ((π n).pl v)).natDegree ≤ J.p - 1 ∧ ((π n).euler ((π n).pl v)).coeff 0 = 1) ∧
    ∀ i < J.p, ∃ (t : G.fam.TT) (r : ℚ_[J.p]), r ≠ 0 ∧ (i = J.p - 1 → IsUnit t) ∧ ∀ χ x π, HasAppr G χ x π → (∀ᶠ n in NatHyperfilter, ¬ (π n).Unr v) →
      Tendsto (fun n => J.iC.symm (((π n).euler ((π n).pl v)).coeff i)) NatHyperfilter (𝓝 (algebraMap _ _ r * x t)) := by
  obtain ⟨A, rt, co⟩ := exists_coeffs hF G.fam h (natCast_mem_place_iff.2 (hv ▸ v.char_mem))
  have card {φ a} (h : Ord.Roots (D := G.D) φ (pl G.D.K v) a) : a.card = J.p - 1 := Nat.eq_sub_of_add_eq h.card
  have deg (a : Multiset ℂ) : (Z.ofRoots a).natDegree ≤ a.card := natDegree_le_iff_coeff_eq_zero.2 fun i lt => by
    simp [Fam.Tr.coeff_roots, Multiset.esymm, lt]
  refine ⟨fun χ x π ⟨Fs, ap, is⟩ ram => ?_, fun i lt => ?_⟩
  · filter_upwards [rt _ _ _ ap, is, ram] with n rt is ram
    obtain e | e := (em _).imp (rt.euler _ is v rfl ram).1 (rt.euler _ is v rfl ram).2 <;> rw [e] <;> 
      exact ⟨(deg _).trans (by simp [card rt]), by simp [Fam.Tr.coeff_roots, Multiset.esymm]⟩
  by_cases st : ArtinGalois.Fam.Str G.D (pl G.D.K v)
  · obtain ⟨t, r, r0, u, l⟩ := co i lt
    refine ⟨t, r, r0, fun e => u (.inr e), fun χ x π ⟨Fs, ap, is⟩ ram => (l _ _ _ ap).congr' ?_⟩
    filter_upwards [rt _ _ _ ap, is, ram] with n rt is ram
    rw [(rt.euler _ is v rfl ram).1 st]
  obtain ⟨t, r, r0, u, l⟩ := co (J.p - 1 - i) (by omega)
  obtain ⟨_, s, s0, u', l'⟩ := co (J.p - 1) (by omega)
  obtain ⟨d, rfl⟩ := u' (.inr rfl)
  refine ⟨t * d⁻¹.1, r / s, div_ne_zero r0 s0, fun e => (u (by omega)).mul (Units.isUnit _), fun χ x π ⟨Fs, ap, is⟩ ram => ?_⟩
  rw [x.map_mul, map_units_inv, ← div_eq_mul_inv, map_div₀, div_mul_div_comm]
  refine ((l _ _ _ ap).div (l' _ _ _ ap) (mul_ne_zero ((_root_.map_ne_zero _).2 s0) (d.isUnit.map x).ne_zero)).congr' ?_
  filter_upwards [rt _ _ _ ap, is, ram] with n rt is ram
  rw [(rt.euler _ is v rfl ram).2 st, coeff_inv rt.ne (by rw [card rt]; omega), card rt, map_div₀]; rfl

end OrdinaryEulerFactors

theorem exists_euler_ord (hF : Main.FamilyTheorems) (M : Model G B) (hv : v.char = J.p) (h : IsHida G v) :
    ∃ k P, IsEuler G B v k P ∧ P.natDegree + 1 = J.p := by
  obtain ⟨deg, co⟩ := OrdinaryEulerFactors.exists_lims hF hv h
  obtain ⟨θ, inj, hθ⟩ := OrdinaryEulerFactors.exists_scalars (G := G) hF
  choose! t r r0 un lim using co
  have := J.h7
  obtain ⟨k, hk⟩ : ∃ k, ∀ i ∈ Finset.Ioo 0 J.p, ∃ a : ℤ_[J.p], a = r i * (J.p ^ k) ^ i := Eventually.exists (f := atTop) <|
    (eventually_all_finset _).2 fun i m => ((((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := J.p))).pow i).const_mul
      (r i)).norm.eventually_le_const (u := 1) (by simp [(Finset.mem_Ioo.1 m).1.ne'])).mono fun _ h => ⟨⟨_, h⟩, rfl⟩
  simp only [Finset.mem_Ioo] at hk
  choose! a ha using hk
  obtain ⟨P, hP⟩ : ∃ P : G.fam.TT[X], ∀ i, P.coeff i = if i < J.p then if i = 0 then 1 else θ (a i) * t i else 0 :=
    ⟨∑ i ∈ .range J.p, monomial i (if i = 0 then 1 else θ (a i) * t i), fun i => by simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]⟩
  have lt : J.p - 1 < J.p := by omega
  have top : P.coeff (J.p - 1) = θ (a (J.p - 1)) * t (J.p - 1) := by rw [hP, if_pos lt, if_neg (by omega)]
  have a0 : a (J.p - 1) ≠ 0 := PadicInt.coe_ne_zero.1 (by rw [ha _ (by omega)]; simp [r0 _ lt, NeZero.ne J.p])
  have d : P.natDegree = J.p - 1 := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun i _ => by rw [hP, if_neg (by omega)])
    (top.trans_ne (mul_ne_zero ((map_ne_zero_iff θ inj).2 a0) (un _ lt rfl).ne_zero))
  refine ⟨k, P, ⟨by rw [hP, if_pos (by omega), if_pos rfl], ?_, fun χ x π ap ram => ?_⟩, by omega⟩
  · refine (IsDiscreteValuationRing.associated_pow_irreducible a0 PadicInt.irreducible_p).imp fun m e => ?_
    rw [leadingCoeff, d, top, (un _ lt rfl).mul_right_dvd, ← map_natCast θ, ← θ.map_pow]
    exact _root_.map_dvd θ e.dvd
  have le : ∀ᶠ n in NatHyperfilter, ((π n).H B.ι v).natDegree ≤ P.natDegree := (deg χ x π ap (ram h)).mono fun _ l => natDegree_map_le.trans (l.1.trans d.ge)
  refine ⟨le, fun i => ?_⟩
  rw [hP]
  split_ifs with l z
  · exact tendsto_const_nhds.congr' ((deg χ x π ap (ram h)).mono fun n k => by simp [z, Z.Form.H, k.2])
  · rw [x.map_mul, hθ χ x π ap, ha i (by omega), map_mul, mul_right_comm]
    refine (ArtinGaloisProofs.F8_blocks.tendsto_algebraMap_padicComplex_iff.2 ((lim i l χ x π ap (ram h)).mul_const _)).congr fun n => ?_
    simp only [map_mul, map_pow, map_natCast, Z.Form.H, coeff_map]
    exact congrArg (· * _) ((M.base.ι _).symm.trans (congrArg _ (J.iC.apply_symm_apply _)))
  · exact tendsto_const_nhds.congr' (le.mono fun n k => by simp [coeff_eq_zero_of_natDegree_lt (k.trans_lt (show _ < i by omega))])

end ArtinSoluble.L.PatchedFamilies
