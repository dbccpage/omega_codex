import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.NoExactRegularForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part17

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Raynaud
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)

variable {p l g : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k}
  {d : Derivation k Y.F Y.F} {x : Y.F} {K : Dv k Y.F}

theorem mk_mem_torsion_iff {E : Dv k Y.F} :
    (E : AuxiliaryDivisorType Y) ∈ PicardTorsion Y l ↔ ∃ f : Y.F, f ≠ 0 ∧ ∀ V, ord V f = l * E V := by
  refine (QuotientAddGroup.eq_zero_iff (l • E)).trans (exists_congr fun f => and_congr_right' ?_)
  simp only [Finsupp.ext_iff, principalDivisor_apply₂, Finsupp.smul_apply, nsmul_eq_mul, eq_comm]

theorem mk_eq_mk_iff (hl : l ≠ 0) {E E' : Dv k Y.F} {f f' : Y.F} (h0 : f ≠ 0) (h0' : f' ≠ 0)
    (hf : ∀ V, ord V f = l * E V) (hf' : ∀ V, ord V f' = l * E' V) :
    (E : AuxiliaryDivisorType Y) = E' ↔ ∃ u, f = f' * u ^ l := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨u, u0, hu⟩
    have h1 := mul_ne_zero h0' (pow_ne_zero l u0)
    obtain ⟨c, hc⟩ := const_of_regular (k := k) (f := f / (f' * u ^ l)) fun V => by
      rw [ord_div V h0 h1, ord_mul V h0' (pow_ne_zero l u0), ord_pow, hf, hf', ← principalDivisor_apply₂, ← hu,
        Finsupp.sub_apply]
      linarith
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hl)
    exact ⟨algebraMap k _ c * u, by rw [(div_eq_iff h1).1 hc, map_pow]; ring⟩
  · rintro ⟨u, rfl⟩
    have u0 := right_ne_zero_of_mul h0
    refine ⟨u, ne_zero_pow hl u0, Finsupp.ext fun V => mul_left_cancel₀ (Nat.cast_ne_zero.2 hl) ?_⟩
    have := hf V
    rw [ord_mul V h0' u0, ord_pow, hf'] at this
    rw [Finsupp.sub_apply, principalDivisor_apply₂]
    linarith

variable [CharP k p]

theorem card_le_of_subset_torsion (hk : ConstantFieldCondition p k) (hx : d x = 1) (hg : IsRiemannGenus k Y.F g) (hl : l ≠ 0)
    {s : Finset (AuxiliaryDivisorType Y)} (hs : ↑s ⊆ PicardTorsion Y l) : s.card ≤ l ^ (2 * g) := by
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := hs_holds p k Y d x hx
  choose E hE using fun c : s => QuotientAddGroup.mk_surjective c.1
  choose f f0 hf using fun c : s => mk_mem_torsion_iff.1 ((hE c).symm ▸ hs c.2)
  rw [← Fintype.card_coe]
  refine card_le_pow_of_dvd_ord_mod_powers Y _ (torsionRank_holds p k Y d x hx g t K hg ht hK hk) l hl f f0 (fun c V => ⟨_, hf c V⟩)
    fun c c' h => Subtype.ext ?_
  rwa [← hE, ← hE, mk_eq_mk_iff hl (f0 c) (f0 c') (hf c) (hf c')]

theorem eventually_exists_off_theta (hk : ConstantFieldCondition p k) (hx : d x = 1) (hg : IsRiemannGenus k Y.F g) (g1 : 1 ≤ g)
    (hK : IsDivisorOfDualForm d K) : ∀ᶠ l : ℕ in atTop, l.Prime → ∀ f : Fin (g + g) → Y.F, Ind l f →
      (∀ i, DivisorDivisibleBy k l (f i)) → ∃ (a : Fin (g + g) → ℕ) (E : Dv k Y.F), (¬ ∀ i, l ∣ a i) ∧
        (∀ V, ord V (∏ i, f i ^ a i) = l * E V) ∧ ∀ j : ℕ, ¬ l ∣ j → ¬ HasExactFormWithPoles p d K (j • E) := by
  classical
  obtain ⟨⟨t, ht⟩, -⟩ := hs_holds p k Y d x hx
  obtain ⟨M, hM, hTh⟩ := exact_form_statement_holds p k Y d x hx g t K hg ht hK
  obtain ⟨E₀, hdeg, hE₀⟩ := f1_holds p k Y d x hx g t K hg ht hK
  obtain ⟨C, hC⟩ := f2_holds p k Y d x hx _ M E₀ hM fun h => hE₀ ((hTh _).1 h)
  filter_upwards [eventually_gt_atTop p, eventually_gt_atTop (2 * C + 2)] with l hpl hCl hl f hf hd
  choose D hD using fun i => show ∃ D : Dv k Y.F, ∀ V, ord V (f i) = l * D V from
    ⟨(dv k (f i)).mapRange (· / (l : ℤ)) (Int.zero_ediv _), fun V => (Int.mul_ediv_cancel' (hd i V)).symm⟩
  let E (a : Fin (g + g) → Fin l) : Dv k Y.F := ∑ i, (a i).1 • D i
  have h0 (a : Fin (g + g) → Fin l) : ∏ i, f i ^ (a i).1 ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf.1 i)
  have hE (a : Fin (g + g) → Fin l) (V) : ord V (∏ i, f i ^ (a i).1) = l * E a V := by
    rw [ord_prod_pow_fin f hf.1]
    simp [E, hD, Finset.mul_sum, mul_left_comm]
  have hinj : Function.Injective fun a => (E a : AuxiliaryDivisorType Y) := fun a b h => funext fun i => Fin.ext <| by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff hl.ne_zero (h0 a) (h0 b) (hE a) (hE b)).1 h
    have h1 := hf.2 (fun i => a i + (l - b i)) ⟨(∏ i, f i) * u, by
      simp only [pow_add, Finset.prod_mul_distrib]
      rw [hu, mul_right_comm, ← Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow]
      simp [← pow_add]⟩ i
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h1 (by omega)
    omega
  let S := Finset.univ.image fun a => (E a : AuxiliaryDivisorType Y)
  have hcard : S.card = l ^ (2 * g) := by simp [S, Finset.card_image_of_injective _ hinj, two_mul]
  have hsub : ↑S ⊆ PicardTorsion Y l := fun c hc => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    exact mk_mem_torsion_iff.2 ⟨_, h0 a, hE a⟩
  have hS : ↑S = PicardTorsion Y l := hsub.antisymm fun c hc => by_contra fun hn => by
    have := card_le_of_subset_torsion hk hx hg hl.ne_zero (s := insert c S)
      (by rw [Finset.coe_insert]; exact Set.insert_subset hc hsub)
    rw [Finset.card_insert_of_notMem hn] at this
    omega
  have hfin : (PicardTorsion Y l).Finite := hS ▸ S.finite_toSet
  have hlk : (l : k) ≠ 0 := fun h =>
    hpl.ne ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 ((CharP.cast_eq_zero_iff k p l).1 h))
  have hzero : (0 : AuxiliaryDivisorType Y) ∈ PicardTorsion Y l := smul_zero l
  obtain ⟨c, hc, ⟨hoff, hne⟩, -⟩ := lb_cnt (S := PicardTorsion Y l) (B := {0}) (C₂ := 1) hl (fun _ => Iff.rfl) hfin
    (Set.sep_subset _ _) (Set.singleton_subset_iff.2 hzero) (hC l hlk hfin 0 (by rw [deg_zero, hdeg]))
    (by
      rw [Set.ncard_singleton, ← hS, Set.ncard_coe_finset, hcard, one_mul, one_mul]
      exact Nat.pow_le_pow_right hl.pos (by omega))
    (by nlinarith) hzero
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hS.symm.subset hc)
  refine ⟨fun i => a i, E a, fun h => hne ?_, hE a, fun j hj h => hoff j hj ⟨?_, j • E a, rfl, ?_⟩⟩
  · simp [E, fun i => Nat.eq_zero_of_dvd_of_lt (h i) (a i).2]
  · change l • j • (E a : AuxiliaryDivisorType Y) = 0
    rw [smul_comm, show l • (E a : AuxiliaryDivisorType Y) = 0 from hc, smul_zero]
  · rwa [zero_add, hTh]

theorem ord_map_of_free (m : CurveMapWithPlaces k Y.F T.F) (hG : IsGaloisCovering m.ψ)
    (hfree : ∀ γ : T.F ≃ₐ[k] T.F, (∀ a, γ (m.ψ a) = m.ψ a) → Fr γ) (τ : Place k T.F) (a : Y.F) :
    ord τ (m.ψ a) = ord (m.π τ) a := by
  classical
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  obtain ⟨-, hdeg, hord, hpull⟩ := (curvePullbackStatement_holds k Y T).2 m u hu
  obtain ⟨E, hE, hdE⟩ := hpull (.single (m.π τ) 1)
  let G := {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a}
  have hG : Nat.card G = m.dg := hG
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hdeg)
  let _ := Fintype.ofFinite G
  have hinj : Function.Injective fun γ : G => placeImage₄ γ.1 τ := fun γ δ h => by
    have := hfree (δ.1⁻¹ * γ.1) (fun a => δ.1.symm_apply_eq.2 ((γ.2 a).trans (δ.2 a).symm)) 1 τ fun a => by
      rw [← map_mem_placeImage_iff γ.1 τ a, ← map_mem_placeImage_iff δ.1 τ, show placeImage₄ γ.1 τ = placeImage₄ δ.1 τ from h]
      simp
    exact Subtype.ext (inv_mul_eq_one.1 (by simpa using this)).symm
  have hval (γ : G) : E (placeImage₄ γ.1 τ) = ord τ (m.ψ (u (m.π τ))) := by
    rw [hE, proj_placeImage_deck m γ.2, Finsupp.single_eq_same, one_mul,
      ← ord_apply_eq_of_mem_iff γ.1.toRingEquiv τ _ (map_mem_placeImage_iff γ.1 τ)]
    exact congrArg _ (γ.2 _).symm
  have hpos := (hord τ a).1
  have hle : ∑ V ∈ Finset.univ.image fun γ : G => placeImage₄ γ.1 τ, E V ≤ deg E := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun V hV => ?_) fun V _ _ => ?_
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hV
      exact Finsupp.mem_support_iff.2 (hval γ ▸ hpos.ne')
    · rw [hE]
      exact mul_nonneg (Finsupp.single_nonneg.2 zero_le_one _) (hord V a).1.le
  rw [Finset.sum_image hinj.injOn, Finset.sum_congr rfl fun γ _ => hval γ, hdE, deg_single,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hG, nsmul_eq_mul] at hle
  rw [(hord τ a).2, le_antisymm (le_of_mul_le_mul_left hle (by omega)) hpos, mul_one]

theorem derivation_apply_eq (hx : d x = 1) (hK : IsDivisorOfDualForm d K) {ψ : Y.F →ₐ[k] T.F} {d' : Derivation k T.F T.F}
    {K' : Dv k T.F} (hex : DerivationExtends (d := d) ψ d' K') (hG : IsGaloisCovering ψ) (hl : l.Prime) (hpl : p ≠ l) {y : T.F}
    (hdeck : ∀ γ : T.F ≃ₐ[k] T.F, (∀ a, γ (ψ a) = ψ a) → Fr γ ∧ (γ y = y → γ = 1)) {f : Y.F}
    {E : Dv k Y.F} (y0 : y ≠ 0) (hy : y ^ l = ψ f) (hf : ∀ V, ord V f = l * E V)
    (hoff : ∀ j : ℕ, ¬ l ∣ j → ¬ HasExactFormWithPoles p d K (j • E)) {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (ψ a) = ψ a)
    {φ : T.F} (hφ : d' φ ∈ LL K') : d' (γ φ) = d' φ := by
  obtain ⟨m, rfl⟩ := (curvePullbackStatement_holds k Y T).1 ψ
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  obtain ⟨hsurj, hdeg, -⟩ := (curvePullbackStatement_holds k Y T).2 m u hu
  have hord := ord_map_of_free m hG fun γ h => (hdeck γ h).1
  obtain ⟨ζ, hζl, hγy⟩ := exists_deck_root_eq_rootOfUnity_smul m hl.ne_zero hγ y0 hy
  by_cases hζ1 : ζ = 1
  · rw [(hdeck γ hγ).2 (by rw [hγy, hζ1, one_smul]), AlgEquiv.one_apply]
  have := Fact.mk hl
  have hζ : IsPrimitiveRoot ζ l := orderOf_eq_prime hζl hζ1 ▸ IsPrimitiveRoot.orderOf ζ
  have hpow {a} (h : γ a = a) (j : ℕ) : (γ ^ j) a = a :=
    pred_pow_apply_of_stable (U := (· = a)) (fun b e => by rw [e, h]) j rfl
  have hγl : γ ^ l = 1 := (hdeck _ fun a => hpow (hγ a) l).2 (by rw [pow_apply_eq_pow_smul_of_eigenvector hγy, hζl, one_smul])
  have hfixed {a} (h : γ a = a) : ∃ b, m.ψ b = a := by
    have : FiniteDimensional m.ψ.fieldRange T.F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hdeg)
    have := IsGalois.of_card_aut_eq_finrank m.ψ.fieldRange T.F ((Nat.card_congr (deckMapEquiv m.ψ)).symm.trans hG)
    refine mem_range_of_fixed_by_deck m.ψ fun δ hδ => ?_
    obtain ⟨ξ, hξ, hδy⟩ := exists_deck_root_eq_rootOfUnity_smul m hl.ne_zero hδ y0 hy
    obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [inv_mul_eq_one.1 ((hdeck (δ⁻¹ * γ ^ j) fun a =>
      δ.symm_apply_eq.2 ((hpow (hγ a) j).trans (hδ a).symm)).2
      (δ.symm_apply_eq.2 ((pow_apply_eq_pow_smul_of_eigenvector hγy j).trans hδy.symm))), hpow h]
  have hx' : d' (m.ψ x) = 1 := by rw [hex.1, hx, map_one]
  have hcomm (j : ℕ) (a) : d' ((γ ^ j) a) = (γ ^ j) (d' a) := by
    have := ((hs_holds p k T d' _ hx').2.2.2.1 T.F).2 (γ ^ j : T.F ≃ₐ[k] T.F) d' a
    rwa [show ((γ ^ j : T.F ≃ₐ[k] T.F) : T.F →ₐ[k] T.F) (m.ψ x) = m.ψ x from hpow (hγ x) j, hx',
      mul_one] at this
  have hreg (h) (hh : h ∈ RiemannRochSubmodule₅ K') : γ h ∈ RiemannRochSubmodule₅ K' := by
    rw [mem_riemannRochSpace] at hh ⊢
    refine hh.imp (by simp +contextual) fun hh τ => ?_
    have := hh (placeImage₄ γ.symm τ)
    rw [lb_K m hord hK hex, proj_placeImage_deck m fun a => γ.symm_apply_eq.2 (hγ a).symm] at this
    rw [lb_K m hord hK hex]
    exact this.trans (ord_apply_eq_of_mem_iff γ.toRingEquiv (placeImage₄ γ.symm τ) τ (fun _ => Iff.rfl) h).ge
  have hcomm₁ : d' (γ φ) = γ (d' φ) := by simpa using hcomm 1 φ
  have hlk : (l : k) ≠ 0 := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 ((CharP.cast_eq_zero_iff k p l).1 h))
  have hω := (hζ.pow_of_coprime p ((Nat.coprime_primes hp.out hl).2 hpl)).inv
  rw [← sub_eq_zero, ← map_sub]
  refine eq_zero_of_forall_twistedTrace_eq_zero (γ := γ) hω hlk fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [pow_zero, weight_one_eq_sum_range_pow_apply]
    simp only [map_sub, hcomm₁, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub fun j => (γ ^ j) (d' φ), hγl, pow_zero, sub_self]
  have w0 : y ^ (p * i) ≠ 0 := pow_ne_zero _ y0
  obtain ⟨b, hb⟩ := hfixed (a := ouP γ l ((ζ ^ p)⁻¹ ^ i) (γ φ - φ) / y ^ (p * i)) (by
    rw [map_div₀, map_pow, hγy, smul_pow]
    conv_rhs => rw [← smul_map_twistedTrace hγl (by rw [pow_right_comm, hω.pow_eq_one, one_pow])]
    rw [Algebra.smul_def, Algebra.smul_def, inv_pow, map_inv₀, ← pow_mul]
    ring)
  have : CharP T.F p := charP_of_injective_algebraMap (algebraMap k T.F).injective p
  have heq : ouP γ l ((ζ ^ p)⁻¹ ^ i) (d' (γ φ - φ)) = y ^ (p * i) * m.ψ (d b) := by
    have := congrArg d' ((eq_div_iff w0).1 hb)
    rw [twistedTrace_apply₂, map_sum] at this
    simp only [Derivation.map_smul, hcomm] at this
    rw [twistedTrace_apply₂, ← this]
    simp [hex.1]
  have hmem : y ^ (p * i) * m.ψ (d b) ∈ RiemannRochSubmodule₅ K' := by
    have h : d' φ ∈ RiemannRochSubmodule₅ K' := (mem_riemannRochSpace _ _).2 hφ
    rw [← heq, twistedTrace_apply₂, map_sub, hcomm₁]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (pred_pow_apply_of_stable (U := (· ∈ RiemannRochSubmodule₅ K')) hreg j (sub_mem (hreg _ h) h))
  rw [heq]
  by_contra hne
  have b0 : d b ≠ 0 := (map_ne_zero m.ψ).1 (right_ne_zero_of_mul hne)
  refine hoff i (Nat.not_dvd_of_pos_of_lt i0 (Finset.mem_range.1 hi)) ⟨b, b0, Or.inr fun V => ?_⟩
  obtain ⟨τ, rfl⟩ := hsurj V
  have := ((mem_riemannRochSpace _ _).1 hmem).resolve_left hne τ
  rw [ord_mul_pullback m hord w0 b0, ord_pow, ord_root_eq_divisor_proj m hord hl.ne_zero hf hy, lb_K m hord hK hex, Nat.cast_mul] at this
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  linarith

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Raynaud
