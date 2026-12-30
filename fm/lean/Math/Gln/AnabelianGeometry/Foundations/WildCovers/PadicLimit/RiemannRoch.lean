import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.MovingDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.ValuesFromDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace Y

open B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inL_of_mem_riemannRochSpace₆ {D : HDiv K F} {f : F} (hf : f ∈ LSp D) : InL D f := by
  unfold LSp at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro Z t ht; rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact fun Z t ht =>
      (Valuation.map_add _ _ _).trans (max_le (hx Z t ht) (hy Z t ht))
  | smul c x _ hx =>
    intro Z t ht
    rw [Algebra.smul_def, map_mul]
    have hc : Z.1.valuation (algebraMap K F c) ≤ 1 := (Z.1.valuation_le_one_iff _).2 (Z.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hx Z t ht)

theorem mem_riemannRochSpace_iff_inL₈ {D : HDiv K F} {f : F} : f ∈ LSp D ↔ InL D f :=
  ⟨inL_of_mem_riemannRochSpace₆, fun h => Submodule.subset_span h⟩

theorem valuation_unif_zpow_le_iff₆ {V : HPlace K F} {t : F} (ht : IsUnif V t) {m n : ℤ} :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem riemannRochSpace_mono₁₀ {A B : HDiv K F} (h : A ≤ B) : LSp A ≤ LSp B := fun f hf =>
  mem_riemannRochSpace_iff_inL₈.2 fun V t ht => (inL_of_mem_riemannRochSpace₆ hf V t ht).trans
    ((valuation_unif_zpow_le_iff₆ ht).2 (neg_le_neg (h V)))

theorem finrank_riemannRochSpace_mono₂ {A B : HDiv K F} [FiniteDimensional K (LSp B)]
    (h : A ≤ B) : Module.finrank K (LSp A) ≤ Module.finrank K (LSp B) :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion (riemannRochSpace_mono₁₀ h))
    (Submodule.inclusion_injective _)

theorem finrank_riemannRochSpace_le_of_sub_mem_prin {D D' : HDiv K F} [FiniteDimensional K (LSp D')]
    (h : D - D' ∈ Prin K F) : Module.finrank K (LSp D) ≤ Module.finrank K (LSp D') := by
  obtain ⟨h0, hne, hdiv⟩ := h
  have key : ∀ f ∈ LSp D, h0 * f ∈ LSp D' := by
    intro f hf
    rw [mem_riemannRochSpace_iff_inL₈]
    intro V t ht
    have h1 := inL_of_mem_riemannRochSpace₆ hf V t ht
    rw [map_mul, hdiv V t ht]
    calc V.1.valuation t ^ ((D - D') V) * V.1.valuation f
        ≤ V.1.valuation t ^ ((D - D') V) * V.1.valuation t ^ (-(D V)) := by gcongr
      _ = V.1.valuation t ^ (-(D' V)) := by
        rw [← zpow_add₀ (Voc_unif_ne_zero V ht)]; congr 1; rw [Finsupp.sub_apply]; ring
  let φ : LSp D →ₗ[K] LSp D' :=
    { toFun := fun f => ⟨h0 * f, key f f.2⟩
      map_add' := fun a b => by ext; show h0 * ((a : F) + b) = h0 * a + h0 * b; ring
      map_smul' := fun c a => by ext; show h0 * (c • (a : F)) = c • (h0 * a); rw [mul_smul_comm] }
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
  intro a b hab
  have e : h0 * (a : F) = h0 * b := congrArg Subtype.val hab
  exact Subtype.ext (mul_left_cancel₀ hne e)

theorem add_div_nonneg_of_mem_riemannRochSpace (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) {D E : HDiv K F}
    {f : F} (hf : f ∈ LSp D) (hE : IsDivOf K F f E) : 0 ≤ D + E := by
  intro V
  obtain ⟨t, ht⟩ := hU V
  have h1 := inL_of_mem_riemannRochSpace₆ hf V t ht
  rw [hE V t ht, valuation_unif_zpow_le_iff₆ ht] at h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem divisor_deg_nonneg_of_effective₂ {X : HDiv K F} (h : 0 ≤ X) : 0 ≤ X.deg := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _)

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₈ (hdeg : ∀ V : HPlace K F, V.deg = 1) {X : HDiv K F}
    (h0 : 0 ≤ X) (hX : X.deg = 0) : X = 0 := by
  unfold HDiv.deg Finsupp.sum at hX
  simp only [hdeg, Nat.cast_one, mul_one] at hX
  ext V
  by_contra hV
  have hmem : V ∈ X.support := Finsupp.mem_support_iff.2 hV
  exact hV ((Finset.sum_eq_zero_iff_of_nonneg (fun W _ => by simpa using h0 W)).1 hX V hmem)


theorem mem_place_of_valuation_unif_mul_lt_one {Q : HPlace K F} {t f : F} (ht : IsUnif Q t)
    (h : Q.1.valuation (t * f) < 1) : f ∈ Q.1 := by
  by_contra hf
  have h1 : ¬ Q.1.valuation f ≤ 1 := fun h' => hf ((Q.1.valuation_le_one_iff _).1 h')
  have h1' : 1 < Q.1.valuation f := lt_of_not_ge h1
  have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero] at h1'; exact not_lt.2 zero_le h1'
  have h2 : Q.1.valuation f⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1'
  have h3 := ht.2 _ h2
  have h4 : Q.1.valuation (f⁻¹ * f) ≤ Q.1.valuation (t * f) := by
    rw [map_mul, map_mul]; gcongr
  rw [inv_mul_cancel₀ hf0, map_one] at h4
  exact not_lt.2 h4 h

end

theorem canonical_riemann_roch_non_hyperelliptic : CanonicalRiemannRochNonHyperelliptic := by
  classical
  intro K F _ _ _ _ _ hF g hg hNH
  obtain ⟨-, hU, hDx, hl0, hInf, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨Kc, -, -, -, hKdeg, hRR⟩ := PadicSections.V.riemannRoch_form_divisor K F hF g hg
  have hval := PadicSections.V.Sec4IsoVal2_val PadicSections.V.CPDeg1_main K F hF
  have hfin : ∀ D : HDiv K F, FiniteDimensional K (LSp D) := fun D => (hg.1 D).1
  have dadd : ∀ A B : HDiv K F, (A + B).deg = A.deg + B.deg := fun A B => map_add (degHom K F) A B
  have dsub : ∀ A B : HDiv K F, (A - B).deg = A.deg - B.deg := fun A B => map_sub (degHom K F) A B
  have dsing : ∀ (P : HPlace K F) (n : ℤ), HDiv.deg (Finsupp.single P n : HDiv K F) = n := by
    intro P n; unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp), hdeg P]; simp
  have leq : ∀ D D' : HDiv K F, D - D' ∈ Prin K F →
      Module.finrank K (LSp D) = Module.finrank K (LSp D') := by
    intro D D' h
    haveI := hfin D; haveI := hfin D'
    refine le_antisymm (finrank_riemannRochSpace_le_of_sub_mem_prin h)
      (finrank_riemannRochSpace_le_of_sub_mem_prin (by rw [← neg_sub]; exact neg_mem h))
  have hdp : ∀ E ∈ Prin K F, E.deg = 0 := by
    intro E hE
    have h1 := hRR 0
    have h2 := hRR E
    have e1 : Module.finrank K (LSp E) = Module.finrank K (LSp (0 : HDiv K F)) :=
      leq E 0 (by rw [sub_zero]; exact hE)
    have e2 : Module.finrank K (LSp (Kc - E)) = Module.finrank K (LSp (Kc - 0)) := by
      refine leq _ _ ?_
      have : Kc - E - (Kc - 0) = -E := by abel
      rw [this]; exact neg_mem hE
    rw [e1, e2] at h2
    have : (0 : HDiv K F).deg = 0 := map_zero (degHom K F)
    linarith
  have hpos : ∀ (D : HDiv K F) (f : F), f ∈ LSp D → f ≠ 0 →
      0 ≤ D.deg ∧ (D.deg = 0 → D ∈ Prin K F) := by
    intro D f hf hf0
    obtain ⟨E, hE⟩ := hDx f hf0
    have hnn := add_div_nonneg_of_mem_riemannRochSpace hU hf hE
    have hEd : E.deg = 0 := hdp E ⟨f, hf0, hE⟩
    have hsum : (D + E).deg = D.deg := by rw [dadd, hEd, add_zero]
    refine ⟨by rw [← hsum]; exact divisor_deg_nonneg_of_effective₂ hnn, fun hD => ?_⟩
    have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₈ hdeg hnn (by rw [hsum, hD])
    have : D = -E := eq_neg_of_add_eq_zero_left hz
    rw [this]; exact neg_mem ⟨f, hf0, hE⟩
  have hlz : ∀ D : HDiv K F, (D.deg < 0 ∨ (D.deg = 0 ∧ D ∉ Prin K F)) →
      Module.finrank K (LSp D) = 0 := by
    intro D hD
    by_contra hne
    have hb : LSp D ≠ ⊥ := fun h => hne (by rw [h, finrank_bot])
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have := hpos D f hf hf0
    rcases hD with hD | ⟨hD, hD'⟩
    · linarith [this.1]
    · exact hD' (this.2 hD)
  have hsnn : ∀ P : HPlace K F, (0 : HDiv K F) ≤ Finsupp.single P 1 :=
    fun P => Finsupp.single_nonneg.2 zero_le_one
  have hlP : ∀ P : HPlace K F, Module.finrank K (LSp (Finsupp.single P (1 : ℤ))) = 1 := by
    intro P
    have := hfin (Finsupp.single P (1 : ℤ))
    have := hfin (Finsupp.single P (1 : ℤ) + Finsupp.single P 1)
    have h1 := finrank_riemannRochSpace_mono₂ (hsnn P)
    have h2 := finrank_riemannRochSpace_mono₂
      (le_add_of_nonneg_right (hsnn P) : Finsupp.single P (1 : ℤ) ≤ Finsupp.single P 1 + Finsupp.single P 1)
    have h3 := hNH P P
    rw [hl0] at h1
    omega
  haveI := hInf
  obtain ⟨P0⟩ := (inferInstance : Nonempty (HPlace K F))
  have hg2 : 2 ≤ g := by
    have h1 := (hg.1 (Finsupp.single P0 1 + Finsupp.single P0 1)).2
    rw [dadd, dsing] at h1
    have h3 := hNH P0 P0
    omega
  have h1mem : ∀ P : HPlace K F, (1 : F) ∈ LSp (Finsupp.single P (1 : ℤ)) := fun P =>
    riemannRochSpace_mono₁₀ (hsnn P)
      (mem_riemannRochSpace_iff_inL₈.2 fun V t ht => by simp)
  refine ⟨Kc, ?_, ?_⟩
  swap
  · intro G P P' hne hG hGP f hf
    have hnp : Finsupp.single P' (1 : ℤ) - Finsupp.single P 1 ∉ Prin K F := by
      rintro ⟨h, hh0, hh⟩
      have hmem : h ∈ LSp (Finsupp.single P (1 : ℤ)) := by
        rw [mem_riemannRochSpace_iff_inL₈]
        intro V t ht
        rw [hh V t ht, valuation_unif_zpow_le_iff₆ ht]
        rw [Finsupp.sub_apply]
        have h0 : (0 : ℤ) ≤ (Finsupp.single P' (1 : ℤ)) V := by
          rw [Finsupp.single_apply]; split_ifs <;> norm_num
        omega
      have hone : (⟨1, h1mem P⟩ : LSp (Finsupp.single P (1 : ℤ))) ≠ 0 := by
        intro h'; exact one_ne_zero (congrArg Subtype.val h')
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hone).1 (hlP P) ⟨h, hmem⟩
      have hceq : algebraMap K F c = h := by
        have := congrArg Subtype.val hc
        simpa [Algebra.smul_def] using this
      obtain ⟨t, ht⟩ := hU P
      have e := hh P t ht
      have ev : (Finsupp.single P' (1 : ℤ) - Finsupp.single P 1 : HDiv K F) P = -1 := by
        simp [Finsupp.single_apply, hne]
      rw [ev] at e
      have hle : P.1.valuation h ≤ 1 := by
        rw [← hceq]; exact (P.1.valuation_le_one_iff _).2 (P.2.1 c)
      rw [e, ← zpow_zero (P.1.valuation t), valuation_unif_zpow_le_iff₆ ht] at hle
      omega
    have r1 := hRR (Finsupp.single P' (1 : ℤ) - Finsupp.single P 1)
    rw [hlz _ (Or.inr ⟨by rw [dsub, dsing, dsing]; ring, hnp⟩), dsub, dsing, dsing] at r1
    have ek : Kc - (Finsupp.single P' (1 : ℤ) - Finsupp.single P 1) =
        Kc - Finsupp.single P' 1 + Finsupp.single P 1 := by abel
    rw [ek] at r1
    have r2 := hRR (Finsupp.single P' (1 : ℤ))
    rw [hlP, dsing] at r2
    have eG := leq G _ hG
    have eGP : Module.finrank K (LSp (G - Finsupp.single P 1)) =
        Module.finrank K (LSp (Kc - Finsupp.single P' 1)) := by
      refine leq _ _ ?_
      have : G - Finsupp.single P 1 - (Kc - Finsupp.single P' 1) =
          G - (Kc - Finsupp.single P' 1 + Finsupp.single P 1) := by abel
      rw [this]; exact hG
    have hle : LSp (G - Finsupp.single P 1) ≤ LSp G :=
      riemannRochSpace_mono₁₀ (sub_le_self _ (hsnn P))
    haveI := hfin G
    have heq : LSp (G - Finsupp.single P 1) = LSp G :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq] at hf
    unfold V.IsFunctionValueAtPlace
    rw [map_zero, sub_zero]
    obtain ⟨t, ht⟩ := hU P
    have := inL_of_mem_riemannRochSpace₆ hf P t ht
    have ee : -((G - Finsupp.single P 1 : HDiv K F) P) = 1 := by simp [hGP]
    rw [ee, zpow_one] at this
    exact this.trans_lt ht.1
  · intro D₀ hD₀ hnp D₁ hD₁ Q t hQ hD1Q ht
    have hd0 : HDiv.deg D₀ = 0 := AddMonoidHom.mem_ker.1 hD₀
    have hl0D : Module.finrank K (LSp D₀) = 0 := hlz D₀ (Or.inr ⟨hd0, hnp⟩)
    have r0 := hRR D₀
    rw [hl0D, hd0] at r0
    have hlD1 : (Module.finrank K (LSp D₁) : ℤ) = g - 1 := by
      rw [leq D₁ (Kc - D₀) hD₁]; omega
    have hdD1 : HDiv.deg D₁ = 2 * g - 2 := by
      have := hdp _ hD₁; rw [dsub, dsub, hKdeg, hd0] at this; linarith
    constructor
    · have hne : LSp D₁ ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hlD1; omega
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨s, hs, hs0, fun Z hZ => ?_⟩
      obtain ⟨u, hu⟩ := hU Z
      have := inL_of_mem_riemannRochSpace₆ hs Z u hu
      rw [hZ, neg_zero, zpow_zero] at this
      exact (Z.1.valuation_le_one_iff _).1 this
    · have key : ∀ b, ∃ w : F, w ∈ LSp (D₁ + ∑ a, Finsupp.single (Q a) 1) ∧
          (∀ Z : HPlace K F, D₁ Z = 0 → (∀ a, Z ≠ Q a) → w ∈ Z.1) ∧
          ∀ a, V.IsFunctionValueAtPlace (Q a) (t a * w) (if a = b then 1 else 0) := by
        intro b
        have rb := hRR (D₁ + Finsupp.single (Q b) 1)
        have hz : Module.finrank K (LSp (Kc - (D₁ + Finsupp.single (Q b) 1))) = 0 :=
          hlz _ (Or.inl (by rw [dsub, dadd, dsing, hKdeg, hdD1]; omega))
        rw [hz, dadd, dsing, hdD1] at rb
        have hle : LSp D₁ ≤ LSp (D₁ + Finsupp.single (Q b) 1) :=
          riemannRochSpace_mono₁₀ (le_add_of_nonneg_right (hsnn (Q b)))
        have hlt : LSp D₁ < LSp (D₁ + Finsupp.single (Q b) 1) :=
          lt_of_le_of_ne hle fun h => by rw [← h] at rb; omega
        obtain ⟨w, hw, hwn⟩ := SetLike.exists_of_lt hlt
        have hQb : (D₁ + Finsupp.single (Q b) 1 : HDiv K F) (Q b) = 1 := by simp [hD1Q b]
        have htb0 : (Q b).1.valuation (t b) ≠ 0 := Voc_unif_ne_zero _ (ht b)
        have hwv : (Q b).1.valuation (t b * w) = 1 := by
          apply le_antisymm
          · have h1 := inL_of_mem_riemannRochSpace₆ hw (Q b) (t b) (ht b)
            rw [hQb] at h1
            rw [map_mul]
            calc (Q b).1.valuation (t b) * (Q b).1.valuation w
                ≤ (Q b).1.valuation (t b) * (Q b).1.valuation (t b) ^ (-1 : ℤ) := by gcongr
              _ = 1 := by rw [zpow_neg_one, mul_inv_cancel₀ htb0]
          · by_contra hlt'
            push Not at hlt'
            apply hwn
            rw [mem_riemannRochSpace_iff_inL₈]
            intro Z u hu
            by_cases hZ : Z = Q b
            · rw [hZ, hD1Q b, neg_zero, zpow_zero]
              exact ((Q b).1.valuation_le_one_iff _).2 (mem_place_of_valuation_unif_mul_lt_one (ht b) hlt')
            · have := inL_of_mem_riemannRochSpace₆ hw Z u hu
              have e : (D₁ + Finsupp.single (Q b) 1 : HDiv K F) Z = D₁ Z := by
                simp [Finsupp.single_apply, Ne.symm hZ]
              rwa [e] at this
        have hw0 : t b * w ≠ 0 := by
          intro h; rw [h, map_zero] at hwv; exact zero_ne_one hwv
        obtain ⟨Dw, hDw⟩ := hDx _ hw0
        have hnot : Q b ∉ Dw.support := by
          rw [Finsupp.notMem_support_iff]
          have e := hDw (Q b) (t b) (ht b)
          rw [hwv] at e
          have h1 : (Q b).1.valuation (t b) ^ (Dw (Q b)) ≤ (Q b).1.valuation (t b) ^ (0 : ℤ) := by
            rw [zpow_zero, ← e]
          have h2 : (Q b).1.valuation (t b) ^ (0 : ℤ) ≤ (Q b).1.valuation (t b) ^ (Dw (Q b)) := by
            rw [zpow_zero, ← e]
          rw [valuation_unif_zpow_le_iff₆ (ht b)] at h1 h2
          omega
        obtain ⟨c, hc0, hcv⟩ := hval (t b * w) Dw hw0 hDw (Q b) hnot
        have hsle : D₁ + Finsupp.single (Q b) 1 ≤ D₁ + ∑ a, Finsupp.single (Q a) (1 : ℤ) :=
          add_le_add le_rfl (Finset.single_le_sum (f := fun a => Finsupp.single (Q a) (1 : ℤ))
            (fun a _ => hsnn (Q a)) (Finset.mem_univ b))
        refine ⟨algebraMap K F c⁻¹ * w, ?_, ?_, ?_⟩
        · rw [← Algebra.smul_def]
          exact (LSp _).smul_mem _ (riemannRochSpace_mono₁₀ hsle hw)
        · intro Z hZ hZQ
          obtain ⟨u, hu⟩ := hU Z
          have := inL_of_mem_riemannRochSpace₆ hw Z u hu
          have e : (D₁ + Finsupp.single (Q b) 1 : HDiv K F) Z = 0 := by
            simp [Finsupp.single_apply, hZ, Ne.symm (hZQ b)]
          rw [e, neg_zero, zpow_zero] at this
          exact Z.1.mul_mem _ _ (Z.2.1 _) ((Z.1.valuation_le_one_iff _).1 this)
        · intro a
          unfold V.IsFunctionValueAtPlace
          by_cases hab : a = b
          · subst hab
            rw [if_pos rfl, map_one]
            have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc0
            have e : t a * (algebraMap K F c⁻¹ * w) - 1 =
                algebraMap K F c⁻¹ * (t a * w - algebraMap K F c) := by
              rw [map_inv₀, mul_sub, inv_mul_cancel₀ hc']; ring
            rw [e, map_mul]
            exact (mul_le_of_le_one_left' (((Q a).1.valuation_le_one_iff _).2 ((Q a).2.1 _))).trans_lt hcv
          · rw [if_neg hab, map_zero, sub_zero, map_mul]
            have hreg : (Q a).1.valuation (algebraMap K F c⁻¹ * w) ≤ 1 := by
              have := inL_of_mem_riemannRochSpace₆ hw (Q a) (t a) (ht a)
              have e : (D₁ + Finsupp.single (Q b) 1 : HDiv K F) (Q a) = 0 := by
                simp [Finsupp.single_apply, hD1Q a, hQ.ne (Ne.symm hab)]
              rw [e, neg_zero, zpow_zero] at this
              rw [map_mul]
              exact (mul_le_of_le_one_left' (((Q a).1.valuation_le_one_iff _).2 ((Q a).2.1 _))).trans this
            exact (mul_le_of_le_one_right' hreg).trans_lt (ht a).1
      choose v hv using key
      exact ⟨v, hv⟩

end Y
end PadicSections
