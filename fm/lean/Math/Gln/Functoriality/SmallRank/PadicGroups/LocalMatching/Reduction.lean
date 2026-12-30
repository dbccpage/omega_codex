import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.HermitianNorms
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open scoped NumberField Matrix
open NumberField Matrix
open UnitaryLift (OddUnitaryIndex ixE)
namespace UnitaryBaseChange.LocalMatchingReduction₂
open scoped Classical in
def LocalMatchingNonidentity : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : AdelicSymplecticBasics.Pl E) (hw : AutomorphyLiftingStatement.conjPlace E w = w),
  (∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) → ∀ n : ℕ, 1 ≤ n →
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  ∀ (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ) (t : (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E w))ˣ) (τ : OddUnitaryIndex n → (DefiniteUnitaryGroup.Ew E w)ˣ),
  t.val.m = diagonal (fun a => (τ a).val) →
  ((e = fun a b => if ixE n b < ixE n a then 1 else 0) ∧ ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
    ((∃ j, 1 ≤ j ∧ e = fun _ _ => j) ∧ (∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧
      (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧ τ (.inr ()) = 1 ∧
      ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b)) →
  ∀ γ : (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E w))ˣ, γ.val.m.charpoly.Separable → (∃ h, star h = h ∧ star γ * h * γ = h) →
  ∃ d, MatchingRealisedBy (NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val)
    (fun g => if g ∈ DoubleCosetSet₃ (NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) then 1 else 0)
    (fun x => if x ∈ DoubleCosetSet₃ (NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val) t then 1 else 0) γ d ∧
    (NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val = NormCongruenceLevel (s0 n) (fun _ _ => 0) (SymplecticTransfer.unif w).val →
      γ ∈ NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val → d ∈ NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val)
end UnitaryBaseChange.LocalMatchingReduction₂
end
section
open scoped NumberField Matrix Topology
open NumberField Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open scoped Classical

theorem star_mem_normCongruenceLevel_of_symm {ι : Type} [Fintype ι] [DecidableEq ι] {s : IndexInvolution ι} {k : Type} [NormedField k] [StarRing k]
    (hst : ∀ x : k, ‖star x‖ = ‖x‖) {e : ι → ι → ℕ} (he : ∀ a b, e (s.σ b) (s.σ a) = e a b) {ϖ : k}
    {g : (PermutedInvolutionMatrix s k)ˣ} (h : g ∈ NormCongruenceLevel s e ϖ) : star g ∈ NormCongruenceLevel s e ϖ :=
  star_mem_closure (S := {g : (PermutedInvolutionMatrix s k)ˣ | (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧ (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧
    ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖ϖ‖ ^ e a b}) (fun g hg => ⟨fun a b => by rw [Units.coe_star, star_entry, hst]; exact hg.1 _ _,
    fun a b => by rw [← star_inv, Units.coe_star, star_entry, hst]; exact hg.2.1 _ _,
    fun a b => by
      rw [Units.coe_star, star_sub_one]
      show ‖(star ((g : PermutedInvolutionMatrix s k) - 1)).m a b‖ ≤ _
      rw [star_entry, hst, ← he a b]; exact hg.2.2 _ _⟩) h

theorem ixE_sigma (n : ℕ) (x : OddUnitaryIndex n) : ((ixE n ((s0 n).σ x) : ℕ)) = 2 * n - ixE n x := by
  rcases x with ((i | i) | i) <;> simp [UnitaryLift.ixE, s0] <;> omega

theorem iwahori_exponent_symm (n : ℕ) (a b : OddUnitaryIndex n) :
    (fun a b : OddUnitaryIndex n => if ixE n b < ixE n a then 1 else 0) ((s0 n).σ b) ((s0 n).σ a) =
      (fun a b : OddUnitaryIndex n => if ixE n b < ixE n a then 1 else 0) a b := by
  have ha := ixE_sigma n a
  have hb := ixE_sigma n b
  have h1 := (ixE n a).2
  have h2 := (ixE n b).2
  simp only [Fin.lt_def, ha, hb]
  congr 1; apply propext; omega

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem kind_e {J : Subgroup (LocalInvolutionMatrixUnits n v)} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) : ∃ e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ, J = EntrywiseCongruenceSubgroup n v e ∧
    ∀ a b, e ((s0 n).σ b) ((s0 n).σ a) = e a b := by
  rcases h with ⟨rfl, -⟩ | ⟨τ, -, ⟨rfl, -⟩ | ⟨⟨j, -, rfl⟩, -⟩⟩
  · exact ⟨0, rfl, fun _ _ => rfl⟩
  · exact ⟨_, rfl, iwahori_exponent_symm n⟩
  · exact ⟨_, rfl, fun _ _ => rfl⟩

theorem star_norm_at_conjFixed_place {w : AdelicSymplecticBasics.Pl E} (hw : cP w = w) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw; ∀ x : DefiniteUnitaryGroup.Ew E w, ‖star x‖ = ‖x‖ := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  intro x
  exact le_antisymm (nv_le.2 (DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) hw x).le) (nv_le.2 (DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) hw x).ge)

theorem mem_unitary_iff_of_not_split (hv : ¬ Split v) (g : LocalInvolutionMatrixUnits n v) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv); Φu hv g ∈ UnitarySubgroupOfUnits _ ↔ g ∈ UnitarySubgroupOfUnits _ := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  show star (Φu hv g) * Φu hv g = 1 ↔ star g * g = 1
  rw [← Φu_star, ← map_mul, map_eq_one_iff _ (Φu hv).injective]

theorem nrmT_Φu (hv : ¬ Split v) (t : LocalInvolutionMatrixUnits n v) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv); twistedNorm₂ (Φu hv t) = Φu hv (twistedNorm₂ t) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  simp only [twistedNorm₂, map_mul, map_inv, Φu_star]

theorem comap_inf_unitarySubgroup (hv : ¬ Split v) (K : Subgroup (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1))ˣ) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv);
    (K ⊓ UnitarySubgroupOfUnits _).comap (Φu hv).toMonoidHom = K.comap (Φu hv).toMonoidHom ⊓ UnitarySubgroupOfUnits _ := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  ext g; simp only [Subgroup.mem_comap, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom, mem_unitary_iff_of_not_split]

theorem sep_Φu (hv : ¬ Split v) (γ : LocalInvolutionMatrixUnits n v) (h : (γ.val.m.charpoly.map (evO (UnitaryLift.chosenPlaceAbove₂ v))).Separable) :
    (Φu hv γ).val.m.charpoly.Separable := by
  have : (Φu hv γ).val.m = γ.val.m.map (evO (UnitaryLift.chosenPlaceAbove₂ v)) := rfl
  rwa [this, Matrix.charpoly_map]

theorem herm_Φu (hv : ¬ Split v) {γ : LocalInvolutionMatrixUnits n v} (h : ∃ h : LocalInvolutionMatrixUnits n v, star h = h ∧ star γ * h * γ = h) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv); ∃ h, star h = h ∧ star (Φu hv γ) * h * Φu hv γ = h := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  obtain ⟨h, h1, h2⟩ := h
  exact ⟨Φu hv h, by rw [← Φu_star, h1], by rw [← Φu_star, ← map_mul, ← map_mul, h2]⟩

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem slope {w : AdelicSymplecticBasics.Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w = w) (n : ℕ) (τ : OddUnitaryIndex n → (DefiniteUnitaryGroup.Ew E w)ˣ)
    (hK : (∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
      ((∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧ (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧
        τ (.inr ()) = 1 ∧ ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b))) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
    ∃ ν : OddUnitaryIndex n → ℤ, (∀ a, ν ((s0 n).σ a) = -ν a) ∧
      (∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (SymplecticTransfer.qv w)⁻¹) ∧ (∀ a b, ν a = ν b → τ a = τ b) ∧
      (∀ a b, ν b < ν a → ‖(τ a * (star (τ ((s0 n).σ a)))⁻¹).val‖ *
        ‖((τ b * (star (τ ((s0 n).σ b)))⁻¹)⁻¹).val‖ ≤ (SymplecticTransfer.qv w)⁻¹) ∧
      (∀ a b, ν a = ν b → τ a * (star (τ ((s0 n).σ a)))⁻¹ = τ b * (star (τ ((s0 n).σ b)))⁻¹) ∧
      (∀ a b, ixE n a ≤ ixE n b → ν b ≤ ν a) ∧
      ((∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) → ∀ a b, ν a = ν b → a = b) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  have hst := star_norm_at_conjFixed_place hw
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := zero_lt_one.trans q1
  choose m hm using fun a => SymplecticTransfer.exists_norm_zpow (τ a).ne_zero
  have hle : ∀ a b, ‖(τ a).val‖ ≤ ‖(τ b).val‖ ↔ m a ≤ m b := fun a b => by
    rw [hm, hm, zpow_le_zpow_iff_right₀ q1]
  have hlt : ∀ a b, ‖(τ a).val‖ < ‖(τ b).val‖ ↔ m a < m b := fun a b => by
    rw [hm, hm, zpow_lt_zpow_iff_right₀ q1]
  let σ := (s0 n).σ
  have hσ : ∀ a, σ (σ a) = a := (s0 n).inv
  have hix : ∀ a, ((ixE n (σ a) : ℕ)) = 2 * n - ixE n a := ixE_sigma n
  have hb : ∀ a, ((ixE n a : ℕ)) < 2 * n + 1 := fun a => (ixE n a).2
  have hM : ∀ a b, ixE n a ≤ ixE n b → m a ≤ m b := fun a b h => by
    rcases hK with hK | hK
    · rcases h.lt_or_eq with h | h
      · exact ((hlt a b).1 (hK a b h)).le
      · rw [(ixE n).injective h]
    · exact (hle a b).1 (hK.1 a b h)
  have hI : ∀ a b, m a = m b → τ a = τ b := fun a b h => by
    rcases hK with hK | hK
    · by_contra hne
      have hab : a ≠ b := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne ((ixE n).injective.ne hab) with h' | h'
      · exact absurd h ((hlt a b).1 (hK a b h')).ne
      · exact absurd h.symm ((hlt b a).1 (hK b a h')).ne
    · exact hK.2.1 a b (by rw [hm, hm, h])
  have hE : ∀ a b, m a = m b → m (σ a) = m (σ b) := fun a b h => by
    rcases hK with hK | hK
    · have : a = b := by
        by_contra hab
        rcases lt_or_gt_of_ne ((ixE n).injective.ne hab) with h' | h'
        · exact absurd h ((hlt a b).1 (hK a b h')).ne
        · exact absurd h.symm ((hlt b a).1 (hK b a h')).ne
      rw [this]
    · have := hK.2.2.2 a b (hI a b h)
      show m (Sum.map Sum.swap id a) = m (Sum.map Sum.swap id b)
      have e1 := hm (Sum.map Sum.swap id a)
      have e2 := hm (Sum.map Sum.swap id b)
      rw [this] at e1
      exact zpow_right_injective₀ q0 q1.ne' (e1.symm.trans e2)
  let ν : OddUnitaryIndex n → ℤ := fun a => m (σ a) - m a
  have h6 : ∀ a b, ixE n a ≤ ixE n b → ν b ≤ ν a := fun a b h => by
    have h1 := hM a b h
    have h2 := hM (σ b) (σ a) (by rw [Fin.le_def, hix, hix]; have := hb a; have := hb b; rw [Fin.le_def] at h; omega)
    simp only [ν]; omega
  have h2 : ∀ a b, ν b < ν a → m a < m b := fun a b h => by
    by_contra hc; push_neg at hc
    rcases le_total (ixE n a) (ixE n b) with h' | h'
    · have e : m a = m b := le_antisymm (hM a b h') hc
      have := hE a b e
      simp only [ν] at h; omega
    · exact absurd (h6 b a h') (not_le.2 h)
  have h3 : ∀ a b, ν a = ν b → m a = m b := fun a b h => by
    rcases le_total (ixE n a) (ixE n b) with h' | h'
    · have := h6 a b h'
      have e1 := hM a b h'
      have e2 := hM (σ b) (σ a) (by rw [Fin.le_def, hix, hix]; have := hb a; have := hb b; rw [Fin.le_def] at h'; omega)
      simp only [ν] at h; omega
    · have e1 := hM b a h'
      have e2 := hM (σ a) (σ b) (by rw [Fin.le_def, hix, hix]; have := hb a; have := hb b; rw [Fin.le_def] at h'; omega)
      simp only [ν] at h; omega
  have hνσ : ∀ a, ν (σ a) = -ν a := fun a => by simp only [ν, hσ]; ring
  have ns : ∀ a, ‖(τ a * (star (τ (σ a)))⁻¹).val‖ = SymplecticTransfer.qv w ^ (-ν a) := fun a => by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.coe_star, hst, hm, hm]
    simp only [ν]; rw [← _root_.zpow_neg, ← zpow_add₀ q0.ne']; congr 1; ring
  have ninv : ∀ x : (DefiniteUnitaryGroup.Ew E w)ˣ, ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := fun x => by
    rw [Units.val_inv_eq_inv_val, norm_inv]
  refine ⟨ν, hνσ, fun a b h => ?_, fun a b h => hI a b (h3 a b h), fun a b h => ?_, fun a b h => ?_, h6,
    fun hK' a b h => ?_⟩
  · rw [ninv, hm, hm, ← _root_.zpow_neg, ← zpow_add₀ q0.ne', ← _root_.zpow_neg_one]
    exact (zpow_le_zpow_iff_right₀ q1).2 (by have := h2 a b h; omega)
  · rw [ninv, ns, ns, ← _root_.zpow_neg, ← zpow_add₀ q0.ne', ← _root_.zpow_neg_one]
    exact (zpow_le_zpow_iff_right₀ q1).2 (by omega)
  · have e1 := hI a b (h3 a b h)
    have e2 := hI (σ a) (σ b) (h3 _ _ (by rw [hνσ, hνσ, h]))
    show τ a * (star (τ (σ a)))⁻¹ = τ b * (star (τ (σ b)))⁻¹
    rw [e1, e2]
  · have e := h3 a b h
    by_contra hab
    rcases lt_or_gt_of_ne ((ixE n).injective.ne hab) with h' | h'
    · exact absurd e ((hlt a b).1 (hK' a b h')).ne
    · exact absurd e.symm ((hlt b a).1 (hK' b a h')).ne

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField Matrix Topology
open NumberField Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem fin_tr (hv : ¬ Split v) {e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ} :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv);
    ∀ (K : Subgroup (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1))ˣ), EntrywiseCongruenceSubgroup n v e = K.comap (Φu hv).toMonoidHom →
    (∀ g ∈ K, star g ∈ K) → ∀ (t γ : LocalInvolutionMatrixUnits n v) dB,
    MatchingRealisedBy K (fun g => if g ∈ DoubleCosetSet₃ (K ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (Φu hv t)) then 1 else 0)
      (fun x => if x ∈ DoubleCosetSet₃ K (Φu hv t) then 1 else 0) (Φu hv γ) dB →
    MatchingRealisedBy (EntrywiseCongruenceSubgroup n v e) (fK (EntrywiseCongruenceSubgroup n v e) t) (φK (EntrywiseCongruenceSubgroup n v e) t) γ ((Φu hv).symm dB) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  intro K hJ hKs t γ dB H
  have := matchingRealisedBy_comap (Φu hv) (Φu_star hv) K _ _ (lev_indicator_doubleCosetSet K hKs (twistedNorm₂ (Φu hv t))).2 (γ := γ)
    (d := (Φu hv).symm dB) (by simpa using H)
  have f1 : fK (EntrywiseCongruenceSubgroup n v e) t = fun x => if Φu hv x ∈ DoubleCosetSet₃ (K ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (Φu hv t)) then (1 : ℂ) else 0 :=
    funext fun x => by
      have : Φu hv x ∈ DoubleCosetSet₃ (K ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (Φu hv t)) ↔ x ∈ DoubleCosetSet₃ (EntrywiseCongruenceSubgroup n v e ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) := by
        rw [nrmT_Φu, map_mem_doubleCosetSet_iff, comap_inf_unitarySubgroup, ← hJ]
      exact if_congr this.symm rfl rfl
  have f2 : φK (EntrywiseCongruenceSubgroup n v e) t = fun x => if Φu hv x ∈ DoubleCosetSet₃ K (Φu hv t) then (1 : ℂ) else 0 :=
    funext fun x => by
      have : Φu hv x ∈ DoubleCosetSet₃ K (Φu hv t) ↔ x ∈ DoubleCosetSet₃ (EntrywiseCongruenceSubgroup n v e) t := by rw [map_mem_doubleCosetSet_iff, ← hJ]
      exact if_congr this.symm rfl rfl
  rw [f1, f2, hJ]; exact this

theorem case_D (hD : LocalMatchingNonidentity) (hU : UnitaryLift.Unr E) (hv : ¬ Split v) (hn : 1 ≤ n) (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ)
    (he : ∀ a b, e ((s0 n).σ b) ((s0 n).σ a) = e a b) (t : LocalInvolutionMatrixUnits n v) (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ)
    (hτ : t.val.m = Matrix.diagonal (fun a => (τ a).val))
    (hk : ((e = fun a b => if ixE n b < ixE n a then 1 else 0) ∧
        ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
      ((∃ j, 1 ≤ j ∧ e = fun _ _ => j) ∧ (∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧
        (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧ τ (.inr ()) = 1 ∧
        ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b)))
    (γ : LocalInvolutionMatrixUnits n v) (hsep : (γ.val.m.charpoly.map (evO (UnitaryLift.chosenPlaceAbove₂ v))).Separable)
    (hh : ∃ h : LocalInvolutionMatrixUnits n v, star h = h ∧ star γ * h * γ = h) :
    ∃ d, MatchingRealisedBy (EntrywiseCongruenceSubgroup n v e) (fK (EntrywiseCongruenceSubgroup n v e) t) (φK (EntrywiseCongruenceSubgroup n v e) t) γ d ∧
      (EntrywiseCongruenceSubgroup n v e = IntegralLevelSubgroup n v → γ ∈ EntrywiseCongruenceSubgroup n v e → d ∈ EntrywiseCongruenceSubgroup n v e) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  have hst := star_norm_at_conjFixed_place (hw0 hv)
  have hJe := JK_eq_comap_JL_of_not_split hv e
  have hKs : ∀ g ∈ NormCongruenceLevel (s0 n) e (ϖw v), star g ∈ NormCongruenceLevel (s0 n) e (ϖw v) := fun g hg => star_mem_normCongruenceLevel_of_symm hst he hg
  let τB : OddUnitaryIndex n → (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1)ˣ := fun a => Units.map (ev hv).toRingHom.toMonoidHom (τ a)
  have n1 : ∀ a, ‖(τB a).val‖ = ‖(τ a).val‖ := fun a => norm_ev hv _
  have i1 : ∀ a b, τB a = τB b ↔ τ a = τ b := fun a b =>
    ⟨fun h => Units.ext ((ev hv).injective (congrArg Units.val h)), fun h => by simp only [τB, h]⟩
  have o1 : τB (.inr ()) = 1 ↔ τ (.inr ()) = 1 := by
    constructor
    · intro h; apply Units.ext; apply (ev hv).injective
      have := congrArg Units.val h; simpa [τB] using this
    · intro h; simp [τB, h]
  have ht : (Φu hv t).val.m = Matrix.diagonal (fun a => (τB a).val) := by
    refine Matrix.ext fun a b => ?_
    show ev hv (t.val.m a b) = (Matrix.diagonal (fun a => (τB a).val) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) _) a b
    rw [hτ]
    by_cases hab : a = b <;> simp [τB, Matrix.diagonal_apply, hab]
  have hk' : ((e = fun a b => if ixE n b < ixE n a then 1 else 0) ∧
        ∀ a b, ixE n a < ixE n b → ‖(τB a).val‖ < ‖(τB b).val‖) ∨
      ((∃ j, 1 ≤ j ∧ e = fun _ _ => j) ∧ (∀ a b, ixE n a ≤ ixE n b → ‖(τB a).val‖ ≤ ‖(τB b).val‖) ∧
        (∀ a b, ‖(τB a).val‖ = ‖(τB b).val‖ → τB a = τB b) ∧ τB (.inr ()) = 1 ∧
        ∀ a b, τB a = τB b → τB (Sum.map Sum.swap id a) = τB (Sum.map Sum.swap id b)) := by
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, fun a b h => by rw [n1, n1]; exact h2 a b h⟩
    · exact Or.inr ⟨h1, fun a b h => by rw [n1, n1]; exact h2 a b h,
        fun a b h => (i1 a b).2 (h3 a b (by rwa [n1, n1] at h)), o1.2 h4,
        fun a b h => (i1 _ _).2 (h5 a b ((i1 a b).1 h))⟩
  obtain ⟨dB, H, H'⟩ := hD E (UnitaryLift.chosenPlaceAbove₂ v).1 (hw0 hv) (hU _ (hw0 hv)) n hn e (Φu hv t) τB ht hk' (Φu hv γ)
    (sep_Φu hv γ hsep) (herm_Φu hv hh)
  refine ⟨(Φu hv).symm dB, fin_tr hv _ hJe hKs t γ dB (by simpa using H), fun hJ1 hγ => ?_⟩
  have hJ0 : EntrywiseCongruenceSubgroup n v e = (NormCongruenceLevel (s0 n) (fun _ _ => 0) (ϖw v)).comap (Φu hv).toMonoidHom :=
    hJ1.trans (JK_eq_comap_JL_of_not_split hv 0)
  have hKK : NormCongruenceLevel (s0 n) e (ϖw v) = NormCongruenceLevel (s0 n) (fun _ _ => 0) (ϖw v) :=
    Subgroup.comap_injective (Φu hv).surjective (hJe.symm.trans hJ0)
  rw [hJe] at hγ ⊢
  simpa using H' hKK hγ

theorem lm_of (hD : LocalMatchingNonidentity) : InertPointwiseMatching := by
  intro E _ _ _ n v hU hv hn J t hK
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  have hst := star_norm_at_conjFixed_place (hw0 hv)
  have common : ∀ e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ, (∀ a b, e ((s0 n).σ b) ((s0 n).σ a) = e a b) →
      IsOpen (EntrywiseCongruenceSubgroup n v e : Set (LocalInvolutionMatrixUnits n v)) ∧ IsCompact (EntrywiseCongruenceSubgroup n v e : Set (LocalInvolutionMatrixUnits n v)) ∧
        Lev (EntrywiseCongruenceSubgroup n v e) (fK (EntrywiseCongruenceSubgroup n v e) t) := fun e he => by
    have hJe := JK_eq_comap_JL_of_not_split hv e
    have hJs : ∀ g ∈ EntrywiseCongruenceSubgroup n v e, star g ∈ EntrywiseCongruenceSubgroup n v e := fun g hg => by
      rw [hJe] at hg ⊢
      show Φu hv (star g) ∈ NormCongruenceLevel (s0 n) e (ϖw v)
      rw [Φu_star]; exact star_mem_normCongruenceLevel_of_symm hst he hg
    exact ⟨isOpen_JK_of_not_split hv e, isCompact_JK_of_not_split hv e, lev_indicator_doubleCosetSet _ hJs _⟩
  rcases hK with ⟨rfl, rfl⟩ | ⟨τ, hτ, ⟨rfl, h2⟩ | ⟨⟨j, hj, rfl⟩, h2⟩⟩
  · obtain ⟨c1, c2, c3⟩ := common 0 (fun _ _ => rfl)
    refine ⟨c1, c2, c3, fun γ hsep hh => ?_⟩
    have hu := hU _ (hw0 hv)
    have hJ0 : IntegralLevelSubgroup n v = (NormCongruenceLevel (s0 n) (fun _ _ => 0) (ϖw v)).comap (Φu hv).toMonoidHom := JK_eq_comap_JL_of_not_split hv 0
    have hK0 : ∀ g ∈ NormCongruenceLevel (s0 n) (fun _ _ => 0) (ϖw v), star g ∈ NormCongruenceLevel (s0 n) (fun _ _ => 0) (ϖw v) :=
      fun g hg => star_mem_normCongruenceLevel_const hst hg
    obtain ⟨dB, H, H'⟩ := t1W (s0 n) (hw0 hv) hu (SymplecticTransfer.norm_unif _) 0 (Φu hv γ) (sep_Φu hv γ hsep) (herm_Φu hv hh)
    refine ⟨(Φu hv).symm dB, fin_tr hv _ hJ0 hK0 1 γ dB ?_, fun _ hγ => ?_⟩
    · have e1 : twistedNorm₂ (Φu (n := n) hv 1) = 1 := by simp [twistedNorm₂]
      rw [e1, map_one]
      convert H using 2
      · exact if_congr (mem_doubleCosetSet_one_iff _ _) rfl rfl
      · exact if_congr (mem_doubleCosetSet_one_iff _ _) rfl rfl
    · rw [hJ0] at hγ ⊢
      simpa using H' rfl hγ
  · obtain ⟨c1, c2, c3⟩ := common (fun a b => if ixE n b < ixE n a then 1 else 0) (iwahori_exponent_symm n)
    exact ⟨c1, c2, c3, fun γ hsep hh => case_D hD hU hv hn (fun a b => if ixE n b < ixE n a then 1 else 0) (iwahori_exponent_symm n) t τ hτ (Or.inl ⟨rfl, h2⟩) γ hsep hh⟩
  · obtain ⟨c1, c2, c3⟩ := common (fun _ _ => j) (fun _ _ => rfl)
    exact ⟨c1, c2, c3, fun γ hsep hh =>
      case_D hD hU hv hn _ (fun _ _ => rfl) t τ hτ (Or.inr ⟨⟨j, hj, rfl⟩, h2⟩) γ hsep hh⟩

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
