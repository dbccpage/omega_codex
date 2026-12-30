import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open NumberField Matrix Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open SymmetricPowerDeduction (RI)
section blocks
variable {m : ℕ} (β : SymplecticTransfer.Blocks m) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
def Fst (i : Fin m) : Prop := ∃ b, i < b ∧ β.blk b = β.blk i
def kB (i : Fin m) : ℕ := match (a (β.blk i)).1 with
  | .inl _ => 0
  | .inr c => if Fst β i then (c.1 : ℕ) else 0
def eB (i : Fin m) : ℕ := match (a (β.blk i)).1 with
  | .inl c => c.1.toNat
  | .inr c => if Fst β i then (c.1 : ℕ) + 1 + ε (β.blk i) else ε (β.blk i)
def tB (i : Fin m) : ℝ := match (a (β.blk i)).1 with
  | .inl c => c.2
  | .inr c => c.2
variable {β a ε}
theorem tB_eq_of_blk_eq {i j : Fin m} (h : β.blk i = β.blk j) : tB β a i = tB β a j := by
  simp only [tB, h]
variable (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
include hc
theorem three {i b t : Fin m} (h : i < b) (e : β.blk b = β.blk i) (et : β.blk t = β.blk i) : t = i ∨ t = b := by
  by_contra hn
  push Not at hn
  have h3 : ({⟨i, rfl⟩, ⟨b, e⟩, ⟨t, et⟩} : Finset (β.B (β.blk i))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, fun q => h.ne (congrArg Subtype.val q), fun q => hn.1.symm (congrArg Subtype.val q),
      fun q => hn.2.symm (congrArg Subtype.val q), rfl⟩
  have := Finset.card_le_univ ({⟨i, rfl⟩, ⟨b, e⟩, ⟨t, et⟩} : Finset (β.B (β.blk i)))
  rw [h3, hc] at this
  rcases hx : (a (β.blk i)).1 with c | c <;> simp [hx, RI.dim] at this
theorem isInr {i b : Fin m} (h : i < b) (e : β.blk b = β.blk i) : ∃ c, (a (β.blk i)).1 = .inr c := by
  have h2 : ({⟨i, rfl⟩, ⟨b, e⟩} : Finset (β.B (β.blk i))).card = 2 := by
    rw [Finset.card_eq_two]
    exact ⟨_, _, fun q => h.ne (congrArg Subtype.val q), rfl⟩
  have := Finset.card_le_univ ({⟨i, rfl⟩, ⟨b, e⟩} : Finset (β.B (β.blk i)))
  rw [h2, hc] at this
  rcases hx : (a (β.blk i)).1 with c | c
  · simp [hx, RI.dim] at this
  · exact ⟨c, rfl⟩
theorem next {i b : Fin m} (h : i < b) (e : β.blk b = β.blk i) : b.val = i.val + 1 := by
  by_contra hn
  have h1 : i.val + 1 < b.val := by have : i.val < b.val := h; omega
  let t : Fin m := ⟨i.val + 1, by omega⟩
  have l1 : i ≤ t := by show i.val ≤ i.val + 1; omega
  have l2 : t ≤ b := by show i.val + 1 ≤ b.val; omega
  have et : β.blk t = β.blk i := le_antisymm (e ▸ β.mono l2) (β.mono l1)
  rcases three hc h e et with q | q
  · have := congrArg Fin.val q; simp [t] at this
  · have := congrArg Fin.val q; simp only [t] at this; omega
theorem not_fst {i b : Fin m} (h : i < b) (e : β.blk b = β.blk i) : ¬ Fst β b := by
  rintro ⟨b', hb', e'⟩
  have := next hc (h.trans hb') (e'.trans e)
  have := next hc h e
  have : b.val < b'.val := hb'
  omega
theorem other {i : Fin m} {c} (h : (a (β.blk i)).1 = .inr c) (hF : ¬ Fst β i) : ∃ j, j < i ∧ β.blk j = β.blk i := by
  have : 1 < Fintype.card (β.B (β.blk i)) := by rw [hc, h]; simp [RI.dim]
  have := Fintype.exists_ne_of_one_lt_card this ⟨i, rfl⟩
  obtain ⟨⟨y, hy⟩, hne⟩ := this
  have hne' : y ≠ i := fun q => hne (Subtype.ext q)
  rcases lt_or_gt_of_ne hne' with q | q
  · exact ⟨y, q, hy⟩
  · exact absurd ⟨y, q, hy⟩ hF
omit hc in
theorem fst_and_exists_inr_of_kB_pos {i : Fin m} (h : 0 < kB β a i) : Fst β i ∧ ∃ c, (a (β.blk i)).1 = .inr c ∧ kB β a i = c.1 := by
  unfold kB at h ⊢
  rcases hx : (a (β.blk i)).1 with c | c
  · simp [hx] at h
  · simp only [hx] at h ⊢
    by_cases hF : Fst β i
    · simp only [hF, if_true]; exact ⟨trivial, c, rfl, rfl⟩
    · simp [hF] at h
omit hc in
theorem kB_eq_of_inr_of_fst {i : Fin m} {c} (h : (a (β.blk i)).1 = .inr c) (hF : Fst β i) : kB β a i = c.1 := by
  simp [kB, h, hF]
omit hc in
theorem kB_eq_zero_of_not_fst {i : Fin m} (hF : ¬ Fst β i) : kB β a i = 0 := by
  unfold kB
  rcases hx : (a (β.blk i)).1 with c | c <;> simp [hF]
omit hc in
theorem eB_eq_of_inr_of_fst {i : Fin m} {c} (h : (a (β.blk i)).1 = .inr c) (hF : Fst β i) :
    eB β a ε i = (c.1 : ℕ) + 1 + ε (β.blk i) := by simp [eB, h, hF]
omit hc in
theorem eB_eq_of_inr_of_not_fst {i : Fin m} {c} (h : (a (β.blk i)).1 = .inr c) (hF : ¬ Fst β i) : eB β a ε i = ε (β.blk i) := by
  simp [eB, h, hF]
theorem exists_succ_kB_eq_zero {i : Fin m} (h : 0 < kB β a i) : ∃ j : Fin m, j.val = i.val + 1 ∧ kB β a j = 0 := by
  obtain ⟨⟨b, hb, e⟩, c, hx, -⟩ := fst_and_exists_inr_of_kB_pos h
  exact ⟨b, next hc hb e, kB_eq_zero_of_not_fst (not_fst hc hb e)⟩
theorem eB_add_kB_parity {i j : Fin m} (h : 0 < kB β a i) (hj : j.val = i.val + 1) :
    (eB β a ε i + eB β a ε j + kB β a i + 1) % 2 = 0 := by
  obtain ⟨⟨b, hb, e⟩, c, hx, hk⟩ := fst_and_exists_inr_of_kB_pos h
  obtain rfl : b = j := Fin.ext ((next hc hb e).trans hj.symm)
  have hF := (fst_and_exists_inr_of_kB_pos h).1
  rw [eB_eq_of_inr_of_fst hx hF, eB_eq_of_inr_of_not_fst (e.symm ▸ hx) (not_fst hc hb e), hk, e]
  omega
theorem st_fst {i : Fin m} (h : ¬ ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kB β a j) : st (kB β a) i = i := by
  simp only [st]; rw [dif_neg h]
omit hc in
theorem st_snd {k : Fin m → ℕ} {i j : Fin m} (h : j.val + 1 = i.val) (hk : 0 < k j) : st k i = j := by
  have hx : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < k j := ⟨j, h, hk⟩
  simp only [st]; rw [dif_pos hx]
  exact Fin.ext (by have := hx.choose_spec.1; omega)
theorem st_blk (i : Fin m) : β.blk (st (kB β a) i) = β.blk i := by
  by_cases h : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kB β a j
  · obtain ⟨j, h1, h2⟩ := h
    rw [st_snd h1 h2]
    obtain ⟨⟨b, hb, e⟩, -⟩ := fst_and_exists_inr_of_kB_pos h2
    obtain rfl : b = i := Fin.ext ((next hc hb e).trans h1)
    exact e.symm
  · rw [st_fst hc h]
theorem standardCharacter_eq (h0 : ∀ i, (a i).2 = 0) (i : Fin m) :
    realInducingCharacter β a ε i = chR (eB β a ε i) ((tB β a (st (kB β a) i) : ℂ) * Complex.I + off (kB β a) i) := by
  have ht := tB_eq_of_blk_eq (a := a) (st_blk hc i)
  rw [ht]
  have hx0 := h0 (β.blk i)
  by_cases h : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kB β a j
  · obtain ⟨j, h1, h2⟩ := h
    obtain ⟨⟨b, hb, e⟩, c, hx, hk⟩ := fst_and_exists_inr_of_kB_pos h2
    obtain rfl : b = i := Fin.ext ((next hc hb e).trans h1)
    have hF := not_fst hc hb e
    have hxi : (a (β.blk b)).1 = .inr c := e.symm ▸ hx
    have hst := st_snd h1 h2
    have hoff : off (kB β a) b = -((c.1 : ℕ) : ℂ) / 2 := by
      simp only [off]
      rw [if_neg (by rw [hst]; exact hb.ne), hst, hk]
    rw [hoff, eB_eq_of_inr_of_not_fst hxi hF]
    have hp : a (β.blk b) = (.inr c, 0) := Prod.ext hxi hx0
    have hF' : ¬ ∃ b', b < b' ∧ β.blk b' = β.blk b := hF
    simp only [realInducingCharacter, hp, tB]
    rw [if_neg hF']
    congr 1
    push_cast
    ring
  · have hst := st_fst hc h
    have hoff : off (kB β a) i = ((kB β a i : ℕ) : ℂ) / 2 := by
      simp only [off]; rw [if_pos hst]
    rw [hoff]
    rcases hx : (a (β.blk i)).1 with c | c
    · have hp : a (β.blk i) = (.inl c, 0) := Prod.ext hx hx0
      have hk : kB β a i = 0 := by simp [kB, hx]
      simp only [realInducingCharacter, hp, eB, tB, hk, hx]
      congr 1
      simp
    · have hp : a (β.blk i) = (.inr c, 0) := Prod.ext hx hx0
      by_cases hF : Fst β i
      · rw [kB_eq_of_inr_of_fst hx hF, eB_eq_of_inr_of_fst hx hF]
        simp only [realInducingCharacter, hp, tB]
        have hF' : ∃ b, i < b ∧ β.blk b = β.blk i := hF
        rw [if_pos hF']
        congr 1
        push_cast
        ring
      · obtain ⟨j, hj, e⟩ := other hc hx hF
        have hn := next hc hj e.symm
        have hm : β.blk j = β.blk i := e
        have hFj : Fst β j := ⟨i, hj, e.symm⟩
        have hxj : (a (β.blk j)).1 = .inr c := by rw [hm]; exact hx
        exact absurd ⟨j, hn.symm, by rw [kB_eq_of_inr_of_fst hxj hFj]; exact c.1.pos⟩ h
theorem four_std {f} (hf : f ∈ realStandardModule β a ε) {i j : Fin m} (h : 0 < kB β a i) (hj : j.val = i.val + 1) :
    Four i j (kB β a i) f := by
  obtain ⟨⟨b, hb, e⟩, c, hx, hk⟩ := fst_and_exists_inr_of_kB_pos h
  obtain rfl : b = j := Fin.ext ((next hc hb e).trans hj.symm)
  suffices H : SmoothG f ∧ Four i b (kB β a i) f from H.2
  rw [realStandardModule_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f h' => exact ⟨h'.1.1, h'.2 i b _ hb ⟨e.symm, c, (a (β.blk i)).2, Prod.ext hx rfl, hk⟩⟩
  | zero => exact ⟨smoothG_const 0, fun _ _ _ _ _ => by simp⟩
  | add f g _ _ p q => exact ⟨smoothG_add₂ p.1 q.1, fun r hr m x hm => by
      simp only [Pi.add_apply, add_mul]
      rw [intervalIntegral.integral_add (BadulescuRenardClassification.four_int p.1 hr m x) (BadulescuRenardClassification.four_int q.1 hr m x), p.2 r hr m x hm, q.2 r hr m x hm,
        add_zero]⟩
  | smul t f _ p => exact ⟨smoothG_smul t p.1, fun r hr m x hm => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc t]
      rw [intervalIntegral.integral_const_mul, p.2 r hr m x hm, mul_zero]⟩
end blocks
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem params (ρ : Cusp K (Fin m)) (hT : TotallyRealFunctoriality.TpA ρ) : ∃ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ)
    (c : Par K m) (MR : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (MC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)), IsDiscreteSeriesBlockData k ∧
    (∀ i, (∀ v, ((cn k c).1 v i).re = 0) ∧ ∀ v, (c.2 v i).re = 0) ∧
    (∀ v (i j : Fin m), 0 < k v i → j.val = i.val + 1 → (e v i + e v j + k v i + 1) % 2 = 0) ∧
    (∀ w, MR w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e w i) ((bp k c).1 w i)) ∧ IsGK (MR w) ∧ Maps (jR w) (MR w) ρ.1 ∧
      ∀ f ∈ MR w, ∀ i j : Fin m, 0 < k w i → j.val = i.val + 1 → Four i j (k w i) f) ∧
    ∀ w, MC w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) ((bp k c).2 w i)) ∧ IsGK (MC w) ∧ Maps (jC w) (MC w) ρ.1 := by
  have hR : ∀ w, ∃ (β : SymplecticTransfer.Blocks m) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
      (∀ i, (a i).2 = 0) ∧ Maps (jR w) (realStandardModule β a ε) ρ.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parR_iff ρ w _).2 rfl
    obtain ⟨β, a, ε, h1, -, h3, h4⟩ := id p
    exact ⟨β, a, ε, h1, fun i => hT.1 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h4⟩
  have hC : ∀ w, ∃ a : Fin m → ℤ × ℂ, (∀ i, (a i).2.re = 0) ∧
      Maps (jC w) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) ρ.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parC_jC_iff_eq ρ w _).2 rfl
    obtain ⟨a, -, h3, h4⟩ := id p
    exact ⟨a, fun i => hT.2 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h4⟩
  choose β a ε h1 h0 hM using hR
  choose z hz hMz using hC
  refine ⟨fun w => eB (β w) (a w) (ε w), fun w i => (z w i).1, fun w => kB (β w) (a w),
    (fun w i => (tB (β w) (a w) i : ℂ) * Complex.I, fun w i => (z w i).2), fun w => realStandardModule (β w) (a w) (ε w),
    fun w => Submodule.span ℂ (principalSeriesKFinite fun i => chC (z w i).1 (z w i).2), fun w i h => exists_succ_kB_eq_zero (h1 w) h, fun i => ⟨fun v => ?_, fun v => hz v i⟩,
    fun v i j h hj => eB_add_kB_parity (h1 v) h hj, fun w => ⟨?_, by show IsGK (realStandardModule _ _ _); rw [realStandardModule_eq_span]; exact Loc.isLieKModule_span_standard, hM w,
      fun f hf i j h hj => four_std (h1 w) hf h hj⟩, fun w => ⟨le_rfl, by show IsGK (Submodule.span ℂ _); rw [BadulescuRenardClassification.span_principalSeriesKFinite]; exact LocalHarmonicAnalysis.Lr.E.gk _, hMz w⟩⟩
  · simp [cn]
  · have : (fun i => chR (eB (β w) (a w) (ε w) i) ((bp (fun w => kB (β w) (a w)) (fun w i => (tB (β w) (a w) i : ℂ) * Complex.I,
        fun w i => (z w i).2)).1 w i)) = realInducingCharacter (β w) (a w) (ε w) := funext fun i => (standardCharacter_eq (h1 w) (h0 w) i).symm
    rw [this]
    exact Submodule.span_mono fun f h => h.1
end UnitaryWhittaker.BlockParameterCone
