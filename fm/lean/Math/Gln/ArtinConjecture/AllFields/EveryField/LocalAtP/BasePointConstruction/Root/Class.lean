import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open MvPowerSeries

variable {τ K : Type} [Field K]

def FreeOf (f : MvPowerSeries τ K) (x : τ) : Prop := ∀ d : τ →₀ ℕ, coeff d f ≠ 0 → d x = 0

theorem freeOf_one (x : τ) : FreeOf (1 : MvPowerSeries τ K) x := by
  classical
  intro d hd
  rw [coeff_one] at hd
  split at hd
  · simp [*]
  · exact absurd rfl hd

theorem freeOf_X {x y : τ} (h : y ≠ x) : FreeOf (X y : MvPowerSeries τ K) x := by
  classical
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · simp [*]
  · exact absurd rfl hd

theorem FreeOf.sub {f g : MvPowerSeries τ K} {x : τ} (hf : FreeOf f x) (hg : FreeOf g x) : FreeOf (f - g) x := by
  intro d hd
  by_cases h : coeff d f = 0
  · exact hg d fun e => hd (by simp [h, e])
  · exact hf d h

theorem FreeOf.mul {f g : MvPowerSeries τ K} {x : τ} (hf : FreeOf f x) (hg : FreeOf g x) : FreeOf (f * g) x := by
  classical
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨u, v⟩, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hm, Finsupp.add_apply, hf u (left_ne_zero_of_mul hne), hg v (right_ne_zero_of_mul hne)]

theorem FreeOf.pow {f : MvPowerSeries τ K} {x : τ} (hf : FreeOf f x) (k : ℕ) : FreeOf (f ^ k) x := by
  induction k with
  | zero => simpa using freeOf_one x
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem subst_scaled_eq_zero [Finite τ] (v : Fin 2 → τ) (hv : Function.Injective v) (m : Fin 2 → MvPowerSeries τ K)
    (m0 : ∀ k, m k ≠ 0) (i j : Fin 2) (hij : i ≠ j) (hi : FreeOf (m i) (v i)) (hj : FreeOf (m j) (v i))
    (hy : m j = 1 ∨ FreeOf (m i) (v j) ∧ FreeOf (m j) (v j))
    (F : MvPowerSeries (Fin 2) K) (hF : subst (fun k => X (v k) * m k) F = 0) : F = 0 := by
  classical
  have hu : (Finset.univ : Finset (Fin 2)) = {i, j} := by revert hij; clear * - i j; revert i j; decide
  have hsub : HasSubst (fun k => X (v k) * m k : Fin 2 → MvPowerSeries τ K) := hasSubst_of_constantCoeff_zero (by simp)
  have hne : v i ≠ v j := hv.ne hij
  let s : (Fin 2 →₀ ℕ) → τ →₀ ℕ := fun d => Finsupp.single (v i) (d i) + Finsupp.single (v j) (d j)
  have six (d : Fin 2 →₀ ℕ) : s d (v i) = d i := by simp [s, hne]
  have sjy (d : Fin 2 →₀ ℕ) : s d (v j) = d j := by simp [s, hne.symm]
  let P : (Fin 2 →₀ ℕ) → MvPowerSeries τ K := fun d => m i ^ d i * m j ^ d j
  have Px (d : Fin 2 →₀ ℕ) : FreeOf (P d) (v i) := (hi.pow _).mul (hj.pow _)
  have hterm (d : Fin 2 →₀ ℕ) (e : τ →₀ ℕ) : coeff e (d.prod fun k a => (X (v k) * m k) ^ a) =
      if s d ≤ e then coeff (e - s d) (P d) else 0 := by
    have : (d.prod fun k a => (X (v k) * m k) ^ a) = monomial (s d) 1 * P d := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hu, Finset.prod_pair hij, mul_pow, mul_pow, X_pow_eq, X_pow_eq,
        mul_mul_mul_comm, monomial_mul_monomial, mul_one]
    rw [this, coeff_monomial_mul]; simp
  have hPdef : ∀ d, P d = m i ^ d i * m j ^ d j := fun _ => rfl
  clear_value s P
  by_contra h0
  obtain ⟨d₁, hd₁⟩ : ∃ d, coeff d F ≠ 0 := by by_contra h; push Not at h; exact h0 (MvPowerSeries.ext fun d => by simpa using h d)
  have hex : ∃ b, ∃ d : Fin 2 →₀ ℕ, coeff d F ≠ 0 ∧ d i = d₁ i ∧ d j = b := ⟨_, d₁, hd₁, rfl, rfl⟩
  obtain ⟨d₀, hd₀, hdi, hdj⟩ := Nat.find_spec hex
  have hP : ∃ b, ∃ e, coeff e (P d₀) ≠ 0 ∧ e (v j) = b := by
    have hne0 : P d₀ ≠ 0 := hPdef d₀ ▸ mul_ne_zero (pow_ne_zero _ (m0 i)) (pow_ne_zero _ (m0 j))
    obtain ⟨e, he⟩ : ∃ e, coeff e (P d₀) ≠ 0 := by by_contra h; push Not at h; exact hne0 (MvPowerSeries.ext fun e => by simpa using h e)
    exact ⟨_, e, he, rfl⟩
  obtain ⟨e', he', hey⟩ := Nat.find_spec hP
  have key := congrArg (coeff (e' + s d₀)) hF
  rw [coeff_subst hsub, map_zero, finsum_eq_single _ d₀] at key
  · rw [hterm, if_pos le_add_self, add_tsub_cancel_right, smul_eq_mul] at key
    exact mul_ne_zero hd₀ he' key
  intro d hd
  by_contra h
  have hF0 : coeff d F ≠ 0 := fun z => h (by rw [z, zero_smul])
  have ht : coeff (e' + s d₀) (d.prod fun k a => (X (v k) * m k) ^ a) ≠ 0 := fun z => h (by rw [z, smul_zero])
  rw [hterm] at ht
  split at ht
  swap
  · exact ht rfl
  rename_i hle
  have lx := hle (v i)
  have ly := hle (v j)
  rw [Finsupp.add_apply, six, six, Px d₀ e' he', zero_add] at lx
  rw [Finsupp.add_apply, sjy, sjy] at ly
  have zx := Px d _ ht
  rw [Finsupp.tsub_apply, Finsupp.add_apply, six, six, Px d₀ e' he', zero_add] at zx
  have hxi : d i = d₀ i := by omega
  have hge : d₀ j ≤ d j := hdj ▸ Nat.find_min' hex ⟨d, hF0, hxi.trans hdi, rfl⟩
  have hyj : d j ≤ d₀ j := by
    rcases hy with h1 | ⟨hi', hj'⟩
    · have hPd : P d = P d₀ := by simp [hPdef, h1, hxi]
      have := hey ▸ Nat.find_min' hP ⟨_, hPd ▸ ht, rfl⟩
      rw [Finsupp.tsub_apply, Finsupp.add_apply, sjy, sjy] at this
      omega
    · rw [hPdef] at he'
      have := ((hi'.pow _).mul (hj'.pow _)) e' he'
      omega
  refine hd (Finsupp.ext fun k => ?_)
  have : k ∈ ({i, j} : Finset (Fin 2)) := hu ▸ Finset.mem_univ k
  rcases Finset.mem_insert.1 this with rfl | hk
  · exact hxi
  · rw [Finset.mem_singleton.1 hk]; omega

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem constantCoeff_parameterSeries (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split <;> simp

theorem hasSubst_pair {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0) :
    MvPowerSeries.HasSubst (fun i : Fin 2 => if i = 0 then u else v) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by split <;> assumption

theorem chr_add {τ : Type} {f : MvPowerSeries τ (ResidueField O)} (hf : MvPowerSeries.constantCoeff f = 0) (b c : ℤ_[p]) :
    chr O (b + c) f = chr O b f * chr O c f := by
  rw [chr, chr, chr, PowerSeries.binomialSeries_add, map_mul, PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hf)]

theorem chr_zero_2 {τ : Type} {f : MvPowerSeries τ (ResidueField O)} (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (0 : ℤ_[p]) f = 1 := by
  rw [chr, PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hf),
    map_one]

theorem kindOf_eq (s : Seeds D) (m : ℕ) : kindOf s m = kb s (decide (m < 3 * D.N)) := by
  simp [kindOf, kb]

theorem sub2_chr_2 {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (c : ℤ_[p]) (i : Fin 2) : sub2 u v (chr O c (MvPowerSeries.X i)) = chr O c (if i = 0 then u else v) := by
  unfold sub2 chr PowerSeries.subst
  rw [MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.const (PowerSeries.HasSubst.X i)) (hasSubst_pair hu hv)]
  simp [MvPowerSeries.subst_X (hasSubst_pair hu hv)]

def rootMultiplier (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (a n M : ℕ) (x : Fin (n + 1)) : R0 O n :=
  if 3 * D.N ≤ a + n ∧ a + x.1 < 3 * D.N then mix (O := O) D a n ^ M else 1

theorem parameterSeries_eq (a n M : ℕ) (x : Fin (n + 1)) : fv (O := O) D a n M x = MvPowerSeries.X x * rootMultiplier O D a n M x := by
  unfold fv rootMultiplier; split <;> simp

theorem freeOf_prod {τ ι K : Type} [Field K] (t : Finset ι) (f : ι → MvPowerSeries τ K) (x : τ) (h : ∀ i ∈ t, FreeOf (f i) x) :
    FreeOf (∏ i ∈ t, f i) x :=
  Finset.prod_induction f (FreeOf · x) (fun _ _ => FreeOf.mul) (freeOf_one x) h

theorem mix_free (a n : ℕ) {x : Fin (n + 1)} (hx : a + x.1 < 3 * D.N) : FreeOf (mix (O := O) D a n) x := by
  refine freeOf_prod _ _ _ fun y _ => ?_
  split
  · rename_i hy
    have hyx : y ≠ x := by rintro rfl; omega
    refine (freeOf_X hyx).mul (freeOf_prod _ _ _ fun z _ => ?_)
    split
    · rename_i hz
      exact (freeOf_X hyx).sub (freeOf_X (by rintro rfl; omega))
    · exact freeOf_one _
  · exact freeOf_one _

theorem mix_ne_zero (a n : ℕ) : mix (O := O) D a n ≠ 0 := by
  have hX (y : Fin (n + 1)) : (MvPowerSeries.X y : R0 O n) ≠ 0 := fun e => by
    simpa [MvPowerSeries.coeff_X] using congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) e
  refine Finset.prod_ne_zero_iff.2 fun y _ => ?_
  split
  · refine mul_ne_zero (hX y) (Finset.prod_ne_zero_iff.2 fun z _ => ?_)
    split
    · rename_i hz
      intro e
      have := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) e
      simp [MvPowerSeries.coeff_X, Finsupp.single_left_inj, hz.2.ne] at this
    · exact one_ne_zero
  · exact one_ne_zero

theorem sub2_eq_zero (a n M : ℕ) {x y : Fin (n + 1)} (ne : x ≠ y) {F : MvPowerSeries (Fin 2) (ResidueField O)}
    (h : sub2 (fv D a n M x) (fv D a n M y) F = 0) : F = 0 := by
  let v : Fin 2 → Fin (n + 1) := fun k => if k = 0 then x else y
  let m : Fin 2 → R0 O n := fun k => rootMultiplier O D a n M (v k)
  have hv : Function.Injective v := by
    intro i j e; fin_cases i <;> fin_cases j <;> simp_all [v, ne.symm]
  have hF : MvPowerSeries.subst (fun k => MvPowerSeries.X (v k) * m k) F = 0 := by
    rw [← h, sub2]; congr 1; funext k
    by_cases hk : k = 0 <;> simp [v, m, hk, parameterSeries_eq]
  have m0 (z : Fin (n + 1)) : rootMultiplier O D a n M z ≠ 0 := by
    unfold rootMultiplier; split
    · exact pow_ne_zero _ (mix_ne_zero a n)
    · exact one_ne_zero
  have self (z : Fin (n + 1)) : FreeOf (rootMultiplier O D a n M z) z := by
    unfold rootMultiplier; split
    · exact (mix_free a n (by tauto)).pow M
    · exact freeOf_one z
  by_cases hy : rootMultiplier O D a n M y = 1
  · exact subst_scaled_eq_zero v hv m (fun k => m0 _) 0 1 (by decide) (self _) (by simp [m, v, hy, freeOf_one]) (.inl (by simp [m, v, hy])) F hF
  by_cases hx : rootMultiplier O D a n M x = 1
  · exact subst_scaled_eq_zero v hv m (fun k => m0 _) 1 0 (by decide) (self _) (by simp [m, v, hx, freeOf_one]) (.inl (by simp [m, v, hx])) F hF
  have cy : 3 * D.N ≤ a + n ∧ a + y.1 < 3 * D.N := by by_contra c; exact hy (if_neg c)
  have cx : 3 * D.N ≤ a + n ∧ a + x.1 < 3 * D.N := by by_contra c; exact hx (if_neg c)
  have my : rootMultiplier O D a n M y = mix (O := O) D a n ^ M := if_pos cy
  have mx : rootMultiplier O D a n M x = mix (O := O) D a n ^ M := if_pos cx
  refine subst_scaled_eq_zero v hv m (fun k => m0 _) 0 1 (by decide) ?_ ?_ (.inr ⟨?_, ?_⟩) F hF <;>
    simp only [m, v, ↓reduceIte, Fin.isValue, one_ne_zero, mx, my]
  exacts [(mix_free a n cx.2).pow M, (mix_free a n cx.2).pow M, (mix_free a n cy.2).pow M, (mix_free a n cy.2).pow M]

theorem sub2_injective (a n M : ℕ) {x y : Fin (n + 1)} (ne : x ≠ y) :
    Function.Injective (sub2 (O := O) (fv D a n M x) (fv D a n M y)) := by
  intro F G e
  have hs := hasSubst_pair (constantCoeff_parameterSeries (O := O) (D := D) a n M x) (constantCoeff_parameterSeries (O := O) (D := D) a n M y)
  refine sub_eq_zero.1 (sub2_eq_zero (D := D) a n M ne ?_)
  simp only [sub2] at e ⊢
  rw [← MvPowerSeries.coe_substAlgHom hs] at e ⊢
  rw [map_sub, e, sub_self]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem coeff_X_mul_C {σ R : Type} [CommRing R] (q r : σ) (u : R) :
    MvPowerSeries.coeff (Finsupp.single r 1) (MvPowerSeries.X q * MvPowerSeries.C u) = if r = q then u else 0 := by
  rw [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
  simp [Finsupp.single_left_inj]

theorem mem_k_of_Γ {g : 𝔾 p} (hg : g ∈ D.Γ) : g ∈ D.k := D.L_le_k (D.Γ_le_L hg)

theorem kb_conj_complexConjugation (s : Seeds D) (k : Bool) {g : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) :
    kb s k (complexConjugation p * g * (complexConjugation p)⁻¹) = -kb s k g := by
  cases k
  · exact s.anti.anti g ⟨s.galois.le hg.1, hg.2⟩
  · exact s.anti'.anti g ⟨s.galois.le hg.1, hg.2⟩

theorem rootChi_conj_mul (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) :
    rootChi O s a n M x (complexConjugation p * g * (complexConjugation p)⁻¹) * rootChi O s a n M x g = 1 := by
  rw [rootChi, rootChi, ← map_mul, ← chr_add (constantCoeff_parameterSeries a n M x), kindOf_eq, kb_conj_complexConjugation s _ hg, neg_add_cancel,
    chr_zero_2 (constantCoeff_parameterSeries a n M x), map_one]

theorem coeff_entry (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    {x y : Fin (n + 1)} (ne : x ≠ y) {g : 𝔾 p} (hg : g ∈ D.Γ) :
    MvPowerSeries.coeff (Finsupp.single (x, y) 1) (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x y) =
      sub2 (fv D a n M x) (fv D a n M y) (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g) := by
  have hk : g ∈ D.F ⊓ D.E.E := mem_k_of_Γ hg
  have hq : (x, y) ≠ (y, x) := fun e => ne (congrArg Prod.fst e)
  have hF : g ∈ D.F := hk.1
  have hE : g ∈ D.E.E := hk.2
  rw [mkR, if_pos hF, if_pos hE, rE, Matrix.of_apply, if_neg ne]
  split
  · rw [rootEntry, rootChi, rootChi, mul_assoc, mul_assoc, ← map_mul, ← map_mul, map_sub, coeff_X_mul_C, coeff_X_mul_C,
      if_pos rfl, if_neg hq, sub_zero]
  · have hc : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_left complexConjugation_sq₂
    have hcc : complexConjugation p * (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹ = g := by
      simp only [hc, mul_assoc, complexConjugation_sq₂, mul_one]
      rw [← mul_assoc, complexConjugation_sq₂, one_mul]
    have hx := rootChi_conj_mul (O := O) s a n M x hk
    have hy := rootChi_conj_mul (O := O) s a n M y hk
    rw [rootEntry, hcc]
    generalize hA : sub2 (fv D a n M x) (fv D a n M y) (Eu _ _ g) = B
    generalize sub2 (fv D a n M y) (fv D a n M x) (Eu _ _ _) = B'
    have e : -((MvPowerSeries.X (y, x) * MvPowerSeries.C B' - MvPowerSeries.X (x, y) * MvPowerSeries.C B *
          rootChi O s a n M y (complexConjugation p * g * (complexConjugation p)⁻¹) * rootChi O s a n M x (complexConjugation p * g * (complexConjugation p)⁻¹)) *
          rootChi O s a n M x g * rootChi O s a n M y g) = MvPowerSeries.X (x, y) * MvPowerSeries.C B -
        MvPowerSeries.X (y, x) * (MvPowerSeries.C B' * (rootChi O s a n M x g * rootChi O s a n M y g)) := by
      linear_combination (MvPowerSeries.X (x, y) * MvPowerSeries.C B * rootChi O s a n M y (complexConjugation p * g * (complexConjugation p)⁻¹) *
        rootChi O s a n M y g) * hx + (MvPowerSeries.X (x, y) * MvPowerSeries.C B) * hy
    rw [e, rootChi, rootChi, ← map_mul, ← map_mul, map_sub, coeff_X_mul_C, coeff_X_mul_C, if_pos rfl, if_neg hq, sub_zero]

theorem diag_sub (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    (x y : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ D.Γ) :
    mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x x - mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g y y =
      MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
        (cU O s (decide (a + x.1 < 3 * D.N)) g - cV O s (decide (a + y.1 < 3 * D.N)) g)) := by
  have hk : g ∈ D.F ⊓ D.E.E := mem_k_of_Γ hg
  have hu := constantCoeff_parameterSeries (O := O) (D := D) a n M x
  have hv := constantCoeff_parameterSeries (O := O) (D := D) a n M y
  have hsub : sub2 (fv D a n M x) (fv D a n M y) (cU O s (decide (a + x.1 < 3 * D.N)) g - cV O s (decide (a + y.1 < 3 * D.N)) g) =
      sub2 (fv D a n M x) (fv D a n M y) (cU O s (decide (a + x.1 < 3 * D.N)) g) -
        sub2 (fv D a n M x) (fv D a n M y) (cV O s (decide (a + y.1 < 3 * D.N)) g) := by
    simp only [sub2, ← MvPowerSeries.coe_substAlgHom (hasSubst_pair hu hv), map_sub]
  rw [hsub, cU, cV, sub2_chr_2 hu hv, sub2_chr_2 hu hv, map_sub, ← kindOf_eq, ← kindOf_eq]
  have hF : g ∈ D.F := hk.1
  have hE : g ∈ D.E.E := hk.2
  simp [mkR, hF, hE, rE, rootChi]

theorem entry_no_coboundary (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    {x y : Fin (n + 1)} (ne : x ≠ y)
    (hcls : ∀ c : FractionRing (MvPowerSeries (Fin 2) (ResidueField O)), ∃ g ∈ D.Γ,
      algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O)))
          (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g) ≠
        c * algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O)))
          (cU O s (decide (a + x.1 < 3 * D.N)) g - cV O s (decide (a + y.1 < 3 * D.N)) g))
    (c : FractionRing (RootPowerSeriesRing O n)) :
    ∃ g ∈ D.Γ, algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x y) ≠
      c * algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x x -
        mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g y y) := by
  by_contra hn
  push Not at hn
  let K := FractionRing (MvPowerSeries (Fin 2) (ResidueField O))
  let r : 𝔾 p → RootPowerSeriesRing O n := fun g => mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x y
  let E := Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N))
  let d := fun g => cU O s (decide (a + x.1 < 3 * D.N)) g - cV O s (decide (a + y.1 < 3 * D.N)) g
  let φ := sub2 (O := O) (fv D a n M x) (fv D a n M y)
  have hinj : Function.Injective φ := sub2_injective a n M ne
  have hmul (F G : MvPowerSeries (Fin 2) (ResidueField O)) : φ (F * G) = φ F * φ G :=
    MvPowerSeries.subst_mul (hasSubst_pair (constantCoeff_parameterSeries a n M x) (constantCoeff_parameterSeries a n M y)) F G
  have hφ0 : φ 0 = 0 := by
    simp only [φ, sub2, ← MvPowerSeries.coe_substAlgHom
      (hasSubst_pair (constantCoeff_parameterSeries (O := O) (D := D) a n M x) (constantCoeff_parameterSeries (O := O) (D := D) a n M y)), map_zero]
  have hc (g : 𝔾 p) (hg : g ∈ D.Γ) : algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (r g) =
      c * algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (MvPowerSeries.C (φ (d g))) := by
    rw [← diag_sub s Eu a n M x y hg]; exact hn g hg
  have cross (g : 𝔾 p) (hg : g ∈ D.Γ) (g' : 𝔾 p) (hg' : g' ∈ D.Γ) : E g * d g' = E g' * d g := by
    have : r g * MvPowerSeries.C (φ (d g')) = r g' * MvPowerSeries.C (φ (d g)) :=
      IsFractionRing.injective (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (by rw [map_mul, map_mul, hc g hg, hc g' hg']; ring)
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (x, y) 1)) this
    rw [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_mul_C, coeff_entry s Eu a n M ne hg,
      coeff_entry s Eu a n M ne hg'] at this
    exact hinj (by rw [hmul, hmul]; exact this)
  by_cases hd : ∃ g' ∈ D.Γ, d g' ≠ 0
  · obtain ⟨g', hg', hd'⟩ := hd
    obtain ⟨g, hg, hne⟩ := hcls (algebraMap _ K (E g') / algebraMap _ K (d g'))
    refine hne ?_
    have h0 : algebraMap (MvPowerSeries (Fin 2) (ResidueField O)) K (d g') ≠ 0 :=
      fun e => hd' (IsFractionRing.injective _ K (e.trans (map_zero _).symm))
    rw [div_mul_eq_mul_div, eq_div_iff h0, ← map_mul, ← map_mul]
    exact congrArg _ (cross g hg g' hg')
  · push Not at hd
    obtain ⟨g, hg, hne⟩ := hcls 0
    refine hne ?_
    rw [zero_mul]
    have h1 := hc g hg
    rw [hd g hg, hφ0, map_zero, map_zero, mul_zero] at h1
    have h2 : r g = 0 := IsFractionRing.injective (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) (h1.trans (map_zero _).symm)
    have h3 := congrArg (MvPowerSeries.coeff (Finsupp.single (x, y) 1)) h2
    rw [coeff_entry s Eu a n M ne hg, map_zero] at h3
    have h4 : E g = 0 := hinj (h3.trans hφ0.symm)
    exact (congrArg _ h4).trans (map_zero _)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem root_cls (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) (x y : Fin (n + 1)) (ne : x ≠ y) (c : FractionRing (RootPowerSeriesRing O n)) :
    ∃ g ∈ D.Γ, algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) ((rootPt O s l h a n).r g x y) ≠
      c * algebraMap (RootPowerSeriesRing O n) (FractionRing (RootPowerSeriesRing O n)) ((rootPt O s l h a n).r g x x - (rootPt O s l h a n).r g y y) := by
  obtain ⟨M, hM⟩ : ∃ M, M = RootBound₂ O s h a n := ⟨_, rfl⟩
  obtain ⟨Eu, hEu⟩ : ∃ Eu, Eu = (exists_cocycle_conj_local_eq (O := O) s l h).choose := ⟨_, rfl⟩
  have hcls := ((exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose_spec (decide (a + x.1 < 3 * D.N))
    (decide (a + y.1 < 3 * D.N))).2.2.2.2.2.2
  replace hcls := hcls.2.2.2
  rw [← hEu] at hcls
  have hr (g : 𝔾 p) : (rootPt O s l h a n).r g = mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g := by subst hM hEu; rfl
  simp only [hr]
  exact entry_no_coboundary s Eu a n M ne hcls c

end ArtinAllFieldsProofs.GrowthAtP
end
end
