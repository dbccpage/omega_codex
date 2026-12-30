import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketStrictness

namespace PadicSections
namespace B
namespace LeadingPartWeight

variable {E : Type}

theorem homog_single (l : List E) (c : ℤ) : Homog l.length (Finsupp.single l c) := by
  intro l' hl'
  have h := Finsupp.support_single_subset hl'
  rw [Finset.mem_singleton] at h
  rw [h]

theorem prj_homog {n : ℕ} {g : WordCombination₃ E} (hg : Homog n g) (d : ℕ) :
    prj d g = if n = d then g else 0 := by
  ext l
  simp only [prj, Finsupp.filter_apply]
  by_cases hl : g l = 0
  · split_ifs <;> simp [hl]
  · have h := hg l (Finsupp.mem_support_iff.2 hl)
    split_ifs with h1 h2 h2 <;> simp_all

theorem prj_zero' (d : ℕ) : prj d (0 : WordCombination₃ E) = 0 := by
  ext l
  simp [prj, Finsupp.filter_apply]

theorem prj_add (d : ℕ) (f g : WordCombination₃ E) : prj d (f + g) = prj d f + prj d g := by
  simp [prj, Finsupp.filter_add]

theorem prj_sub (d : ℕ) (f g : WordCombination₃ E) : prj d (f - g) = prj d f - prj d g := by
  simp [prj, Finsupp.filter_sub]

theorem prj_smul (d : ℕ) (c : ℤ) (f : WordCombination₃ E) : prj d (c • f) = c • prj d f := by
  ext l
  simp [prj, Finsupp.filter_apply]

theorem prj_apply (d : ℕ) (f : WordCombination₃ E) (l : List E) :
    prj d f l = if l.length = d then f l else 0 := by
  simp [prj, Finsupp.filter_apply]

theorem prj_map (φ : WordCombination₃ E →+ WordCombination₃ E) (s : ℕ)
    (hφ : ∀ (l : List E) (c : ℤ), Homog (l.length + s) (φ (Finsupp.single l c)))
    (d : ℕ) (f : WordCombination₃ E) : prj (d + s) (φ f) = φ (prj d f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [prj_zero']
  | add f g hf hg => rw [map_add, prj_add, hf, hg, prj_add, map_add]
  | single l c =>
    rw [prj_homog (hφ l c), prj_homog (homog_single l c)]
    by_cases h : l.length = d
    · simp [h]
    · have h' : ¬ l.length + s = d + s := by omega
      simp [h]

theorem prj_map_lt (φ : WordCombination₃ E →+ WordCombination₃ E) (s : ℕ)
    (hφ : ∀ (l : List E) (c : ℤ), Homog (l.length + s) (φ (Finsupp.single l c)))
    (e : ℕ) (he : e < s) (f : WordCombination₃ E) : prj e (φ f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp [prj_zero']
  | add f g hf hg => rw [map_add, prj_add, hf, hg, add_zero]
  | single l c =>
    rw [prj_homog (hφ l c)]
    have h' : ¬ l.length + s = e := by omega
    simp [h']

noncomputable def adWordHom (x : Fin 3 → E) (u : Fin 3 → ℤ) : WordCombination₃ E →+ WordCombination₃ E where
  toFun := wordBracket₂ x u
  map_zero' := by simp [wordBracket₂]
  map_add' f g := by
    simp only [wordBracket₂, Finsupp.mapDomain_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← smul_add]
    congr 1
    abel

theorem adWordHom_apply (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) : adWordHom x u f = wordBracket₂ x u f := rfl

theorem homog_adWordHom_single (x : Fin 3 → E) (u : Fin 3 → ℤ) (l : List E) (c : ℤ) :
    Homog (l.length + 1) (adWordHom x u (Finsupp.single l c)) := by
  intro l' hl'
  classical
  rw [Finsupp.mem_support_iff] at hl'
  by_contra hne
  apply hl'
  simp only [adWordHom_apply, wordBracket₂, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg, if_neg]
  · simp
  · intro h; apply hne; rw [← h]; simp
  · intro h; apply hne; rw [← h]; simp


theorem Fil_anti (p : ℕ) (wt : E → ℕ) {n n' : ℕ} (h : n ≤ n') {g : WordCombination₃ E}
    (hg : g ∈ Fil p wt n') : g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  exact (pow_dvd_pow _ (by omega)).trans (hg l)

theorem Fil_prj (p : ℕ) (wt : E → ℕ) (n d : ℕ) {g : WordCombination₃ E} (hg : g ∈ Fil p wt n) :
    prj d g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  rw [prj_apply]
  split_ifs
  · exact hg l
  · exact dvd_zero _

theorem Fil_of_prj (p : ℕ) (wt : E → ℕ) (n : ℕ) (g : WordCombination₃ E)
    (h : ∀ d, prj d g ∈ Fil p wt n) : g ∈ Fil p wt n := by
  rw [memFil]
  intro l
  have h' := (memFil p wt n _).1 (h l.length) l
  rwa [prj_apply, if_pos rfl] at h'

theorem Fil_smul' (p : ℕ) (wt : E → ℕ) (n : ℕ) (c : ℤ) {g : WordCombination₃ E} (hg : g ∈ Fil p wt n) :
    c • g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact (hg l).mul_left c

theorem le_wordWeight_of_ne_nil (wt : E → ℕ) (w₁ : ℕ) (hw : ∀ e, w₁ ≤ wt e) (l : List E) (hl : l ≠ []) :
    w₁ ≤ wordWeight wt l := by
  obtain ⟨e, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [wordWeight, List.map_cons, List.sum_cons]
  have := hw e
  omega

theorem Fil_low (p : ℕ) (wt : E → ℕ) (w₁ : ℕ) (hw : ∀ e, w₁ ≤ wt e) (n : ℕ) (hn : n ≤ w₁)
    (g : WordCombination₃ E) (hg : g [] = 0) : g ∈ Fil p wt n := by
  rw [memFil]
  intro l
  by_cases hl : l = []
  · subst hl; rw [hg]; exact dvd_zero _
  · have := le_wordWeight_of_ne_nil wt w₁ hw l hl
    rw [show n - wordWeight wt l = 0 by omega, pow_zero]
    exact one_dvd _

theorem homog_of {n : ℕ} {g : WordCombination₃ E} (h : ∀ l : List E, l.length ≠ n → g l = 0) : Homog n g := by
  intro l hl
  by_contra h'
  exact (Finsupp.mem_support_iff.1 hl) (h l h')

theorem hom_smul (φ : WordCombination₃ E →+ WordCombination₃ E) (c : ℤ) (f : WordCombination₃ E) : φ (c • f) = c • φ f := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, add_smul, one_smul, one_smul, map_add, ih]
  | pred n ih => rw [sub_smul, sub_smul, one_smul, one_smul, map_sub, ih]

theorem vec_apply_x [DecidableEq E] (x : Fin 3 → E) (hx : Function.Injective x)
    (u : Fin 3 → ℤ) (k : Fin 3) : vec x u [x k] = u k := by
  simp only [vec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    apply hx
    simpa using h
  · simp

theorem vec_homog (x : Fin 3 → E) (u : Fin 3 → ℤ) : Homog 1 (vec x u) := by
  classical
  apply homog_of
  intro l hl
  simp only [vec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro h
  apply hl
  rw [← h]
  rfl

theorem adWord_vec (x : Fin 3 → E) (u : Fin 3 → ℤ) : wordBracket₂ x u (vec x u) = 0 := by
  simp only [wordBracket₂, vec, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    List.singleton_append, smul_sub, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul,
    Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [mul_comm]


section
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁}

theorem prj_der (δ : WordDerivationPair Λ r) (k : Fin 2) (d : ℕ) (f : WordCombination₃ Λ.E) :
    prj d (δ.der k f) = δ.der k (prj d f) := by
  have h := prj_map (δ.der k) 0
    (fun l c => by simpa using δ.der_hom k _ _ (homog_single l c)) d f
  simpa using h

theorem prj_adWord (x : Fin 3 → E) (u : Fin 3 → ℤ) (d : ℕ) (f : WordCombination₃ E) :
    prj (d + 1) (wordBracket₂ x u f) = wordBracket₂ x u (prj d f) :=
  prj_map (adWordHom x u) 1 (homog_adWordHom_single x u) d f

theorem prj_zero_adWord (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) : prj 0 (wordBracket₂ x u f) = 0 :=
  prj_map_lt (adWordHom x u) 1 (homog_adWordHom_single x u) 0 (by omega) f

theorem prj_D (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ)
    (f : WordCombination₃ Λ.E) :
    prj (d + 1) (δ.D v j u a f) = (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) f) +
      a 1 • δ.der 1 (prj (d + 1) f)) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d f) := by
  simp only [WordDerivationPair.D, prj_add, prj_smul, prj_der, prj_adWord]

theorem D_add (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f + g) = δ.D v j u a f + δ.D v j u a g := by
  simp only [WordDerivationPair.D, map_add, ← adWordHom_apply, smul_add]
  abel

theorem D_smul (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (c : ℤ)
    (f : WordCombination₃ Λ.E) : δ.D v j u a (c • f) = c • δ.D v j u a f := by
  simp only [WordDerivationPair.D, hom_smul, ← adWordHom_apply]
  module

theorem der_vec_apply (δ : WordDerivationPair Λ r) (k : Fin 2) (u : Fin 3 → ℤ) (e : Λ.E) :
    δ.der k (vec Λ.x u) [e] = LetterImage Λ.x (δ.A k) u e := by
  have h1 : vec Λ.x u = ∑ k', u k' • Finsupp.single [Λ.x k'] (1 : ℤ) := by
    simp only [vec, Finsupp.smul_single_one]
  rw [h1, map_sum]
  simp only [hom_smul, δ.der_T, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, LetterImage, smul_eq_mul]
  refine Finset.sum_congr rfl (fun k' _ => ?_)
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    simpa using hb
  · simp

end


theorem smul_mem' (S : AddSubgroup (WordCombination₃ E)) (c : ℤ) {g : WordCombination₃ E} (hg : g ∈ S) : c • g ∈ S := by
  induction c using Int.induction_on with
  | zero => rw [zero_smul]; exact S.zero_mem
  | succ n ih => rw [add_smul, one_smul]; exact S.add_mem ih hg
  | pred n ih => rw [sub_smul, one_smul]; exact S.sub_mem ih hg

theorem Fil_dvd_smul (hs : PrimePowSmulWeightShift) (p : ℕ) [Fact p.Prime] (wt : E → ℕ) (n e : ℕ) (μ : ℤ)
    (hμ : (p : ℤ) ^ e ∣ μ) {g : WordCombination₃ E} (hg : g ∈ Fil p wt n) : μ • g ∈ Fil p wt (n + e) := by
  obtain ⟨c, rfl⟩ := hμ
  rw [mul_comm, mul_smul]
  exact Fil_smul' _ _ _ _ ((hs p wt n e g).2 hg)

theorem prj_zero_eq_zero_of_nil {g : WordCombination₃ E} (hg : g [] = 0) : prj 0 g = 0 := by
  ext l
  rw [prj_apply]
  split_ifs with hl
  · rw [List.length_eq_zero_iff.1 hl]; exact hg
  · rfl

theorem pow_dvd_of_mul (p : ℕ) [hp : Fact p.Prime] (a b : ℕ) (x y : ℤ)
    (h : (p : ℤ) ^ (a + b + 1) ∣ x * y) (hy : ¬ (p : ℤ) ^ (b + 1) ∣ y) :
    (p : ℤ) ^ (a + 1) ∣ x := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  induction b generalizing y with
  | zero =>
    have hy' : ¬ (p : ℤ) ∣ y := by simpa using hy
    exact hpr.pow_dvd_of_dvd_mul_right _ hy' (by simpa using h)
  | succ b ih =>
    by_cases hpy : (p : ℤ) ∣ y
    · obtain ⟨y', rfl⟩ := hpy
      apply ih y'
      · rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, pow_succ,
          show x * ((p : ℤ) * y') = (x * y') * p by ring] at h
        exact (mul_dvd_mul_iff_right hpr.ne_zero).1 h
      · intro h'
        apply hy
        rw [pow_succ, mul_comm]
        exact mul_dvd_mul_left _ h'
    · exact hpr.pow_dvd_of_dvd_mul_right _ hpy ((pow_dvd_pow _ (by omega)).trans h)

theorem top (hst : BracketWeightStrict) (hs : PrimePowSmulWeightShift) (p : ℕ) [Fact p.Prime] (w₁ r v j : ℕ)
    (Λ : WeightedWordData p w₁) (δ : WordDerivationPair Λ r) (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ)
    (k : Fin 3) (hk : ¬ (p : ℤ) ∣ u k) (n : ℕ) (g : WordCombination₃ Λ.E) (hgP : g ∈ Λ.P)
    (hg : g ∈ Fil p Λ.wt n) (hx : (p : ℤ) ^ (n + 1 - w₁) ∣ g [Λ.x k])
    (hD : ∀ d, 2 ≤ d → prj d (δ.D v j u a g) ∈ Fil p Λ.wt (n + v + 1)) :
    g ∈ Fil p Λ.wt (n + 1) := by
  classical
  have hzero : ∀ d, g.support.sup List.length + 1 ≤ d → prj d g = 0 := by
    intro d hd
    ext l
    rw [prj_apply]
    split_ifs with hl
    · by_contra h
      have := Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.2 h)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h
      omega
    · rfl
  have key : ∀ t d, g.support.sup List.length + 1 ≤ d + t → prj d g ∈ Fil p Λ.wt (n + 1) := by
    intro t
    induction t with
    | zero =>
      intro d hd
      rw [hzero d (by omega)]
      exact (Fil p Λ.wt (n + 1)).zero_mem
    | succ t ih =>
      intro d hd
      have h1 := ih (d + 1) (by omega)
      rcases d with _ | d
      · rw [prj_zero_eq_zero_of_nil (Λ.P_nil g hgP)]
        exact (Fil p Λ.wt (n + 1)).zero_mem
      · have hpd := hD (d + 1 + 1) (by omega)
        rw [prj_D] at hpd
        have hA : (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1 + 1) g) +
            a 1 • δ.der 1 (prj (d + 1 + 1) g)) ∈ Fil p Λ.wt (n + v + 1) := by
          rw [show n + v + 1 = n + 1 + v by omega]
          exact (hs p Λ.wt (n + 1) v _).2 ((Fil p Λ.wt (n + 1)).add_mem
            (Fil_smul' _ _ _ _ (δ.der_fil 0 _ _ h1)) (Fil_smul' _ _ _ _ (δ.der_fil 1 _ _ h1)))
        have hB : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj (d + 1) g) ∈ Fil p Λ.wt (n + w₁ + 1 + j) := by
          have h2 := (Fil p Λ.wt (n + v + 1)).sub_mem hpd hA
          rw [add_sub_cancel_left] at h2
          rwa [show n + w₁ + 1 + j = n + v + 1 by omega]
        have hadw := (hs p Λ.wt (n + w₁ + 1) j _).1 hB
        refine hst p w₁ Λ u k hk n (prj (d + 1) g) (Λ.P_deg g hgP _) ?_ (Fil_prj _ _ _ _ hg) hadw
        rw [prj_apply]
        split_ifs
        · exact hx
        · exact dvd_zero _
  exact Fil_of_prj _ _ _ _ (fun d => key (g.support.sup List.length + 1) d (by omega))


theorem wordWeight_singleton (wt : E → ℕ) (e : E) : wordWeight wt [e] = wt e := by
  simp [wordWeight]

theorem vec_nil (x : Fin 3 → E) (u : Fin 3 → ℤ) : vec x u [] = 0 := by
  by_contra h
  have := vec_homog x u [] (Finsupp.mem_support_iff.2 h)
  simp at this

theorem cl_test_of (hst : BracketWeightStrict) (hs : PrimePowSmulWeightShift) : TestLeadingPartWeightBound := by
  intro p _ w₁ r v j i i₁ Λ δ hC hv hir u a hu ha0 m f hfP hf hDf
  classical
  by_cases hm : m + 1 ≤ w₁
  · exact Fil_low p Λ.wt w₁ Λ.wt_ge (m + 1) hm f (Λ.P_nil f hfP)
  obtain ⟨q, rfl⟩ : ∃ q, m = w₁ + q := ⟨m - w₁, by omega⟩
  obtain ⟨k, hk⟩ := hu
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out)
  obtain ⟨t, s, hts⟩ : IsCoprime (u k) ((p : ℤ) ^ (w₁ + q + i + 1)) :=
    ((hpr.coprime_iff_not_dvd).2 hk).symm.pow_right
  have hfx : (p : ℤ) ^ q ∣ f [Λ.x k] := by
    have h := (memFil p Λ.wt _ f).1 hf [Λ.x k]
    rwa [wordWeight_singleton, Λ.x_wt k, show w₁ + q - w₁ = q by omega] at h
  set μ : ℤ := f [Λ.x k] * t with hμ
  have hvP : vec Λ.x u ∈ Λ.P := AddSubgroup.sum_mem _ (fun k _ => Λ.P_T _ _)
  have hvF : vec Λ.x u ∈ Fil p Λ.wt w₁ :=
    Fil_low p Λ.wt w₁ Λ.wt_ge w₁ le_rfl _ (vec_nil _ _)
  set f' := f - μ • vec Λ.x u with hf'
  have hff : f = f' + μ • vec Λ.x u := by rw [hf', sub_add_cancel]
  have hf'P : f' ∈ Λ.P := Λ.P.sub_mem hfP (smul_mem' _ _ hvP)
  have hf'F : f' ∈ Fil p Λ.wt (w₁ + q) :=
    (Fil p Λ.wt _).sub_mem hf (Fil_dvd_smul hs p Λ.wt w₁ q μ (hfx.mul_right t) hvF)
  have hf'x : (p : ℤ) ^ (w₁ + q + i + 1) ∣ f' [Λ.x k] := by
    rw [hf', Finsupp.sub_apply, Finsupp.smul_apply, vec_apply_x _ Λ.x_inj, smul_eq_mul, hμ,
      show f [Λ.x k] - f [Λ.x k] * t * u k = f [Λ.x k] * (s * (p : ℤ) ^ (w₁ + q + i + 1)) by
        linear_combination (-(f [Λ.x k])) * hts]
    exact (dvd_mul_left _ _).mul_left _
  have hDv : ∀ d, 2 ≤ d → prj d (δ.D v j u a (vec Λ.x u)) = 0 := by
    intro d hd
    simp only [WordDerivationPair.D, adWord_vec, smul_zero, add_zero, prj_add, prj_smul, prj_der,
      prj_homog (vec_homog Λ.x u) d, if_neg (show 1 ≠ d by omega), map_zero]
  have hDf' : ∀ d, 2 ≤ d → prj d (δ.D v j u a f') = prj d (δ.D v j u a f) := by
    intro d hd
    rw [hff, D_add, D_smul, prj_add, prj_smul, hDv d hd, smul_zero, add_zero]
  have hit : ∀ s', s' ≤ i + 1 → f' ∈ Fil p Λ.wt (w₁ + q + s') := by
    intro s'
    induction s' with
    | zero => simpa using hf'F
    | succ s' ih =>
      intro hs'
      refine top hst hs p w₁ r v j Λ δ hv u a k hk (w₁ + q + s') f' hf'P (ih (by omega))
        ((pow_dvd_pow _ (by omega)).trans hf'x) ?_
      intro d hd
      rw [hDf' d hd]
      exact Fil_anti _ _ (by omega) (Fil_prj _ _ _ _ hDf)
  have hf'i := hit (i + 1) le_rfl
  obtain ⟨e, he⟩ := hC.A0 u ⟨k, hk⟩
  have hwe : Λ.wt e = w₁ := by
    have hne : LetterImage Λ.x (δ.A 0) u e ≠ 0 := fun h => he (h ▸ dvd_zero _)
    obtain ⟨k', _, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [δ.A_wt 0 (Λ.x k') e (right_ne_zero_of_mul hk'), Λ.x_wt]
  have hDe : (p : ℤ) ^ (q + v + i + 1) ∣ δ.D v j u a f [e] := by
    have h := (memFil p Λ.wt _ _).1 hDf [e]
    rwa [wordWeight_singleton, hwe, show w₁ + q + v + i + 1 - w₁ = q + v + i + 1 by omega] at h
  have hD1 : prj 1 (δ.D v j u a f') ∈ Fil p Λ.wt (w₁ + q + (i + 1) + v) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, prj_D, prj_zero_eq_zero_of_nil (Λ.P_nil f' hf'P)]
    have h0 : wordBracket₂ Λ.x u (0 : WordCombination₃ Λ.E) = 0 := map_zero (adWordHom Λ.x u)
    rw [h0, smul_zero, add_zero]
    exact (hs p Λ.wt _ v _).2 ((Fil p Λ.wt _).add_mem
      (Fil_smul' _ _ _ _ (δ.der_fil 0 _ _ (Fil_prj _ _ _ _ hf'i)))
      (Fil_smul' _ _ _ _ (δ.der_fil 1 _ _ (Fil_prj _ _ _ _ hf'i))))
  have hD'e : (p : ℤ) ^ (q + v + i + 1) ∣ δ.D v j u a f' [e] := by
    have h := (memFil p Λ.wt _ _).1 hD1 [e]
    rw [prj_apply, if_pos (by rfl), wordWeight_singleton, hwe,
      show w₁ + q + (i + 1) + v - w₁ = q + v + i + 1 by omega] at h
    exact h
  set c : ℤ := a 0 * LetterImage Λ.x (δ.A 0) u e + a 1 * LetterImage Λ.x (δ.A 1) u e with hc
  have hDve : δ.D v j u a (vec Λ.x u) [e] = (p : ℤ) ^ v * c := by
    simp only [WordDerivationPair.D, adWord_vec, smul_zero, add_zero, Finsupp.smul_apply, Finsupp.add_apply,
      der_vec_apply, smul_eq_mul, hc]
  have hmc : (p : ℤ) ^ (q + i + 1) ∣ μ * c := by
    have h := dvd_sub hDe hD'e
    rw [hff, D_add, D_smul, Finsupp.add_apply, Finsupp.smul_apply, hDve, smul_eq_mul,
      add_sub_cancel_left, show q + v + i + 1 = v + (q + i + 1) by omega, pow_add,
      show μ * ((p : ℤ) ^ v * c) = (p : ℤ) ^ v * (μ * c) by ring] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hpr.ne_zero)).1 h
  have hcn : ¬ (p : ℤ) ^ (i + 1) ∣ c := by
    intro h
    have h1 : (p : ℤ) ^ (i + 1) ∣ LetterImage Λ.x (δ.A 1) u e := by
      unfold LetterImage
      exact Finset.dvd_sum (fun k' _ => (hC.A1 e (Λ.x k')).mul_left _)
    have h2 : (p : ℤ) ^ (i + 1) ∣ a 0 * LetterImage Λ.x (δ.A 0) u e := by
      have h3 := dvd_sub h (h1.mul_left (a 1))
      rwa [hc, add_sub_cancel_right] at h3
    exact he (hpr.pow_dvd_of_dvd_mul_left _ ha0 h2)
  have hμq : (p : ℤ) ^ (q + 1) ∣ μ := pow_dvd_of_mul p q i μ c hmc hcn
  rw [hff, show w₁ + q + 1 = w₁ + (q + 1) by omega]
  exact (Fil p Λ.wt _).add_mem (Fil_anti _ _ (by omega) hf'i)
    (Fil_dvd_smul hs p Λ.wt w₁ (q + 1) μ hμq hvF)

end LeadingPartWeight

theorem leadingPartWeightBound_holds : TestLeadingPartWeightBound := LeadingPartWeight.cl_test_of bracketStrictness_holds weightOfMultiple_holds

end B
end PadicSections
