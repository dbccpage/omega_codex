import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.IndicatorFourierTransform
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {sq : Om} {pi : P ka K → Kˣ} {S : Finset (P ka K)} {m : ℕ} {A : Sat ka K Om} {N : B.HDiv ka K} {φ W : Fam ka K (k + 1) → Om}

def HoweTorusElement (k : ℕ) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (m : ℕ) : Fam ka K k :=
  fun V => if V ∈ S then Lo.pw (pi V) fun i => 2 * m * ((i : ℕ) : ℤ) else 1

theorem ad_howeTorusElement : IsAdelicFamily (HoweTorusElement k pi S m) := adelic_of_finite_support S fun _ hV => if_neg hV

def IsHoweTypeEigenform (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (sq : Om) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (m : ℕ) (A : Sat ka K Om)
    (N : B.HDiv ka K) (φ W : Fam ka K (k + 1) → Om) : Prop :=
  IsCuspFormWithoutCentralCharacter N φ ∧ IsWhittakerFunction₂ om ψ φ W ∧ IsHeckeEigenOffSet sq S N φ A ∧ (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) ∧ (∀ g h, IsInPrincipalCongruenceLevel N h → W (g * h) = W g) ∧
    ∀ z ∈ S, ∀ h, Lo.InHoweSubgroup z.1 (pi z) m h → ∀ g, W (g * Pi.mulSingle z h) = ψ (om (Pi.single z (Lo.sd h))) * W g

theorem howeGroup_inv_mem_and_mul_mem (g1 : G1) (hl : Lo.HoweSubgroupProperties) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {z : P ka K} {π : Kˣ} (hπ : B.IsUnif z (π : K)) (hm : 1 ≤ m)
    {h h' : GL (Fin (k + 1)) K} (a : Lo.InHoweSubgroup z.1 π m h) (b : Lo.InHoweSubgroup z.1 π m h') : Lo.InHoweSubgroup z.1 π m h⁻¹ ∧ Lo.InHoweSubgroup z.1 π m (h * h') := by
  obtain ⟨-, ψ', f, -⟩ := (g1 ka K Om gen K0 om ψ k fr).1 z π hπ
  have H := (hl K z.1 π Om ψ' k f m hm).1
  have i : ∀ h : GL (Fin (k + 1)) K, Lo.InHoweSubgroup z.1 π m h → Lo.InHoweSubgroup z.1 π m h⁻¹ := fun h a => by
    have := (H 1 h (one_mem_howeGroup _ _ _) a).1
    rwa [one_mul] at this
  have := (H h _ a (i _ b)).1
  rw [inv_inv] at this
  exact ⟨i h a, this⟩

theorem exists_isHoweTypeEigenform_translate (g0 : G0) (g1 : G1) (wu : WhittakerFunctionUniqueness₂) (fo : Four) (tw : CuspFormTwistsAndAdjoints) (hl : Lo.HoweSubgroupProperties) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hsq : sq ^ 2 = Nat.card ka)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (hm : 1 ≤ m) (hE : Eig sq (sS S) φ A) (hH : HoweAt om ψ pi S m φ) :
    ∃ (N₁ : B.HDiv ka K) (W : Fam ka K (k + 1) → Om), 0 ≤ N₁ ∧ (∀ V, V ∉ S → N₁ V = 0) ∧ ∀ N, N₁ ≤ N → (∀ V, V ∉ S → N V = 0) →
      IsHoweTypeEigenform om ψ sq pi S m A N (fun g => φ (g * HoweTorusElement _ pi S m)) W := by
  obtain ⟨N₀, cf, ⟨x, ax, nx⟩, e0⟩ := hE
  simp only [val_mem_sS_iff_mem] at e0
  have c0 : IsCuspFormWithoutCentralCharacter N₀ φ := ⟨cf.1, cf.2.1, cf.2.2.1, cf.2.2.2.2⟩
  have ad : IsAdelicFamily (HoweTorusElement (k + 1) pi S m) := ad_howeTorusElement
  have d1 : ∀ V, V ∉ S → HoweTorusElement (k + 1) pi S m V = 1 := fun V hV => if_neg hV
  obtain ⟨-, N₁, l1, o1, h1⟩ := ((g0 ka K Om gen K0 om ψ (k + 1) fr).2.2 N₀ cf.1).2.2.1 _ ad
  have p1 := cf.1.trans l1
  obtain ⟨W, hW, -⟩ := fo ka K Om gen K0 om ψ k fr N₁ _ (cuspForm_translate_of_conj_level c0 ad p1 h1)
  refine ⟨N₁, W, p1, fun V hV => by rw [o1 V (d1 V hV ▸ one_mem _), (e0 V hV).1], fun N l o => ?_⟩
  have c1 := cuspForm_translate_of_conj_level c0 ad (p1.trans l) fun h hh => h1 h (kn_of_le p1 l hh)
  refine ⟨c1, hW, ⟨au_top_of_isC0 c1, fun V hV => ⟨o V hV, ?_, heckeEigenAt_translate_of_apply_eq_one (e0 V hV).2 ad (d1 V hV)⟩⟩,
    ⟨x * _⁻¹, adelic_mul ax (isAdelicFamily_inv ad), by simpa using nx⟩, fun g h hh => ?_, fun z hz h hh => whittaker_mul_right_eq_mul wu fr hW (adelic_mulSingle z h) fun g hg => ?_⟩
  · exact ((tw ka K Om gen K0 om ψ (k + 1) fr sq N₀ φ φ V _ hsq (au_top_of_isC0 c0) (e0 V hV).1 (e0 V hV).2).2.1 _ ⟨x, ax, nx⟩ (e0 V hV).2).2
  · rw [whittaker_mul_right_eq_mul wu fr hW (ad_of_kn hh) (c := 1) (fun g hg => by rw [one_mul]; exact c1.2.2.1 g h hg hh), one_mul]
  · obtain ⟨a, b⟩ := howeGroup_conj_congruent_and_superdiagonal_sum (hpi z) (d := HoweTorusElement (k + 1) pi S m z) (if_pos hz) hh (howeGroup_inv_mem_and_mul_mem g1 hl fr (hpi z) hm hh hh).1
    have := hH z hz _ (adelic_mul hg ad) _ a
    rw [b] at this
    rw [← this]
    congr 1
    funext U
    by_cases hU : U = z
    · subst hU; simp [mul_assoc]
    · simp [Pi.mulSingle_eq_of_ne hU]

theorem unipotent_character_mulSingle {z : P ka K} {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) : Up (Pi.mulSingle z n : Fam ka K (k + 1)) ∧
    psN om ψ (Pi.mulSingle z n : Fam ka K (k + 1)) = ψ (om (Pi.single z (Lo.sd n))) := by
  refine ⟨⟨adelic_mulSingle z n, fun V a b hab => ?_⟩, ?_⟩
  · by_cases hU : V = z
    · subst hU; simpa using hn a b hab
    · simp [Pi.mulSingle_eq_of_ne hU, Matrix.one_apply]
  · unfold psN
    congr 2
    funext V
    by_cases hU : V = z
    · subst hU; simp [Lo.sd]
    · simp [Pi.mulSingle_eq_of_ne hU, Pi.single_eq_of_ne hU, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne]

theorem mirabolic_mem_unipotent_mul_howe_of_ne_zero (g1 : G1) (hl : Lo.HoweSubgroupProperties) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (hK : ∀ z ∈ S, K0 z = 0) (hm : 1 ≤ m)
    (G : IsHoweTypeEigenform om ψ sq pi S m A N φ W) {z : P ka K} (hz : z ∈ S) {g : Fam ka K (k + 1)} (hg : W g ≠ 0) (hM : IsMirabolicMatrix (g z)) :
    (∃ n h, Lo.Up n ∧ Lo.InHoweSubgroup z.1 (pi z) m h ∧ g z = n * h) ∧ W (g * Pi.mulSingle z (g z)⁻¹) ≠ 0 := by
  obtain ⟨-, ψ', f, e⟩ := (g1 ka K Om gen K0 om ψ k fr).1 z _ (hpi z)
  simp only [hK z hz, zpow_zero, div_one] at e
  have ag : IsAdelicFamily g := by_contra fun H => hg (G.2.1.2.1 g H)
  set g' := g * Pi.mulSingle z (g z)⁻¹ with hg'
  have a' : IsAdelicFamily g' := adelic_mul ag (adelic_mulSingle _ _)
  have lw : Lo.IsLeftWhittakerEquivariant ψ' fun x => W (g' * Pi.mulSingle z x) := fun n x hn => by
    rw [e, ← (unipotent_character_mulSingle hn).2, ← G.2.1.1 _ _ (unipotent_character_mulSingle (om := om) (ψ := ψ) hn).1 (adelic_mul a' (adelic_mulSingle _ _))]
    refine congrArg W ?_
    funext U
    by_cases hU : U = z
    · subst hU; simp [hg']
    · simp [Pi.mulSingle_eq_of_ne hU]
  have rh : ∀ x h, Lo.InHoweSubgroup z.1 (pi z) m h → W (g' * Pi.mulSingle z (x * h)) = ψ' (Lo.sd h) * W (g' * Pi.mulSingle z x) := fun x h hh => by
    rw [e, Pi.mulSingle_mul, ← mul_assoc, G.2.2.2.2.2 z hz h hh]
  have nz : W (g' * Pi.mulSingle z (g z)) ≠ 0 := by
    rwa [hg', mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, mul_one]
  obtain ⟨n, h, a, b, c⟩ := (hl K z.1 _ Om ψ' k f m hm).2.2 _ lw (fun x h _ => rh x h) _ hM nz
  refine ⟨⟨n, h, a, b, c⟩, fun H => nz ?_⟩
  have := lw n 1 a
  simp only [mul_one, Pi.mulSingle_one, H, mul_zero] at this
  rw [c, rh _ _ b, this, mul_zero]

theorem whittaker_ne_zero_at_base_torus (g1 : G1) (ln : FormDeterminedByMirabolicWhittaker) (hl : Lo.HoweSubgroupProperties) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hsq : sq ^ 2 = Nat.card ka) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hK : ∀ z ∈ S, K0 z = 0) (hm : 1 ≤ m) (G : IsHoweTypeEigenform om ψ sq pi S m A N φ W) : W (tp pi (t0 k K0)) ≠ 0 := by
  intro H
  obtain ⟨x, ax, nx⟩ := G.2.2.2.1
  refine nx (ln ka K Om gen K0 om ψ k fr sq S N φ W A pi hsq hpi G.2.2.1 G.2.1 (fun g hg => by_contra fun ng => ?_) x ax)
  have key : ∀ T : Finset (P ka K), T ⊆ S → W (fun V => if V ∈ T then 1 else g V) ≠ 0 := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using ng
    | insert z T hz ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      have := (mirabolic_mem_unipotent_mul_howe_of_ne_zero g1 hl fr hpi hK hm G hT.1 (ih hT.2) (by simpa [hz, hT.1] using hg z)).2
      convert this using 2
      funext U
      by_cases hU : U = z
      · subst hU; simp
      · simp [hU]
  apply key S le_rfl
  rw [← H]
  congr 1
  funext V
  have := hg V
  split_ifs at this ⊢ with h
  · exact (torusPow_eq_one_of_forall_eq_zero _ fun i => by simp [t0, hK V h]).symm
  · exact this

theorem modulus_degree_add (a b : Fin (k + 1) → B.HDiv ka K) : de (a + b) = de a + de b := by
  unfold de
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_add]; exact congrArg _ ((B.degHom ka K).map_add _ _)

theorem divisor_partial_sum_add (a b : Fin k → B.HDiv ka K) (j : ℕ) : hd (a + b) j = hd a j + hd b j := by
  unfold hd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact (B.degHom ka K).map_add _ _
  · simp

theorem whittaker_tp_add_eq_prod_mul (sw : ShintaniFormulaPlacewise) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hsq : sq ^ 2 = Nat.card ka) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hE : IsHeckeEigenOffSet sq S N φ A) (hW : IsWhittakerFunction₂ om ψ φ W) {s : P ka K → (Fin (k + 1) → ℤ) → Om} (hs : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) (s V))
    (T : Finset (P ka K)) : (∀ V ∈ T, V ∉ S) → ∀ E : Fin (k + 1) → B.HDiv ka K, (∀ i V, V ∉ T → E i V = 0) →
      W (tp pi (t0 k K0 + E)) = sq ^ (-de E) * (∏ V ∈ T, s V fun i => E i V) * W (tp pi (t0 k K0)) := by
  have := fr.1
  have := fr.2.2.1
  have s0 : sq ≠ 0 := by
    rintro rfl
    exact Nat.cast_ne_zero.2 (Nat.card_pos (α := ka)).ne' (by rw [← hsq]; simp : ((_ : ℕ) : Om) = 0)
  induction T using Finset.induction_on with
  | empty =>
    intro _ E h
    have : E = 0 := by ext i V; simpa using h i V
    simp [this, de, B.HDiv.deg]
  | insert z T hz ih =>
    intro hT E h
    have zS := hT z (Finset.mem_insert_self _ _)
    have e1 := ih (fun V hV => hT V (Finset.mem_insert_of_mem hV)) (fun i => (E i).erase z) fun i V hV => by
      by_cases hU : V = z
      · subst hU; simp
      · rw [Finsupp.erase_ne hU]; exact h i V (by simp [hU, hV])
    have e2 := sw ka K Om gen K0 om ψ k fr sq S N φ W A pi hsq hpi hE hW z zS _ (hs z zS) (tp pi (t0 k K0 + fun i => (E i).erase z))
      (fun i => E i z) (adelic_torus_power _ _) (by simp [tp])
    have e3 : tp pi (t0 k K0 + E) = tp pi (t0 k K0 + fun i => (E i).erase z) * Pi.mulSingle z (Lo.pw (pi z) fun i => E i z) := by
      funext U
      by_cases hU : U = z
      · subst hU; simp [tp, diagonalPower_add]
      · simp [tp, hU]
    have e4 : de E = de (fun i => Finsupp.single z (E i z)) + de fun i => (E i).erase z := by
      rw [← modulus_degree_add]; congr 1; funext i; exact (Finsupp.single_add_erase z (E i)).symm
    have e5 : (∏ V ∈ T, s V fun i => (E i).erase z V) = ∏ V ∈ T, s V fun i => E i V :=
      Finset.prod_congr rfl fun V hV => by simp only [Finsupp.erase_ne (show V ≠ z by rintro rfl; exact hz hV)]
    rw [e3, e2, e1, e4, e5, Finset.prod_insert hz, neg_add, zpow_add₀ s0]
    ring
end PadicSections.G.FunctionFieldLanglands.B2
