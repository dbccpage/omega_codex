import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.EntryBounds
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {sq : Om} {pi : P ka K → Kˣ} {S : Finset (P ka K)} {S' : ValuationSubringSet K} {m : ℕ} {A : Sat ka K Om} {φ : Fam ka K (k + 1) → Om}

abbrev TranslateSpan (S : Finset (P ka K)) (φ : Fam ka K (k + 1) → Om) : Submodule Om (Fam ka K (k + 1) → Om) :=
  Submodule.span Om {f | ∃ h : Fam ka K (k + 1), IsSupportedOnPlaces₂ S h ∧ f = fun g => φ (g * h)}

def IsHeckeEigenOrZero (sq : Om) (S' : ValuationSubringSet K) (A : Sat ka K Om) (f : Fam ka K (k + 1) → Om) : Prop :=
  ∃ N, IsFiniteOrderCuspForm N f ∧ ∀ V : P ka K, V.1 ∉ S' → N V = 0 ∧ EigAt sq f V (A V)

theorem translate_mem_translateSpan₂ {f : Fam ka K (k + 1) → Om} (hf : f ∈ TranslateSpan S φ) {h : Fam ka K (k + 1)} (hh : IsSupportedOnPlaces₂ S h) :
    (fun g => f (g * h)) ∈ TranslateSpan S φ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    exact Submodule.subset_span ⟨h * x, fun V hV => by simp [hh V hV, hx V hV], by simp only [mul_assoc]⟩
  | zero => exact zero_mem _
  | add f f' _ _ a b => exact add_mem a b
  | smul c f _ a => exact Submodule.smul_mem _ c a

theorem finite_residueField_of_isUnif (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) : Finite (Lo.κ V.1) := by
  obtain ⟨-, _, f, -⟩ := (g1 ka K Om gen K0 om ψ 0 fr).1 V π hπ
  exact f.1

theorem isHeckeEigenOrZero_smul_add (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (c : Om) {f f' : Fam ka K (k + 1) → Om}
    (h : IsHeckeEigenOrZero sq S' A f) (h' : IsHeckeEigenOrZero sq S' A f') : IsHeckeEigenOrZero sq S' A (c • f + f') := by
  obtain ⟨N, a, e⟩ := h
  obtain ⟨N', a', e'⟩ := h'
  have c0 := cuspForm_smul_add c ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.2⟩ ⟨a'.1, a'.2.1, a'.2.2.1, a'.2.2.2.2⟩
    (le_add_of_nonneg_right a'.1) (le_add_of_nonneg_left a.1)
  obtain ⟨M, m1, z⟩ := a.2.2.2.1
  obtain ⟨M', m1', z'⟩ := a'.2.2.2.1
  refine ⟨N + N', ⟨c0.1, c0.2.1, c0.2.2.1, ⟨M * M', Nat.mul_pos m1 m1', fun g x hg hx hc => ?_⟩, c0.2.2.2⟩, fun V hV => ⟨by simp [(e V hV).1, (e' V hV).1], ?_⟩⟩
  · have p := z g _ hg (adelic_pow hx M') (pow_mem hc _)
    have q := z' g _ hg (adelic_pow hx M) (pow_mem hc _)
    rw [← pow_mul] at p q
    rw [mul_comm M'] at p
    simp [p, q]
  · have := finite_residueField_of_isUnif g1 fr (hpi V)
    exact heckeEigenAt_smul_add (hpi V) c (e V hV).2 (e' V hV).2

theorem isHeckeEigenOrZero_of_mem_translateSpan (g0 : G0) (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (hS : ∀ V ∈ S, V.1 ∈ S')
    (h : IsHeckeEigenOrZero sq S' A φ) {f : Fam ka K (k + 1) → Om} (hf : f ∈ TranslateSpan S φ) : IsHeckeEigenOrZero sq S' A f := by
  have z : IsHeckeEigenOrZero sq S' A (0 : Fam ka K (k + 1) → Om) := by simpa using isHeckeEigenOrZero_smul_add g1 fr hpi (-1) h h
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    obtain ⟨N, a, e⟩ := h
    have ad := adelic_of_finite_support S hx
    obtain ⟨-, N₁, l1, o1, h1⟩ := ((g0 ka K Om gen K0 om ψ (k + 1) fr).2.2 N a.1).2.2.1 _ ad
    have c0 := cuspForm_translate_of_conj_level ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.2⟩ ad (a.1.trans l1) h1
    obtain ⟨M, m1, z⟩ := a.2.2.2.1
    refine ⟨N₁, ⟨c0.1, c0.2.1, c0.2.2.1, ⟨M, m1, fun g y hg hy hc => ?_⟩, c0.2.2.2⟩, fun V hV => ?_⟩
    · simp only [mul_assoc]; exact z _ y (adelic_mul hg ad) hy hc
    · have x1 := hx V fun H => hV (hS V H)
      exact ⟨by rw [o1 V (x1 ▸ one_mem _), (e V hV).1], heckeEigenAt_translate_of_apply_eq_one (e V hV).2 ad x1⟩
  | zero => exact z
  | add f f' _ _ a b => simpa using isHeckeEigenOrZero_smul_add g1 fr hpi 1 a b
  | smul c f _ a => simpa using isHeckeEigenOrZero_smul_add g1 fr hpi c a z

theorem exists_howe_vector_whittaker_ne_zero (g1 : G1) (wu : WhittakerFunctionUniqueness₂) (hl : Lo.HoweSubgroupProperties) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {z : P ka K} {π : Kˣ} (hπ : B.IsUnif z (π : K)) (hK : K0 z = 0) (hm : 1 ≤ m)
    {f W : Fam ka K (k + 1) → Om} {y : Fam ka K (k + 1)} (hW : IsWhittakerFunction₂ om ψ f W) (hy : W y ≠ 0) (y1 : y z = 1)
    (hf : ∀ g, IsAdelicFamily g → ∀ h, Cong z m h → f (g * Pi.mulSingle z h) = f g) :
    ∃ f' ∈ TranslateSpan {z} f, ∃ W', IsWhittakerFunction₂ om ψ f' W' ∧ W' y ≠ 0 ∧
      ∀ g h, IsAdelicFamily g → Lo.InHoweSubgroup z.1 π m h → f' (g * Pi.mulSingle z h) = ψ (om (Pi.single z (Lo.sd h))) * f' g := by
  obtain ⟨-, ψ', fl, e⟩ := (g1 ka K Om gen K0 om ψ k fr).1 z _ hπ
  simp only [hK, zpow_zero, div_one] at e
  obtain ⟨l1, l2, -⟩ := hl K z.1 π Om ψ' k fl m hm
  have := fl.1
  have := fr.2.2.1
  have w := wu ka K Om gen K0 om ψ k fr
  have ay : IsAdelicFamily y := by_contra fun H => hy (hW.2.1 y H)
  have nz : ∀ x, ψ' x ≠ 0 := fun x => (ψ'.val_isUnit x).ne_zero
  let H : Subgroup (GL (Fin (k + 1)) K) := ⟨⟨⟨{h | Lo.InHoweSubgroup z.1 π m h}, fun a b => (howeGroup_inv_mem_and_mul_mem g1 hl fr hπ hm a b).2⟩, one_mem_howeGroup _ _ _⟩,
    fun a => (howeGroup_inv_mem_and_mul_mem g1 hl fr hπ hm a a).1⟩
  let F : Fam ka K (k + 1) → H → Om := fun g x => (ψ' (Lo.sd x.1))⁻¹ * f (g * Pi.mulSingle z x.1)
  let L : Subgroup H := ⟨⟨⟨{l | ∀ g, IsAdelicFamily g → ∀ x, F g (x * l) = F g x}, fun a b g hg x => by rw [← mul_assoc, b g hg, a g hg]⟩,
    fun g _ x => by rw [mul_one]⟩, fun a g hg x => by rw [← a g hg, inv_mul_cancel_right]⟩
  have fi : Finite (H ⧸ L) := by
    refine Set.finite_univ_iff.1 (finite_of_entries_bounded_of_congruence_injective hπ (2 * m * k) m (fun c : H ⧸ L => (c.out : H).1) _
      (fun c _ i j => ⟨howeGroup_entry_divisible hπ c.out.2 i j, howeGroup_entry_divisible hπ c.out⁻¹.2 i j⟩) fun a _ b _ E => ?_)
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 fun g hg x => ?_
    change Cong z m (a.out⁻¹ * b.out : H).1 at E
    generalize a.out⁻¹ * b.out = l at E
    have s : ψ' (Lo.sd l.1) = 1 := by
      obtain ⟨u, hu⟩ := E.1
      exact fl.2.2.2.2.1 _ (sum_mem fun i _ => hu ▸ (u.val _ _).2)
    simp only [F, Subgroup.coe_mul]
    rw [(l1 _ _ x.2 l.2).2, s, mul_one, Pi.mulSingle_mul, ← mul_assoc, hf _ (adelic_mul hg (adelic_mulSingle _ _)) _ E]
  have := Fintype.ofFinite (H ⧸ L)
  have ws : ∀ T : Finset (H ⧸ L), IsWhittakerFunction₂ om ψ (∑ c ∈ T, (ψ' (Lo.sd c.out.1))⁻¹ • fun g => f (g * Pi.mulSingle z c.out.1))
      (∑ c ∈ T, (ψ' (Lo.sd c.out.1))⁻¹ • fun g => W (g * Pi.mulSingle z c.out.1)) := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using (w f W f W hW).2.1 (-1) hW
    | insert c T hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      exact (w _ _ _ _ ((w f W f W hW).2.2 _ (adelic_mulSingle _ _))).2.1 _ ih
  refine ⟨_, sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun V hV => Pi.mulSingle_eq_of_ne (by simpa using hV) _, rfl⟩),
    _, ws Finset.univ, ?_, fun g h hg hh => ?_⟩
  · have : ∀ x : H, (ψ' (Lo.sd x.1))⁻¹ * W (y * Pi.mulSingle z x.1) = W y := fun x => by
      obtain ⟨n, b, un, -, e1, e2, hb⟩ := l2 x.1 x.2
      have e3 : y * Pi.mulSingle z x.1 = Pi.mulSingle z n * y * Pi.mulSingle z b := by
        funext U
        by_cases hU : U = z
        · subst hU; simp [y1, e1]
        · simp [Pi.mulSingle_eq_of_ne hU]
      rw [e3, whittaker_mul_right_eq_mul wu fr hW (adelic_mulSingle z b) (c := 1) (fun g hg => by rw [one_mul, hf g hg b (congruent_one_of_entries_divisible hπ hm hb)]), one_mul,
        hW.1 _ _ (unipotent_character_mulSingle (om := om) (ψ := ψ) un).1 ay, (unipotent_character_mulSingle un).2, ← e, e2, inv_mul_cancel_left₀ (nz _)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne') hy
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (congrArg _ (sum_cosets_mul_left_eq L (F g) (fun x l hl => hl g hg x) ⟨h, hh⟩))
    rw [Finset.mul_sum, ← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [F, Subgroup.coe_mul]
    rw [(l1 _ _ hh c.out.2).2, Pi.mulSingle_mul, mul_inv, mul_assoc _⁻¹, mul_inv_cancel_left₀ (nz _), mul_assoc g]

theorem translateSpan_apply_mul_mulSingle_eq_mul {f : Fam ka K (k + 1) → Om} (hf : f ∈ TranslateSpan S φ) {z : P ka K} (hz : z ∉ S) {h : GL (Fin (k + 1)) K} {c : Om}
    (e : ∀ g, IsAdelicFamily g → φ (g * Pi.mulSingle z h) = c * φ g) {g : Fam ka K (k + 1)} (hg : IsAdelicFamily g) : f (g * Pi.mulSingle z h) = c * f g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    refine Eq.trans (congrArg φ ?_) (e _ (adelic_mul hg (adelic_of_finite_support S hx)))
    funext U
    by_cases hU : U = z
    · subst hU; simp [hx U hz]
    · simp [Pi.mulSingle_eq_of_ne hU]
  | zero => simp
  | add f f' _ _ a b => simp [a, b, mul_add]
  | smul c f _ a => simp [a, mul_left_comm]

theorem translateSpan_le_of_mem₂ {f : Fam ka K (k + 1) → Om} {T : Finset (P ka K)} (hf : f ∈ TranslateSpan S φ) (hT : T ⊆ S) : TranslateSpan T f ≤ TranslateSpan S φ :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact translate_mem_translateSpan₂ hf fun V hV => hx V fun H => hV (hT H))

theorem self_mem_translateSpan₂ : φ ∈ TranslateSpan S φ := Submodule.subset_span ⟨1, fun _ _ => rfl, by simp⟩

theorem hv_of_howeL : G0 → G1 → Four → WhittakerFunctionUniqueness₂ → Lo.HoweSubgroupProperties → HoweMeanOnPartOfBadSet := by
  intro g0 g1 fo wu hl ka K Om _ _ _ _ gen K0 om ψ k fr sq pi S S' A φ hpi hK hS ⟨N₀, cf, ⟨x₀, a0, n0⟩, e0⟩
  have sp := fun f => isHeckeEigenOrZero_of_mem_translateSpan (S := S) (f := f) g0 g1 fr hpi (fun V hV => val_mem_sS_iff_mem.2 (hS hV)) ⟨N₀, cf, e0⟩
  have w := wu ka K Om gen K0 om ψ k fr
  obtain ⟨W₀, hW₀, -⟩ := fo ka K Om gen K0 om ψ k fr N₀ φ ⟨cf.1, cf.2.1, cf.2.2.1, cf.2.2.2.2⟩
  obtain ⟨x, hx⟩ : ∃ x, W₀ x ≠ 0 := by
    by_contra! H
    exact n0 (by simpa [H] using (hW₀.2.2 x₀ a0).2)
  have ox : IsSupportedOnPlaces₂ S fun V => if V ∈ S then x V else 1 := fun V hV => if_neg hV
  have m1 := translate_mem_translateSpan₂ (self_mem_translateSpan₂ (φ := φ)) ox
  have hW := (w φ W₀ φ W₀ hW₀).2.2 _ (adelic_of_finite_support S ox)
  have hy : (fun g => W₀ (g * fun V => if V ∈ S then x V else 1)) (fun V => if V ∈ S then 1 else x V) ≠ 0 := by
    convert hx using 1
    refine congrArg W₀ (funext fun V => ?_)
    by_cases h : V ∈ S <;> simp [h]
  generalize (fun g => W₀ (g * fun V => if V ∈ S then x V else 1)) = W at hW hy
  generalize (fun g => φ (g * fun V => if V ∈ S then x V else 1)) = φ₁ at hW m1
  obtain ⟨N, c1, -⟩ := sp _ m1
  refine ⟨S.sup (fun V => (N V).toNat) + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have iv : ∀ z ∈ S, ∀ h, Cong z m h → ∀ g, IsAdelicFamily g → φ₁ (g * Pi.mulSingle z h) = 1 * φ₁ g := fun z hz h hh g hg => by
    rw [one_mul]
    refine c1.2.2.1 g _ hg fun V => ?_
    by_cases hU : V = z
    · subst hU
      have : (N V).toNat ≤ m := (Finset.le_sup (f := fun V => (N V).toNat) hz).trans (Nat.le_of_succ_le hm)
      exact cong_of_cong_add (b := m - N V) (c1.1 V) (by omega) (by simpa using hh)
    · rw [Pi.mulSingle_eq_of_ne hU]
      exact ⟨one_mem _, fun t _ i j => by simp⟩
  have key : ∀ T : Finset (P ka K), T ⊆ S → ∃ f ∈ TranslateSpan T φ₁, ∃ W', IsWhittakerFunction₂ om ψ f W' ∧ W' (fun V => if V ∈ S then 1 else x V) ≠ 0 ∧
      ∀ z ∈ T, ∀ g h, IsAdelicFamily g → Lo.InHoweSubgroup z.1 (pi z) m h → f (g * Pi.mulSingle z h) = ψ (om (Pi.single z (Lo.sd h))) * f g := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨φ₁, self_mem_translateSpan₂, W, hW, hy, by simp⟩
    | insert z T hz ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      obtain ⟨f, mf, W', a, b, c⟩ := ih hT.2
      obtain ⟨f', mf', W'', a', b', c'⟩ := exists_howe_vector_whittaker_ne_zero g1 wu hl fr (hpi z) (hK z hT.1) hm1 a b (if_pos hT.1)
        fun g hg h hh => by rw [translateSpan_apply_mul_mulSingle_eq_mul mf hz (iv z hT.1 h hh) hg, one_mul]
      refine ⟨f', translateSpan_le_of_mem₂ (translateSpan_le_of_mem₂ self_mem_translateSpan₂ (Finset.subset_insert z T) mf) (by simp) mf', W'', a', b', fun u hu g h hg hh => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hv
      · exact c' g h hg hh
      · exact translateSpan_apply_mul_mulSingle_eq_mul mf' (by rw [Finset.mem_singleton]; rintro rfl; exact hz hv) (fun g hg => c u hv g h hg hh) hg
  obtain ⟨f, mf, W', a, b, c⟩ := key S le_rfl
  have ad : IsAdelicFamily (HoweTorusElement (k + 1) pi S m) := ad_howeTorusElement
  have m2 := translate_mem_translateSpan₂ (h := (HoweTorusElement (k + 1) pi S m)⁻¹) (translateSpan_le_of_mem₂ m1 le_rfl mf) fun V hV => by simp [HoweTorusElement, hV]
  obtain ⟨N₂, c2, e2⟩ := sp _ m2
  refine ⟨_, ⟨N₂, c2, ?_, e2⟩, fun z hz g hg h hh => ?_, m2⟩
  · by_contra! H
    refine b (congrFun ((w f W' f W' a).1 fun g hg => ?_) _)
    simpa using H _ (adelic_mul hg ad)
  · have dz : HoweTorusElement (k + 1) pi S m z = _ := if_pos hz
    have e : (HoweTorusElement (k + 1) pi S m z)⁻¹ * (HoweTorusElement (k + 1) pi S m z * h * (HoweTorusElement (k + 1) pi S m z)⁻¹) * HoweTorusElement (k + 1) pi S m z = h := by group
    have h1 := hm_of_cong_conj_pw (hpi z) dz (e.symm ▸ hh)
    have h2 := (howeGroup_conj_congruent_and_superdiagonal_sum (hpi z) dz h1 (howeGroup_inv_mem_and_mul_mem g1 hl fr (hpi z) hm1 h1 h1).1).2
    rw [e] at h2
    rw [h2]
    refine Eq.trans (congrArg f ?_) (c z hz _ _ (adelic_mul hg (isAdelicFamily_inv ad)) h1)
    funext U
    by_cases hU : U = z
    · subst hU; simp [mul_assoc]
    · simp [Pi.mulSingle_eq_of_ne hU]

theorem howe_implication_holds : HoweOf := by
  intro g0 g1 fo wu ln tw hl ka K Om _ _ _ _ gen K0 om ψ k fr sq pi S A hsq hpi hK
  refine ⟨fun m hm φ φ' E E' H H' => ?_, fun φ => hv_of_howeL g0 g1 fo wu hl ka K Om gen K0 om ψ k fr sq pi S S A φ hpi hK le_rfl⟩
  obtain ⟨N, W, p, o, G⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fr hsq hpi hm E H
  obtain ⟨N', W', p', o', G'⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fr hsq hpi hm E' H'
  have o2 : ∀ V, V ∉ S → (N + N') V = 0 := fun V hV => by simp [o V hV, o' V hV]
  replace G := G _ (le_add_of_nonneg_right p') o2
  replace G' := G' _ (le_add_of_nonneg_left p) o2
  have t := whittaker_ne_zero_at_base_torus g1 ln hl fr hsq hpi hK hm G
  refine ⟨W' (tp pi (t0 k K0)) / W (tp pi (t0 k K0)), fun g hg => by_contra fun ne => ?_⟩
  have c0 := cuspForm_smul_add (-(W' (tp pi (t0 k K0)) / W (tp pi (t0 k K0)))) G.1 G'.1 le_rfl le_rfl
  refine whittaker_ne_zero_at_base_torus (A := A) g1 ln hl fr hsq hpi hK hm ⟨c0, (wu ka K Om gen K0 om ψ k fr _ _ _ _ G.2.1).2.1 _ G'.2.1, ⟨au_top_of_isC0 c0, fun V hV => ?_⟩,
    ⟨g * (HoweTorusElement (k + 1) pi S m)⁻¹, adelic_mul hg (isAdelicFamily_inv ad_howeTorusElement), fun e => ne ?_⟩, fun g h hh => ?_, fun z hz h hh g => ?_⟩ ?_
  · have := finite_residueField_of_isUnif g1 fr (hpi V)
    exact ⟨o2 V hV, (G.2.2.1.2 V hV).2.1, heckeEigenAt_smul_add (hpi V) _ (G.2.2.1.2 V hV).2.2 (G'.2.2.1.2 V hV).2.2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right] at e
    linear_combination e
  · simp only [Pi.add_apply, Pi.smul_apply, G.2.2.2.2.1 g h hh, G'.2.2.2.2.1 g h hh]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G.2.2.2.2.2 z hz h hh, G'.2.2.2.2.2 z hz h hh]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
end PadicSections.G.FunctionFieldLanglands.B2
