import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.SatakeComparison
section
open scoped Topology Classical
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMTanneryLimit
variable {I A B : Type}
theorem tan {𝓕 : Filter I} {a : A → ℝ} (ha : Summable a) (a0 : ∀ x, 0 ≤ a x) {g : I → Set A} {u : I → A → ℂ}
    (hu : ∀ i, ∀ x ∈ g i, ‖u i x‖ ≤ a x) :
    Tendsto (fun i => ∑' x, if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0) 𝓕 (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓕)
    (f := fun i x => if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0) (g := fun _ => (0 : ℂ)) (bound := a) ha ?_ ?_
  · simpa using this
  · intro x
    by_cases h : ∃ᶠ j in 𝓕, x ∈ g j
    · simpa [h] using tendsto_const_nhds
    · have e : ∀ᶠ i in 𝓕, x ∉ g i := not_frequently.1 h
      refine tendsto_const_nhds.congr' (e.mono fun i hi => ?_)
      simp [hi]
  · refine Eventually.of_forall fun i x => ?_
    show ‖if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0‖ ≤ a x
    split_ifs with h
    · exact hu i x h.1
    · simpa using a0 x
theorem split {f : A → ℂ} (hf : Summable f) (p : A → Prop) :
    ∑' x, f x = (∑' x, if p x then f x else 0) + ∑' x, if ¬ p x then f x else 0 := by
  have s1 : Summable fun x => if p x then f x else 0 := Summable.of_norm_bounded hf.norm fun x => by
    split_ifs <;> simp
  have s2 : Summable fun x => if ¬ p x then f x else 0 := Summable.of_norm_bounded hf.norm fun x => by
    split_ifs <;> simp
  rw [← s1.tsum_add s2]
  exact tsum_congr fun x => by by_cases h : p x <;> simp [h]
theorem split2 {g : Set A} {U : A → ℂ} {z : ℂ} (p : A → Prop) (h : HasSum (fun x => if x ∈ g then U x else 0) z) :
    z = (∑' x, if x ∈ g ∧ p x then U x else 0) + ∑' x, if x ∈ g ∧ ¬ p x then U x else 0 := by
  rw [← h.tsum_eq, split h.summable p]
  congr 1
  · exact tsum_congr fun x => by by_cases a : p x <;> by_cases b : x ∈ g <;> simp [a, b]
  · exact tsum_congr fun x => by by_cases a : p x <;> by_cases b : x ∈ g <;> simp [a, b]
theorem cm_base_sum_eq_stable_add_remainder {𝓕 : Filter I} {a : A → ℝ} {g : I → Set A} {lF : I → A → ℂ} {l : ℂ}
    (e : ∀ x, (∃ᶠ j in 𝓕, x ∈ g j) → ∀ i, x ∈ g i → lF i x = l) (s : ℤ) {i : I} {y : ℂ}
    (h : HasSum (fun x => if x ∈ g i then (a x : ℂ) * lF i x ^ s else 0) y) :
    y = ((∑' x, if x ∈ g i ∧ (∃ᶠ j in 𝓕, x ∈ g j) then a x else 0 : ℝ) : ℂ) * l ^ s +
      ∑' x, if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then (a x : ℂ) * lF i x ^ s else 0 := by
  rw [split2 (fun x => ∃ᶠ j in 𝓕, x ∈ g j) h, Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun x => ?_
  by_cases f : ∃ᶠ j in 𝓕, x ∈ g j
  · by_cases m : x ∈ g i
    · simp [f, m, e x f i m]
    · simp [m]
  · simp [f]
theorem sum_pi_single_int {m : ℕ} (k : Fin (m + 1)) (e : ℤ) : ∑ j, (Pi.single k e : Fin (m + 1) → ℤ) j = e := by simp
theorem prod_zpow_pi_single {m : ℕ} (f : Fin (m + 1) → ℂ) (k : Fin (m + 1)) (e : ℤ) :
    ∏ j, f j ^ (Pi.single k e : Fin (m + 1) → ℤ) j = f k ^ e := by
  rw [Finset.prod_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
theorem lim {𝓕 : Filter I} [𝓕.NeBot] {m n : ℕ} (ho : Odd n) {aF : A → ℝ} {aL : B → ℂ} (sF : Summable aF)
    (sL : Summable fun P => ‖aL P‖) (nF : ∀ x, 0 ≤ aF x) {τ : A} (pτ : 0 < aF τ) {C : ℂ} (C0 : C ≠ 0)
    {gF : I → Set A} {gL : I → Set B} {lF : I → A → ℂ} {lL : I → B → Fin (m + 1) → ℂ} {l : ℂ} (hl : ‖l‖ = 1)
    (hτ : ∀ i, τ ∈ gF i) (nlF : ∀ i, ∀ x ∈ gF i, ‖lF i x‖ = 1) (nlL : ∀ i, ∀ P ∈ gL i, ∀ k, ‖lL i P k‖ = 1)
    (eF : ∀ x, (∃ᶠ j in 𝓕, x ∈ gF j) → ∀ i, x ∈ gF i → lF i x = l)
    (uL : ∀ P P', (∃ᶠ j in 𝓕, P ∈ gL j) → (∃ᶠ j in 𝓕, P' ∈ gL j) → P = P')
    (Id : ∀ i (κ : Fin (m + 1) → ℤ), IsCoprime (∑ k, κ k) (n : ℤ) → ∃ y,
      HasSum (fun P => if P ∈ gL i then aL P * ∏ k, lL i P k ^ κ k else 0) (C * y) ∧
      HasSum (fun x => if x ∈ gF i then (aF x : ℂ) * lF i x ^ ∑ k, κ k else 0) y) :
    ∃ P, (∃ᶠ j in 𝓕, P ∈ gL j) ∧ ∀ k, Tendsto (fun i => lL i P k) (𝓕 ⊓ 𝓟 {i | P ∈ gL i}) (𝓝 l) := by
  obtain ⟨S, hS⟩ : ∃ S : I → ℝ, S = fun i => ∑' x, if x ∈ gF i ∧ (∃ᶠ j in 𝓕, x ∈ gF j) then aF x else 0 := ⟨_, rfl⟩
  have S0 : ∀ i, aF τ ≤ S i := fun i => by
    have hf : ∃ᶠ j in 𝓕, τ ∈ gF j := Frequently.of_forall hτ
    have sm : Summable fun x => if x ∈ gF i ∧ (∃ᶠ j in 𝓕, x ∈ gF j) then aF x else 0 :=
      Summable.of_nonneg_of_le (fun x => by split_ifs; exacts [nF x, le_rfl])
        (fun x => by split_ifs; exacts [le_rfl, nF x]) sF
    have := sm.le_tsum τ (fun x _ => by split_ifs; exacts [nF x, le_rfl])
    rw [if_pos ⟨hτ i, hf⟩] at this
    rw [hS]; exact this
  have key : ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) (n : ℤ) → ∃ ε : I → ℂ, Tendsto ε 𝓕 (𝓝 0) ∧ ∀ i,
      (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ κ k else 0) =
        C * S i * l ^ (∑ k, κ k) + ε i := fun κ hκ => by
    have t1 := tan (𝓕 := 𝓕) sF nF (g := gF) (u := fun i x => (aF x : ℂ) * lF i x ^ ∑ k, κ k) fun i x hx => by
      rw [norm_mul, norm_zpow, nlF i x hx, one_zpow, mul_one, Complex.norm_real, Real.norm_of_nonneg (nF x)]
    have t2 := tan (𝓕 := 𝓕) sL (fun _ => norm_nonneg _) (g := gL) (u := fun i P => aL P * ∏ k, lL i P k ^ κ k) fun i P hP => by
      rw [norm_mul, norm_prod, Finset.prod_eq_one (fun k _ => by rw [norm_zpow, nlL i P hP k, one_zpow]), mul_one]
    have t3 := (t1.const_mul C).sub t2
    simp only [mul_zero, sub_zero] at t3
    refine ⟨_, t3, fun i => ?_⟩
    obtain ⟨y, h1, h2⟩ := Id i κ hκ
    have e1 := split2 (fun P => ∃ᶠ j in 𝓕, P ∈ gL j) h1
    have e2 := cm_base_sum_eq_stable_add_remainder eF _ h2
    rw [hS]
    simp only at e1 ⊢
    rw [e2] at e1
    linear_combination -e1
  have nz : (0 : ℝ) < ‖C‖ * aF τ := mul_pos (norm_pos_iff.2 C0) pτ
  have hC : ∀ i, ‖C‖ * aF τ ≤ ‖C‖ * S i := fun i => mul_le_mul_of_nonneg_left (S0 i) (norm_nonneg _)
  have ex : ∃ P, ∃ᶠ j in 𝓕, P ∈ gL j := by
    by_contra hne
    obtain ⟨ε, t, e⟩ := key (Pi.single 0 1) (by rw [sum_pi_single_int]; exact isCoprime_one_left)
    have small := (t.norm.eventually (gt_mem_nhds (by simpa using nz : ‖(0 : ℂ)‖ < ‖C‖ * aF τ))).exists
    obtain ⟨i, hi⟩ := small
    have z : (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ (Pi.single 0 1 : Fin (m + 1) → ℤ) k else 0) = 0 := by
      refine (tsum_congr fun P => if_neg fun h => ?_).trans tsum_zero
      exact hne ⟨P, h.2⟩
    have e' := e i
    rw [z, sum_pi_single_int, zpow_one] at e'
    have : ‖C * S i * l‖ = ‖ε i‖ := by
      rw [eq_neg_of_add_eq_zero_left e'.symm, norm_neg]
    rw [norm_mul, norm_mul, hl, mul_one, Complex.norm_real, Real.norm_of_nonneg (pτ.le.trans (S0 i))] at this
    linarith [hC i]
  obtain ⟨P₀, f₀⟩ := ex
  have W : ∀ (κ : Fin (m + 1) → ℤ) i, P₀ ∈ gL i →
      (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ κ k else 0) =
        aL P₀ * ∏ k, lL i P₀ k ^ κ k := fun κ i hi => by
    rw [tsum_eq_single P₀ (fun P hP => if_neg fun h => hP (uL P P₀ h.2 f₀))]
    exact if_pos ⟨hi, f₀⟩
  refine ⟨P₀, f₀, fun k => ?_⟩
  obtain ⟨r, hr⟩ := ho
  obtain ⟨ε₁, t1, e1⟩ := key (Pi.single k 1) (by rw [sum_pi_single_int]; exact isCoprime_one_left)
  obtain ⟨ε₂, t2, e2⟩ := key (Pi.single k 2) (by
    rw [sum_pi_single_int]
    exact ⟨-r, 1, by rw [hr]; push_cast; ring⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have bd : Tendsto (fun i => (‖ε₁ i‖ + ‖ε₂ i‖) / (‖C‖ * aF τ)) (𝓕 ⊓ 𝓟 {i | P₀ ∈ gL i}) (𝓝 0) := by
    have := ((t1.norm.add t2.norm).div_const (‖C‖ * aF τ)).mono_left (inf_le_left (b := 𝓟 {i | P₀ ∈ gL i}))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bd
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun i hi => ?_
  have a1 := e1 i
  have a2 := e2 i
  rw [W _ i hi, prod_zpow_pi_single, sum_pi_single_int, zpow_one, zpow_one] at a1
  rw [W _ i hi, prod_zpow_pi_single, sum_pi_single_int] at a2
  obtain ⟨x, hx⟩ : ∃ x, x = lL i P₀ k := ⟨_, rfl⟩
  rw [← hx] at a1 a2
  have x2 : x ^ (2 : ℤ) = x * x := by rw [zpow_ofNat, sq]
  have l2 : l ^ (2 : ℤ) = l * l := by rw [zpow_ofNat, sq]
  rw [x2, l2] at a2
  have id : C * S i * l * (x - l) = ε₂ i - ε₁ i * x := by linear_combination x * a2 - x * a2 + a2 - x * a1
  have nx : ‖x‖ = 1 := hx ▸ nlL i P₀ hi k
  have nn := congrArg norm id
  rw [norm_mul, norm_mul, norm_mul, hl, mul_one, Complex.norm_real, Real.norm_of_nonneg (pτ.le.trans (S0 i))] at nn
  have tr : ‖ε₂ i - ε₁ i * x‖ ≤ ‖ε₁ i‖ + ‖ε₂ i‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, nx, mul_one, add_comm]
  rw [le_div_iff₀ nz, ← hx]
  calc ‖x - l‖ * (‖C‖ * aF τ) ≤ ‖x - l‖ * (‖C‖ * S i) := mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)
    _ = ‖ε₂ i - ε₁ i * x‖ := by rw [← nn]; ring
    _ ≤ _ := tr
end UnitaryWhittaker.R.CMTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.R.CMTanneryLimit
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
def At {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
    {wI : AutomorphicRepresentationsGL.RP F ≃ AutomorphicRepresentationsGL.CP L} (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ)
    (aF : Cusp F (Fin n) → ℝ) (aL : Cusp L (Fin n) → ℂ) (C : ℂ) (T N : Finset (Pl F)) (hv : v ∈ T) (b : CMBaseChangeDatum σ m n T N wI) : Prop :=
  ∃ (gF : Set (Cusp F (Fin n))) (gL : Set (Cusp L (Fin n))) (lF : Cusp F (Fin n) → ℂ) (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ),
    τ ∈ gF ∧
    (∀ τ' ∈ gF, Triv ((m + 1) * c) τ' ∧ t.In (τ'.loc v) (lF τ') ∧ ‖lF τ'‖ = 1 ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, Triv c P ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k) ∧ ‖lL P k‖ = 1) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n → ∃ y,
      HasSum (fun P => if P ∈ gL then aL P * ∏ k, lL P k ^ κ k else 0) (C * y) ∧
      HasSum (fun τ' => if τ' ∈ gF then aF τ' * lF τ' ^ ∑ k, κ k else 0) y
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
variable [Algebra k k'] {h : k ≤ k'}
theorem cm_heckeParameter_relation_of_cases (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ τ' : Cusp k (Fin n)) (uτ : τ.Unitary) (uτ' : τ'.Unitary)
    {w : Pl k'} {α : Fin n → ℂ} (hα : HeckeM (τ.loc (und h w)) α)
    (hb : ∀ i j, ‖α i‖ < SymplecticTransfer.qv (und h w) * ‖α j‖)
    (c : IsIsomorphicRep (τ.loc (und h w)) (τ'.loc (und h w)) ∨ (fd h w = m + 1 ∧ ∃ β, HeckeM (τ'.loc (und h w)) β ∧
      AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α i ^ (m + 1))) : SatakePowersAgree h τ τ' w := by
  rcases c with c | ⟨f, β, hβ, e⟩
  · exact eqF (m := m) hG hE hn τ τ' uτ uτ' hα hb (.inl c)
  · have mβ : ∀ i, ∃ j, ‖β i‖ = ‖α j‖ := fun i => by
      have : β i ^ (m + 1) ∈ AutomorphicRepresentationsGL.ms fun i => α i ^ (m + 1) := by
        rw [← e]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
      exact ⟨j, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero m)).1 (by
        rw [← norm_pow, ← norm_pow, hj])⟩
    have q0 := SymplecticTransfer.residueCard_pos₃ (und h w)
    show (sat (τ.loc (und h w))).map (· ^ fd h w) = (sat (τ'.loc (und h w))).map (· ^ fd h w)
    rw [sat_eq hG hE hn τ uτ _ hα (isUnlinkedParameter_of_norm_lt q0 hb), sat_eq hG hE hn τ' uτ' _ hβ (isUnlinkedParameter_of_norm_lt q0 fun i j => by
      obtain ⟨a, ha⟩ := mβ i
      obtain ⟨b, hb'⟩ := mβ j
      rw [ha, hb']; exact hb a b), f, Multiset.map_map, Multiset.map_map]
    exact e.symm
theorem in_tr {v : Pl k} {t : SimpleSupercuspidalType v n} (P : Cusp k' (Fin n))
    (lf3 : ∀ (x : Pl k') (u : Pl k) (ι ι' : Fv k u →+* Fv k' x), IsExt ι → IsExt ι' → ι = ι') {x x' : Pl k'} (e : x = x')
    (ι : Fv k v ≃+* Fv k' x) (ι' : Fv k v ≃+* Fv k' x') (c : IsExt ι.toRingHom) (c' : IsExt ι'.toRingHom) {y : ℂ}
    (i : t.In (pb (P.loc x) ι) y) : t.In (pb (P.loc x') ι') y := by
  subst e
  have e := lf3 _ _ _ _ c c'
  have : ι = ι' := RingEquiv.ext fun a => DFunLike.congr_fun e a
  rwa [← this]
end UnitaryWhittaker.R.CMTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.R.CMTanneryLimit
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
variable [Algebra k k'] {h : k ≤ k'}
theorem core (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (ho : Odd n) {σ : k' ≃ₐ[k] k'} {wI : AutomorphicRepresentationsGL.RP k ≃ AutomorphicRepresentationsGL.CP k'}
    {c : ℝ} (hc : 0 < c) {τ : Cusp k (Fin n)} (uτ : τ.Unitary) {v : Pl k} {t : SimpleSupercuspidalType v n} {l : ℂ} (hi : t.In (τ.loc v) l)
    {S₀ : Finset (Pl k)} {α : Pl k → Fin n → ℂ} (hvS : v ∈ S₀) (hsv : Splits k' v)
    (hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖)
    (bex : ∀ T N : Finset (Pl k), (∀ u ∈ T, Splits k' u) → (∀ u ∈ N, ¬ Splits k' u) → Nonempty (CMBaseChangeDatum σ m n T N wI))
    (lw : ∀ (T N : Finset (Pl k)) (b : CMBaseChangeDatum σ m n T N wI) (u : T) (k₁ : Fin (m + 1)), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (b.ιT u k₁))
    (lf3 : ∀ (x : Pl k') (u : Pl k) (ι ι' : Fv k u →+* Fv k' x), IsExt ι → IsExt ι' → ι = ι')
    (hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree h τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v))
    (hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P' w) → P = P')
    {aF : Cusp k (Fin n) → ℝ} {aL : Cusp k' (Fin n) → ℂ} {C : ℂ} (C0 : C ≠ 0) (sF : Summable aF)
    (sL : Summable fun P => ‖aL P‖) (nF : ∀ x, 0 ≤ aF x) (pτ : 0 < aF τ)
    (H : ∀ (T N : Finset (Pl k)) (hv : v ∈ T) (b : CMBaseChangeDatum σ m n T N wI), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits k' u) →
      (∀ u ∈ N, ¬ Splits k' u) → At c τ v t S₀ α aF aL C T N hv b) :
    ∃ P : Cusp k' (Fin n), Triv c P ∧ (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) ∧ ∀ X : Finset (Pl k),
      ∃ (T N : Finset (Pl k)) (b : CMBaseChangeDatum σ m n T N wI), X ⊆ T ∪ N ∧ (∀ u ∈ N, ¬ Splits k' u) ∧
      ∀ (u : Pl k) (hu : u ∈ T) (k₁ : Fin (m + 1)), IsIsomorphicRep (τ.loc u) (pb (P.loc (b.wT ⟨u, hu⟩ k₁)) (b.ιT ⟨u, hu⟩ k₁)) := by
  have Y : ∀ X : Finset (Pl k), ∃ (T N : Finset (Pl k)) (hv : v ∈ T) (b : CMBaseChangeDatum σ m n T N wI), X ⊆ T ∪ N ∧ S₀ ⊆ T ∪ N ∧
      (∀ u ∈ T, Splits k' u) ∧ (∀ u ∈ N, ¬ Splits k' u) ∧ At c τ v t S₀ α aF aL C T N hv b := fun X => by
    obtain ⟨X', hX'⟩ : ∃ X', X' = S₀ ∪ X := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = X'.filter (Splits k') := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = X'.filter fun u => ¬ Splits k' u := ⟨_, rfl⟩
    have hTN : T ∪ N = X' := by rw [hT, hN]; exact Finset.filter_union_filter_not_eq _ _
    have hv : v ∈ T := by rw [hT, Finset.mem_filter, hX']; exact ⟨Finset.mem_union_left _ hvS, hsv⟩
    have sT : ∀ u ∈ T, Splits k' u := fun u hu => by rw [hT, Finset.mem_filter] at hu; exact hu.2
    have sN : ∀ u ∈ N, ¬ Splits k' u := fun u hu => by rw [hN, Finset.mem_filter] at hu; exact hu.2
    obtain ⟨b⟩ := bex T N sT sN
    have s1 : S₀ ⊆ T ∪ N := by rw [hTN, hX']; exact Finset.subset_union_left
    have s2 : X ⊆ T ∪ N := by rw [hTN, hX']; exact Finset.subset_union_right
    exact ⟨T, N, hv, b, s2, s1, sT, sN, H T N hv b s1 sT sN⟩
  choose T N hv b hX hX₀ sT sN Hat using Y
  unfold At at Hat
  choose gF gL lF lL hτ hgF hgL Id using Hat
  have c1 : ((m : ℝ) + 1) * c ≠ 0 := by positivity
  have uF : ∀ X, ∀ x ∈ gF X, x.Unitary := fun X x hx => unit_of_triv c1 (hgF X x hx).1
  have uL : ∀ X, ∀ x ∈ gL X, x.Unitary := fun X x hx => unit_of_triv hc.ne' (hgL X x hx).1
  have mem : ∀ X u, u ∈ X → (Splits k' u → u ∈ T X) ∧ (¬ Splits k' u → u ∈ N X) := fun X u hu =>
    ⟨fun sp => (Finset.mem_union.1 (hX X hu)).resolve_right fun y => sN X u y sp,
      fun sp => (Finset.mem_union.1 (hX X hu)).resolve_left fun y => sp (sT X u y)⟩
  have stF : ∀ X, ∀ x ∈ gF X, ∀ w, und h w ∈ X → und h w ∉ S₀ → SatakePowersAgree h τ x w := fun X x hx w hu a => by
    obtain ⟨-, -, -, rT, rN⟩ := hgF X x hx
    obtain ⟨hU, hα, hb⟩ := hS _ a
    refine cm_heckeParameter_relation_of_cases (m := m) hG hE hn τ x uτ (uF X x hx) hα hb ?_
    by_cases sp : Splits k' (und h w)
    · exact .inl (rT _ ((mem X _ hu).1 sp) fun e => a (e ▸ hvS))
    · exact .inr ⟨fd_N E rfl hU sp, rN _ ((mem X _ hu).2 sp) a⟩
  have stL : ∀ X, ∀ x ∈ gL X, ∀ u ∈ X, u ∉ S₀ → ∀ w, und h w = u → IsSatakeBaseChangeAt h τ x w := fun X x hx u hu a w hw => by
    obtain ⟨-, -, rT, rN⟩ := hgL X x hx
    obtain ⟨hU, hα, hb⟩ := hS _ a
    by_cases sp : Splits k' u
    · have hm := (mem X _ hu).1 sp
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      obtain ⟨k₁, hk, -⟩ := (b X).wT_all ⟨u, hm⟩ w ι hι
      subst hk
      obtain ⟨s1, -⟩ := hα
      exact eqL_T' E hG hE hn τ x uτ hw ((b X).ιT ⟨u, hm⟩ k₁) (lw _ _ (b X) _ _) s1
        (rT ⟨u, hm⟩ k₁ fun e => a (by have e' : u = v := e; rw [e']; exact hvS))
    · have hm := (mem X _ hu).2 sp
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      have e := (b X).w_uniq ⟨u, hm⟩ w ι hι
      have r := rN ⟨u, hm⟩ a
      rw [← e] at r
      subst hw
      exact eqL_N E hG hE hn τ x uτ (uL X x hx) hα hb (fd_N E rfl hU sp) r
  have gF' : ∀ x, (∃ᶠ X in atTop, x ∈ gF X) → ∀ᶠ w in cofinite, SatakePowersAgree h τ x w := fun x f => by
    by_contra g
    obtain ⟨w, nq, hw⟩ := wit h g S₀
    obtain ⟨X, hXg, hx⟩ := frequently_atTop.1 f {und h w}
    exact nq (stF X x hx w (hXg (Finset.mem_singleton_self _)) hw)
  have gL' : ∀ x, (∃ᶠ X in atTop, x ∈ gL X) → ∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ x w := fun x f => by
    by_contra g
    obtain ⟨w, nq, hw⟩ := wit h g S₀
    obtain ⟨X, hXg, hx⟩ := frequently_atTop.1 f {und h w}
    exact nq (stL X x hx _ (hXg (Finset.mem_singleton_self _)) hw w rfl)
  have gv := (hG k n τ v hn).1
  obtain ⟨l0, -, riso⟩ := simpleSupercuspidalType_param_unique hn t gv hi
  have eF : ∀ x, (∃ᶠ X in atTop, x ∈ gF X) → ∀ X, x ∈ gF X → lF X x = l := fun x f X hx =>
    (simpleSupercuspidalType_param_unique hn t (hG k n x v hn).1 (in_iso (hFib x (uF X x hx) (gF' x f)) hi)).2.1 _ (hgF X x hx).2.1
  have hl : ‖l‖ = 1 := by
    rw [← eF τ (Frequently.of_forall hτ) ∅ (hτ ∅)]
    exact (hgF ∅ τ (hτ ∅)).2.2.1
  have uq : ∀ P P', (∃ᶠ X in atTop, P ∈ gL X) → (∃ᶠ X in atTop, P' ∈ gL X) → P = P' := fun P P' f f' => by
    obtain ⟨X, hx⟩ := f.exists
    obtain ⟨X', hx'⟩ := f'.exists
    exact hUq P P' (uL X P hx) (uL X' P' hx') (gL' P f) (gL' P' f')
  obtain ⟨P, f₀, tend⟩ := lim (𝓕 := atTop) ho sF sL nF pτ C0 hl hτ (fun X x hx => (hgF X x hx).2.2.1)
    (fun X P hP k₁ => ((hgL X P hP).2.1 k₁).2) eF uq Id
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Set ℂ, Λ = ⋃ k₁, {y | t.In (pb (P.loc ((b ∅).wT ⟨v, hv ∅⟩ k₁)) ((b ∅).ιT ⟨v, hv ∅⟩ k₁)) y} := ⟨_, rfl⟩
  have fin : Λ.Finite := by
    rw [hΛ]
    refine Set.finite_iUnion fun k₁ => Set.Subsingleton.finite fun y hy y' hy' => ?_
    exact (simpleSupercuspidalType_param_unique hn t ((lw _ _ (b ∅) ⟨v, hv ∅⟩ k₁).good (hG k' n P _ hn).1) hy).2.1 _ hy' |>.symm
  have inΛ : ∀ X, P ∈ gL X → ∀ k₁, lL X P k₁ ∈ Λ := fun X hP k₁ => by
    have i := ((hgL X P hP).2.1 k₁).1
    have ie := ((b X).ιT_ext ⟨v, hv X⟩ k₁).1
    obtain ⟨k₂, e, -⟩ := (b ∅).wT_all ⟨v, hv ∅⟩ _ _ ie
    rw [hΛ]
    exact Set.mem_iUnion.2 ⟨k₂, in_tr P lf3 e _ _ ie ((b ∅).ιT_ext ⟨v, hv ∅⟩ k₂).1 i⟩
  have ev : ∀ Z : Finset (Pl k), ∃ X, Z ≤ X ∧ P ∈ gL X ∧ ∀ k₁, lL X P k₁ = l := fun Z => by
    haveI : (atTop ⊓ 𝓟 {X | P ∈ gL X}).NeBot := frequently_mem_iff_neBot.1 f₀
    have fc : (Λ \ {l}).Finite := fin.subset Set.sdiff_subset
    have e1 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, ∀ k₁, lL X P k₁ ∈ (Λ \ {l})ᶜ :=
      eventually_all.2 fun k₁ => (tend k₁).eventually (fc.isClosed.isOpen_compl.mem_nhds (by simp))
    have e2 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, P ∈ gL X := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have e3 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, Z ≤ X := (eventually_ge_atTop Z).filter_mono inf_le_left
    obtain ⟨X, a, b', d⟩ := (e1.and (e2.and e3)).exists
    refine ⟨X, d, b', fun k₁ => ?_⟩
    by_contra ne
    exact a k₁ ⟨inΛ X b' k₁, ne⟩
  obtain ⟨X₀, -, h0, -⟩ := ev ∅
  refine ⟨P, (hgL X₀ P h0).1, gL' P f₀, fun Z => ?_⟩
  obtain ⟨X, hz, hP, hlv⟩ := ev Z
  refine ⟨T X, N X, b X, hz.trans (hX X), sN X, fun u hu k₁ => ?_⟩
  by_cases e : u = v
  · subst e
    refine riso _ ((lw _ _ (b X) ⟨u, hu⟩ k₁).good (hG k' n P _ hn).1) ?_
    rw [← hlv k₁]
    exact ((hgL X P hP).2.1 k₁).1
  · exact (hgL X P hP).2.2.1 ⟨u, hu⟩ k₁ e
end UnitaryWhittaker.R.CMTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.R
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion CMTanneryLimit
def CMBaseChangeOfStep : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → ExistsInfinitePlaceMatching → LF → WeakBaseChangeFibres → QuadraticCharacterProperties → (∀ (k : Fld) [NumberField k], SphericalComponentProperties k) → BaseChangeStep → TotallyRealFunctoriality.UPr
theorem cmBaseChangeOfStep_holds : CMBaseChangeOfStep := fun hSM hG hE hW hLF hFIB hETA hGX hyp288 k k' _ _ d s σ η C hd d2 tr tc n hn τ v t l ho uτ sp hi => by
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  haveI : IsTotallyReal k := tr
  haveI : IsTotallyComplex k' := tc
  subst d2
  obtain ⟨g1, fr, ⟨σ', hσ, oσ⟩, hext, hsp, hq, hη⟩ := hETA k k' 2 s σ η C hd
  haveI := g1
  obtain ⟨wI, hwI⟩ := hW k k' fr
  obtain ⟨-, -, lf3, lf4, lf5, lf6⟩ := hLF k k' σ' 1 n wI rfl fr oσ hn hwI
  have E : ExtensionPlaceProperties C.le 1 := ⟨hext, hq, lf5⟩
  obtain ⟨c, c0, tc'⟩ := exists_triv uτ (d := ((1 : ℕ) : ℝ) + 1) (by positivity)
  have f1 : {u | ¬ (τ.loc u).Sph}.Finite := Filter.eventually_cofinite.1 (hG k n τ v hn).2.2.2.2.2.2.2.2.2.2.2.2
  have f2 : {u | ¬ Unram k' u}.Finite := Filter.eventually_cofinite.1 lf4
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Pl k), S₀ = insert v (f1.toFinset ∪ f2.toFinset) := ⟨_, rfl⟩
  have hvS : v ∈ S₀ := by rw [hS₀]; exact Finset.mem_insert_self _ _
  have m1 : ∀ u ∉ S₀, (τ.loc u).Sph ∧ Unram k' u := fun u hu => by
    rw [hS₀] at hu
    simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu
    exact hu.2
  have ha : ∀ u, ∃ a : Fin n → ℂ, u ∉ S₀ → HeckeM (τ.loc u) a ∧ ∀ i j, ‖a i‖ < SymplecticTransfer.qv u * ‖a j‖ := fun u => by
    by_cases x : u ∈ S₀
    · exact ⟨0, fun y => (y x).elim⟩
    · obtain ⟨a, a1, -, a2⟩ := glob_ex hG hE hn τ uτ u (m1 u x).1
      exact ⟨a, fun _ => ⟨a1, a2⟩⟩
  choose α hα using ha
  have hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖ :=
    fun u hu => ⟨(m1 u hu).2, hα u hu⟩
  have hsv : Splits k' v := (hsp v).1 sp
  obtain ⟨aF, aL, C₁, C0, sF, sL, nF, pτ, H⟩ := hyp288 k k' σ' 1 n wI rfl fr oσ hn hwI (hGX k) (hGX k') c τ v t l S₀ α c0 tc' hi hvS hS
  have hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree C.le τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v) := fun τ' u' e => by
    obtain ⟨j, hj⟩ := hFIB k k' 2 s σ η C hd n τ τ' hn uτ u' e
    exact loc_twist η j (fun x => hη v x hsv) hj
  have hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P' w) → P = P' := fun P P' u u' e e' =>
    LocalDegreesAndTwists.cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 (hSM k' {cf P hn} {cf P' hn} (by simpa [AutomorphicTensorProduct.Unit] using u)
      (by simpa [AutomorphicTensorProduct.Unit] using u') ((e.and e').mono fun w x => by
        simp only [satI, Multiset.singleton_bind]; exact x.1.trans x.2.symm)))
  obtain ⟨P, t0, q0, R⟩ := core (σ := σ') (wI := wI) E hG hE hn ho c0 uτ hi hvS hsv hS (fun T N a b => lf6 T N a b)
    (fun T N b u k₁ => ⟨(b.ιT_ext u k₁).2.1, (b.ιT_ext u k₁).2.2.symm⟩) lf3 hFib hUq C0 sF sL nF pτ H
  have uP : P.Unitary := unit_of_triv c0.ne' t0
  refine ⟨P, uP, q0.mono fun w x => by simpa [satI] using x, fun u w e hs => ?_⟩
  obtain ⟨T, N, b, hX, sN, R'⟩ := R {u}
  have ie : IsExt e.toRingHom := hs
  have su : Splits k' u := ⟨w, e.toRingHom, ie, e.surjective⟩
  have hu : u ∈ T := (Finset.mem_union.1 (hX (Finset.mem_singleton_self u))).resolve_right fun x => sN u x su
  obtain ⟨k₁, hk, -⟩ := b.wT_all ⟨u, hu⟩ w e.toRingHom ie
  subst hk
  have ee : e.toRingHom = (b.ιT ⟨u, hu⟩ k₁).toRingHom := lf3 _ u _ _ ie (b.ιT_ext _ _).1
  have e2 : e = b.ιT ⟨u, hu⟩ k₁ := RingEquiv.ext fun x => DFunLike.congr_fun ee x
  rw [e2]
  exact R' u hu k₁
end UnitaryWhittaker.R
end
end
