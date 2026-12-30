import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.CompactWhittakerSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.FixedVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.ParabolicSubgroups

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

namespace ShellInnerProducts
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {m : ℕ} {φ W : GLv v m → ℂ} {e : (kv v)ˣ}

variable (L) in
def total (A : GLv v m → ℂ) : ℂ := ∑' l, cell L.μ L.ϖ A l
omit [AdeleTopologyProperties K] in
theorem total_smul (z : ℂ) (A : GLv v m → ℂ) : total L (fun g => z * A g) = z * total L A := by simp only [total, cell_smul, tsum_mul_left]
omit [AdeleTopologyProperties K] in
theorem cover (h : φ ∈ compacts L m) (e : (kv v)ˣ) : ∃ T : Finset (GLv v m), ∀ g, φ g ≠ 0 → ∃ s ∈ T, g ∈ coset e s := by
  obtain ⟨C, hC, h⟩ := h.2
  obtain ⟨T, -, hT⟩ := hC.elim_nhds_subcover (fun s => {g | s⁻¹ * g ∈ PrincipalCongruenceSubgroup₉ v m e.val}) fun s _ =>
    ((isOpen_Kl e.ne_zero).preimage (continuous_const_mul _)).mem_nhds (by simp [← mem_congr])
  refine ⟨T, fun g a => ?_⟩
  obtain ⟨u, hu, hg⟩ := h g a
  obtain ⟨s, hs, hk⟩ := Set.mem_iUnion₂.1 (hT hg)
  exact ⟨s, hs, u⁻¹, uni_inv hu, _, hk, by group⟩
omit [AdeleTopologyProperties K] in
theorem summable (h : φ ∈ compacts L m) {B : GLv v m → ℂ} (hB : ∀ g, φ g = 0 → B g = 0) : Summable (cell L.μ L.ϖ B) := by
  obtain ⟨T, hT⟩ := cover h 1
  choose j hj using fun g : GLv v m => (iwasawa L g).exists
  refine summable_of_ne_finset_zero (s := T.image j) fun l hl => (cell_const L fun κ hκ => hB _ (by_contra fun a => hl ?_)).trans (mul_zero _)
  obtain ⟨s, hs, u, hu, k, hk, E⟩ := hT _ a
  obtain ⟨u', hu', κ', hκ', E'⟩ := hj s
  exact Finset.mem_image.2 ⟨s, hs, (iwasawa L _).unique ⟨_, uni_mul hu hu', _, mul_mem hκ' hk.1, by rw [E, ← mul_assoc _ κ', ← mul_assoc, mul_assoc u u', ← E']⟩ ⟨1, uni_one, κ, hκ, (one_mul _).symm⟩⟩
omit [AdeleTopologyProperties K] in
theorem total_pos (h : φ ∈ compacts L m) (h0 : φ ≠ 0) : total L (φ * star φ) ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨l, u, hu, κ, hκ, rfl⟩ := (iwasawa L g).exists
  have p (g) : 0 ≤ normSq (φ g) := normSq_nonneg _
  rw [show φ * star φ = fun g => (normSq (φ g) : ℂ) from funext fun g => mul_conj _, total, tsum_congr (cell_nonneg L p), ← ofReal_tsum, ofReal_ne_zero]
  exact ((summable h fun g a => by simp [a]).norm.tsum_pos (fun _ => norm_nonneg _) l (norm_pos_iff.2 (cell_pos L (continuous_normSq.comp (whittaker_continuous h.1)) p hκ
    (normSq_pos.2 (right_ne_zero_of_mul (h.1.1 u _ hu ▸ hg))).ne'))).ne'

variable (m) in
def whittakerSubmodule (ψ : AddChar (kv v) ℂ) : Submodule ℂ (GLv v m → ℂ) where
  carrier := {W | IsWhittaker ψ W}
  zero_mem' := ⟨fun _ _ _ => by simp, 1, one_ne_zero, fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨a, _, t0, b⟩ ⟨a', _, t0', b'⟩ => ⟨fun u g e => by simp only [Pi.add_apply, a u g e, a' u g e, mul_add], (exists_small t0 t0').imp fun _ s =>
    ⟨s.1, fun k c d g => by simp only [Pi.add_apply, smoothOfLevel_mono b s.2.2.1 k c d, smoothOfLevel_mono b' s.2.2.2 k c d]⟩⟩
  smul_mem' c _ h := ⟨fun u g e => by simp only [Pi.smul_apply, h.1 u g e, smul_eq_mul, mul_left_comm], h.2.imp fun _ s => ⟨s.1, fun k a b g => by simp only [Pi.smul_apply, s.2 k a b]⟩⟩
variable (L m) in
def pairing : whittakerSubmodule m L.ψ⁻¹ →ₗ[ℂ] Module.Dual ℂ (compactSpace L m) :=
  have c (W : whittakerSubmodule m L.ψ⁻¹) (φ : compactSpace L m) : Continuous (φ.1 * W.1) := (whittaker_continuous φ.2.1).mul (whittaker_continuous W.2)
  have s (W : whittakerSubmodule m L.ψ⁻¹) (φ : compactSpace L m) : Summable (cell L.μ L.ϖ (φ.1 * W.1)) := summable φ.2 fun g a => by simp [a]
  LinearMap.mk₂ ℂ (fun W φ => total L (φ.1 * W.1)) (fun W W' φ => by simp only [total, Submodule.coe_add, mul_add, cell_add L (c _ _) (c _ _), (s _ _).tsum_add (s _ _)])
    (fun z W φ => by rw [Submodule.coe_smul, mul_smul_comm]; exact total_smul ..)
    (fun W φ φ' => by simp only [total, Submodule.coe_add, add_mul, cell_add L (c _ _) (c _ _), (s _ _).tsum_add (s _ _)]) fun z W φ => by rw [Submodule.coe_smul, smul_mul_assoc]; exact total_smul ..
variable (L m) in
def compactRep : Representation ℂ (GLv v m) (compactSpace L m) where
  toFun h := ⟨⟨fun φ => ⟨fun g => φ.1 (g * h), compacts_right φ.2 h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]
def move (h : GLv v m) (W : whittakerSubmodule m L.ψ⁻¹) : whittakerSubmodule m L.ψ⁻¹ := ⟨fun g => W.1 (g * h), whittaker_right W.2 h⟩
theorem pairing_move (h : GLv v m) (W φ) : pairing L m (move h W) (compactRep L m h φ) = pairing L m W φ := by
  obtain ⟨t, t0, a⟩ := φ.2.1.2
  obtain ⟨t', t0', a'⟩ := W.2.2
  obtain ⟨s, s0, -, b, b'⟩ := exists_small t0 t0'
  refine (s_invariant K v L m (φ.1 * W.1) h ⟨fun u g hu => ?_, s, s0, fun k c d g => ?_⟩ (summable φ.2 fun g a => by simp [a])).tsum_eq
  · rw [Pi.mul_apply, φ.2.1.1 u g hu, W.2.1 u g hu, mul_mul_mul_comm, AddChar.inv_apply, ← AddChar.map_add_eq_mul]; simp
  · simp only [Pi.mul_apply, smoothOfLevel_mono a b k c d, smoothOfLevel_mono a' b' k c d]

omit [AdeleTopologyProperties K] in
theorem coset_eq {g s : GLv v m} (h : g ∈ coset e s) : coset e g = coset e s := by
  obtain ⟨u, hu, k, hk, rfl⟩ := h
  ext x
  constructor <;> rintro ⟨u', hu', k', hk', rfl⟩
  exacts [⟨_, uni_mul hu' hu, _, (congr v m e).mul_mem hk hk', by group⟩, ⟨_, uni_mul hu' (uni_inv hu), _, (congr v m e).mul_mem ((congr v m e).inv_mem hk) hk', by group⟩]
omit [AdeleTopologyProperties K] in
theorem coset_move (g : GLv v m) : (∀ u, Uni u → coset e (u * g) = coset e g) ∧ ∀ k ∈ PrincipalCongruenceSubgroup₉ v m e.val, coset e (g * k) = coset e g :=
  ⟨fun u hu => coset_eq ⟨u, hu, 1, (congr v m e).one_mem, by simp⟩, fun k hk => coset_eq ⟨1, uni_one, k, hk, by simp⟩⟩
omit [AdeleTopologyProperties K] in
theorem cut (h : Left L.ψ W) (h' : IsCongruenceRightInvariant v e.val W) (s : GLv v m) : (coset e s).indicator W ∈ compacts L m ∧ IsCongruenceRightInvariant v e.val ((coset e s).indicator W) := by
  have i (g) : g ∈ coset e s ↔ s ∈ coset e g := ⟨fun a => coset_eq a ▸ Cells.self s, fun a => coset_eq a ▸ Cells.self g⟩
  have l : IsCongruenceRightInvariant v e.val ((coset e s).indicator W) := smoothOfLevel_iff.2 fun k hk g => by simp only [Set.indicator, Cells.level s g hk, smoothOfLevel_iff.1 h' k hk]
  refine ⟨⟨⟨fun u g hu => by simp only [Set.indicator, i, (coset_move g).1 u hu, h u g hu, mul_ite, mul_zero], _, e.ne_zero, l⟩, _, isCompact_integralGL₇.image (continuous_const_mul s), fun g a => ?_⟩, l⟩
  obtain ⟨u, hu, k, hk, rfl⟩ := Set.mem_of_indicator_ne_zero a
  exact ⟨_, uni_inv hu, k, hk.1, by simp [mul_assoc]⟩
theorem pairing_injective : Function.Injective (pairing L m) := (injective_iff_map_eq_zero _).2 fun W h => Subtype.ext <| funext fun g => by_contra fun a => by
  obtain ⟨t, t0, ht⟩ := W.2.2
  have c := (cut (e := .mk0 t t0) (LocalBijection.left_star' W.2.1) (LocalBijection.hasLevel_star ht) g).1
  refine total_pos c (Function.ne_iff.2 ⟨g, by simpa [Cells.self] using a⟩) (.trans (congrArg _ (funext fun x => ?_)) (DFunLike.congr_fun h ⟨_, c⟩))
  simp only [Set.indicator, Pi.mul_apply, Pi.star_apply]
  split_ifs <;> simp
omit [AdeleTopologyProperties K] in
theorem eq_zero {l : Module.Dual ℂ (compactSpace L m)} (h : ∀ k ∈ PrincipalCongruenceSubgroup₉ v m e.val, ∀ φ, l (compactRep L m k φ) = l φ)
    (h' : ∀ (φ : compactSpace L m) s, IsCongruenceRightInvariant v e.val φ.1 → (∀ g, φ.1 g ≠ 0 → g ∈ coset e s) → l φ = 0) : l = 0 := LinearMap.ext fun φ => by
  obtain ⟨t, t0, ht⟩ := φ.2.1.2
  obtain ⟨ν, a, b, -, c⟩ := LocalBijection.s_means _ (congr v m e.val) ⟨congr v m t, isOpen_Kl t0⟩
    (isCompact_integralGL₇.of_isClosed_subset (OpenSubgroup.isClosed ⟨congr v m e.val, isOpen_Kl e.ne_zero⟩) fun _ h => h.1)
  rw [← LocalBijection.apply_comb_const (ρ := compactRep L m) b fun k hk => h k (a hk) φ]
  have c := (c _ (compactRep L m) φ fun k hk => Subtype.ext (funext (smoothOfLevel_iff.1 ht k hk))).2
  generalize LocalBijection.comb (compactRep L m) ν φ = φ at c
  replace c : IsCongruenceRightInvariant v e.val φ.1 := smoothOfLevel_iff.2 fun k hk => congrFun (congrArg Subtype.val (c k hk))
  obtain ⟨T, hT⟩ := cover φ.2 e
  induction T using Finset.induction_on generalizing φ with
  | empty => exact h' φ 1 c (by simpa using fun g a => (hT g a).elim (by simp))
  | insert s T _ ih =>
    obtain ⟨d, d'⟩ := cut φ.2.1.1 c s
    have := ih (φ - ⟨_, d⟩) (fun k a b g => by simp only [Submodule.coe_sub, Pi.sub_apply, c k a b, d' k a b]) fun g a => by
      by_cases i : g ∈ coset e s
      · simp [i] at a
      · simpa [i] using hT g (by simpa [i] using a)
    rwa [map_sub, h' ⟨_, d⟩ s d' fun g => Set.mem_of_indicator_ne_zero, sub_zero] at this
theorem represent {l : Module.Dual ℂ (compactSpace L m)} (h : ∀ k ∈ PrincipalCongruenceSubgroup₉ v m e.val, ∀ φ, l (compactRep L m k φ) = l φ) : ∃ W, pairing L m W = l := by
  have this (D : Set (GLv v m)) : ∃ B : compactSpace L m, IsCongruenceRightInvariant v e.val B.1 ∧ (∀ g, B.1 g ≠ 0 → g ∈ D) ∧
      ∀ φ : compactSpace L m, IsCongruenceRightInvariant v e.val φ.1 → (∀ g, φ.1 g ≠ 0 → g ∈ D) → φ.1 ≠ 0 → B.1 ≠ 0 := by
    by_contra! a
    obtain ⟨φ, b, c, d, -⟩ := a 0 (fun _ _ _ _ => rfl) (by simp)
    exact (a φ b c).elim fun _ h => d h.2.2.2
  choose B lev sup ne using this
  let W (g) := l (B (coset e g)) / total L ((B (coset e g)).1 * star (B (coset e g)).1) * star (B (coset e g)).1 g
  have s : IsCongruenceRightInvariant v e.val W := smoothOfLevel_iff.2 fun k hk g => by simp only [W, (coset_move g).2 k hk, smoothOfLevel_iff.1 (LocalBijection.hasLevel_star (lev _)) k hk]
  have w : IsWhittaker L.ψ⁻¹ W := ⟨fun u g hu => by simp only [W, (coset_move g).1 u hu, LocalBijection.left_star (B _).2.1.1 u g hu, mul_left_comm], _, e.ne_zero, s⟩
  refine ⟨⟨W, w⟩, sub_eq_zero.1 (eq_zero (e := e) (fun k hk φ => ?_) fun φ g a b => ?_)⟩
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, h k hk, ← pairing_move k _ φ, show move k ⟨W, w⟩ = ⟨W, w⟩ from Subtype.ext (funext (smoothOfLevel_iff.1 s k hk))]
  by_cases z : φ.1 = 0
  · rw [show φ = 0 from Subtype.ext z, map_zero]
  have n := ne _ φ a b z
  have val (φ : compactSpace L m) (a : IsCongruenceRightInvariant v e.val φ.1) {u k} (hu : Uni u) (hk : k ∈ PrincipalCongruenceSubgroup₉ v m e.val) : φ.1 (u * g * k) = L.ψ (SymmetricFunctions.sup 0 u) * φ.1 g := by rw [smoothOfLevel_iff.1 a k hk, φ.2.1.1 u g hu]
  have n' : (B (coset e g)).1 g ≠ 0 := fun z => n (funext fun x => by_contra fun c => by
    obtain ⟨u, hu, k, hk, rfl⟩ := sup _ x c
    exact c (by rw [val _ (lev _) hu hk, z, mul_zero, Pi.zero_apply]))
  have : φ = (φ.1 g / (B (coset e g)).1 g) • B (coset e g) := Subtype.ext <| funext fun x => by
    by_cases i : x ∈ coset e g
    · obtain ⟨u, hu, k, hk, rfl⟩ := i
      rw [Submodule.coe_smul, Pi.smul_apply, val _ a hu hk, val _ (lev _) hu hk, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ n']
    · simp [of_not_not (mt (b x) i), of_not_not (mt (sup _ x) i)]
  rw [this, map_smul, LinearMap.sub_apply, ← div_mul_cancel₀ (l _) (total_pos (B _).2 n), ← total_smul]
  refine smul_eq_zero_of_right _ (sub_eq_zero.2 (congrArg (total L) (funext fun x => ?_)))
  by_cases i : (B (coset e g)).1 x = 0
  · simp [i]
  · simp only [Pi.mul_apply, W, coset_eq (sup _ x i), mul_left_comm]
end ShellInnerProducts

end GeneralLinearForms.Deligne
