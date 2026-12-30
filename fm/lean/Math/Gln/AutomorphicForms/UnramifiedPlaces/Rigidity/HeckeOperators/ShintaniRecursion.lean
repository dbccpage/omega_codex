import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.TamagawaOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.LocalAdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.Generation

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (intAt muAt s_haar)
open GeneralLinearForms.Arcs.PieriHermiteIntegrals (tt norm_primeIdele_zpow tt_zero local_iwasawa_decomposition₂ int_upper_tt norm_det_tt cont_of_left)
open GeneralLinearForms.Arcs.RecursiveChain (ord_of_norm ord_unit mem_max int_mul)
open GeneralLinearForms.Proofs₂.ShintaniRecursionProof (zero_part comb twoRho_add₅)
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (hk1 hk2)
open RamanujanBound.Change (upper simple Above SelfDual upper_apply)
variable {n : ℕ} {v : Pl ℚ}

variable (v) in
def ch : AddChar (v.adicCompletion ℚ) ℂ := GeneralLinearForms.Proofs₂.HeckeWhittakerAction.chi v (adelic_analysis_basis_statement ℚ) adelic_analysis_additive_character 1
lemma localCharacter_apply₂ (x) : ch v x = psi (RankinSelbergDefinitions.ev v x) := by
  show psi (algebraMap ℚ _ 1 * _) = _
  rw [map_one, one_mul]
lemma selfDual_localCharacter (L : St_local) : SelfDual (ch v) := fun y => by simpa only [localCharacter_apply₂, mul_comm y] using L.dual v y
variable (v) in
abbrev pr : (v.adicCompletion ℚ)ˣ := GaussianFoundations.Ideles.fin v (GaussianFoundations.Ideles.primeIdele v)
lemma unif : Unif v (pr v) := (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 1).2 (by have := norm_primeIdele_zpow (v := v) 1; rwa [zpow_one] at this)
lemma tt_eq (l : Fin n → ℤ) : tt v l = dg fun j => pr v ^ l j := Units.ext (by rw [tt, RamanujanBound.Lat.torus_val]; rfl)
lemma one_lt_q : 1 < q v := GaussianFoundations.Ideles.one_lt_pnorm' v

lemma uni_upper (y : Above n → v.adicCompletion ℚ) : Uni (upper y) := fun a b h => by rw [upper_apply, dite_eq_right h.not_gt]
lemma sup_upper (y : Above n → v.adicCompletion ℚ) : sup 0 (upper y) = simple y := by
  rw [sup, ← Fintype.sum_prod_type', ← Finset.sum_filter, simple]
  refine (Finset.sum_bij (fun p _ => p.1) (fun p h => by simpa using h) (fun _ _ _ _ e => Subtype.ext e) (fun p h => ?_) fun p _ => ?_).symm
  · have e : p.1.1 + 1 = p.2.1 := by simpa using h
    exact ⟨⟨p, by show p.1.1 < p.2.1; omega⟩, by simpa using e, rfl⟩
  · rw [upper_apply, dite_eq_left p.2]

variable {W F : AdicGeneralLinear v n → ℂ} {μ ν : AdicGeneralLinear v n →₀ ℂ}
lemma whittaker_iff_isLocalWhittakerEquivariant : IsLocalWhittakerFunction v W ↔ IsLocalWhittakerEquivariant (ch v) W := by
  refine ⟨fun h y g => by rw [h _ _ (uni_upper y), sup_upper, localCharacter_apply₂], fun h y g u => ?_⟩
  rw [← RamanujanBound.Change.upper_entries (g := y) (fun i j l => (u i j l.le).trans (ite_eq_right l.ne')) fun i => (u i i le_rfl).trans (ite_eq_left rfl), h, sup_upper, localCharacter_apply₂]
lemma whittaker_unipotent_mul_eq_ch_mul (h : IsLocalWhittakerFunction v W) : ∀ y g, Uni y → W (y * g) = ch v (sup 0 y) * W g := fun y g u => by rw [h y g u, localCharacter_apply₂]
lemma localCharacter_eq_one_of_mem_integers (L : St_local) : ∀ x ∈ v.adicCompletionIntegers ℚ, ch v x = 1 := fun x h =>
  GeneralLinearForms.Arcs.PieriHermiteIntegrals.psi_int (selfDual_localCharacter L) (((adelic_analysis_basis_statement ℚ).nrm v x).1.2 h)
lemma exists_localCharacter_div_ne_one (L : St_local) : ∃ x ∈ v.adicCompletionIntegers ℚ, ch v (x / pr v) ≠ 1 := by
  by_contra! h
  have := (selfDual_localCharacter (v := v) L (pr v ^ (-1 : ℤ)).val).1 fun u hu => by
    rw [_root_.zpow_neg_one, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
    exact h u (((adelic_analysis_basis_statement ℚ).nrm v u).1.1 hu)
  rw [norm_primeIdele_zpow, neg_neg, zpow_one] at this
  exact this.not_gt one_lt_q
lemma wt_zero (L : St_local) (w : IsLocalWhittakerFunction v W) (k : IsRightMaximalCompactInvariant W) {l} (h : ¬Antitone l) : wt W l = 0 := by
  rw [wt, tt_eq, zero_part (ch v) W unif (exists_localCharacter_div_ne_one L) (whittaker_unipotent_mul_eq_ch_mul w) k l h, zero_mul]
lemma wt_one : wt W 0 = W 1 := by simp [wt, tt_zero, twoRhoPairing]
lemma IsRightMaximalCompactInvariant.cont (k : IsRightMaximalCompactInvariant W) : Continuous W := by
  simpa [Function.comp_def] using (cont_of_left (F := fun x => W x⁻¹) fun κ m x => by rw [_root_.mul_inv_rev, k _ (inv_mem m)]).comp continuous_inv

section
variable {ι : Type} (s : Finset ι) (c : ι → ℂ)
lemma act_lin (g) : act μ F g = Finsupp.linearCombination ℂ (fun y => F (g * y)) μ := by simp [act, Finsupp.linearCombination_apply]
lemma act_sum (m : ι → AdicGeneralLinear v n →₀ ℂ) : act (∑ i ∈ s, c i • m i) F = ∑ i ∈ s, c i • act (m i) F := funext fun g => by
  simp only [act_lin, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
lemma wt_sum (f : ι → AdicGeneralLinear v n → ℂ) : wt (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • wt (f i) := funext fun l => by
  simp only [wt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
lemma fixed_finset_sum {f : ι → AdicGeneralLinear v n → ℂ} (h : ∀ i ∈ s, IsRightMaximalCompactInvariant (f i)) : IsRightMaximalCompactInvariant (∑ i ∈ s, c i • f i) := fun κ m g => by
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi κ m]
lemma whittaker_sum₃ {f : ι → AdicGeneralLinear v n → ℂ} (h : ∀ i ∈ s, IsLocalWhittakerFunction v (f i)) : IsLocalWhittakerFunction v (∑ i ∈ s, c i • f i) := fun y g u => by
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi y g u, mul_left_comm]
lemma mass_nonneg : 0 ≤ mass μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma mass_sum (m : ι → AdicGeneralLinear v n →₀ ℂ) : mass (∑ i ∈ s, m i) ≤ ∑ i ∈ s, mass (m i) := by
  refine Finset.le_sum_of_subadditive mass (by simp [mass]) (fun a b => ?_) s m
  rw [mass, mass, mass, Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset a Finset.subset_union_left _ (by simp), Finsupp.sum_of_support_subset b Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => norm_add_le _ _
end
lemma mass_single (x : AdicGeneralLinear v n) (c : ℂ) : mass (Finsupp.single x c) = ‖c‖ := Finsupp.sum_single_index norm_zero
lemma whittaker_act (h : IsLocalWhittakerFunction v W) : IsLocalWhittakerFunction v (act μ W) := fun y g u => by
  simp only [act, Finsupp.sum, Finset.mul_sum, mul_assoc, h y _ u, mul_left_comm]

def conv (μ ν : AdicGeneralLinear v n →₀ ℂ) : AdicGeneralLinear v n →₀ ℂ := μ.sum fun y c => ν.sum fun x d => Finsupp.single (y * x) (c * d)
lemma act_conv : act (conv μ ν) F = act μ (act ν F) := (GeneralLinearForms.Proofs₂.BigCellGeneration.act_act μ ν F).symm
lemma mass_conv : mass (conv μ ν) ≤ mass μ * mass ν := by
  refine (mass_sum _ _).trans ((Finset.sum_le_sum fun y _ => mass_sum _ _).trans_eq ?_)
  simp only [mass_single, norm_mul]
  exact (Finset.sum_mul_sum _ _ _ _).symm

def flat (s : Finset (AdicGeneralLinear v n)) (c : ℂ) : AdicGeneralLinear v n →₀ ℂ := ∑ x ∈ s, Finsupp.single x c
lemma act_flat (s : Finset (AdicGeneralLinear v n)) (c : ℂ) (g) : act (flat s c) F g = c * ∑ x ∈ s, F (g * x) := by
  simp [act_lin, flat, Finset.mul_sum]
lemma mem_flat {s : Finset (AdicGeneralLinear v n)} {c : ℂ} {x} (h : x ∈ (flat s c).support) : x ∈ s := by
  obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]

structure Rl (μ : AdicGeneralLinear v n →₀ ℂ) (T : WeightFunction₂ n → WeightFunction₂ n) : Prop where
  fx : ∀ F, IsRightMaximalCompactInvariant F → IsRightMaximalCompactInvariant (act μ F)
  wt : ∀ W, IsLocalWhittakerFunction v W → IsRightMaximalCompactInvariant W → wt (act μ W) = T (wt W)
def SupportedInOrderRange (a b : ℤ) (μ : AdicGeneralLinear v n →₀ ℂ) : Prop := ∀ x ∈ μ.support, IsIntegralAt₂ x⁻¹ ∧ a ≤ ordDet x⁻¹ ∧ ordDet x⁻¹ ≤ b

lemma Rl.conv {T T'} (h : Rl μ T) (h' : Rl ν T') : Rl (conv μ ν) fun s => T (T' s) :=
  ⟨fun F k => act_conv ▸ h.fx _ (h'.fx F k), fun W w k => by rw [act_conv, h.wt _ (whittaker_act w) (h'.fx W k), h'.wt W w k]⟩
lemma SupportedInOrderRange.conv {a b a' b'} (h : SupportedInOrderRange a b μ) (h' : SupportedInOrderRange a' b' ν) : SupportedInOrderRange (a + a') (b + b') (conv μ ν) := fun z m => by
  obtain ⟨y, hy, m⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum m)
  obtain ⟨x, hx, m⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum m)
  obtain ⟨a1, a2, a3⟩ := h y hy
  obtain ⟨b1, b2, b3⟩ := h' x hx
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), _root_.mul_inv_rev]
  have : ordDet (x⁻¹ * y⁻¹) = ordDet x⁻¹ + ordDet y⁻¹ := ord_mul _ _
  exact ⟨int_mul b1 a1, by omega, by omega⟩

lemma double (t : AdicGeneralLinear v n) (c : ℂ) : ∃ μ : AdicGeneralLinear v n →₀ ℂ, (∀ x ∈ μ.support, ∃ κ ∈ KO v n, ∃ κ' ∈ KO v n, x = κ * t * κ') ∧ (∀ F, IsRightMaximalCompactInvariant F → IsRightMaximalCompactInvariant (act μ F)) ∧
    ∀ F g, act μ F g = c * ∑ᶠ h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n), F (g * h.out) := by
  have hf : (MulAction.orbit (KO v n) (t : _ ⧸ KO v n)).Finite := RamanujanBound.Cusp.Bounded.finite_cosets t
  have e : ∀ F g, act (flat (hf.toFinset.map ⟨Quotient.out, Quotient.out_injective⟩) c) F g =
      c * ∑ᶠ h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n), F (g * h.out) := fun F g => by
    rw [act_flat, Finset.sum_map, finsum_mem_eq_finite_toFinset_sum _ hf]; rfl
  refine ⟨_, fun x h => ?_, fun F k κ m g => ?_, e⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (mem_flat h)
    obtain ⟨κ, rfl⟩ := hf.mem_toFinset.1 hy
    obtain ⟨κ', e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (κ.val * t)
    exact ⟨_, κ.2, _, κ'.2, e⟩
  · rw [e, e]
    congr 1
    have b := (MulAction.injective (⟨κ, m⟩ : KO v n)).injOn.bijOn_image (s := MulAction.orbit (KO v n) (t : _ ⧸ KO v n))
    rw [Set.image_smul, MulAction.smul_orbit] at b
    refine finsum_mem_eq_of_bijOn _ b fun h _ => ?_
    obtain ⟨κ', e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (κ * h.out)
    have : (⟨κ, m⟩ : KO v n) • h = ((κ * h.out : AdicGeneralLinear v n) : _ ⧸ KO v n) := by
      conv_lhs => rw [← h.out_eq']
      rfl
    show F _ = F _
    rw [this, e, ← mul_assoc, k _ κ'.2, mul_assoc]

lemma q_pow (I : Finset (Fin n)) : ((q v : ℝ) : ℂ) ^ GeneralLinearForms.Proofs₂.HeckeWhittakerAction.CosetExponent I =
    Q v ^ ((I.card : ℤ) * (n - I.card)) * Q v ^ twoRhoPairing fun j => if j ∈ I then 1 else 0 := by
  rw [← zpow_add₀ Q_ne, ← comb, _root_.zpow_mul, zpow_natCast, zpow_ofNat, Q_sq]
  rfl

lemma twoRho_indicator_compl (I : Finset (Fin n)) : twoRhoPairing (fun j => if j ∈ Iᶜ then 1 else 0) = twoRhoPairing fun j => if j ∈ I then -1 else 0 := by
  have := comb (Finset.univ : Finset (Fin n))
  simp only [Finset.mem_univ, not_true, and_false, Finset.filter_false, Finset.card_empty, Finset.card_fin, ite_true] at this
  rw [show (fun j => if j ∈ Iᶜ then 1 else 0) = (fun j => if j ∈ I then (-1 : ℤ) else 0) + fun _ => 1 from funext fun j => by by_cases h : j ∈ I <;> simp [h], twoRho_add₅]
  simp at this
  omega

lemma exists_actsOnWeightsBy_elementary (L : St_local) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : ℕ) (hi : i ≤ n) : ∃ μ : AdicGeneralLinear v n →₀ ℂ, Rl μ (eOp ε i) ∧ (ε = -1 → SupportedInOrderRange 0 n μ) := by
  obtain ⟨μ, a, b, e⟩ := double (blockScalarDiagonal i (pr v) ^ ε : AdicGeneralLinear v n) (Q v ^ ((i : ℤ) * (n - i)))⁻¹
  have z := zpow_ne_zero ((i : ℤ) * (n - i)) (Q_ne (v := v))
  refine ⟨μ, ⟨b, fun W w k => funext fun l => ?_⟩, fun h x m => ?_⟩
  · rw [eOp]
    split_ifs with hl
    swap
    · exact wt_zero L (whittaker_act w) (b W k) hl
    simp only [wt, tt_eq, e]
    obtain rfl | rfl := hε
    · rw [zpow_one, hk1 (ch v) W symmetric_functions_aux_one unif (localCharacter_eq_one_of_mem_integers L) (whittaker_unipotent_mul_eq_ch_mul w) k i hi l hl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [q_pow, (Finset.mem_powersetCard.1 hI).2, twoRho_add₅, zpow_add₀ Q_ne, mul_assoc (_ ^ _), inv_mul_cancel_left₀ z]
      ring
    · rw [_root_.zpow_neg_one, hk2 (ch v) W symmetric_functions_aux_one unif (localCharacter_eq_one_of_mem_integers L) (whittaker_unipotent_mul_eq_ch_mul w) k i hi l hl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [q_pow, twoRho_indicator_compl, Finset.card_compl, (Finset.mem_powersetCard.1 hI).2, Fintype.card_fin, Nat.cast_sub hi, sub_sub_cancel, mul_comm _ (i : ℤ),
        twoRho_add₅, zpow_add₀ Q_ne, mul_assoc (_ ^ _), inv_mul_cancel_left₀ z,
        show (fun j => l j - if j ∈ I then 1 else 0) = l + fun j => if j ∈ I then -1 else 0 from funext fun j => by by_cases h : j ∈ I <;> simp [h, sub_eq_add_neg]]
      ring
  · obtain ⟨κ, m₀, κ', m', rfl⟩ := a x m
    let δ : Fin n → ℤ := fun j => if j.1 < i then 1 else 0
    have d : (blockScalarDiagonal i (pr v) : AdicGeneralLinear v n) = tt v δ := by
      rw [tt_eq]
      exact Units.ext (congrArg diagonal (funext fun j => by simp only [δ]; split_ifs <;> simp))
    have d0 : ∀ j, 0 ≤ δ j ∧ δ j ≤ 1 := fun j => by simp only [δ]; split_ifs <;> simp
    have m1 : tt v δ ∈ ij n v (∑ j, δ j) := ⟨by
      have := (int_upper_tt (v := v) 0 δ).2 ⟨fun j => (d0 j).1, fun p => by rw [Pi.zero_apply, norm_zero]; positivity⟩
      rwa [RamanujanBound.Change.upper_zero, one_mul] at this, ord_of_norm (norm_det_tt δ)⟩
    have B := (isBoundedDoubleCosetUnion_integral (n := n) (v := v) (∑ j, δ j)).symm.inv
    have m2 := (B _ m' _).2.2 ((B _ m₀ _).1.2 (Set.inv_mem_inv.2 m1))
    rw [h, _root_.zpow_neg_one, d]
    refine ⟨m2.1, (Finset.sum_nonneg fun j _ => (d0 j).1).trans_eq m2.2.symm, m2.2.trans_le ?_⟩
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (d0 j).2

lemma exists_actsOnWeightsBy_polynomial (L : St_local) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (l : List ℂ) : ∃ μ : AdicGeneralLinear v n →₀ ℂ, Rl μ (ePol ε l) ∧ (ε = -1 → SupportedInOrderRange 0 (n * l.length) μ) := by
  induction l with
  | nil =>
    have e : ∀ F : AdicGeneralLinear v n → ℂ, act (flat {1} 1) F = F := fun F => funext fun g => by simp [act_flat]
    refine ⟨flat {1} 1, ⟨fun F k => by rwa [e], fun W _ _ => by rw [e]; rfl⟩, fun _ x m => ?_⟩
    have o := mem_max.1 (one_mem (RamanujanBound.Statement.maximalCompact n v))
    rw [Finset.mem_singleton.1 (mem_flat m), inv_one]
    exact ⟨o.1, (ord_unit o.2).ge, (ord_unit o.2).trans_le (by simp)⟩
  | cons x l ih =>
    obtain ⟨ν, a, b⟩ := ih
    choose! e he using exists_actsOnWeightsBy_elementary (n := n) (v := v) L hε
    have he' i (h : i ∈ Finset.range (n + 1)) := he i (Finset.mem_range_succ_iff.1 h)
    have r : Rl (∑ i ∈ Finset.range (n + 1), (-x) ^ i • e i) fun s => ∑ i ∈ Finset.range (n + 1), (-x) ^ i • eOp ε i s :=
      ⟨fun F k => act_sum (F := F) _ _ e ▸ fixed_finset_sum _ _ fun i h => (he' i h).1.fx F k, fun W w k => by
        rw [act_sum, wt_sum]
        exact Finset.sum_congr rfl fun i h => by rw [(he' i h).1.wt W w k]⟩
    refine ⟨_, r.conv a, fun h => ?_⟩
    have i : SupportedInOrderRange 0 n (∑ i ∈ Finset.range (n + 1), (-x) ^ i • e i) := fun y m => by
      obtain ⟨i, hi, m⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum m)
      exact (he' i hi).2 h y (Finsupp.support_smul m)
    have := i.conv (b h)
    rwa [add_zero, add_comm, ← mul_add_one, ← Nat.cast_succ] at this

lemma exists_actsOnWeightsBy_mass_le (L : St_local) (hn : 1 ≤ n) (j : ℕ) : ∃ μ : AdicGeneralLinear v n →₀ ℂ, Rl μ (hDn j) ∧ SupportedInOrderRange j j μ ∧ mass μ ≤ 2 ^ n * q v ^ (n * j) := by
  have B := (isBoundedDoubleCosetUnion_integral (n := n) (v := v) j).symm
  obtain ⟨s, a, b⟩ := B.cosets
  have e : ∀ c F, IsRightMaximalCompactInvariant F → ∀ g, act (flat s c) F g = c * op (ij n v j)⁻¹ F g := fun c F k g => by rw [act_flat, op, (b _ (k.left g)).2]
  refine ⟨flat s (Q v ^ ((j : ℤ) * (n - 1)))⁻¹, ⟨fun F k κ m g => by rw [e _ _ k, e _ _ k, B.fx κ m], fun W w k => funext fun l => ?_⟩,
    fun x m => ⟨(a x (mem_flat m)).1, (a x (mem_flat m)).2.ge, (a x (mem_flat m)).2.le⟩, (mass_sum _ _).trans (le_trans ?_ (card_cosets_le j))⟩
  · have := congrFun (wt_dn (selfDual_localCharacter L) (whittaker_iff_isLocalWhittakerEquivariant.1 w) k j) l
    rw [wt] at this ⊢
    rw [e _ _ k, mul_assoc, this, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (zpow_ne_zero _ Q_ne)]
  · rw [op, (b (fun _ => 1) fun _ _ _ => rfl).2]
    simp only [mass_single, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast, norm_inv, norm_zpow]
    refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_zpow₀ ?_ (mul_nonneg (by omega) (by omega))))
    rw [Q, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.2 one_lt_q.le

def part (c : ℕ → ℂ) (i e : ℕ) (F : AdicGeneralLinear v n → ℂ) (g : AdicGeneralLinear v n) : ℂ := intAt fun h : AdicGeneralLinear v n => if ordDet h = e then kv v c i h * F (g * h) else 0

lemma hUp_smul (j : ℕ) (z : ℂ) (s : WeightFunction₂ n) : hUp j (z • s) = z • hUp j s := funext fun l => by simp [hUp, Finset.mul_sum]

lemma wt_part (L : St_local) (K : GodementJacquetKernelStatement) (hn : 1 ≤ n) (c : ℕ → ℂ) (w : IsLocalWhittakerFunction v W) (k : IsRightMaximalCompactInvariant W) (i e : ℕ) :
    IsLocalWhittakerFunction v (part c i e W) ∧ IsRightMaximalCompactInvariant (part c i e W) ∧ wt (part c i e W) = Q v ^ ((e : ℤ) * (n - 1)) • chain c i e (wt W) := by
  induction i generalizing e with
  | zero =>
    have : part c 0 e W = if e = 0 then W else 0 := funext fun g => by
      have : (fun h : AdicGeneralLinear v n => if ordDet h = e then kv v c 0 h * W (g * h) else 0) =
          (RamanujanBound.Statement.maximalCompact n v : Set _).indicator fun _ => (if e = 0 then W else 0) g := funext fun h => by
        by_cases m : h ∈ RamanujanBound.Statement.maximalCompact n v
        · rw [Set.indicator_of_mem m, kv, ite_eq_left (show h ∈ KO v n from m), k _ m, show ordDet h = 0 from ord_unit (mem_max.1 m).2]
          by_cases z : e = 0
          · simp [z]
          · rw [ite_eq_right z, ite_eq_right (by omega)]; rfl
        · rw [Set.indicator_of_notMem m, kv, ite_eq_right (show h ∉ KO v n from m), zero_mul, ite_self]
      rw [part, this, s_haar.int, integral_indicator_const _ RamanujanBound.Cusp.Bounded.isOpen_maximalCompact.measurableSet, Measure.real, s_haar.one]
      simp
    rw [this, chain]
    split_ifs with z
    · exact ⟨w, k, by simp [z]⟩
    · exact ⟨fun _ _ _ => by simp, fun _ _ _ => rfl, funext fun l => by simp [wt]⟩
  | succ i ih =>
    have : part c (i + 1) e W = ∑ j ∈ Finset.range (e + 1), c i ^ j • op (ij n v j) (part c i (e - j) W) := funext fun g => by
      rw [part, (K n hn v c i).part e _ (k.left g).cont, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, op, part, mul_assoc]
      congr 2
      funext x
      congr
    rw [this, wt_sum, chain, Finset.smul_sum]
    refine ⟨whittaker_sum₃ _ _ fun j _ => whittaker_iff_isLocalWhittakerEquivariant.2 (whittaker_iff_isLocalWhittakerEquivariant.1 (ih _).1).op, fixed_finset_sum _ _ fun j _ => (isBoundedDoubleCosetUnion_integral _).fx, Finset.sum_congr rfl fun j h => ?_⟩
    rw [wt_up (selfDual_localCharacter L) (whittaker_iff_isLocalWhittakerEquivariant.1 (ih _).1) (ih _).2.1, (ih _).2.2, hUp_smul, smul_smul (Q v ^ _), ← zpow_add₀ Q_ne, smul_comm,
      Nat.cast_sub (Finset.mem_range_succ_iff.1 h)]
    congr 2
    ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk
