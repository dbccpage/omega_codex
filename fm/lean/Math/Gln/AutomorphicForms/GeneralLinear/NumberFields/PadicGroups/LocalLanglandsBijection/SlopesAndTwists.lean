import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.CharacterSummands
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BlockDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace ParameterBijection
open GeneralLinearForms.Cuspidal BoundedParameterInverseRoots ParameterAdditivity
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} {φ ψ φ' ψ' : CompletionLanglandsSubgroup t → ℂ} {S T : Set ℝ} {x y : ℝ}

def total (a : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) : CompletionLanglandsSubgroup t → ℂ := a.sum fun x θ => nu x * θ
theorem total_add (a b : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) : total (a + b) = total a + total b := Finsupp.sum_add_index' (by simp) (by simp [mul_add])

theorem slopes_mono (h : Slopes φ S) (e : S ⊆ T) : Slopes φ T := h.imp fun _ h => ⟨h.1.trans e, h.2⟩

theorem slopes_add (h : Slopes φ S) (h' : Slopes ψ S) : Slopes (φ + ψ) S := by
  obtain ⟨a, s, e, rfl⟩ := h
  obtain ⟨b, s', e', rfl⟩ := h'
  exact ⟨a + b, fun x m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (@s x) (@s' x), fun x => (e x).add (e' x), (total_add a b).symm⟩

theorem slopes_single : Slopes φ {x} ↔ Eff (nu (-x) * φ) := by
  refine ⟨fun ⟨a, s, e, h⟩ => ?_, fun h => ⟨Finsupp.single x (nu (-x) * φ), fun y m => Finset.mem_singleton.1 (Finsupp.support_single_subset m), fun y => ?_,
    by rw [Finsupp.sum_single_index (mul_zero _), nu_mul_neg]⟩⟩
  · rw [h, Finsupp.support_subset_singleton.1 (show a.support ⊆ {x} by exact_mod_cast s), Finsupp.sum_single_index (mul_zero _), nu_neg_mul]
    exact e x
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [h, eff_zero]

theorem slopes_rank (H : St_slopes t) (h : Slopes φ S) (z : φ ≠ 0) : ∃ m > 0, IsParameter m φ := by
  have : ∃ m : ℕ, φ 1 = m := by
    obtain ⟨a, -, e, rfl⟩ := h
    choose d hd using e
    exact ⟨∑ x ∈ a.support, d x, by simp [Finsupp.sum, nu_one, (hd _).map_one]⟩
  obtain ⟨m, e⟩ := this
  have k := (H.1 m φ).2 ⟨e, slopes_mono h S.subset_univ⟩
  refine ⟨m, Nat.pos_of_ne_zero ?_, k⟩
  rintro rfl
  obtain ⟨r, -, k⟩ := k
  exact z (funext fun g => by simp [← k])

theorem slopes_split (h : Slopes φ Set.univ) (z : φ ≠ 0) : ∃ x ψ ψ', ψ ≠ 0 ∧ Slopes ψ {x} ∧ Slopes ψ' (Set.Ioi x) ∧ φ = ψ + ψ' := by
  obtain ⟨a, -, e, rfl⟩ := h
  obtain ⟨x, m, le⟩ := a.support.exists_min_image id (Finsupp.support_nonempty_iff.2 fun k => z (by simp [k]))
  refine ⟨x, nu x * a x, total (a.erase x), fun k => Finsupp.mem_support_iff.1 m (by rw [← nu_neg_mul x (a x), k, mul_zero]), slopes_single.2 (by rw [nu_neg_mul]; exact e x),
    ⟨_, fun y k => ?_, fun y => ?_, rfl⟩, (Finsupp.add_sum_erase a x _ m).symm⟩
  · rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at k
    exact (le y k.2).lt_of_ne k.1.symm
  · rw [Finsupp.erase_apply]
    split_ifs
    exacts [eff_zero, e y]

section
variable (H : St_slopes t)
include H
theorem slopes_meet {S'} (h : Slopes φ S) (h' : Slopes ψ S') (k : Slopes (φ + ψ) T) (z : φ ≠ 0) : ∃ x ∈ S, x ∈ T := by
  obtain ⟨a, s, e, rfl⟩ := h
  obtain ⟨b, -, e', rfl⟩ := h'
  obtain ⟨c, s', e'', k⟩ := k
  obtain rfl : a + b = c := H.2 (fun x => (e x).add (e' x)) e'' ((total_add a b).trans k)
  obtain ⟨x, m⟩ := Finsupp.support_nonempty_iff.2 fun k : a = 0 => z (by simp [k])
  refine ⟨x, s m, s' (Finsupp.mem_support_iff.2 fun u => Finsupp.mem_support_iff.1 m (eq_zero (e x) ?_))⟩
  obtain ⟨d, hd⟩ := e x
  obtain ⟨d', hd'⟩ := e' x
  have : d + d' = 0 := Nat.cast_eq_zero.1 ((hd.add hd').map_one.symm.trans (congrFun u 1))
  rw [hd.map_one, Nat.cast_eq_zero]; omega

theorem slopes_mem (h : Slopes φ {x}) (z : φ ≠ 0) : Slopes φ T ↔ x ∈ T :=
  ⟨fun k => by simpa using slopes_meet H h (slopes_single (φ := 0) (x := x).2 (by simpa using eff_zero)) (by rwa [add_zero]) z, fun k => slopes_mono h (by simpa)⟩

theorem split_unique (h : Slopes φ {x}) (h' : Slopes ψ (Set.Ioi x)) (k : Slopes φ' {y}) (k' : Slopes ψ' (Set.Ioi y)) (z : φ ≠ 0) (z' : φ' ≠ 0) (e : φ + ψ = φ' + ψ') : x = y ∧ φ = φ' ∧ ψ = ψ' := by
  have le {φ ψ : CompletionLanglandsSubgroup t → ℂ} {x} (h : Slopes φ {x}) (h' : Slopes ψ (Set.Ioi x)) : Slopes (φ + ψ) (Set.Ici x) := slopes_add (slopes_mono h (by simp)) (slopes_mono h' Set.Ioi_subset_Ici_self)
  obtain rfl : x = y := le_antisymm (by simpa using slopes_meet (T := Set.Ici x) H k k' (e ▸ le h h') z') (by simpa using slopes_meet (T := Set.Ici y) H h h' (e ▸ le k k') z)
  suffices u : φ = φ' from ⟨rfl, u, add_left_cancel (u ▸ e)⟩
  obtain ⟨a, s, f, rfl⟩ := h
  obtain ⟨b, r, g, rfl⟩ := h'
  obtain ⟨a', s', f', rfl⟩ := k
  obtain ⟨b', r', g', rfl⟩ := k'
  have := DFunLike.congr_fun (show a + b = a' + b' from H.2 (fun x => (f x).add (g x)) (fun x => (f' x).add (g' x)) ((total_add a b).trans (e.trans (total_add a' b').symm))) x
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.notMem_support_iff.1 fun m => lt_irrefl x (r m), Finsupp.notMem_support_iff.1 fun m => lt_irrefl x (r' m), add_zero, add_zero] at this
  rw [Finsupp.support_subset_singleton.1 (show a.support ⊆ {x} by exact_mod_cast s), Finsupp.support_subset_singleton.1 (show a'.support ⊆ {x} by exact_mod_cast s'), this]
end

variable {π π' π'' : Irr v n} {s s' : ℂ}
theorem absPow_add (s s' : ℂ) (z : (kv v)ˣ) : absPow (s + s') z = absPow s z * absPow s' z := by rw [absPow, add_mul, Complex.exp_add]; rfl
theorem absPow_mul (s : ℂ) (z z' : (kv v)ˣ) : absPow s (z * z') = absPow s z * absPow s z' := by
  rw [absPow, Units.val_mul, norm_mul, Real.log_mul (by simp) (by simp), ofReal_add, mul_add, Complex.exp_add]; rfl
theorem twist_trans (h : π.Twist π' (absPow s)) (h' : π'.Twist π'' (absPow s')) : π.Twist π'' (absPow (s' + s)) :=
  have ⟨e, h⟩ := h; have ⟨e', h'⟩ := h'; ⟨e.trans e', fun g x => by simp [h, h', absPow_add, smul_smul]⟩
theorem twist_symm (h : π.Twist π' (absPow s)) : π'.Twist π (absPow (-s)) :=
  have ⟨e, h⟩ := h; ⟨e.symm, fun g x => by
    obtain ⟨x, rfl⟩ := e.surjective x
    simp [h, smul_smul, ← absPow_add, show ∀ z : (kv v)ˣ, absPow 0 z = 1 by simp [absPow]]⟩
theorem iso_iff : π.Iso π' ↔ π.Twist π' (absPow 0) :=
  ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv, fun g x => by simpa [absPow] using (LinearMap.congr_fun (e.isIntertwining' g) x).symm⟩,
    fun ⟨e, h⟩ => ⟨.mk e fun g => LinearMap.ext fun x => by simpa [absPow] using (h g x).symm⟩⟩
theorem twist_refl : π.Twist π (absPow 0) := iso_iff.1 ⟨.refl _⟩

theorem embeds_twist {h : m + m' = n} {τ σ : Irr v m} {τ' σ' : Irr v m'} (e : π.Embeds h τ τ') (a : π.Twist π' (absPow s)) (b : τ.Twist σ (absPow s)) (c : τ'.Twist σ' (absPow s)) :
    π'.Embeds h σ σ' := by
  obtain ⟨ℓ, z, e⟩ := e
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  obtain ⟨k, c⟩ := c
  refine ⟨(TensorProduct.congr j k).toLinearMap ∘ₗ ℓ ∘ₗ i.symm.toLinearMap, fun u => z (LinearMap.ext fun x => (TensorProduct.congr j k).map_eq_zero_iff.1 (i.symm_apply_apply x ▸ LinearMap.congr_fun u (i x))), fun g y y' x B => ?_⟩
  obtain ⟨x, rfl⟩ := i.surjective x
  simp only [a, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, i.symm_apply_apply, e g y y' x B, B.det', absPow_mul]
  induction ℓ x with
  | tmul => simp [levi, b, c, TensorProduct.smul_tmul', smul_smul, mul_comm, mul_left_comm]
  | add _ _ u u' => simp only [map_add, smul_add, u, u']

variable [AdeleTopologyProperties K] {L : Place v}
theorem exponent_twist (h : π.Twist π' (absPow s)) {k c} (e : π'.Exponent L k c) : ∃ c', π.Exponent L k c' ∧ order v c = order v c' + k * s.re := by
  refine ⟨_, (((s_exponents L).twist n π' (-s)).2 π k c (twist_symm h)).1 e, ?_⟩
  rw [absPow, order_mul (pow_ne_zero _ (exp_ne_zero _)) (exponent_ne e), order, order, norm_pow, Real.logb_pow, norm_exp, GeneralLinearForms.Pairs.norm_unif L.unif, Real.logb, Real.logb, Real.log_exp]
  simp [(Real.log_pos (one_lt_q v)).ne']
theorem pure_twist (h : π.Twist π' (absPow s)) (a : π.Pure L x) : π'.Pure L (x + s.re) := fun k c e => by
  obtain ⟨c', e', u⟩ := exponent_twist h e
  have := a k c' e'
  exact ⟨by linarith [this.1], fun z => by rw [u, this.2 z, z, mul_add]⟩
theorem above_twist (h : π.Twist π' (absPow s)) (a : π.Above L x) : π'.Above L (x + s.re) := fun k c z e => by
  obtain ⟨c', e', u⟩ := exponent_twist h e
  linarith [a k c' z e']

end ParameterBijection

end GeneralLinearForms.LocalBijection
