import Gln.ForMathlib.WittJet.Teichmuller
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.HomotheticSplittings
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Twist
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open RealFiltration Splitting RankModule WittJet ValuedModule MvPolynomial Function
open WittVector (teichmuller)
open scoped NNReal

noncomputable section

namespace LocalComparison.DistributionModel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {dep : ι → ℕ} {K : Type}
  [Field K] [IsPrimeFieldClosure K p] {M : RankModule K} {S : Margins}
  (X : DistributionModel p dep M S) (β : WittIndex dep) (z z' : ℕ)

local notation "𝕎" => WittVector p K
local notation "𝐏" => ι → WittVector p K
local notation "R" => p ^ (S.a + 1)
local notation "e" => p ^ (dep (Sigma.fst β) - 1)

theorem torus_mem_moving (t : Kˣ) (χ) : (X.splitting β z).torus R (t ^ e : Kˣ) ∈
    X.moving β χ (z + teichmuller p (t : K) * (χ - z)) (p ^ S.a) := by
  set n := X.splitting β z
  have mem : n.torus R (t ^ e : Kˣ) ∈ X.blockOperators β :=
    sum_mem fun _ _ => SMulMemClass.smul_mem _ X.level_mem_blockOperators
  refine ⟨mem, fun θ v hv => ?_⟩
  replace hv := Sub.mem_inf.1 hv
  refine Sub.mem_inf.2 ⟨apply_mem_step_y mem hv.1, ?_⟩
  let Ψ (η) := (p ^ S.a : ℝ≥0)⁻¹ • X.x β η
  have step (η c) : (X.x β η).step c = (Ψ η).step (c / p ^ S.a) := by
    simp [Ψ, step_smul, NeZero.ne p]
  have forth : n.orbitMap (t ^ e) (Ψ χ) = Ψ (z + teichmuller p (t : K) * (χ - z)) :=
    X.orbitMap_eq ..
  have orbit : n.HasOrbit (Ψ χ) := by simpa using! X.orbitMap_eq β z 1 χ
  have up : n.up = X.y β := X.up_eq β z
  have before : v ∈ ((Ψ χ).step (-θ / p ^ S.a) ⊔ n.up.step (R : ℕ)).toSubmodule := by
    simpa only [up, step] using! hv.2
  have after : n.torus R (t ^ e : Kˣ) v ∈
      ((n.orbitMap (t ^ e) (Ψ χ)).step (-θ / p ^ S.a - 1) ⊔ n.up.step (R : ℕ)).toSubmodule :=
    torus_apply_mem_step_orbitMap orbit (up ▸ hv.1) before
  have level : -θ / p ^ S.a - 1 = -(θ + p ^ S.a) / p ^ S.a := by field [NeZero.ne p]
  simpa only [forth, level, ← step, up] using! after

structure IsGenericTranslation (a : 𝐏 → 𝕎) (c : ℝ) (A : 𝐏 → (Module.End K M.Carrier)ˣ) : Prop where
  mem_raising : (A · |>.val) ∈ polynomialMaps p (X.raising β z z' c)
  mem_moving : ∀ ξ : 𝐏, (∀ v : WittIndex dep, (ξ v.1).coeff v.2 ≠ 0) →
    ∀ χ, (A ξ).val ∈ X.moving β χ (χ + a ξ) c

variable {X β} in
theorem mul_mem_polynomialMaps_raising {χ χ' χ'' c c' c''} {f g : 𝐏 → _}
    (hf : f ∈ polynomialMaps p (X.raising β χ' χ'' c))
    (hg : g ∈ polynomialMaps p (X.raising β χ χ' c')) (le : c' + c ≤ c'') :
    f * g ∈ polynomialMaps p (X.raising β χ χ'' c'') :=
  mul_mem_polynomialMaps hf hg (mul_mem_raising · · le)

variable {X β z z'} in
theorem IsGenericTranslation.mul {z'' a a' a'' c c' c'' A A'}
    (h : X.IsGenericTranslation β z' z'' a c A) (h' : X.IsGenericTranslation β z z' a' c' A')
    (sum : ∀ ξ, a'' ξ = a' ξ + a ξ) (le : c' + c ≤ c'') :
    X.IsGenericTranslation β z z'' a'' c'' (A * A') where
  mem_raising := mul_mem_polynomialMaps_raising h.mem_raising h'.mem_raising le
  mem_moving ξ ne χ := by
    rw [sum, ← add_assoc]
    exact mul_mem_moving (h.mem_moving ξ ne _) (h'.mem_moving ξ ne χ) le

variable (i : Fin (blockDepth dep β))

local notation "ρ" i:max ξ:max =>
  ((RingEquiv.symm (frobeniusEquiv K p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : K)

def digitTranslation (ξ : 𝐏) : (Module.End K M.Carrier)ˣ where
  val := (X.splitting β z').transition (X.splitting β z) R (ρ i ξ ^ e)
  inv := (X.splitting β z).transition (X.splitting β z') R (ρ i ξ ^ e)
  val_inv := transition_mul_transition _ _ X.up_eq_up
  inv_val := transition_mul_transition _ _ X.up_eq_up

theorem isGenericTranslation_digitTranslation :
    X.IsGenericTranslation β z z' (fun ξ => (1 - teichmuller p (ρ i ξ)) * (z' - z)) (2 * p ^ S.a)
      (X.digitTranslation β z z' i) where
  mem_moving ξ ne χ := by
    obtain ⟨t, ht⟩ : IsUnit (ρ i ξ) := (ne ⟨β.1, i.castLE (blockDepth_le β)⟩).isUnit.map _
    let χ' := z + teichmuller p (t⁻¹ : Kˣ).val * (χ - z)
    have point : χ + (1 - teichmuller p (t : K)) * (z' - z) =
        z' + teichmuller p (t : K) * (χ' - z') := by
      simp [χ', mul_add, mul_sub, ← mul_assoc, ← map_mul]
      ring
    have product : (X.digitTranslation β z z' i ξ).val = (X.splitting β z').torus R (t ^ e : Kˣ) *
        (X.splitting β z).torus R (t⁻¹ ^ e : Kˣ) := by
      simp only [digitTranslation, ← ht, ← Units.val_pow_eq_pow_val, ← inv_pow,
        transition_eq_torus_mul_torus _ X.up_eq_up]
    rw [product, ← ht, point]
    exact mul_mem_moving (X.torus_mem_moving β z' t χ') (X.torus_mem_moving β z t⁻¹ χ)
      (two_mul _).ge
  mem_raising := by
    let v : WittIndex dep := ⟨β.1, i.castLE (blockDepth_le β)⟩
    let j : ℕ := v.2.rev
    let I (r : ℕ) : WittIndex dep →₀ ℕ := .single v (p ^ j * r)
    have value (r) (ξ : 𝐏) : (ρ i ξ ^ e) ^ r = eval K _ ξ (monomial (I r) 1) := by
      have exponent : dep β.1 - 1 = i + j := by grind [blockDepth]
      have power : ρ i ξ ^ e = (ξ β.1).coeff i ^ p ^ j := by simp [exponent, pow_add, pow_mul]
      rw [← X_pow_eq_monomial, map_pow, WittJet.eval_X, power, pow_mul, Fin.val_castLE]
    have weight (r) : (I r).weight (normalizedWeight p) = r := by
      have unit : p ^ j * normalizedWeight p v = 1 := pow_mul_normalizedWeight _
      rw [Finsupp.weight_single]
      simp [mul_right_comm _ (r : ℝ), unit]
    have block (r) (γ) (mem : γ ∈ (I r).support) : γ ≤ β :=
      calc γ = v := Finset.mem_singleton.1 (Finsupp.support_single_subset mem)
        _ ≤ β := Sigma.mk_le_mk_iff.2 (Fin.is_le i)
    have expansion : (fun ξ => (X.digitTranslation β z z' i ξ).val) = ∑ k : Fin _, ∑ l : Fin _,
        fun ξ : 𝐏 => eval K dep ξ (monomial (I (k.val - l.val)) 1) •
          (X.level β z' k * X.level β z l) := by
      simp only [digitTranslation, transition, value, Finset.sum_fn]
    have entry (k l : Fin _) :
        X.level β z' k * X.level β z l ∈ X.raising β z z' (2 * p ^ S.a) (I (k - l)) := by
      obtain lt | le := lt_or_ge k l
      · simp [level_mul_level X.up_eq_up lt]
      have one_le : (1 : ℝ) ≤ 2 * p ^ S.a := mod_cast NeZero.one_le
      exact X.level_mul_level_mem_raising le one_le (block _) (by rw [weight, Nat.cast_sub le])
    rw [expansion]
    exact sum_mem fun k _ => sum_mem fun l _ => monomial_mem_polynomialMaps (entry k l)

theorem exists_isGenericTranslation (s : Finset (Fin (blockDepth dep β))) :
    let a (ξ : 𝐏) := ∑ i ∈ s, teichmuller p (ρ i ξ) * p ^ (i : ℕ)
    let c := (s.card + 1) * (2 * p ^ S.a : ℝ)
    ∃ (z : ℕ) (A : _), X.IsGenericTranslation β z 0 (a · - z) c A ∧
      X.IsGenericTranslation β 0 z (z - a ·) c A⁻¹ := by
  have digit := X.isGenericTranslation_digitTranslation β
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, _, by simpa using digit 0 0 0, by simpa using! digit 0 0 0⟩
  | cons i s _ ih =>
    obtain ⟨z, A, forth, back⟩ := ih
    let z' := z + p ^ (i : ℕ)
    have sum (t a : 𝕎) : t * p ^ (i : ℕ) + a - z' = (1 - t) * (z - z') + (a - z) := by grind
    have sum' (t a : 𝕎) : z' - (t * p ^ (i : ℕ) + a) = z - a + (1 - t) * (z' - z) := by grind
    exact ⟨z', _, forth.mul (digit z' z i) (by simp [*]) (by simp [*, add_mul, add_comm]),
      (digit z z' i).mul back (by simp [*]) (by simp [*, add_mul])⟩

structure IsTranslation (U : 𝐏 → (Module.End K M.Carrier)ˣ) : Prop where
  add_div_mem : ∀ ξ η, (fun ε => (U (ξ + ε) / U η).val) ∈
    polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ)
  div_add_mem : ∀ ξ η, (fun ε => (U ξ / U (η + ε)).val) ∈
    polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ)

variable {X β z} in
theorem IsGenericTranslation.div_mem_raising {a : 𝐏 → 𝕎} {c A}
    (forth : X.IsGenericTranslation β z 0 (a · - z) c A)
    (back : X.IsGenericTranslation β 0 z (z - a ·) c A⁻¹)
    (dvd : ∀ w : 𝐏, (p : 𝕎) ^ blockDepth dep β ∣ w β.1 - a w) (ξ η) :
    (fun ε => (A (ξ + ε) / A (η + ε)).val) ∈
      polynomialMaps p (X.raising β (η β.1) (ξ β.1) (c + c)) := by
  have shifted {f χ χ'} (hf : f ∈ polynomialMaps p (X.raising β χ χ' c)) (w : 𝐏) :
      (f <| w + ·) ∈ polynomialMaps p (X.weightRaising β) :=
    add_mem_polynomialMaps hf w fun _ _ hJ => inf_le_of_right_le (weightRaising_le hJ)
  obtain ⟨u, raises, (value : polynomialMap p K u = fun ε => (A (ξ + ε) * A⁻¹ (η + ε)).val)⟩ :=
    mul_mem_polynomialMaps (A'' := X.weightRaising β) (shifted forth.mem_raising ξ)
      (shifted back.mem_raising η) mul_mem_weightRaising
  refine ⟨u, fun I => ⟨?_, raises I⟩, by simpa [div_eq_mul_inv] using value⟩
  refine moving_mono (le_add_of_nonneg_left (weight_nonneg I))
    (apply_mem_of_forall_mem ![ξ, η] (fun ε ne => ?_) I)
  let χ := η β.1 + (z - a (η + ε)) + (a (ξ + ε) - z)
  have moved : polynomialMap p K u ε ∈ X.moving β (η β.1) χ (c + c) :=
    value ▸ mul_mem_moving (forth.mem_moving _ (ne 0) _) (back.mem_moving _ (ne 1) _) le_rfl
  have difference : ξ β.1 - χ = ξ β.1 + ε β.1 - a (ξ + ε) - (η β.1 + ε β.1 - a (η + ε)) := by ring
  have same : X.x β (ξ β.1) = X.x β χ :=
    X.periodic β (difference ▸ (dvd (ξ + ε)).sub (dvd (η + ε)))
  simpa only [moving, distributionsUpTo, same] using moved

theorem exists_isTranslation : ∃ U, X.IsTranslation β U := by
  obtain ⟨z, A, forth, back⟩ := X.exists_isGenericTranslation β .univ
  set c := ((Finset.univ : Finset (Fin (blockDepth dep β))).card + 1) * (2 * p ^ S.a : ℝ)
  have small : 6 * c ≤ S.Δ := by
    unfold c
    grw [Finset.card_fin, X.depth_le β, X.isAdmissible.one_le_n]
    linarith [X.isAdmissible.le_Δ]
  have law := forth.div_mem_raising back fun w => by
    simpa only [← Nat.range_succ_eq_Iic, Finset.sum_range] using!
      (w β.1).dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff β.2
  have forthAt (ξ) :
      (fun ε => (A (ξ + ε)).val) ∈ polynomialMaps p (X.raising β z (ξ β.1) (c + (c + c))) := by
    simpa [Pi.mul_def, div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (law ξ (0 : ℕ)) forth.mem_raising le_rfl
  have backAt (η) :
      (fun ε => (A (η + ε))⁻¹.val) ∈ polynomialMaps p (X.raising β (η β.1) z (c + c + c)) := by
    simpa [Pi.mul_def, div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising back.mem_raising (law (0 : ℕ) η) le_rfl
  refine ⟨A, fun ξ η => ?_, fun ξ η => ?_⟩
  · simpa [Pi.mul_def, div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (forthAt ξ) (const_mem_polynomialMaps (backAt η)) (by linarith)
  · simpa [Pi.mul_def, div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (const_mem_polynomialMaps (forthAt ξ)) (backAt η) (by linarith)

def translation : 𝐏 → (Module.End K M.Carrier)ˣ := (X.exists_isTranslation β).choose

local notation "U" => translation X β

theorem isTranslation : X.IsTranslation β U := (X.exists_isTranslation β).choose_spec

variable [DecidableEq ι] (w : ι → WittVector p K)

def taylor : (WittIndex dep →₀ ℕ) →₀ Module.End K M.Carrier :=
  ((X.isTranslation β).div_add_mem (axisPoint p β 1) w).choose

theorem polynomialMap_taylor :
    polynomialMap p K (X.taylor β w) = fun ε => (U (axisPoint p β 1) / U (w + ε)).val :=
  ((X.isTranslation β).div_add_mem (axisPoint p β 1) w).choose_spec.2

variable {β w} in
theorem taylor_mem_raising {I} : X.taylor β w I ∈ X.raising β (w β.1) (lastPoint p β) S.Δ I :=
  axisPoint_one (β := β) (K := K) ▸
    ((X.isTranslation β).div_add_mem (axisPoint p β 1) w).choose_spec.1 I

end LocalComparison.DistributionModel
