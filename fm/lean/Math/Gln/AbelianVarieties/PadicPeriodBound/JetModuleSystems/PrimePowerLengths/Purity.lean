import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.SmithNormalFormZMod

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
namespace Ww
section
variable {k ι κ μ : Type} [CommRing k] [Fintype ι] [Fintype κ] [Fintype μ] {π : k} {d : ℕ} (hd : ∀ x : k, ∃ n ≤ d, ∃ u : kˣ, x = u * π ^ n)
  {M : FiniteLengthSystem.{0} k}
include hd in
theorem smith (θ : Matrix κ ι k) : ∃ (n : ι ⊕ κ → ℕ) (a : Matrix κ (ι ⊕ κ) k) (a' : Matrix (ι ⊕ κ) κ k) (c : Matrix (ι ⊕ κ) ι k)
    (c' : Matrix ι (ι ⊕ κ) k), (∀ i, n i ≤ d) ∧ a * a' = 1 ∧ a' * θ = diagonal (fun i => π ^ n i) * c ∧
      a' * (θ * c') = diagonal fun i => π ^ n i := by
  obtain ⟨n, hn, U, V, e⟩ := MumfordTateTateForms.T.exists_smithFormRelation_diagonal_pow π d hd Finset.univ (fromRows (0 : Matrix ι κ k) (1 : Matrix κ κ k) * θ * fromCols (1 : Matrix ι ι k) (0 : Matrix ι κ k))
    (fun i j _ h => by simp at h) fun i h => absurd (Finset.mem_univ i) h
  refine ⟨n, fromCols (0 : Matrix κ ι k) (1 : Matrix κ κ k) * U⁻¹.1, U.1 * fromRows (0 : Matrix ι κ k) (1 : Matrix κ κ k),
    V⁻¹.1 * fromRows (1 : Matrix ι ι k) (0 : Matrix κ ι k), fromCols (1 : Matrix ι ι k) (0 : Matrix ι κ k) * V.1, hn, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹.1, U.inv_mul, Matrix.one_mul, fromCols_mul_fromRows]; simp
  · rw [← e, Matrix.mul_assoc _ V.1, ← Matrix.mul_assoc V.1, V.mul_inv, Matrix.one_mul]
    simp only [Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  · simp only [← e, Matrix.mul_assoc]
abbrev s1 (c : k) : Matrix Unit Unit k := diagonal fun _ => c
theorem act_diagonal_apply₂ [DecidableEq μ] (w : μ → k) (x : μ → M.W) (i) : act M.W (diagonal w) x i = w i • x i := by simp [act_apply, diagonal_apply, ite_smul]
theorem act_s1 (c : k) (x : Unit → M.W) : act M.W (s1 c) x = fun _ => c • x () := funext fun _ => by simp [act_apply]
include hd in
theorem pure_of_inf_le_map_pow {U : M.Sub Unit} (h : ∀ n ≤ d, (⊤ : M.Sub Unit).map (s1 (π ^ n)) ⊓ U ≤ U.map (s1 (π ^ n))) : Pur U := fun ι κ _ _ θ => by
  refine le_antisymm (le_inf (Sub.map_mono _ le_top) (Sub.map_pow_le _ _)) ?_
  rintro _ ⟨⟨x, -, rfl⟩, hy⟩
  obtain ⟨n, a, a', c, c', hn, e₁, e₂, e₃⟩ := smith hd θ
  have m := Sub.mem_pow.1 (Sub.map_pow_le a' U ⟨_, hy, rfl⟩)
  rw [act_act, e₂, ← act_act] at m
  choose z hz ez using fun i => h _ (hn i) (Submodule.mem_inf.2 ⟨⟨fun _ => act M.W c x i, trivial, (act_s1 _ _).trans (funext fun _ => (act_diagonal_apply₂ (fun i => π ^ n i) _ i).symm)⟩, m i⟩)
  refine ⟨_, Sub.map_pow_le c' U ⟨fun i => z i (), Sub.mem_pow.2 hz, rfl⟩, ?_⟩
  have e : act M.W (diagonal fun i => π ^ n i) (fun i => z i ()) = act M.W (diagonal fun i => π ^ n i) (act M.W c x) :=
    funext fun i => (act_diagonal_apply₂ _ _ i).trans (congrFun ((act_s1 _ _).symm.trans (ez i)) ())
  rw [act_act, ← Matrix.one_mul (θ * c'), ← e₁, Matrix.mul_assoc, e₃, ← act_act, e, act_act _ c, ← e₂, act_act, ← Matrix.mul_assoc, e₁, Matrix.one_mul]
theorem length_map_diagonal_eq_sum [DecidableEq μ] (w : μ → k) : lg ((⊤ : M.Sub μ).map (diagonal w) : M.Sub μ) = ∑ i, lg ((⊤ : M.Sub Unit).map (s1 (w i)) : M.Sub Unit) := by
  rw [← length_pi₂]
  refine le_antisymm ((sub_length_mono ?_).trans (length_map_le₆ (sel k fun i => ((), i)) _)) ((sub_length_mono ?_).trans (length_map_le₆ (sel k Prod.snd) _))
  · rintro _ ⟨x, -, rfl⟩
    exact Sub.mem_map_selection_iff.2 ⟨fun p => w p.2 • x p.2, Sub.mem_pi.2 fun i => ⟨fun _ => x i, trivial, act_s1 _ _⟩, funext fun i => (act_diagonal_apply₂ _ _ i).symm⟩
  · intro y hy
    choose z _ ez using Sub.mem_pi.1 hy
    exact Sub.mem_map_selection_iff.2 ⟨_, ⟨fun i => z i (), trivial, rfl⟩, funext fun p =>
      (act_diagonal_apply₂ _ _ _).trans (congrFun ((act_s1 _ _).symm.trans (ez p.2)) ())⟩
def cr (θ : Matrix κ ι k) : ℕ := Nat.card (LinearMap.range θ.mulVecLin)
theorem matrixInvariant_mul_le [Finite k] (s : Matrix μ κ k) (t : Matrix κ ι k) : cr (s * t) ≤ cr s ∧ cr (s * t) ≤ cr t := by
  unfold cr
  rw [mulVecLin_mul, LinearMap.range_comp]
  exact ⟨Nat.card_mono (Set.toFinite _) LinearMap.map_le_range, Nat.card_image_le (Set.toFinite _)⟩
include hd in
theorem length_map_eq_log_card_range_div [Finite k] {c₀ : ℝ} (h : ∀ n ≤ d, lg ((⊤ : M.Sub Unit).map (s1 (π ^ n)) : M.Sub Unit) =
    Real.log (Nat.card (Set.range fun y : k => π ^ n * y)) / c₀) (θ : Matrix κ ι k) :
    lg ((⊤ : M.Sub ι).map θ : M.Sub κ) = Real.log (cr θ) / c₀ := by
  obtain ⟨n, a, a', c, c', hn, e₁, e₂, e₃⟩ := smith hd θ
  have e : θ = a * (diagonal (fun i => π ^ n i) * c) := by rw [← e₂, ← Matrix.mul_assoc, e₁, Matrix.one_mul]
  have l : ∀ {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (a : Matrix ν μ k) (s : Matrix μ κ k) (t : Matrix κ ι k),
      lg ((⊤ : M.Sub ι).map (a * (s * t)) : M.Sub ν) ≤ lg ((⊤ : M.Sub κ).map s : M.Sub μ) := fun a s t => by
    rw [← Sub.map_map, ← Sub.map_map]; exact (length_map_le₆ _ _).trans (sub_length_mono (Sub.map_mono _ le_top))
  have q := MumfordTateTateForms.T.card_range_unit_mul_diagonal_mul_unit 1 1 fun i => π ^ n i
  rw [Units.val_one, Matrix.one_mul, Matrix.mul_one] at q
  have l₁ := l a (diagonal fun i => π ^ n i) c
  have l₂ := l a' θ c'
  have r₁ := (matrixInvariant_mul_le a _).2.trans (matrixInvariant_mul_le (diagonal fun i => π ^ n i) c).1
  have r₂ := (matrixInvariant_mul_le a' _).2.trans (matrixInvariant_mul_le θ c').1
  rw [← e] at l₁ r₁
  rw [e₃] at l₂ r₂
  rw [le_antisymm l₁ l₂, le_antisymm r₁ r₂, length_map_diagonal_eq_sum, show cr _ = _ from q, Nat.cast_prod, Real.log_prod fun i _ =>
    Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨_, 0, rfl⟩, inferInstance⟩), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => h _ (hn i)
theorem pure_of_length_lower_bounds (z : π ^ d = 0) {U : M.Sub Unit} (h : ∀ n ≤ d, (d - n : ℝ) * lg U ≤ d * lg (U.map (s1 (π ^ n)) : M.Sub Unit)) (p : 0 < d) {n} (l : n ≤ d) :
    (⊤ : M.Sub Unit).map (s1 (π ^ n)) ⊓ U ≤ U.map (s1 (π ^ n)) ∧ d * lg (U.map (s1 (π ^ n)) : M.Sub Unit) = (d - n : ℝ) * lg U := by
  have a : U.map (s1 (π ^ n)) ≤ (⊤ : M.Sub Unit).map (s1 (π ^ n)) ⊓ U := le_inf (Sub.map_mono _ le_top) (by
    rintro _ ⟨x, hx, rfl⟩; rw [act_s1]; exact U.1.smul_mem _ hx)
  have c : (⊤ : M.Sub Unit).map (s1 (π ^ n)) ⊓ U ≤ U ⊓ Sub.comap (s1 (π ^ (d - n))) ⊥ := le_inf inf_le_right (inf_le_left.trans (by
    rintro _ ⟨x, -, rfl⟩
    change act _ _ _ = 0
    rw [act_s1, act_s1, smul_smul, ← pow_add, Nat.sub_add_cancel l, z, zero_smul]; rfl))
  have e := length_eq_map_add_ker (s1 (π ^ (d - n))) U
  have h₁ := h _ (Nat.sub_le d n)
  have h₂ := h n l
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  have a' := mul_le_mul_of_nonneg_left (sub_length_mono a) p'.le
  have c' := mul_le_mul_of_nonneg_left (sub_length_mono c) p'.le
  rw [Nat.cast_sub l] at h₁
  have e' := congrArg ((d : ℝ) * ·) e
  exact ⟨(ValLat.eq_of_le_of_val_le a (le_of_mul_le_mul_left (show (d : ℝ) * lg _ ≤ d * lg _ by linarith) p')).ge, by linarith⟩
end
section
variable {L O : Type} [Field L] [NumberField L] [CommRing O] {I : Ideal (𝓞 L)} (mx : I.IsMaximal) {ρ : 𝓞 L →+* O} (s : Function.Surjective ρ)
  {d : ℕ} (kr : ∀ a, ρ a = 0 ↔ a ∈ I ^ d) {a u : 𝓞 L} (aI : a ∈ I) (uI : u ∉ I) (h : ∀ x ∈ I, a ∣ u * x)
include mx kr in
omit [NumberField L] in
theorem unit_of {x} (n : x ∉ I) : IsUnit (ρ x) := by
  obtain ⟨y, c, hc, e⟩ := mx.exists_inv n
  have z : IsNilpotent (ρ c) := ⟨d, by rw [← map_pow, kr]; exact Ideal.pow_mem_pow hc d⟩
  have := z.isUnit_one_sub
  rw [← map_one ρ, ← map_sub, ← e, add_sub_cancel_right, map_mul] at this
  exact isUnit_of_mul_isUnit_right this
include mx kr uI h
omit [NumberField L] in
theorem dvd_of {n} {x} (hx : x ∈ I ^ n) : ρ a ^ n ∣ ρ x := by
  have : I.map ρ ≤ Ideal.span {ρ a} := Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_span_singleton.2 (by
    have := map_dvd ρ (h x hx)
    rwa [map_mul, (unit_of mx kr uI).dvd_mul_left] at this)
  have k := Ideal.pow_right_mono this n (Ideal.map_pow ρ I n ▸ Ideal.mem_map_of_mem ρ hx)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at k
include s aI
omit [NumberField L] in
theorem dec (x : O) : ∃ n ≤ d, ∃ u : Oˣ, x = u * ρ a ^ n := by
  have k : ∀ m, (∃ n ≤ m, ∃ u : Oˣ, x = u * ρ a ^ n) ∨ ρ a ^ m ∣ x := fun m => by
    induction m with
    | zero => exact .inr (by simp)
    | succ m ih =>
      rcases ih with ⟨n, l, e⟩ | ⟨y, e⟩
      · exact .inl ⟨n, l.trans m.le_succ, e⟩
      · obtain ⟨y, rfl⟩ := s y
        by_cases c : y ∈ I
        · refine .inr (e ▸ pow_succ (ρ a) m ▸ mul_dvd_mul_left _ ?_)
          simpa using dvd_of mx kr uI h (n := 1) (by rwa [pow_one])
        · exact .inl ⟨m, m.le_succ, (unit_of mx kr c).unit, e.trans (mul_comm _ _)⟩
  have z : ρ a ^ d = 0 := by rw [← map_pow, kr]; exact Ideal.pow_mem_pow aI d
  exact (k d).elim id fun e => ⟨d, le_rfl, 1, by rw [z, mul_zero]; rwa [z, zero_dvd_iff] at e⟩
theorem card_range_pow_mul_card_residue {n} (l : n ≤ d) : Nat.card (Set.range fun y : O => ρ a ^ n * y) * Nat.card (𝓞 L ⧸ I) ^ n = Nat.card O := by
  have e : (Ideal.span {ρ a ^ n}).toAddSubgroup.comap ρ.toAddMonoidHom = (I ^ n).toAddSubgroup := AddSubgroup.ext fun x =>
    ⟨fun hx => by
      obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 hx
      obtain ⟨y, rfl⟩ := s y
      have : x - a ^ n * y ∈ I ^ d := (kr _).1 (by rw [map_sub, map_mul, map_pow]; exact sub_eq_zero.2 e)
      simpa using add_mem (Ideal.pow_le_pow_right l this) (Ideal.mul_mem_right y _ (Ideal.pow_mem_pow aI n)),
    fun hx => Ideal.mem_span_singleton.2 (dvd_of mx kr uI h hx)⟩
  rw [← (Ideal.span {ρ a ^ n}).toAddSubgroup.card_mul_index, ← AddSubgroup.index_comap_of_surjective _ (f := ρ.toAddMonoidHom) s, e,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← map_pow Ideal.absNorm]
  congr 1
  exact congrArg (fun s : Set O => Nat.card s) (show Set.range _ = (Ideal.span {ρ a ^ n} : Set O) from
    Set.ext fun x => (exists_congr fun _ => eq_comm).trans Ideal.mem_span_singleton.symm)
end
end Ww

end JetModuleSystems
