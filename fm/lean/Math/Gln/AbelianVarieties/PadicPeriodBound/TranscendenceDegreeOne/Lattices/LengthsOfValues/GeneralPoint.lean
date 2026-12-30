import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallNorm.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankLemmas.LocalDependence

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP
namespace N
section
variable {R κ J Ω Ω' D : Type} [CommRing R] [Fintype κ] [Fintype J] [Fintype Ω] [Fintype Ω'] [Fintype D] {M : FiniteLengthSystem.{0} R}
def ev (κ : Type) (e : J → Matrix Ω' Ω R) : Matrix (κ × Ω') ((κ × J) × Ω) R := fun y z => if y.1 = z.1.1 then e z.1.2 y.2 z.2 else 0
abbrev vl (e : J → Matrix Ω' Ω R) (y : M.Sub (κ × J)) : M.Sub (κ × Ω') := (Sub.pi fun _ : Ω => y).map (ev κ e)
theorem act_ev {W : Type} [AddCommGroup W] [Module R W] (e : J → Matrix Ω' Ω R) (x : (κ × J) × Ω → W) (k q) :
    act W (ev κ e) x (k, q) = ∑ j, ∑ q', e j q q' • x ((k, j), q') := by
  simp only [act_apply, ev, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single k (fun _ _ h => by simp [h.symm]) (by simp)]; simp
theorem values_mul_le (e : J → Matrix Ω' Ω R) (θ : Matrix Ω D R) (y : M.Sub (κ × J)) : vl (fun j => e j * θ) y ≤ vl e y := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun z => ∑ d, θ z.2 d • x (z.1, d), Sub.mem_pi.2 fun q => ?_, funext fun ⟨k, q⟩ => ?_⟩
  · have := Submodule.sum_mem y.1 (t := Finset.univ) fun d _ => y.1.smul_mem (θ q d) (Sub.mem_pi.1 hx d)
    convert this using 1; ext i; simp
  · simp only [act_ev, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
theorem length_sup_le_sum {I : Type} (s : Finset I) (Y : I → M.Sub κ) : lg (s.sup Y) ≤ ∑ i ∈ s, lg (Y i) := by
  induction s using Finset.induction_on with
  | empty => simp [length_bot₂]
  | insert a s h l => rw [Finset.sup_insert, Finset.sum_insert h]; linarith [sub_length_sup_le (Y a) (s.sup Y)]
theorem length_value_blockDiagonal_le_sum {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)] (e : ∀ i, J → Matrix (Ω i) (Ω i) R) (y : M.Sub (κ × J)) :
    lg (vl (fun j => blockDiagonal' fun i => e i j) y) ≤ ∑ i, lg (vl (e i) y) := by
  refine (sub_length_mono ?_).trans ((length_sup_le_sum Finset.univ fun i => ((vl (e i) y).map (sel R fun z : κ × Ω i => (z.1, (⟨i, z.2⟩ : Σ i, Ω i)))ᵀ : M.Sub _)).trans
    (Finset.sum_le_sum fun i _ => length_map_le₆ _ _))
  rintro _ ⟨x, hx, rfl⟩
  have : act M.W (ev κ fun j => blockDiagonal' fun i => e i j) x = ∑ i, act M.W (sel R fun z : κ × Ω i => (z.1, (⟨i, z.2⟩ : Σ i, Ω i)))ᵀ
      (act M.W (ev κ (e i)) fun z => x (z.1, ⟨i, z.2⟩)) := funext fun ⟨k, i, q⟩ => by
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun _ _ h => by simp [act_apply, sel, h.symm]) (by simp), act_apply (t := _ᵀ),
      Finset.sum_eq_single (k, q) (fun ⟨_, _⟩ _ h => by simp [sel, show ¬(k = _ ∧ q = _) from fun a => h (Prod.ext a.1.symm a.2.symm)]) (by simp)]
    simp only [act_ev, transpose_apply, sel, if_true, one_smul, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i (fun _ _ h => by simp [blockDiagonal'_apply_ne _ _ _ h.symm]) (by simp)]; simp
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Finset.le_sup (f := fun i => ((vl (e i) y).map (sel R fun z : κ × Ω i => (z.1, (⟨i, z.2⟩ : Σ i, Ω i)))ᵀ : M.Sub _))
    (Finset.mem_univ i) ⟨_, ⟨_, Sub.mem_pi.2 fun q => Sub.mem_pi.1 hx ⟨i, q⟩, rfl⟩, rfl⟩
end
section
variable {K κ J Ω : Type} [Field K] [Infinite K] [Fintype κ] [Fintype J] [Fintype Ω] {M : FiniteLengthSystem.{0} K}
theorem core_K (e : J → Matrix Ω Ω K) (D : ℕ) (h : ∀ c : J → K, c ≠ 0 → D * card J ≤ (∑ j, c j • e j).rank) (y : M.Sub (κ × J)) :
    D * lg y ≤ lg (vl e y) := by
  obtain ⟨θ, hθ⟩ := MumfordTateTateForms.LU.loc_dep (K := K) (V := J × Fin D → K) (U := Matrix Ω (Fin D) K) (W := Ω → K)
    (LinearMap.mk₂ K (fun c θ q => ∑ j, ∑ d, (e j * θ) q d * c (j, d)) (by intros; ext; simp [mul_add, Finset.sum_add_distrib])
      (by intros; ext; simp [Finset.mul_sum, mul_left_comm]) (by intros; ext; simp [Matrix.mul_add, add_mul, Finset.sum_add_distrib])
      (by intros; ext; simp [Finset.mul_sum, mul_assoc])) fun c hc => by
    obtain ⟨⟨j, d⟩, n⟩ := Function.ne_iff.1 hc
    refine le_trans (by simp [mul_comm]) ((h (fun j => c (j, d)) (Function.ne_iff.2 ⟨j, n⟩)).trans (Submodule.finrank_mono ?_))
    rintro _ ⟨v, rfl⟩
    refine ⟨Matrix.of fun q d' => if d' = d then v q else 0, funext fun q => ?_⟩
    simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm]
  have i : Function.Injective (ev κ fun j => e j * θ).mulVecLin := (injective_iff_map_eq_zero _).2 fun x hx => funext fun ⟨⟨k, j⟩, d⟩ =>
    congrFun (hθ (fun z => x ((k, z.1), z.2)) (funext fun q => (act_ev (fun j => e j * θ) x k q).symm.trans (congrFun hx (k, q)))) (j, d)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 i)
  have l := length_map_le₆ (LinearMap.toMatrix' g) (vl (fun j => e j * θ) y)
  rw [Sub.map_map, show LinearMap.toMatrix' g * (ev κ fun j => e j * θ) = 1 from by
    rw [← LinearMap.toMatrix'_toLin' (ev κ _), ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply', hg, LinearMap.toMatrix'_id], Sub.map_one, length_pi₂] at l
  simpa using l.trans (sub_length_mono (values_mul_le e θ y))
end
variable {K : Type} [Field K] [NumberField K] {f : P2 K} {δ : ℕ}
abbrev mo {n δ : ℕ} (z : Fin n × Fin δ) : P2 K := .X false ^ (z.1 : ℕ) * .X true ^ (z.2 : ℕ)
theorem nrm (h : Crv f δ) : ∃ C : ℕ, ∀ (n t : ℕ) (c : (Fin n × Fin δ) × B K → ℤ), c ≠ 0 → (∀ z, |c z| ≤ 2 ^ t) → ∃ P : Polynomial ℤ,
    P ≠ 0 ∧ P.natDegree ≤ C * (n + 1) ∧ (∀ k, |P.coeff k| ≤ 2 ^ (C * (n + t + 1))) ∧ ∀ (R Ω : Type) [CommRing R] [Fintype Ω] [DecidableEq Ω]
      (ψ : P2 K →+* Matrix Ω Ω R) ρ x, OnF ψ f ρ x → ∃ G, (∑ z, c z • ρ (RingOfIntegers.basis K z.2) • ψ (mo z.1)) * G = Polynomial.aeval x P • 1 := by
  obtain ⟨C, hC⟩ := MumfordTateTateForms.LU.norm_small K (RingOfIntegers.basis K) f δ h.1 h.2.1 h.2.2
  refine ⟨C, fun n t c a b => ?_⟩
  obtain ⟨P, g, k, p, q, r, e⟩ := hC n t c a b
  refine ⟨P, p, q, r, fun R Ω _ _ _ ψ ρ x o => ⟨ψ g, ?_⟩⟩
  have := congrArg ψ e
  rw [map_add, map_mul, map_mul, o.1, zero_mul, add_zero, map_sum] at this
  simp only [map_zsmul, map_mul ψ _ (.C _), o.2.2, Matrix.mul_smul, Matrix.mul_one] at this
  rw [this, ← Algebra.algebraMap_eq_smul_one, ← Polynomial.aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← o.2.1]
  exact (Polynomial.aeval_algHom_apply ψ.toIntAlgHom _ _).symm
end N
open N
theorem lengths_of_values_general_point : GeneralPointLengthStatement := by
  intro K _ _ f δ h M κ _ n m y ε e0
  obtain ⟨C, hC⟩ := nrm h
  by_contra! bad
  have inf : {a : K | ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (ψ : P2 K →+* Matrix Ω Ω K), card Ω ≤ m ∧ OnF ψ f (algebraMap _ K) a ∧
      lg (valueOnModule ψ y) < card Ω * (lg y / (n * δ) - ε)}.Infinite := fun fi => let ⟨a, n, k⟩ := bad fi.toFinset; n (fi.mem_toFinset.2 k)
  set L := m * (C * (n + 1))
  obtain ⟨N, hN⟩ := exists_nat_gt (((L + n * δ) * (lg y / (n * δ))) / ε)
  obtain ⟨s, hs, cs⟩ := inf.exists_subset_card_eq N
  choose Ω fi de ψ cm on lt using fun a : s => hs a.2
  have y0 := sub_length_nonneg y
  have pos : ∀ a, 0 < card (Ω a) ∧ ε < lg y / (n * δ) := fun a => by
    have := (mul_pos_iff.1 ((sub_length_nonneg _).trans_lt (lt a))).resolve_right fun k => k.1.not_ge (Nat.cast_nonneg _)
    exact ⟨by exact_mod_cast this.1, by linarith [this.2]⟩
  set T := card (Σ a, Ω a) with hT
  have NT : N ≤ T := by rw [hT, card_sigma, ← cs, ← card_coe, card_eq_sum_ones]; exact Finset.sum_le_sum fun a _ => (pos a).1
  have k := core_K (fun j => blockDiagonal' fun a => ψ a (mo j)) ((T - L) / (n * δ)) (fun c hc => ?_) y
  · have b := (length_value_blockDiagonal_le_sum (fun a j => ψ a (mo j)) y).trans (Finset.sum_le_sum fun a _ => (lt a).le)
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← card_sigma, ← hT] at b
    rw [div_lt_iff₀ e0] at hN
    have NT' : (N : ℝ) * ε ≤ T * ε := by gcongr
    rcases Nat.eq_zero_or_pos (n * δ) with z | z
    · have : (n * δ : ℝ) = 0 := by exact_mod_cast z
      simp only [this, div_zero, mul_zero] at hN b
      linarith [(sub_length_nonneg _).trans b]
    have z' : (0 : ℝ) < n * δ := by exact_mod_cast z
    have d : (T : ℝ) ≤ ((T - L) / (n * δ) : ℕ) * (n * δ) + (L + n * δ) := by
      have := Nat.lt_div_mul_add (a := T - L) z
      exact_mod_cast (by omega : T ≤ (T - L) / (n * δ) * (n * δ) + (L + n * δ))
    have := mul_le_mul_of_nonneg_right d (div_nonneg y0 z'.le)
    rw [add_mul, mul_assoc, mul_div_cancel₀ _ z'.ne'] at this
    linarith [k.trans b]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) c
  choose w hw using hb
  let c' : (Fin n × Fin δ) × B K → ℤ := fun z => (RingOfIntegers.basis K).repr (w z.1) z.2
  have b0 : algebraMap _ K b.1 ≠ 0 := fun z => nonZeroDivisors.ne_zero b.2 (RingOfIntegers.coe_injective (z.trans (map_zero _).symm))
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (∑ z, |c' z|) (one_lt_two (α := ℤ))
  obtain ⟨P, p, q, -, r⟩ := hC n t c' (fun z => hc (funext fun j => by
    have : w j = 0 := (RingOfIntegers.basis K).repr.injective (by ext i; simpa using congrFun z (j, i))
    have u := hw j
    rw [this, map_zero, Algebra.smul_def] at u
    exact (mul_eq_zero.1 u.symm).resolve_left b0)) fun z => (Finset.single_le_sum (f := fun z => |c' z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)).trans ht.le
  clear hC bad inf
  choose G hG using fun a => r K (Ω a) (ψ a) _ _ (on a)
  have e : (∑ j, c j • blockDiagonal' fun a => ψ a (mo j)) * (algebraMap _ K b.1 • blockDiagonal' G) =
      diagonal fun z : Σ a, Ω a => Polynomial.aeval z.1.1 P := by
    have u : ∀ a, (∑ j, c j • ψ a (mo j)) * (algebraMap _ K b.1 • G a) = diagonal fun _ => Polynomial.aeval a.1 P := fun a => by
      rw [← smul_one_eq_diagonal, ← hG a, Matrix.mul_smul, ← Matrix.smul_mul, Finset.smul_sum]
      refine congrArg (· * G a) ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun j _ => ?_)).symm
      have : ∑ i, c' (j, i) • algebraMap _ K (RingOfIntegers.basis K i) = algebraMap _ K b.1 * c j := by
        rw [← Algebra.smul_def, ← hw, ← (RingOfIntegers.basis K).sum_repr (w j), map_sum]; simp only [map_zsmul, c']
      rw [smul_smul, ← this, Finset.sum_smul]; simp only [smul_assoc]
    rw [← blockDiagonal'_diagonal (fun (a : s) (_ : Ω a) => Polynomial.aeval a.1 P), ← funext u, blockDiagonal'_mul, ← blockDiagonal'_smul]
    refine congrArg₂ (· * ·) ?_ rfl
    ext ⟨a, q⟩ ⟨a', q'⟩
    by_cases i : a = a'
    · subst i; simp only [Matrix.sum_apply, Matrix.smul_apply, blockDiagonal'_apply_eq]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, blockDiagonal'_apply_ne _ _ _ i, _root_.smul_zero, Finset.sum_const_zero]
  refine le_trans ?_ (rank_mul_le_left _ (algebraMap _ K b.1 • blockDiagonal' G))
  rw [e, rank_diagonal, card_prod, Fintype.card_fin, Fintype.card_fin, card_subtype_compl]
  refine (Nat.div_mul_le_self _ _).trans (Nat.sub_le_sub_left ?_ _)
  rw [card_subtype]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := fun z : Σ a, Ω a => z.1.1) (t := (P.aroots K).toFinset) (fun z hz => ?_) m fun a _ => ?_).trans
    (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans q))))
  · exact Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨p, (Finset.mem_filter.1 hz).2⟩)
  · by_cases as : a ∈ s
    · refine le_trans (Finset.card_le_card (t := Finset.univ.image (Sigma.mk (β := Ω) ⟨a, as⟩)) ?_) (Finset.card_image_le.trans (cm _))
      rintro ⟨⟨a', _⟩, q⟩ hz
      obtain rfl : a' = a := (Finset.mem_filter.1 hz).2
      simp
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z _ k => as (by rw [← k]; exact z.1.2))]; exact m.zero_le

end TranscendenceDegreeOne.E
