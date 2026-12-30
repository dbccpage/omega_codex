import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.DenseShear
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : Cover p K ι} {I : ι → Emb p K} {v : G.X}

namespace SimpleFractionDensity
open Filter Topology
variable {Ψ Φ Φ' : K → ℂ_[p]} (h : G.IsBase I v)

variable (G I v) in
noncomputable abbrev sf (Ψ : K → ℂ_[p]) : M p ι := G.frac I v Ψ ((Set.range I).indicator 1)

theorem simpleFraction_eq_frac : sf G I v Ψ = G.D.frac (fun i => G.q (I i)) (fun a : K => a • v) Ψ 1 1 := by
  rw [sf, Cover.frac]; congr 1
  · simp
  · exact Finset.prod_eq_one fun τ _ => by by_cases h : τ ∈ Set.range I <;> simp [h]
  · exact Finset.prod_eq_one fun τ h => by simp [show τ ∉ Set.range I by simpa using h]

include h

theorem ok (s : IsSchwartz Ψ) : G.FractionHypotheses I v Ψ ((Set.range I).indicator 1) := ⟨h, s, by simp, .inr fun τ h => by simp [h]⟩

theorem ok' (s : IsSchwartz Ψ) : G.D.FractionHypotheses (fun i => G.q (I i)) (fun a : K => a • v) Ψ 1 1 :=
  ⟨h.zeros, s.1, s.2, one_mem _, one_mem _, by simp⟩

theorem shear_simpleFraction_tmul (s : IsSchwartz Ψ) (t : IsSchwartz Φ) (t' : IsSchwartz Φ') (e : ∀ x z, Ψ x * Φ (x + z) = Ψ x * Φ' z) :
    shear G ((sf G I v Ψ).tmul (sf G I v Φ)) = (sf G I v Ψ).tmul (sf G I v Φ') := by
  have o := Disc.ReciprocityFractions.fractionHypotheses_prod (ok' h s) (ok' h t)
  have o' := Disc.ReciprocityFractions.fractionHypotheses_prod (ok' h s) (ok' h t')
  rw [simpleFraction_eq_frac, simpleFraction_eq_frac, simpleFraction_eq_frac, ← (ok' h s).frac_prod (ok' h t), ← (ok' h s).frac_prod (ok' h t')]
  simp only [Pi.one_apply, mul_one] at o o' ⊢
  set f : ι ⊕ ι → G.X × G.X → ℂ_[p] := Sum.elim (fun i => G.q (I i) ∘ Prod.fst) fun i => G.q (I i) ∘ Prod.snd
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) (G.X × G.X → ℂ_[p]) := .fromBlocks 1 0 1 1
  have hA : (fun i => f i ∘ fun x => (x.1, x.1 + x.2)) = A.mulVec f := by
    ext (i | i) x <;> simp [A, f, Matrix.fromBlocks_mulVec, G.q_add]
  have z : (G.D.prod G.D).IsZeros (fun i => f i ∘ fun x => (x.1, x.1 + x.2)) (Prod.map (fun a : K => a • v) fun a : K => a • v) :=
    ⟨fun i => (isAdic_shear G).1.comp_mem (o.zeros.mem i), by rintro (i | i) a <;> simp [f, G.q_add, h.zeros.zero],
      o.zeros.inj, o.zeros.cont, o.zeros.proper, fun ρ l U hU k => o.zeros.near ρ l U hU <| by
        rintro (i | i)
        · exact k (.inl i)
        · simpa [f, G.q_add, Function.comp_def] using (k (.inr i)).sub (k (.inl i))⟩
  have := o.pull_frac (v' := Prod.map (fun a : K => a • v) fun a : K => a • v) (s := fun x => (x.1, x.1 + x.2)) (isAdic_shear G)
    (by ext <;> simp [add_smul])
  rw [hA] at this z
  simp only [Function.comp_def, e] at this
  have o2 := Disc.FractionHypotheses.mk z o'.smooth o'.compact o'.num o'.den o'.ne
  refine (this o2).trans (o'.frac_congr ?_ o2 (by simp [A]))
  rintro (i | i) (j | j) <;> by_cases e : i = j <;> simp [A, e]

def simple : Submodule ℂ_[p] (M p ι) where
  carrier := {α | ∃ Ψ, IsSchwartz Ψ ∧ sf G I v Ψ = α}
  zero_mem' := ⟨_, LF.isSchwartz_smul 0 LF.isSchwartz_zero, ((ok h LF.isSchwartz_zero).frac_smul 0).trans (zero_smul _ _)⟩
  add_mem' := by rintro _ _ ⟨Ψ, s, rfl⟩ ⟨Φ, t, rfl⟩; exact ⟨_, LF.isSchwartz_add s t, (ok h s).frac_add (ok h t)⟩
  smul_mem' := by rintro c _ ⟨Ψ, s, rfl⟩; exact ⟨_, LF.isSchwartz_smul c s, (ok h s).frac_smul c⟩

theorem isDelta (t : IsSchwartz Φ) (e : ∀ x z, Φ x * Φ (x + z) = Φ x * Φ z) (c : ℂ_[p]) : IsDelta G (simple h) (c • sf G I v Φ) := by
  rw [← (ok h t).frac_smul]
  replace t := LF.isSchwartz_smul c t
  refine ⟨shear_simpleFraction_tmul h t t t fun x z => by simp only [Pi.smul_apply, smul_mul_smul_comm, e], ?_⟩
  generalize c • Φ = Φ at t
  rintro _ ⟨Ψ, s, rfl⟩
  obtain ⟨d, d0, hd⟩ := LF.isSchwartz_uniformly_locally_constant t
  obtain ⟨r, ⟨B, -, e⟩, r0, r1⟩ := ((LF.exists_sum s).and (Ioo_mem_nhdsGT d0)).exists
  set N := Submodule.span ℂ_[p] {α | α ∈ simple h ∧ ∃ β, shear G (α.tmul (sf G I v Φ)) = α.tmul β}
  have k (c : ℂ_[p]) (b : K) : IsSchwartz (c • LF.ind p b r) ∧ sf G I v (c • LF.ind p b r) ∈ N := by
    have s := LF.isSchwartz_smul c (LF.isSchwartz_indicator_ball b r0)
    refine ⟨s, Submodule.subset_span ⟨⟨_, s, rfl⟩, _, shear_simpleFraction_tmul h s t (LF.isSchwartz_comp_homeomorph t (.addLeft b)) fun x z => ?_⟩⟩
    by_cases l : ‖x - b‖ ≤ r
    · exact congrArg _ (hd _ (b + z) (by simpa using l.trans_lt r1))
    · simp [LF.ind_apply, l]
  rw [e]
  exact (Finset.sum_induction _ (fun Ψ => IsSchwartz Ψ ∧ sf G I v Ψ ∈ N) (fun _ _ a b => ⟨LF.isSchwartz_add a.1 b.1, by
    rw [sf, (ok h a.1).frac_add (ok h b.1)]; exact add_mem a.2 b.2⟩) (by simpa using k 0 0) fun b _ => k _ b).2

theorem simpleFraction_ne_zero (s : IsSchwartz Ψ) {a : K} (ha : Ψ a ≠ 0) : sf G I v Ψ ≠ 0 := by
  rw [simpleFraction_eq_frac, ← (ok' h s).rationalFractionSymbol_eq (g := 1) (by simp)]
  exact Disc.RF.ne_zero ⟨h.zeros, s.1, s.2, one_mem _⟩ ha one_ne_zero

theorem nonempty : Nonempty ι := not_isEmpty_iff.1 fun _ => zero_ne_one (h.zeros.inj (G.D.inj (Subsingleton.elim _ _)))

theorem dense_simple : Dense (simple h : Set (M p ι)) := by
  have := nonempty h
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have s := LF.isSchwartz_indicator_ball (p := p) (0 : K) one_pos
  have ne := simpleFraction_ne_zero h s (a := 0) (by simp [LF.ind_apply])
  obtain ⟨c, hc⟩ : ∃ c : ℂ_[p], ‖c‖ = ‖sf G I v (LF.ind p 0 1)‖ := ⟨_, (exists_max _).choose_spec⟩
  refine dense (G := G) ?_ ((simple h).smul_mem c⁻¹ ⟨_, s, rfl⟩) (by simp [norm_smul, hc, ne]) fun a a0 => ?_
  · rintro a a0 _ ⟨Ψ, s, rfl⟩
    rw [(ok h s).act_frac a0]; exact Submodule.smul_mem _ _ ⟨_, LF.isSchwartz_dilate s a0, rfl⟩
  · rw [map_smul, (ok h s).act_frac a0, smul_smul]
    refine isDelta h (LF.isSchwartz_dilate s a0) (fun x z => ?_) _
    rw [mul_add]; generalize a * x = x, a * z = z
    by_cases l : ‖x‖ ≤ 1
    · simp [LF.ind_apply, show ‖x + z‖ ≤ 1 ↔ ‖z‖ ≤ 1 from ⟨fun k => by simpa using Symb.ultra_sub k l, Symb.ultra l⟩]
    · simp [LF.ind_apply, l]

end SimpleFractionDensity

open SimpleFractionDensity in
theorem Cover.IsBase.dense (h : G.IsBase I v) :
    Dense {α | ∃ Ψ, IsSchwartz Ψ ∧ Ψ 0 = 0 ∧ α = G.frac I v Ψ ((Set.range I).indicator 1)} := by
  refine dense_closure.1 ((dense_simple h).mono ?_)
  rintro _ ⟨Ψ, s, rfl⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨i⟩ := SimpleFractionDensity.nonempty h
  have c : Continuous (algChar ((Set.range I).indicator 1)) := continuous_finsetProd _ fun τ _ =>
    τ.toLinearMap.continuous_of_finiteDimensional.zpow₀ _ fun _ => .inr (Set.indicator_nonneg (by simp) _)
  have z : algChar ((Set.range I).indicator 1) 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ (I i)) (by simp)
  have := Module.punctured_nhds_neBot ℚ_[p] K 0
  obtain ⟨a, ha, a0 : a ≠ 0⟩ := (((((c.tendsto 0).norm.mul_const ‖sf G I v Ψ‖).eventually_lt_const (u := ε)
    (by simpa [z])).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have t := LF.isSchwartz_dilate s a0
  refine ⟨_, ⟨_, LF.isSchwartz_add s (LF.isSchwartz_smul (-1) t), by simp, rfl⟩, ?_⟩
  rw [(ok h s).frac_add (ok h (LF.isSchwartz_smul _ t)), (ok h t).frac_smul, ← (eq_inv_smul_iff₀ (LF.algChar_ne _ a0)).1 ((ok h s).act_frac a0)]
  simpa [norm_smul, G.norm_act a0] using ha

end ArtinSoluble.C.Rec
