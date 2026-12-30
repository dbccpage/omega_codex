import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.RigidExponentials
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen Filter Topology Chars
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν α Γ : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [Fintype ν] [DecidableEq ν] [Fintype α]
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {U X : Set (Chars G C)}

variable (p U) in
structure AffinoidBanachRing where
  R : Type
  [i₁ : NormedCommRing R] [i₂ : NormedAlgebra (PadicAlgCl p) R] [i₃ : NormOneClass R] [i₄ : IsUltrametricDist R] [i₅ : CompleteSpace R]
  up : C →+* R
  lin : IsLin p up
  cont : Continuous up
  ev : Chars G C → R →+* C
  ev_up : ∀ χ a, ev χ (up a) = a
  le : ∀ χ a, ‖ev χ a‖ ≤ ‖a‖
  ext : ∀ a b, (∀ χ ∈ U, ev χ a = ev χ b) → a = b
  approx : ∀ a, Approx U (ev · a)
  ψ : G →ₜ* Rˣ
  ev_ψ : ∀ χ ∈ U, ∀ g, ev χ (ψ g) = χ g
  [i₆ : NormedAlgebra C R]
  up_eq : algebraMap C R = up
  norm_le : ∀ a M, (∀ χ ∈ U, ‖ev χ a‖ ≤ M) → ‖a‖ ≤ M
  surj : ∀ f, Approx U f → ∃ a, ∀ χ ∈ U, ev χ a = f χ
attribute [instance] AffinoidBanachRing.i₁ AffinoidBanachRing.i₂ AffinoidBanachRing.i₃ AffinoidBanachRing.i₄ AffinoidBanachRing.i₅

theorem AffinoidBanachRing.lin_ev (B : AffinoidBanachRing p U) (χ) : IsLin p (B.ev χ) := fun a => by rw [← B.lin, B.ev_up]
theorem AffinoidBanachRing.hom_ev (B : AffinoidBanachRing p U) (χ) : IsHom p (B.ev χ) := (B.lin_ev χ).isHom (AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using B.le χ))

open BoundedContinuousFunction in
variable (p) in
theorem nonempty_banach_ring_of_affinoid (h : Affinoid U) (ne : U.Nonempty) : Nonempty (AffinoidBanachRing p U) := by
  obtain ⟨Y, _, _, _, j, r, rj, rfl⟩ : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : DiscreteTopology Y) (_ : Nonempty Y) (j : Y → Chars G C) (r : _ → Y),
      (∀ y, r (j y) = y) ∧ Set.range j = U :=
    have := ne.to_subtype
    ⟨U, ⊥, discreteTopology_bot _, this, Subtype.val, _, Function.leftInverse_invFun Subtype.val_injective, Subtype.range_val⟩
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra C (Y →ᵇ C), ∀ f, f ∈ A ↔ Approx (Set.range j) fun χ => f (r χ) :=
    ⟨{ carrier := {f | Approx (Set.range j) fun χ => f (r χ)}, add_mem' := Approx.add, mul_mem' := Approx.mul h, algebraMap_mem' := Approx.const }, fun _ => .rfl⟩
  have : CompleteSpace A := IsClosed.completeSpace_coe (s := (A : Set (Y →ᵇ C))) (hs := IsSeqClosed.isClosed fun x f m t => (hA f).2
    (UnifLim.of_tendsto (.of_forall fun n => ((hA _).1 (m n)).unif) ((tendsto_iff_tendstoUniformly.1 t).comp r).tendstoUniformlyOn).approx)
  have : IsUltrametricDist A := ⟨fun a b c => (dist_le (f := a.1) (g := c.1) (by positivity)).2 fun y =>
    (dist_triangle_max _ (b.1 y) _).trans (max_le_max (dist_coe_le_dist y) (dist_coe_le_dist y))⟩
  have (g : G) : ∃ a : A, ∀ y, a.1 y = j y g := (h.bdd g).elim fun M le =>
    ⟨⟨ofNormedAddCommGroupDiscrete (fun y => (j y g : C)) M fun y => le _ ⟨y, rfl⟩, (hA _).2 ((Approx.apply g).congr (by simp [rj]))⟩, fun _ => rfl⟩
  choose ψ hψ using this
  let f : G →* A := ⟨⟨ψ, by ext; simp [hψ]⟩, fun _ _ => by ext; simp [hψ]⟩
  have c : Continuous f := continuous_of_continuousAt_one f <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => (h.equi ε pos).mono fun g le =>
    (dist_le (f := (ψ g).1) (g := (ψ 1).1) pos.le).2 fun y => by simpa [hψ, dist_eq_norm] using le _ ⟨y, rfl⟩
  have : NormOneClass A := ⟨(norm_const_eq (α := Y) (1 : C)).trans norm_one⟩
  exact ⟨{
    R := A, i₂ := .restrictScalars _ C A, up := algebraMap C A, lin := fun _ => rfl, cont := continuous_algebraMap C A
    ev := fun χ => ⟨⟨⟨(·.1 (r χ)), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, ev_up := fun _ _ => rfl, le := fun _ a => a.1.norm_coe_le_norm _
    ext := fun a b e => by ext y; rw [← rj y]; exact e _ ⟨y, rfl⟩
    up_eq := rfl
    norm_le := fun a M le => (norm_le_of_nonempty (f := a.1)).2 fun y => by rw [← rj y]; exact le _ ⟨y, rfl⟩
    surj := fun F ap => (ap.unif.bdd h.unif).elim fun M le =>
      ⟨⟨ofNormedAddCommGroupDiscrete (fun y => F (j y)) M fun y => le _ ⟨y, rfl⟩, (hA _).2 (ap.congr (by simp [rj]))⟩, by
        rintro _ ⟨y, rfl⟩; exact congrArg (fun y => F (j y)) (rj y)⟩
    approx := fun a => (hA _).1 a.2, ψ := ⟨f.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩
    ev_ψ := by rintro _ ⟨y, rfl⟩ g; exact (hψ g _).trans (by rw [rj]) }⟩

variable (p) in
include p in
theorem log_div {g : G} (h : Recurrent g) : ∃ q : Chars G C → C, Hol q ∧ ∀ χ, q χ * (χ g - 1) = P.padicLogarithm (χ g : C) := by
  have := char0 p C
  refine ⟨fun χ => if (χ g : C) = 1 then 1 else P.padicLogarithm (χ g : C) / (χ g - 1), fun U hU => ?_, fun χ => ?_⟩
  swap
  · dsimp only; split_ifs with e
    exacts [by simp [e], div_mul_cancel₀ _ (sub_ne_zero.2 e)]
  have pp : 0 < (p : ℝ) := Nat.cast_pos.2 (NeZero.pos p)
  obtain ⟨m, hm, near⟩ := h _ (hU.equi _ (half_pos (inv_pos.2 pp)))
  refine (UnifLim.of_approx (p / ‖(m : C)‖) fun ε pos => ?_).approx
  obtain ⟨n, hn, le⟩ := h _ (hU.equi _ (lt_min pos (half_pos (inv_pos.2 pp))))
  have pw (i : ℕ) : Hol fun χ : Chars G C => (χ g : C) ^ i := Hol.pow (A := C) (Hol.apply g) i
  have H := Hol.mul (A := C) (Hol.const (n : C)⁻¹) (Hol.sum (.range n) fun i _ => pw i)
  refine ⟨_, (H U hU).unif, fun χ mem => ?_⟩
  replace le := le χ mem
  replace near := near χ mem
  have L := h.hasLog p χ
  simp only [map_pow, Units.val_pow_eq_pow_val, le_min_iff] at le near ⊢
  generalize (χ g : C) = a at le near L ⊢
  split_ifs with e
  · simp [e, hn]; positivity
  have half := half_lt_self (inv_pos.2 pp)
  have a1 := HasLog.norm_padicLog_eq₂ (near.trans_lt half)
  have a2 := HasLog.norm_padicLog_eq₂ (le.2.trans_lt half)
  have a3 := HasLog.norm_padicLog_sub_le (le.2.trans half.le)
  rw [L.padicLog_pow] at a1 a2 a3
  have m0 : (m : C) ≠ 0 := Nat.cast_ne_zero.2 hm
  have n0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e0 := sub_ne_zero.2 e
  have b : ‖P.padicLogarithm a‖ ≤ ‖a - 1‖ / ‖(m : C)‖ := by
    rw [le_div_iff₀' (by positivity), ← norm_mul, a1, ← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [L.norm_eq]))
  rw [geom_sum_eq e, show P.padicLogarithm a / (a - 1) - (n : C)⁻¹ * ((a ^ n - 1) / (a - 1)) = (n * P.padicLogarithm a - (a ^ n - 1)) / (n * (a - 1)) by field_simp,
    norm_div, norm_mul, div_le_iff₀ (by positivity)]
  calc _ ≤ p * (‖a ^ n - 1‖ * (‖(n : C)‖ * ‖P.padicLogarithm a‖)) := by rwa [← norm_mul, a2, ← sq]
    _ ≤ p * (ε * (‖(n : C)‖ * (‖a - 1‖ / ‖(m : C)‖))) := by gcongr; exact le.1
    _ = _ := by ring

variable (C) in
theorem unity (σ : Emb p K) : ∃ (s : Finset Kˣ) (h : s → Chars Kˣ C → C), (∀ u, Hol (h u)) ∧ ∀ ψ, ∑ u, h u ψ * (ψ u - 1) = wt ψ σ := by
  obtain ⟨c, n, e⟩ := exists_logForm_wt C univ_mem σ
  choose q hol hq using fun u : c.support => log_div (C := C) p (.of_norm p (n u u.2).2)
  refine ⟨_, fun u ψ => c u * q u ψ, fun u => (Hol.const _).mul (hol u), fun ψ => ?_⟩
  simp only [mul_assoc, hq, e]; exact c.support.sum_coe_sort fun u => c u * P.padicLogarithm (ψ u : C)

theorem glue {d : Chars G C → Γ → Matrix ν ν C} (hd : ∀ g i k, Hol (d · g i k)) {w : ν → ℤ} (inj : w.Injective) (tri : ∀ χ g i k, w i < w k → d χ g i k = 0)
    {L : ν → α → Chars G C → C} (hL : ∀ i a, Hol (L i a)) (γ : α → Γ) (one : ∀ χ ∈ X, ∀ i, ∑ a, L i a χ * d χ (γ a) i i = 1) (z : Chars G C → Γ → ν → C)
    (loc : ∀ U ⊆ X, Affinoid U → U.Nonempty → ∃ z' : Chars G C → Γ → ν → C, (∀ g i, Approx U (z' · g i)) ∧ ∀ χ ∈ U, ∃ v, ∀ g, z χ g = z' χ g + d χ g *ᵥ v) :
    ∃ e : Chars G C → Γ → ν → C, (∀ g i, An.HolOn X (e · g i)) ∧ (∀ χ ∉ X, e χ = 0) ∧ ∀ χ ∈ X, (∃ v, ∀ g, e χ g = z χ g + d χ g *ᵥ v) ∧
      ∀ i v, (∀ g, e χ g i = d χ g i i * v) → v = 0 := by
  let M (χ) : Matrix ν ν C := .of fun i k => ∑ a, L i a χ * d χ (γ a) i k
  let l (χ) (z : Γ → ν → C) (i) := ∑ a, L i a χ * z (γ a) i
  let π (χ) (z : Γ → ν → C) (g) := z g + d χ g *ᵥ -((M χ).adjugate *ᵥ l χ z)
  have det (χ) (m : χ ∈ X) : (M χ).det = 1 := by
    let _ := LinearOrder.lift' w inj
    rw [Matrix.det_of_lowerTriangular _ fun i k (h : w i < w k) => by simp [M, tri χ _ i k h]]; exact Finset.prod_eq_one fun i _ => one χ m i
  have add (χ z v) : l χ (fun g => z g + d χ g *ᵥ v) = l χ z + M χ *ᵥ v := by
    ext i; simp [l, M, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  have adj (i k) : Hol fun χ => (M χ).adjugate i k := by
    simp only [Matrix.adjugate_apply]
    refine Hol.det fun a b => ?_
    simp only [Matrix.updateRow_apply]; split_ifs
    exacts [.const _, .sum _ fun x _ => (hL a x).mul (hd _ a b)]
  refine ⟨fun χ => if χ ∈ X then π χ (z χ) else 0, fun g i U sub aff => ?_, fun _ h => if_neg h, fun χ m => ?_⟩
  · obtain rfl | ne := U.eq_empty_or_nonempty
    · exact fun _ _ => ⟨0, by simp⟩
    obtain ⟨y, hy, e⟩ := loc U sub aff ne
    have mul {f k : Chars G C → C} (h : Hol f) := (h U aff).unif.mul (g := k) aff.unif
    have : Approx U fun χ => π χ (y χ) g i := (hy g i).add <| UnifLim.approx <| .sum _ fun k _ => mul (hd g i k) <| .neg <| .sum _ fun j _ =>
      mul (adj k j) <| .sum _ fun a _ => mul (hL j a) (hy _ j).unif
    refine this.congr fun χ m => ?_
    obtain ⟨v, e⟩ := e χ m
    simp only [if_pos (sub m)]
    rw [funext e]
    simp only [π, add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_one, Matrix.adjugate_mul, det χ (sub m), one_smul, Matrix.one_mulVec, Matrix.mulVec_neg]
    exact congrFun (by abel) i
  simp only [if_pos m]
  refine ⟨⟨_, fun _ => rfl⟩, fun i v e => ?_⟩
  have : l χ (π χ (z χ)) = 0 := (add ..).trans (by simp [Matrix.mulVec_neg, Matrix.mul_adjugate, det χ m])
  simpa [l, e, ← mul_assoc, ← Finset.sum_mul, one χ m] using congrFun this i

end ArtinAllFields.EF.Companions₂.RigidExponentials
