import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.WideFrames

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Diagonal Diagonal.Seeds
open Diagonal.LatticeTranslates (spanned_le mem_spanned)
open Wide (AreScalars acting)

variable {P E : Type} [Divisors P] [AddCommGroup E] {d : ℕ} {X : Summit.Model P d} {h : (Summit.convex P).Convex} (μ : Torus E X) {g : Deg h} {θ : ℝ}

abbrev monomial (φ : E) : X.self.Ring := Transport.fixed X.self (μ.x φ)

theorem monomial_spec (φ) : monomial μ φ ∈ Subring.center _ ∧ monomial μ φ ∈ X.self.all.sec (-μ.ord φ) ∧ X.self.embed (μ.x φ) ∈ Diagonal.secs X (-μ.ord φ) := by
  obtain ⟨n, v, a, b⟩ := μ.chart φ
  exact ⟨(μ.isMonomial_ring X.self φ).1, (μ.isMonomial_ring X.self φ).2, by rw [← a, ← b]; exact Cone.monomial_mem v⟩

theorem termwise_fixed (c : X.F) : termwise X (X.self.embed c) = mk₃ fun _ => X.self.embed c :=
  ((wild_mk fun _ => c).symm.trans ((congrArg _ (raise_mk fun _ => c).symm).trans (wild_raise _))).symm

variable {μ} [Module ℚ E] [NeZero d] {Ω : Submodule ℚ E}

theorem exists_split (poly : μ.IsPolytope g Ω) (up : 0 ≤ g.1) (pos : 0 < θ) : ∃ S ⊆ monomial μ '' Ω, AreScalars S g ∧
    ∀ ⦃A : Native X⦄ (L : A.Limit) (V : A.Sub) ⦃D⦄, IsConvex (D - θ • h.1) → L.hull V (D + g.1) ≤ L.hull (⨆ s ∈ S, V.map (acting A s)) D := by
  obtain ⟨ι, _, _, φ, eq⟩ := poly
  have c0 : (0 : ℝ) < Fintype.card ι * (1 + d) := by positivity
  obtain ⟨N, z, dom⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos pos c0)).eventually
    ((Transport.IsAmple.polar (A := X.self.all.rich h)).eventually g))).exists
  have z' : (0 : ℝ) < N := mod_cast z
  let W i : P → ℝ := -μ.ord ((N : ℚ)⁻¹ • (φ i).1)
  have sup : Finset.univ.sup' Finset.univ_nonempty W = (N : ℝ)⁻¹ • g.1 := by ext p; simp [W, ← eq, map_rat_smul, Rat.smul_def, Finset.mul₀_sup' (inv_pos.2 z').le]
  let ψ (f : Fin N → ι) : E := ∑ k, (N : ℚ)⁻¹ • (φ (f k)).1
  have deg f : ∑ k, W (f k) = -μ.ord (ψ f) := by simp [W, ψ]
  have one : monomial μ 0 = 1 := by
    unfold monomial Transport.fixed; rw [AddChar.map_zero_eq_one, map_one, map_one]; rfl
  refine ⟨insert 1 (.range (monomial μ <| ψ ·)), Set.insert_subset ⟨0, Ω.zero_mem, one⟩ (Set.range_subset_iff.2 fun f => ⟨_, Ω.sum_mem fun _ _ => Ω.smul_mem _ (φ _).2, rfl⟩),
    ⟨(Set.finite_range _).insert _, .inl rfl, Set.insert_subset (Wide.one_scalars up) (Set.range_subset_iff.2 fun f =>
      ⟨(monomial_spec μ _).1, Diagonal.LatticeTranslates.sec_le (F := X.self.all) ?_ (monomial_spec μ _).2.1⟩), up⟩, fun A L V D room => spanned_le fun s m v k => ?_⟩
  · refine (deg f).ge.trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (Finset.le_sup' W (Finset.mem_univ (f k))).trans sup.le).trans_eq ?_)
    rw [Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne']
  have steps := Cone.skoda_steps (X := X) (D := D) (V := W) (fun _ => Divisors.unit_mem (neg_mem (μ.unit _))) N
  simp only [sup, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne'] at steps
  have less : IsConvex ((N * (θ / (Fintype.card ι * (1 + d)))) • h.1 - g.1) := dom.2
  obtain ⟨t, rfl⟩ := Cone.exists_parts (steps ((congrArg IsConvex (by push_cast; match_scalars <;> field_simp <;> ring)).mp
    (Divisors.add_mem room (Divisors.smul_mem (div_pos c0 z').le less))) m)
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun f _ => ?_
  have a : t f * termwise X (X.self.embed (μ.x (-ψ f))) ∈ X.self.wide.sec D :=
    Fibres.Finer.sec_congr (F := X.self.wide) (X.self.wide.mul (t f).2 (monomial_spec μ (-ψ f)).2.2) (by simp [deg])
  have b : L.w (termwise X (X.self.embed (μ.x (ψ f)))) v ∈ L.lim (⨆ s ∈ insert 1 (Set.range (monomial μ <| ψ ·)), V.map (acting A s)) := by
    rw [termwise_fixed]
    exact L.mono (le_iSup₂_of_le (monomial μ (ψ f)) (.inr ⟨f, rfl⟩) le_rfl) ((L.map (X.self.embed (μ.x (ψ f))) V).le ⟨v, k, rfl⟩)
  convert mem_spanned (w := L.w) a b using 1
  rw [← Module.End.mul_apply, ← map_mul, mul_assoc]
  simp only [← map_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, map_one, mul_one]

end FormsAsCovers.Summit.Far.Double
