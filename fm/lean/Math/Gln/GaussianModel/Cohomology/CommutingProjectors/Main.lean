import Gln.GaussianModel.Cohomology.CommutingProjectors.States
import Gln.GaussianModel.Cohomology.CommutingProjectors.Ultrapower
import Gln.GaussianModel.Cohomology.State.Imitation
import Gln.GaussianModel.Cohomology.Complexes.Limit.RegularRepresentations
import Gln.GaussianModel.Cohomology.Field.GaloisMean
import Gln.GaussianModel.Cohomology.Field.Closed
import Gln.GaussianModel.Cohomology.Motive.ScalarExtension
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Spin Filter Topology
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X : Variety k} [X.Projective] [X.IsSmooth] {c e : CorrespondenceSpace X X R} {ε η : ℝ}

section
variable {K S : Type} [Field K] [OpField S] [Algebra K S] {Y : Variety K} [Y.Projective] [Y.IsSmooth] {f : Map Y X} {σ : k →+* K}

theorem IsCov.of_imitates_change {c' : CorrespondenceSpace Y Y S} (h : IsCov c') (g : f.Ground σ) (φ : R →ₒ S) (s : ∀ a, φ (algebraMap k R a) = algebraMap K S (σ a))
    (e : ∀ G, c ⬝ G = c' ⬝ change (g.prodMap g) φ.toRingHom G) : IsCov c := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, _, d⟩ := exists_norm_le_change f
  refine ⟨C * D ^ 2, by positivity, fun G M q => ?_⟩
  rw [e, mul_assoc]
  refine h _ _ fun L _ _ ψ w l => ?_
  let _ := algebraAlong k (ψ.toOpHom.comp φ)
  let θ : R →ₒ[k] L := ⟨ψ.toOpHom.comp φ, fun _ => rfl⟩
  have t a : OpHom.id L (algebraMap k L a) = algebraMap K L (σ a) := (congrArg ψ (s a)).trans (ψ.commutes' _)
  obtain ⟨w, rfl⟩ := (bijective_change (g.changes (OpHom.id L).toRingHom t) Function.bijective_id).2 w
  have pM := q.nonneg
  rw [map_change ((g.prod g).changes φ.toRingHom s)]
  erw [← change_map ((g.prod g).changes (OpHom.id L).toRingHom t) θ.alg]
  rw [dot_box, ← change_app g g t, change_dot g t, ← dot_box]
  grw [q.le, d _ _ _ (g.changes (OpHom.id L).toRingHom t) Function.bijective_id w, l]; simp [mul_comm]

theorem IsCov.of_change (g : f.Ground σ) (φ : R →ₒ S) (s : ∀ a, φ (algebraMap k R a) = algebraMap K S (σ a))
    (h : IsCov (change (g.prodMap g) φ.toRingHom c)) : IsCov c := h.of_imitates_change g φ s fun _ => (change_dot (g.prod g) s ..).symm

end
variable [Infinite k] [IsHard (lin R)]

protected theorem IsCov.closure (h : IsCov c) : IsCov (ClassSpace.map (toClosure k R).alg c) := by
  obtain ⟨C, p, h⟩ := h
  refine ⟨C, p, fun G M s => ?_⟩
  rw [dot_comm, dot_def, ← chi_mean_mul, ← dot_def, dot_comm]
  refine h _ _ fun L _ _ φ w l => ?_
  obtain ⟨g, le⟩ := exists_mean_le G (dot (ClassSpace.map (toClosure k L).alg (w ⊠ w)) ∘L ClassSpace.map φ.closure.alg)
  rw [ContinuousLinearMap.comp_apply, ClassSpace.map_map, ← Emb.alg_comp, φ.closure_comp, Emb.alg_comp, ← ClassSpace.map_map, map_dot, dot_comm] at le
  exact le.trans (by simpa [dot_comm (_ ⊠ _)] using s _ (φ.closure.comp (galois k g)) _ ((norm_map_le (toClosure k L).alg w).trans l))

namespace Spin

theorem exists_imitates (X : Variety k) [X.Projective] [X.IsSmooth] [Saturated R] [Nontrivial (ClassSpace X R)] :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (W : Window X B) (l : List (ClassSpace X R)),
      ∀ e : CorrespondenceSpace X X R, IsProj e → (∀ y ∈ l, app e y = 0) → ∃ η > 0, Imitates W e η := by
  obtain ⟨_, _, _, long, -, H⟩ := exists_spins X
  obtain ⟨o, o', η, pos, H⟩ := H R
  obtain ⟨D, _, d⟩ := exists_norm_app_le X X
  refine ⟨_, _, _, inferInstance, long.window, [o, o'], fun e p z => ?_⟩
  obtain ⟨r, pos, le⟩ := exists_pos_mul_lt pos (D * ‖e‖)
  refine ⟨r * r, by positivity, fun L _ _ φ w l n s => ?_⟩
  replace z y (m : y ∈ [o, o']) : app (ClassSpace.map φ.alg e) (ClassSpace.map φ.alg y) = 0 := by rw [← map_app, z y m, map_zero]
  obtain ⟨ρ, reg, h⟩ := H L φ (r • app (ClassSpace.map φ.alg e) w) (by grw [norm_smul, d, l, norm_map_le, ← le]; simp [abs_of_pos pos, mul_comm])
    (by rw [← dot_def]; simp [app_dot, (p.map φ).symm, z]) n s
  refine ⟨ρ, ⟨reg, fun i j n => (h i j n).1⟩, fun G m q i n => ?_⟩
  obtain ⟨(c : Com _ _), h⟩ := h i.1 i.2 (by simpa using n)
  rw [dot_def, marginal, pairCl, both, dite_eq_left c, h G m, ← dot_def, ← q]
  simp only [dot_box, CorrespondenceSpace.map_comp, app_comp, app_dot (ClassSpace.map φ.alg e), (p.map φ).symm]
  simp [z, app_app (p.map φ), mul_assoc]

omit [Infinite k] [IsHard (lin R)] in
theorem ultraMk_eq_zero {x : ℕ → R} (h : ∀ᶠ n in hyperfilter ℕ, x n = 0) : ultraMk k R (hyperfilter ℕ) x = 0 :=
  norm_eq_zero.1 <| tendsto_nhds_unique ((isFieldProd_ultraPower _).tendsto x) (tendsto_nhds_of_eventually_eq (by simpa using h))

variable {B : Type} [Ring B] [Algebra k B] [Module.Finite k B] {W : Window X B}

theorem Imitates.exists_state (H : Imitates W e η) (pos : 0 < η) (h : Signed ε e) : ∃ μ > (0 : ℝ), ∃ ρ : ℕ → B →ₐ[k] Sat R, IsState W ρ ∧
    Pairwise fun i j => ClassSpace.map (toSat k R).alg e ⊚ marginal W ρ (i, j) ⊚ ClassSpace.map (toSat k R).alg e = (μ * ε) • ClassSpace.map (toSat k R).alg e := by
  obtain ⟨μ, pμ, H⟩ := H.exists_near pos h
  choose ρ s near using fun n : ℕ => H (n + 1) (1 / (n + 1)) (by positivity)
  let σ (i : ℕ) : B →ₐ[k] Sat R := (ultraMk k R _).comp (AlgHom.pi fun n => ρ n (.ofNat _ i))
  have ne {i j} (h : i ≠ j) : ∀ᶠ n in hyperfilter ℕ, Fin.ofNat (n + 1) i ≠ .ofNat _ j := Nat.hyperfilter_le_atTop <|
    (eventually_ge_atTop (max i j)).mono fun n l => by simp_all [Fin.ext_iff, Nat.mod_eq_of_lt]
  have com : Pairwise fun i j => Com (σ i) (σ j) := fun i j n a b => by
    change ultraMk k R _ _ * ultraMk k R _ _ = ultraMk k R _ _ * ultraMk k R _ _
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    exact ultraMk_eq_zero ((ne n).mono fun m n => sub_eq_zero.2 ((s m).com n a b))
  refine ⟨μ, pμ, σ, ⟨fun i => map_one (ultraMk k R (hyperfilter ℕ)) ▸ (W.lim_cl (hyperfilter ℕ) _ (fun n => (s n).regular _) fun _ => rfl).1, com⟩, fun i j n => ext_chi fun y => ?_⟩
  have lim := ((W.prod W).lim_cl (hyperfilter ℕ) (ultraMk k R (hyperfilter ℕ)) (t := 1) (σ := both (σ i) (σ j))
    (fun n => regular_both ((s n).regular (.ofNat _ i)) ((s n).regular (.ofNat _ j))) fun x => by
      induction x with
      | tmul a b =>
        rw [(com n).tmul]; change _ = ultraMk k R _ _ * ultraMk k R _ _
        rw [← sub_eq_zero, ← map_mul, ← map_sub]; exact ultraMk_eq_zero ((ne n).mono fun m n => sub_eq_zero.2 (Com.tmul ((s m).com n) a b))
      | add _ _ a b => simp only [map_add, ← a, ← b]; exact map_add ..).2
  rw [map_one] at lim
  replace lim := (lim_comp (lim_const e) (lim_comp lim (lim_const e))).of_tendsto (x' := fun _ => (μ * ε) • e) <|
    squeeze_zero' (by simp) ((ne n).mono fun m n => near m n) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨_, -, H⟩ := ClassSpace.exists_family (X.prod X)
  obtain ⟨x, l, -⟩ := H (hyperfilter ℕ) (ultraMk k R _) y
  simpa only [dot_def] using! tendsto_nhds_unique (lim_dot lim l) (lim_dot ((lim_const e).smul _) l)

omit [Infinite k] [IsHard (lin R)] in
theorem nontrivial (n : e ≠ 0) : Nontrivial (ClassSpace X R) := ⟨1, 0, fun h => n (by simpa using congr(e * pull (X.fst X) $h))⟩

omit [Infinite k] [IsHard (lin R)] in
theorem Signed.sat (h : Signed ε e) : Signed ε (ClassSpace.map (toSat k R).alg e) := ⟨h.toIsProj.map _, h.sign, by simpa using h.cov.sat⟩

theorem Signed.trace_nonneg (h : Signed ε e) : 0 ≤ trace e := by
  rw [← trace_map (toSat k R)]
  by_cases n : ClassSpace.map (toSat k R).alg e = 0; · rw [n, map_zero]
  have := nontrivial n
  obtain ⟨B, _, _, _, W, l, H⟩ := exists_imitates (R := Sat R) X
  refine h.sat.trace_nonneg_of l fun e h z => ?_
  obtain ⟨η, pos, H⟩ := H e h.toIsProj z
  simpa [dot_eq_trace, h.symm, h.idem] using H.nonneg pos h (G := e)

theorem Signed.eq_zero [Saturated R] [AlgClosed R] (h : Signed ε e) (z : ∀ x, app e x = 0) : e = 0 := by
  by_contra n
  have := nontrivial n
  obtain ⟨B, _, _, _, W, l, H⟩ := exists_imitates (R := R) X
  obtain ⟨η, pos, H⟩ := H e h.toIsProj fun _ _ => z _
  obtain ⟨μ, pμ, ρ, s, m⟩ := H.exists_state pos h
  have := s.trace_eq_zero h.sat.toIsProj h.sat.trace_nonneg (mul_ne_zero pμ.ne' (left_ne_zero_of_mul_eq_one h.sign)) m (app_sat z)
  obtain ⟨C, -, d⟩ := H.definite pos h
  rw [trace_map] at this
  simpa [dot_eq_trace, h.symm, h.idem, this, n] using d e

end Spin

theorem IsProj.trace_nonneg (p : IsProj e) (s : ε * ε = 1) (h : IsCov (ε • e)) : 0 ≤ trace e := Signed.trace_nonneg ⟨p, s, h⟩

theorem IsProj.exists_squares [AlgClosed R] (p : IsProj e) (s : ε * ε = 1) (h : IsCov (ε • e)) :
    ∃ (b : ℕ) (x : Fin b → ClassSpace X R), trace e = b ∧ (∀ i j, x i ⬝ x j = if i = j then ε else 0) ∧ e = ε • ∑ i, x i ⊠ x i :=
  Signed.lines_of ⟨p, s, h⟩ (fun _ h => h.trace_nonneg) fun _ h z => ClassSpace.map_injective _ (toSat k R) ((h.sat.eq_zero (app_sat z)).trans (map_zero _).symm)

end GaussianCohomology
