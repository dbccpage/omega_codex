import Gln.GaussianModel.Cohomology.Complexes.Limit.SheafAsLimit

noncomputable section
namespace GaussianCohomology.ClassSpace
open Filter Topology Function RamanujanBound Variety Cut Cut.Limit

variable {k : Type} [Field k] (X : Variety k) [X.Projective]

theorem exists_norm_le_lim : ∃ C ≥ (0 : ℝ), ∀ {ι L : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
    [Ring L] [Algebra k L] [Norm L] [Neumann L] {U : Ultrafilter ι} {π : (∀ i, R i) →ₐ[k] L} [IsUltra U π] {x} {y : ClassSpace X L},
    Lim U π x y → ∀ c > C * ‖y‖, ∀ᶠ i in U, ‖x i‖ ≤ c := by
  let b := 0 + X.width + gap X + loss X
  obtain ⟨C, _, le⟩ := Limit.exists_norm_le X b
  choose D d tot using fun n : ℕ => Rep.exists_total_le ((n + b) • X.pol)
  have pos : 0 ≤ C * ∑ n ∈ .range (X.width + 2), D n := mul_nonneg ‹_› (Finset.sum_nonneg fun n _ => d n)
  refine ⟨_, pos, fun {ι L R _ _ _ _ _ _ _ _ U π _ x y} h c l => ?_⟩
  choose φ one e using fun i => exists_dual_vector'' ℝ (x i)
  replace one i z : ‖φ i z‖ ≤ ‖z‖ := by simpa using (φ i).le_of_opNorm_le (one i) z
  have ex (N : X.Rep L) (s : N.IsSheaf) : ∃ μ, ∀ E, Models π E N → Tendsto (fun i => φ i (E i).cl) U (𝓝 μ) := by
    obtain ⟨F, m, l⟩ := exists_models U (π := π) s
    obtain ⟨c, l⟩ := l.bounded
    obtain ⟨μ, -, t⟩ := (isCompact_closedBall (0 : ℝ) c).ultrafilter_le_nhds' (U.map fun i => φ i (F i).cl) (l.mono fun i l => mem_closedBall_zero_iff.2 ((one ..).trans l))
    exact ⟨μ, fun E n => Tendsto.congr_dist t (squeeze_zero (by simp) (fun i => by rw [dist_eq_norm, ← map_sub]; apply one) (m.near U n))⟩
  choose! μ t using ex
  obtain ⟨T, n, v⟩ := exists_lift (μ := μ) (fun K M N s a b c => by
    obtain ⟨F, m, -⟩ := exists_models U (π := π) b
    obtain ⟨E, G, p, q, e⟩ := m.exists_isExt U s a c
    exact tendsto_nhds_unique (t _ b _ m) (by simpa only [e, map_add] using (t _ a _ p).add (t _ c _ q))) pos fun N r => by
    have s := r.isSheaf X.ample_pol
    obtain ⟨E, P, e, -⟩ := exists_pure U (π := π) (b := 0) (r.cast (zero_smul ..).symm)
    refine (le_of_tendsto_of_tendsto' (t _ s _ (P.models e)).norm ((P.bdd.tendsto_esize U P.van).const_mul C) fun i => (one ..).trans (le (P.bdd.fin i))).trans ?_
    rw [mul_assoc, Finset.sum_mul]; gcongr with n
    rw [← Rep.dimH_of_good (P.reg _ le_add_self).1, e.dimH]
    exact (N.dimH_le_total ..).trans (tot n _ N s)
  refine (h.tendsto φ T one fun M s => ?_).congr e |>.eventually (ge_mem_nhds (((le_abs_self _).trans (n y)).trans_lt l))
  obtain ⟨b, r⟩ := (s.eventually X.ample_pol 0).exists
  obtain ⟨E, P, e, z⟩ := (Reg.of_regularFrom (r.cast (zero_add _))).exists_pure π
  simpa only [v _ (s.map π), fun i => (z i).2.trans (M.like_H.map _).cl.symm] using t _ (s.map π) E (P.models (e.trans (M.like_H.map π).symm))

theorem exists_family : ∃ C ≥ (0 : ℝ), ∀ {ι L : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
    [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) [IsUltra U π] (y : ClassSpace X L),
    ∃ x, Lim U π x y ∧ ∀ i, ‖x i‖ ≤ C * ‖y‖ := by
  obtain ⟨C, _, le⟩ := exists_norm_le_lim X
  refine ⟨C + 1, by positivity, fun {ι L R _ _ _ _ _ _ _ _} U π _ y => ?_⟩
  have trim (y : ClassSpace X L) : (∃ x, Lim U π x y) → ∃ x, Lim U π x y ∧ ∀ i, ‖x i‖ ≤ (C + 1) * ‖y‖ := fun ⟨x, h⟩ => by
    obtain rfl | n := eq_or_ne y 0
    · exact ⟨_, .zero, by simp⟩
    refine ⟨fun i => if ‖x i‖ ≤ (C + 1) * ‖y‖ then x i else 0, h.of_tendsto (tendsto_const_nhds.congr' ?_), fun i => ?_⟩
    · exact (le h ((C + 1) * ‖y‖) (by simpa [add_mul])).mono fun i l => by simp [l]
    · dsimp; split; assumption; rw [norm_zero]; positivity
  have near (n : ℕ) : ∃ z, (∃ x, Lim U π x z) ∧ ‖y - z‖ ≤ 2⁻¹ ^ n := by
    refine (Metric.mem_closure_iff.1 (mem_of_twist (A := ((Lim.graph U π X).map (.snd ..)).topologicalClosure) isClosed_closure X.ample_pol 0
      (fun E s => .of_forall fun n => subset_closure ?_) y) (2⁻¹ ^ n) (by positivity)).imp ?_
    · exact have ⟨_, _, l⟩ := exists_models U (π := π) (s.isSheaf.twist (n • X.pol)); ⟨(_, _), l, rfl⟩
    · rintro _ ⟨⟨p, l, rfl⟩, d⟩; exact ⟨⟨_, l⟩, dist_eq_norm y _ ▸ d.le⟩
  choose z lim d using near
  choose w l b using fun n => trim (z (n + 1) - z n) ⟨_, (lim _).choose_spec.sub (lim _).choose_spec⟩
  obtain ⟨a, h⟩ := lim 0
  let s i (n : ℕ) := a i + ∑ m ∈ .range n, w m i
  have step i n : dist (s i n) (s i (n + 1)) ≤ (C + 1) * (3 / 2) * 2⁻¹ ^ n := by
    rw [dist_eq_norm', add_sub_add_left_eq_sub, Finset.sum_range_succ_sub_sum]
    grw [b, norm_sub_le_norm_sub_add_norm_sub _ y, norm_sub_rev, d, d]; exact le_of_eq (by ring)
  choose x t using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (step i))
  refine trim y ⟨x, .closed ((C + 1) * 3) fun ε p => ?_⟩
  obtain ⟨n, e⟩ := exists_pow_lt_of_lt_one p (y := 2⁻¹) (by norm_num)
  refine ⟨(s · n), z n, by simpa only [Finset.sum_range_sub, add_sub_cancel] using h.add (.sum (s := .range n) fun m _ => l m), by nlinarith [d n], .of_forall fun i => ?_⟩
  grw [← dist_eq_norm', dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (step i) (t i), e]; exact le_of_eq (by ring)

variable {X} {ι L Λ : Type} {R S : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [∀ i, Ring (S i)] [∀ i, Algebra k (S i)] [∀ i, Norm (S i)] [∀ i, Neumann (S i)] [Ring L] [Algebra k L] [Norm L] [Neumann L] [Ring Λ] [Algebra k Λ]

theorem Lim.tendsto_sub {U : Ultrafilter ι} {π : (∀ i, R i) →ₐ[k] L} [IsUltra U π] {x x'} {y : ClassSpace X L} (h : Lim U π x y) (h' : Lim U π x' y) :
    Tendsto (fun i => ‖x i - x' i‖) U (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by simpa using (exists_norm_le_lim X).choose_spec.2 (h.sub h') ε (by simpa)

open Neumann.Ultra (alg)

theorem exists_ultra_factor (U : Ultrafilter ι) (φ : ∀ i, R i →ₐ[k] S i) (ψ : ∀ i, Λ →ₐ[k] S i) (h : ∀ r, ∃ a : ∀ i, R i, Tendsto (fun i => ‖ψ i r - φ i (a i)‖) U (𝓝 0)) :
    ∃ (Φ : _ →ₐ[k] _) (χ : Λ →ₐ[k] _), (∀ r, alg U k (fun i => φ i (r i)) = Φ (alg U k r)) ∧ ∀ r, alg U k (ψ · r) = Φ (χ r) := by
  let f := (alg U k).comp (AlgHom.pi fun i => (φ i).comp (Pi.evalAlgHom k R i))
  let p := (Neumann.Ultra.mk U).liftOfSurjective (Neumann.Ultra.mk_surjective U) ⟨f.toRingHom, fun r z => (Neumann.Ultra.mk_eq_mk U (x := fun i => φ i (r i)) (y := 0)).2
    (by simpa [Neumann.norm_map] using (Neumann.Ultra.mk_eq_mk U (y := 0)).1 (.trans z (map_zero _).symm)) |>.trans (map_zero _)⟩
  have e r : p (alg U k r) = f r := RingHom.liftOfRightInverse_comp_apply ..
  let Φ : _ →ₐ[k] _ := ⟨p, fun c => (congrArg p ((alg U k).commutes c).symm).trans ((e _).trans (f.commutes c))⟩
  have i : Injective Φ := (injective_iff_map_eq_zero _).2 fun x z => Neumann.eq_zero (by rw [← Neumann.norm_map Φ, z, Neumann.norm_zero])
  let χ := ((alg U k).comp (AlgHom.pi ψ)).codRestrict Φ.range fun r => have ⟨a, t⟩ := h r; ⟨alg U k a, (e a).trans ((Neumann.Ultra.mk_eq_mk U).2 t).symm⟩
  exact ⟨Φ, (AlgEquiv.ofInjective Φ i).symm.toAlgHom.comp χ, fun r => (e r).symm, fun r => congrArg Subtype.val ((AlgEquiv.ofInjective Φ i).apply_symm_apply (χ r)).symm⟩

theorem tendsto_map_sub [Norm Λ] [Neumann Λ] {l : Filter ι} (φ ψ : ∀ i, Λ →ₐ[k] R i) (h : ∀ r, Tendsto (fun i => ‖φ i r - ψ i r‖) l (𝓝 0)) (z : ClassSpace X Λ) :
    Tendsto (fun i => ‖map (φ i) z - map (ψ i) z‖) l (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun U le =>
  (Lim.const (U := U) (π := alg U k) φ ((alg U k).comp (AlgHom.pi ψ)) (fun r => (Neumann.Ultra.mk_eq_mk U).2 ((h r).mono_left le)) z).tendsto_sub (.const ψ _ (fun _ => rfl) z)

variable (X) in
theorem exists_round : ∃ C ≥ (0 : ℝ), ∀ {ι Λ : Type} {R S : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
    [∀ i, Ring (S i)] [∀ i, Algebra k (S i)] [∀ i, Norm (S i)] [∀ i, Neumann (S i)] [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] {l : Filter ι}
    (φ : ∀ i, R i →ₐ[k] S i) (ψ : ∀ i, Λ →ₐ[k] S i), (∀ r, ∃ a : ∀ i, R i, Tendsto (fun i => ‖ψ i r - φ i (a i)‖) l (𝓝 0)) →
    ∀ z : ClassSpace X Λ, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∃ x, ‖x‖ ≤ C * ‖z‖ ∧ ‖map (ψ i) z - map (φ i) x‖ ≤ ε := by
  obtain ⟨C, p, ex⟩ := exists_family X
  refine ⟨C, p, fun φ ψ h z ε e => mem_iff_ultrafilter.2 fun U le => ?_⟩
  obtain ⟨Φ, χ, a, b⟩ := exists_ultra_factor U φ ψ fun r => (h r).imp fun _ => (·.mono_left le)
  obtain ⟨x, l, n⟩ := ex U (alg U k) (map χ z)
  exact (((Lim.const ψ (Φ.comp χ) b z).tendsto_sub (map_map χ Φ z ▸ l.map φ Φ a)).eventually (ge_mem_nhds e)).mono fun i h => ⟨x i, by grw [n, norm_map_le], h⟩

end GaussianCohomology.ClassSpace
