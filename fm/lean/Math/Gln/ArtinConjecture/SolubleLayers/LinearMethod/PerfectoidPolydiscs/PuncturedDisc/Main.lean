import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.Inflation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.TowerFrame
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SecondCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open Loc Blk
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F) {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
  {δ : Kˣ →ₜ* Rˣ} (hp : p ≠ 2)

theorem isFrame : IsFrame Λ (frame Λ hp) := fun σ τ => by
  show fontaineMap ((raw Λ hp).pt σ • Λ.per τ τ • (raw Λ hp).l τ) = _
  rw [smul_comm, map_smul, ← Frame.per, raw_per_eq]; rfl

include hp
theorem exists_killsH2 (x : R →A[ℂ_[p]] ℂ_[p]) {η} (h : Spec x.toRingHom δ η) (o : AvoidsH2Collisions η) : ∃ g, x g ≠ 0 ∧ Fn.KillsH2 Λ δ g :=
  have := unramifiedQuadratic_le_iff_hasQuad.1 F.le
  (exists_kills_two hp h (x.1.restrictScalars (PadicAlgCl p)).commutes o).imp fun _ => And.imp_right killsH2

variable (R) in
theorem isRegular_ell (σ) : IsRegular (Fn.ell Λ R σ) := isLeftRegular_iff_isRegular.1 fun a b e =>
  toPer_inj (((raw Λ hp).isClosedEmbedding_mul hp σ).injective (by simpa only [map_mul, toPer_ell Λ hp] using congrArg toPer e))

variable {η : Kˣ →ₜ* Rˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {w : Emb p K → ℕ} (sh : Shift w δ η) (pos : ∀ τ, 0 < w τ) (lc : IsLocallyConstant ϑ)
  (un : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (η u : R) = algebraMap ℂ_[p] R (ϑ u))

omit hp in
theorem near_unit : ∀ᶠ u : Kˣ in 𝓝 1, ‖(u : K)‖ = 1 :=
  (Metric.tendsto_nhds.1 (Units.continuous_val.tendsto 1) 1 one_pos).mono fun u h =>
    (C.Rec.LF.norm_eq_of_near (x := 1) (y := u.1.1) (by rw [norm_one, ← dist_eq_norm']; exact h)).trans norm_one

include lc un
theorem exists_values {N : ℕ} (N0 : 0 < N) (r : Emb p K → R) : ∃ (g : Fn Λ R) (c : Kˣ → Fn Λ R), Continuous c ∧
    (∀ u, (∏ τ, Fn.ell Λ R τ ^ N) * c u = Fn.tw η u g - g) ∧
    ∀ σ (u : Kˣ), ‖(u : K)‖ = 1 → (fun y => Fn.ev y g - η u⁻¹ * r σ) =O[toward Λ (u • Λ.t σ)] fun y => Λ.l σ y ^ N := by
  choose e e1 e2 using fun σ => exists_step Λ σ lc N0
  have this (σ) := exists_spread (raw Λ hp) hp (σ := σ) (N := N) (η := η) (x := r σ • io Λ R (e σ)) fun v d => by
    have := dvd_smul_of_dvd (r σ) (map_dvd (io Λ R) (e1 σ _ (deg_eq_zero.1 d)))
    rwa [map_pow, ← raw_ell_eq_io Λ hp, map_sub, periodEval_smul, ← un _ (deg_eq_zero.1 d), ← weil_smul_periodEval, ← characterTwist_apply, smul_sub, ← map_smul] at this
  choose s s1 s2 using this
  obtain ⟨G, hG⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun σ => .span {(raw Λ hp).ell R σ ^ N})
    (fun σ _ h => (Ideal.isCoprime_span_singleton_iff _ _).2 ((raw Λ hp).isCoprime_ell hp σ h).pow) s
  simp only [Ideal.mem_span_singleton] at hG
  obtain ⟨δ, sh⟩ := BlockBundleRank.exists_up η fun _ => N
  obtain ⟨z, z1, z2⟩ := exists_quot (raw Λ hp) hp sh fun σ v => dvd_cob _ (s2 σ v) (hG σ)
  obtain ⟨x, c, hc⟩ := exists_infl Λ δ z1
  obtain ⟨g, g1, g2⟩ := exists_of_cob (δ := η) (fun u => (∏ τ, Fn.ell Λ R τ ^ N) * c.1 u) (G + (∏ τ, (raw Λ hp).ell R τ ^ N) * x) fun v => by
    simp only [map_mul, map_prod, map_pow, toPer_ell Λ hp, hc, mul_add, z2, map_add, tp_prod_ell_pow_mul_of_shift _ sh]; ring
  refine ⟨g, c, c.2.1, g2, fun σ u u1 => ?_⟩
  have d := map_dvd (Per.res (.pure (deg ((raw Λ hp).pt σ))))
    ((hG σ).add ((Finset.dvd_prod_of_mem (fun τ => (raw Λ hp).ell R τ ^ N) (Finset.mem_univ σ)).mul_right x))
  rw [map_pow, ← mem_van] at d
  refine ((isBigO_van Λ hp (σ := σ) (N := N) (sub_mem (toPer_mem g) (Subalgebra.smul_mem _ (periodEval_mem_invariants (e σ)) (r σ)))
    (by convert add_mem d (s1 σ) using 1; rw [g1]; ring) u1).add
    ((((algebraMapCLM ℂ_[p] R).isBigO_comp _ _).trans (e2 σ u u1)).const_mul_left (r σ))).congr_left fun y => ?_
  rw [un _ (by rw [Units.val_inv_eq_inv_val, norm_inv, u1, inv_one])]
  simp; ring

include sh
omit hp in
theorem wt_eq (σ) : wt δ σ = w σ := by
  rw [sh.wt_eq, wt_of_smooth ((near_unit.and (lc.eventually_eq 1)).mono fun u h => Units.ext (by simp [un u h.1, h.2])), zero_add]

include pos
theorem exists_basis (ram : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ ϑ u ≠ 1) : Off δ ∧ ∃ b : Module.Basis (Emb p K) R (H δ), ⇑b = (frame Λ hp).exp δ := by
  have := unramifiedQuadratic_le_iff_hasQuad.1 F.le
  have key (m) : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ IsUnit ((δ u : R) - algebraMap _ R (mono m u)) := by
    obtain ⟨u, u1, h⟩ : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ ϑ u ≠ BlockBundleRank.X ℂ_[p] (m - fun σ => (w σ : ℤ)) u := by
      generalize m - _ = m
      by_contra! h
      obtain rfl : m = 0 := funext fun σ => by
        simpa [BlockBundleRank.wt_X] using wt_of_smooth (δ := BlockBundleRank.X ℂ_[p] m) ((near_unit.and (lc.eventually_eq 1)).mono fun u k => by simp [← h u k.1, k.2]) σ
      obtain ⟨u, a, b⟩ := ram
      exact b (Units.ext (by simp [h u a, BlockBundleRank.X_val, mono]))
    refine ⟨u, u1, ?_⟩
    rw [BlockBundleRank.shift_iff.1 sh, BlockBundleRank.mul_val, un u u1, BlockBundleRank.X_val]
    simp only [IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] R]
    rw [← BlockBundleRank.X_val, ← BlockBundleRank.X_val, ← map_mul, ← map_sub]
    exact (sub_ne_zero.2 fun e => h (by rw [BlockBundleRank.X_sub]; exact eq_div_of_mul_eq' (Units.ext e))).isUnit.map _
  choose u u1 h using key
  have a (m) : Avoids δ (mono m) := .of_isUnit (h m)
  have b : AvoidsH2Collisions δ := fun m _ => .of_isUnit (u := u m) (by rw [Pi.mul_apply, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_eq_zero.2 (u1 m)]; simpa using h m)
  exact ⟨⟨fun m _ => a m, b⟩, Frame.exists_basis_exp (hp := hp) (F := frame Λ hp) (fun σ => ⟨_, pos σ, wt_eq sh lc un σ⟩) b a⟩

theorem cls_eq_sum {g : Fn Λ R} {z : weil K → Unit → Per p R} (h : ∀ v, (∏ σ, (raw Λ hp).ell R σ ^ w σ) * z v () = tp η v (toPer g) - toPer g) :
    cls _ z = ∑ σ, ((∏ τ, Λ.per σ τ ^ w τ) • Fn.ev ⟨_, t_ne Λ σ⟩ g) • (frame Λ hp).exp δ σ := by
  rw [cls_quot _ hp sh pos (wt_eq sh lc un) h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := (raw Λ hp).exp_change hp (frame Λ hp) (c := Λ.per σ σ) (w := 1) rfl (mul_one _).symm (wt_eq sh lc un σ)
  simp only [map_one, Units.val_one, mul_one, one_smul] at this
  rw [← this, smul_smul, evalAtZero_eq_val_of_mem_invariants Λ hp (toPer_mem g), val_toPer, mul_assoc, ← map_pow, ← map_mul, scalarMap_eq_algebraMap, mul_comm, ← Algebra.smul_def,
    Fintype.prod_eq_prod_compl_mul σ, ← Finset.prod_inv_distrib]
  congr 3
  exact Finset.prod_congr rfl fun τ h => by rw [raw_per_eq, Legs.per, if_neg (by simpa using h), inv_pow]

theorem exists_normal (ram : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ ϑ u ≠ 1) (N : ℕ) (b : Fn.Z1 Λ δ) : ∃ (h g : Fn Λ R) (c : Kˣ → Fn Λ R) (r : Emb p K → R), Continuous c ∧
    (∀ u, (∏ τ, Fn.ell Λ R τ ^ w τ) * (b.1 u - (Fn.tw δ u h - h)) = Fn.tw η u g - g) ∧ (∀ u, Fn.tw η u g - g = (∏ τ, Fn.ell Λ R τ) ^ N * c u) ∧
    (∀ σ (u : Kˣ), ‖(u : K)‖ = 1 → (fun y => Fn.ev y g - η u⁻¹ * r σ) =O[toward Λ (u • Λ.t σ)] fun y => Λ.l σ y ^ N) ∧
    (∀ σ (y : Pts Λ), y.1 = Λ.t σ → Fn.ev y g = r σ) ∧ cl Λ δ b = ∑ σ, ((∏ τ, Λ.per σ τ ^ w τ) • r σ) • (frame Λ hp).exp δ σ := by
  obtain ⟨r, hr⟩ : ∃ r : Emb p K → R, cl Λ δ b = ∑ σ, ((∏ τ, Λ.per σ τ ^ w τ) • r σ) • (frame Λ hp).exp δ σ := by
    obtain ⟨-, B, e⟩ := exists_basis Λ hp sh pos lc un ram
    refine ⟨fun σ => (∏ τ, Λ.per σ τ ^ w τ)⁻¹ • B.repr (cl Λ δ b) σ, (B.sum_repr _).symm.trans (Finset.sum_congr rfl fun σ _ => ?_)⟩
    rw [smul_inv_smul₀ (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (per_ne Λ _ _)), e]
  obtain ⟨M, hM⟩ := Finite.exists_le w
  have le (σ) : w σ ≤ N + M := le_add_left (hM σ)
  have M0 := (pos K.val).trans_le (le _)
  obtain ⟨g, c, cc, e, O⟩ := exists_values Λ hp lc un M0 r
  have v (σ) (y : Pts Λ) (h : y.1 = Λ.t σ) : Fn.ev y g = r σ := by
    have l : pure y ≤ toward Λ ((1 : Kˣ) • Λ.t σ) := Tendsto.le_comap (tendsto_pure_left.2 fun s k => by simpa [h, Λ.B1.rad_zero] using mem_of_mem_nhds k)
    have z : Λ.l σ y = 0 := by rw [h, ← one_smul K (Λ.t σ)]; exact (base Λ σ).zeros.zero 0 1
    simpa [sub_eq_zero] using eventually_pure.1 ((O σ 1 norm_one).mono l).eq_zero_imp (by rw [z, zero_pow M0.ne'])
  obtain ⟨L, hL⟩ := Finset.prod_dvd_prod_of_dvd (s := .univ) _ _ fun σ _ => pow_dvd_pow (Fn.ell Λ R σ) (le σ)
  have k (v) : (∏ σ, (raw Λ hp).ell R σ ^ w σ) * toPer (L * c (recip v)) = tp η v (toPer g) - toPer g := by
    rw [← toPer_tw, ← map_sub, ← e, hL]; simp only [map_mul, map_prod, map_pow, toPer_ell Λ hp, mul_assoc]
  obtain ⟨z, z1, z2⟩ := exists_quot (raw Λ hp) hp (g := toPer g) sh fun σ v =>
    k v ▸ (Finset.dvd_prod_of_mem (fun τ => (raw Λ hp).ell R τ ^ w τ) (Finset.mem_univ σ)).mul_right _
  obtain ⟨x, hx⟩ := (cls_eq_iff (infl Λ δ b).2 z1).1 (by
    rw [← cl_apply, hr, cls_eq_sum Λ hp sh pos lc un z2]; exact Finset.sum_congr rfl fun σ _ => by rw [v σ _ rfl])
  obtain ⟨h, -, hh⟩ := exists_of_cob (δ := δ) (fun u => b.1 u - L * c u) (x ()) fun v => by
    rw [map_sub, (emb_prod R _ hp w .univ).2 ((k v).trans (z2 v).symm)]
    simpa [cob_apply] using congr($hx v ()).symm
  refine ⟨h, g, fun u => (∏ τ, Fn.ell Λ R τ) ^ M * c u, r, continuous_const.mul cc, fun u => by rw [← hh, ← e, hL]; ring,
    fun u => by rw [← e, Finset.prod_pow]; ring, fun σ u u1 => (O σ u u1).trans ?_, v, hr⟩
  simpa [pow_add] using (Asymptotics.isBigO_refl (fun y : Pts Λ => Λ.l σ y ^ N) _).mul
    (((tendsto_toward Λ (Hol.mem _ (holomorphicEmbeddingFunction Λ σ)) (u • Λ.t σ)).pow M).isBigO_one ℂ_[p])

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
