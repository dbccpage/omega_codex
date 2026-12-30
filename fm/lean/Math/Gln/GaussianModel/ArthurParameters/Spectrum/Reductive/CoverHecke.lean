import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.SimplyConnectedCover
import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Split
open Matrix NumberField IsDedekindDomain _root_.ArthurParameters.Spectrum
open Chevalley (char char_zpow)
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

theorem proj_mem_integral {x} : G.proj F x ∈ G.integral v ↔ x ∈ (G.cover F).integral v := by
  have up {x} (h : x ∈ (G.cover F).integral v) : G.proj F x ∈ G.integral v := G.proj_mem F _ h
  refine ⟨fun h => ?_, up⟩
  obtain ⟨Δ, _, val⟩ := exists_disc v
  obtain ⟨μ, -, _, p, _, q, e⟩ := ((G.cover F).cartan Δ ((G.cover F).points_le_scheme x.2)).exists
  obtain ⟨k, hk, rfl⟩ := exists_integral _ v p
  obtain ⟨l, hl, rfl⟩ := exists_integral _ v q
  obtain rfl : x = k * ⟨_, (G.cover F).cochar_mem μ Δ.τ⟩ * l := Subtype.ext e
  rw [map_mul, map_mul, mul_mem_cancel_right (up hl), mul_mem_cancel_left (up hk), proj_cochar] at h
  have pos {ν : κ → ℤ} (h : G.tor (Δ.τ ^ ν ·) ∈ G.integral v) (a : n) : 0 ≤ G.wt a ⬝ᵥ ν := by
    obtain ⟨y, -, e⟩ := h
    have : Valued.v ((G.torus (Δ.τ ^ ν ·)).1 a a) ≤ WithZero.exp 0 := (congr(Valued.v ($e.1 a a))).ge.trans (y.1 a a).2
    simpa [coe_torus, val, ← WithZero.exp_zsmul, -WithZero.exp_zero] using this
  have zero := G.mem_of_wt (LinearMap.ker ((dotProductBilin ℤ ℤ).flip (∑ i, μ i • D.coroot i))) fun a => le_antisymm
    (neg_nonneg.1 ((pos (ν := -∑ i, μ i • D.coroot i) (by simpa only [← map_inv, Pi.inv_def, Pi.neg_apply, _root_.zpow_neg] using inv_mem h) a).trans_eq
      (dotProduct_neg _ _))) (pos h a)
  obtain rfl : μ = 0 := eq_zero_of_mulVec_eq_zero C.finite.det_pos.ne' <| funext fun i => by
    simpa only [D.pairing] using! (dot_coroots (D.root i) μ).symm.trans (zero _)
  exact mul_mem (mul_mem hk (by simpa only [Chevalley.cochar_zero] using! one_mem ((G.cover F).integral v))) hl

theorem exists_integral_factors {x} (h : x ∈ G.integral v) :
    ∃ z, G.tor z ∈ G.integral v ∧ ∃ s ∈ (G.cover F).integral v, x = G.proj F s * G.tor z := by
  obtain ⟨y, m, e⟩ := inv_mem h
  obtain ⟨z, s, f⟩ := G.exists_factors F ⟨y, m⟩
  obtain rfl : G.torus z * (G.proj F s).1 = y := congr($f.1)
  let i := algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)
  refine ⟨(fun k => Units.map i (z k))⁻¹, by rw [map_inv]; exact inv_mem ⟨_, (G.tor z).2, G.map_torus z i⟩, ((G.cover F).mapPoints i s)⁻¹,
    inv_mem ⟨_, s.2, rfl⟩, ?_⟩
  rw [map_inv, map_inv, ← _root_.mul_inv_rev, ← inv_eq_iff_eq_inv]
  rw [map_mul, map_torus, map_proj] at e
  exact Subtype.ext e.symm

theorem exists_cosets : ∃ j : _ ⧸ (G.cover F).integral v → _ ⧸ G.integral v, j.Injective ∧ (∀ x, j (QuotientGroup.mk x) = ↑(G.proj F x)) ∧
    ∀ x, MulAction.orbit (G.integral v) (j x) = j '' MulAction.orbit ((G.cover F).integral v) x := by
  have rel (x y) : QuotientGroup.leftRel (G.integral v) (G.proj F x) (G.proj F y) ↔ QuotientGroup.leftRel ((G.cover F).integral v) x y := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← proj_mem_integral, map_mul, map_inv]
  refine ⟨Quotient.map' (G.proj F) fun x y => (rel x y).2, ?_, fun _ => rfl, QuotientGroup.forall_mk.2 fun x => subset_antisymm ?_ ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ e
    exact Quotient.sound ((rel x y).1 (Quotient.exact e))
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨Δ, _, -⟩ := exists_disc v
    obtain ⟨μ, -, _, p, _, q, e⟩ := ((G.cover F).cartan Δ ((G.cover F).points_le_scheme x.2)).exists
    obtain ⟨k, hk, rfl⟩ := exists_integral _ v p
    obtain ⟨l, hl, rfl⟩ := exists_integral _ v q
    replace e : x = k * ⟨_, (G.cover F).cochar_mem μ Δ.τ⟩ * l := Subtype.ext e
    rw [← proj_mem_integral] at hl
    obtain ⟨z, hz, s, hs, f⟩ := G.exists_integral_factors F v (mul_mem ha ((G.proj_mem_integral F v).2 hk))
    refine ⟨↑(s * k⁻¹ * x), ⟨⟨_, mul_mem hs (inv_mem hk)⟩, rfl⟩, ?_⟩
    change (↑(G.proj F (s * k⁻¹ * x)) : _ ⧸ G.integral v) = ↑(a * G.proj F x)
    simp only [e, ← mul_assoc, inv_mul_cancel_right]
    simp only [map_mul, proj_cochar, ← mul_assoc, f, QuotientGroup.mk_mul_of_mem _ hl]
    rw [((Commute.all z _).map G.tor).right_comm, QuotientGroup.mk_mul_of_mem _ hz]
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨_, (G.proj_mem_integral F v).2 k.2⟩, congrArg QuotientGroup.mk (map_mul (G.proj F) k.1 x).symm⟩

theorem hecke_proj (x) {f : _ → ℂ} (h : ∀ y, ∀ k ∈ G.integral v, f (G.proj F y * k) = f (G.proj F y)) :
    G.hecke v (G.proj F x) f = (G.cover F).hecke v x fun y => f (G.proj F y) := by
  obtain ⟨j, inj, mk, orbit⟩ := G.exists_cosets F v
  rw [hecke, ← mk, orbit, finsum_mem_image inj.injOn]
  exact finsum_mem_congr rfl fun y _ => by dsimp only; rw [← apply_out (h y.out), ← mk, QuotientGroup.out_eq']

variable {G v} {g : κ → ℂˣ} {f : G.points (v.adicCompletion E) → ℂ} (h : G.IsPlaneWave v g f)
include h

theorem IsPlaneWave.mul (x k) (m : k ∈ G.integral v) : f (G.proj F x * k) = f (G.proj F x) := by
  obtain ⟨Δ, _, val⟩ := exists_disc v
  obtain ⟨ρ, -, h⟩ := h
  obtain ⟨μ, u, hu, _, p, e⟩ := ((G.cover F).iwasawa _ Δ C.isRegular_reg ((G.cover F).points_le_scheme x.2)).exists
  obtain ⟨j, hj, rfl⟩ := exists_integral _ v p
  rw [← Chevalley.isUnipotent_iff] at hu
  rw [← proj_mem_integral] at hj
  obtain rfl : x = ⟨u, hu.1⟩ * ⟨_, (G.cover F).cochar_mem μ Δ.τ⟩ * j := Subtype.ext e
  have un := G.isUnipotent_proj F (x := ⟨u, hu.1⟩) hu
  rw [map_mul, map_mul, proj_cochar, mul_assoc]
  exact (h _ _ (∑ i, μ i • D.coroot i) _ _ (mul_mem hj m) un val rfl).trans (h _ _ (∑ i, μ i • D.coroot i) _ _ hj un val rfl).symm

theorem IsPlaneWave.cover : (G.cover F).IsPlaneWave v (fun i => ∏ k, g k ^ D.coroot i k) fun y => f (G.proj F y) := by
  intro x u μ ϖ k hk hu val e
  obtain ⟨ρ, one, h⟩ := h
  obtain rfl : x = ⟨u, hu.1⟩ * ⟨_, (G.cover F).cochar_mem μ ϖ⟩ * k := Subtype.ext e
  simp only [map_mul, proj_cochar]
  refine (h _ _ (∑ i, μ i • D.coroot i) _ _ ((G.proj_mem_integral F v).2 hk) (G.isUnipotent_proj F (x := ⟨u, hu.1⟩) hu) val rfl).trans ?_
  have p : ∑ i, ρ i * (D.root i ⬝ᵥ ∑ i, μ i • D.coroot i : ℤ) = ∑ i, (μ i : ℝ) := by
    simp only [dot_coroots, D.pairing]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, one]
  have q : char (∑ i, μ i • D.coroot i) g = ∏ i, char (D.coroot i) g ^ μ i :=
    (map_sum (Chevalley.charHom g) _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul _ _ _)
  replace q := congrArg Units.val q
  simp only [char, MonoidHom.mk'_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val] at q
  rw [p, q, Real.rpow_sum_of_pos (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos)]
  simp [div_zpow]

end ArthurParameters.Split
