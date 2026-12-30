import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem sum_blk (β : Blocks n) (x : Fin β.r → ℝ) :
    ∑ i, (Fintype.card (β.B i) : ℝ) * x i = ∑ a, x (β.blk a) := by
  rw [← Finset.sum_fiberwise (g := β.blk) Finset.univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => x i) fun a ha => by rw [(Finset.mem_filter.1 ha).2],
    Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul]
theorem sum_rho (β : Blocks n) : ∑ a, (β.rho (β.blk a)).re = 0 := by
  rw [← Complex.re_sum]
  simp only [Blocks.rho, Finset.card_filter]
  push_cast
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_comm]; simp
theorem cen_comm {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {t : GL ι R} {c : R}
    (h : t.val = c • 1) (a : GL ι R) : t * a = a * t := by
  ext1; simp [h]
theorem cen_loc {v : Pl F} (hS : InSchur F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v)
    (z : Fin 𝔣.β.r → ℂ) {b0 : ℝ} (hz : ∀ i, |(z i).re| ≤ b0) (c : Fv F v) (c0 : c ≠ 0) (hc : ‖c‖ ≤ 1) :
    ∃ ω : ℂ, ω ≠ 0 ∧ ‖ω‖ ≤ ‖c‖⁻¹ ^ (n * b0) ∧ ‖ω‖⁻¹ ≤ ‖c‖⁻¹ ^ (n * b0) ∧
      ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, ∀ t : GL (Fin n) (Fv F v), t.val = c • 1 → ∀ a, W (t * a) = ω * W a := by
  let l : ∀ i, GL (𝔣.β.B i) (Fv F v) := fun i => GeneralLinearGroup.mkOfDetNeZero (c • 1) (by simp [c0])
  have hl : ∀ i, (l i).val = c • 1 := fun _ => rfl
  choose e he using fun i => hS v _ (𝔣.δ i) (l i) (cen_comm (hl i))
  have e1 : ∀ i, ‖e i‖ = 1 := fun i => by
    have := (𝔣.δ i).irr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (𝔣.δ i).V)
    have h := (𝔣.δ i).ip_inv (l i) x x
    have h0 : (𝔣.δ i).ip x x ≠ 0 := fun h => by simpa [h] using (𝔣.δ i).ip_pos x hx
    simp only [he, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, map_smul, smul_eq_mul] at h
    have h := congrArg norm h
    simp only [norm_mul, RCLike.norm_conj, RingHom.id_apply] at h
    have := norm_pos_iff.2 h0
    have h2 : ‖e i‖ ^ 2 = 1 ^ 2 := mul_right_cancel₀ this.ne' (by linarith)
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2
  have cp := norm_pos_iff.2 c0
  set ω := (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.β.rho i)) * ∏ i, e i with hω
  have nω : ‖ω‖ = ‖c‖⁻¹ ^ (-∑ a, (z (𝔣.β.blk a)).re) := by
    rw [hω, norm_mul, norm_prod, norm_prod]
    simp only [e1, Finset.prod_const_one, mul_one, hl, det_smul, det_one, norm_pow]
    rw [Finset.prod_congr rfl (g := fun i => ‖c‖ ^ ((Fintype.card (𝔣.β.B i) : ℝ) *
      (z i + 𝔣.β.rho i).re)) fun i _ => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos cp _), Real.rpow_natCast_mul cp.le],
      ← Real.rpow_sum_of_pos cp, sum_blk 𝔣.β fun i => (z i + 𝔣.β.rho i).re, Real.inv_rpow cp.le,
      ← Real.rpow_neg cp.le]
    simp only [Complex.add_re, Finset.sum_add_distrib, sum_rho, add_zero, neg_neg]
  have hb : |∑ a, (z (𝔣.β.blk a)).re| ≤ n * b0 := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun a _ => hz _).trans (by simp)
  have c1 : 1 ≤ ‖c‖⁻¹ := (one_le_inv₀ cp).2 hc
  refine ⟨ω, norm_pos_iff.1 (by rw [nω]; positivity), ?_, ?_, fun W hW t ht a => ?_⟩
  · rw [nω]; exact Real.rpow_le_rpow_of_exponent_le c1 (by linarith [(abs_le.1 hb).1])
  · rw [nω, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le c1 (by linarith [(abs_le.1 hb).2])
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, -, ξ, hξ, rfl⟩ := hx
    have hq : 𝔣.β.HasLeviComponent l t := ⟨fun a b h => by
      rw [ht, Matrix.smul_apply, one_apply_ne (fun e => by simp [e] at h), smul_zero], fun i a b => by
      simp [ht, hl, one_apply, Subtype.ext_iff]⟩
    have : rt (t * a) ξ = ω • rt a ξ := funext fun g => by
      rw [rightTranslate_apply₂, ← mul_assoc, ← cen_comm ht, mul_assoc, (Fam.mem_Pi.1 hξ).2 l t _ hq]
      simp only [he]
      have := (PiTensorProduct.mapMultilinear ℂ (fun i => (𝔣.δ i).V) fun i => (𝔣.δ i).V).map_smul_univ e
        fun _ => 1
      simp only [PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_one] at this
      rw [this, hω, mul_smul]; rfl
    simp only [this, map_smul, smul_eq_mul]
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy, mul_add]
  | smul a x _ hx => simp only [Pi.smul_apply, hx, smul_eq_mul]; ring
variable [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem ev_norm {x : F} (hx : x ≠ 0) : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 x‖ = 1 := by
  simpa [finiteAdeleEval_toFiniteAdelesAway] using eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 x hx))
theorem goodT_ne {T : ℕ} (h : IsPrimeToPlaces S0 T) : (T : F) ≠ 0 := by
  rintro e; exact h.1 (by rw [Nat.cast_eq_zero.1 e]; simp)
theorem cen_glob {b0 : ℝ} (hS : InSchur F) (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0)
    (hs : ∀ᶠ v in cofinite, ∃ W ∈ φ.P ψ v, IsNormalizedSphericalGL W) (T : ℕ) : ∃ ω : Pf F S0 → ℂ, IsPrimeToPlaces S0 T →
    (∀ᶠ v in cofinite, ω v = 1) ∧ (∏ᶠ v, ω v ≠ 0 ∧ ‖∏ᶠ v, ω v‖ ≤ absR S0 (T : F) ^ (n * b0) ∧
    ‖∏ᶠ v, ω v‖⁻¹ ≤ absR S0 (T : F) ^ (n * b0)) ∧ ∀ v, ∀ W ∈ φ.P ψ v, ∀ t : GL (Fin n) (Fv F v.1),
      t.val = toV v.1 (T : F) • 1 → ∀ a, W (t * a) = ω v * W a := by
  by_cases hT : IsPrimeToPlaces S0 T
  swap; · exact ⟨1, fun h => absurd h hT⟩
  have T0 := goodT_ne hT
  have T0' : ∀ v : Pf F S0, toV v.1 (T : F) ≠ 0 := fun v => (map_ne_zero _).2 T0
  choose ω h0 h1 h2 h3 using fun v : Pf F S0 => cen_loc hS (ψ.loc v) (φ.fam v) (φ.z v) (φ.bd v)
    (toV v.1 (T : F)) (T0' v) (by simpa using norm_toCompletion_integer_le_one (v := v.1) (T : 𝓞 F))
  have ev : ∀ᶠ v in cofinite, ω v = 1 := by
    filter_upwards [hs, ev_norm (S0 := S0) T0] with v ⟨W, hW, hW'⟩ hv
    let t : GL (Fin n) (Fv F v.1) := dg fun _ => Units.mk0 _ (T0' v)
    have := h3 v W hW t (by ext i j; simp [t, diagonalGL_val, diagonal, one_apply]) 1
    have h2 := congrFun (hW'.2 t (diagonal_mem_integralGL_iff.2 fun _ => hv)) 1
    rw [rightTranslate_apply₂, one_mul] at h2
    rw [mul_one, h2, hW'.1, mul_one] at this
    exact this.symm
  have evn : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 (T : F)‖⁻¹ = 1 :=
    (ev_norm T0).mono fun v h => by rw [h, inv_one]
  have eR : absR S0 (T : F) ^ (n * b0) = ∏ᶠ v : Pf F S0, ‖toV v.1 (T : F)‖⁻¹ ^ (n * b0) := by
    rw [fp_rpow evn fun _ => by positivity, finprod_inv_distrib]
    congr 1
    exact eq_inv_of_mul_eq_one_left (semilocalAbs_mul_finiteAbs_eq_one T0)
  have evn' := hfs (evn.mono fun v h => show ‖toV v.1 (T : F)‖⁻¹ ^ (n * b0) = 1 by rw [h, Real.one_rpow])
  refine ⟨ω, fun _ => ⟨ev, ⟨finprod_ne_zero h0, ?_, ?_⟩, h3⟩⟩
  · rw [eR, fp_norm ev]
    exact finprod_le_finprod₀ (hfs (ev.mono fun v h => by simp [h])) (fun _ => norm_nonneg _) evn' h1
  · rw [eR, fp_norm ev, ← finprod_inv_distrib]
    exact finprod_le_finprod₀ (hfs (ev.mono fun v h => by simp [h])) (fun _ => by positivity) evn' h2
end SymplecticTransfer.HeightsAndSections
