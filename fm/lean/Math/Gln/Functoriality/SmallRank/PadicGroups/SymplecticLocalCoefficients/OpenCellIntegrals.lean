import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SL2Embedding
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.TateIntegral
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.UnramifiedGammaFactors
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.CasselmanCriterion
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
open AutomorphicRepresentationsGL.BorelFunctionalSatake MeasureTheory LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicComparison (GLv)
variable {ψ : AddChar (Fv F v) Circle} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ}
  {κ : (Fv F v)ˣ →* ℂˣ} {χ : Fv F v → ℂ} {ρ : AutomorphicComparison.Rp (GLv (Fin 1) v)}
theorem lev_iff {a : GLv (Fin 1) v} {h : Sp n (Fv F v)} {l : GG v n} :
    AutomorphicRepresentationsGL.Sp.Lev a h l ↔ l = DD (GeneralLinearGroup.det a) * io h := by
  have k : ∀ b h, (DD b * io h : GG v n).val (tp n) (tp n) = b ∧ ∀ x y, (DD b * io h : GG v n).val (em x) (em y) = h.val x y :=
    fun b h => by simp only [Dio_val, bm9, d1v]; simp
  refine ⟨fun ⟨x, y, z⟩ => ?_, fun e => ⟨e ▸ Dio_M, fun i j => ?_, fun x y => e ▸ (k _ _).2 x y⟩⟩
  · obtain ⟨b, h', rfl⟩ := M_dec x
    obtain rfl : b = GeneralLinearGroup.det a := Units.ext (((k _ _).1.symm.trans (y 0 0)).trans (det_fin_one _).symm)
    obtain rfl : h' = h := Subtype.ext (Matrix.ext fun x y => ((k _ _).2 x y).symm.trans (z x y))
    rfl
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, e]; exact (k _ _).1.trans (det_fin_one _)
theorem conj_mem (h : IsWhittakerModel₂ ψ 𝒲) {Y} (hY : Y ∈ 𝒲) {u} (hu : u ∈ BorelUnipotentRadicalSp v n) : (fun x => Y (u * x * u⁻¹)) ∈ 𝒲 := by
  convert 𝒲.smul_mem (ψ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ (h.1.1 u⁻¹ _ hY) using 1
  funext x; rw [mul_assoc, h.2 Y hY u hu]; rfl
theorem sec_eq_SU (wm : IsWhittakerModel₂ ψ 𝒲) (q : IsQuasiCharacter₃ χ) (c : Ch ρ χ) {w : GG v n} {z : ℂ} {e : (Fv F v)ˣ ≃ (Fv F v)ˣ} {u} (hu : u ∈ BorelUnipotentRadicalSp v n)
    (e1 : e 1 = 1) (hw : ∀ a h, w * (DD a * io h) * w⁻¹ = DD (e a) * io (u * h * u⁻¹))
    (hκ : ∀ a, (κ (e a) : ℂ) = χ a * (‖a.val‖ : ℂ) ^ z) : Sec ψ ρ 𝒲 w z = SU κ 𝒲 := Set.ext fun f => by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H => ?_, fun H g => ?_⟩)
  · have : ∀ g, ∃ Y ∈ 𝒲, ∀ a h, f (DD (e a) * io (u * h * u⁻¹) * g) = κ (e a) * Y h := fun g => by
      obtain ⟨Z, hZ, E⟩ := H g
      obtain ⟨Y, hY, rfl⟩ : ∃ Y ∈ 𝒲, Z = fun p => χ p.1.val.det * Y p.2 := by
        clear E
        induction hZ using Submodule.span_induction with
        | mem W hW =>
          obtain ⟨_, a, W₂, b, rfl⟩ := hW
          obtain ⟨c, rfl⟩ := c.wh.1 a
          exact ⟨c • W₂, 𝒲.smul_mem _ b, funext fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
        | zero => exact ⟨0, 𝒲.zero_mem, by funext; simp⟩
        | add _ _ _ _ a b =>
          obtain ⟨c, c', rfl⟩ := a; obtain ⟨d, d', rfl⟩ := b; exact ⟨c + d, 𝒲.add_mem c' d', by funext; simp [mul_add]⟩
        | smul r _ _ a => obtain ⟨c, c', rfl⟩ := a; exact ⟨r • c, 𝒲.smul_mem _ c', by funext; simp [mul_left_comm]⟩
      refine ⟨Y, hY, fun a h => ?_⟩
      have d : GeneralLinearGroup.det (dg fun _ : Fin 1 => a) = a := Units.ext (by simp [dg])
      have := E (dg fun _ => a) h _ (lev_iff.2 rfl)
      rw [← GeneralLinearGroup.val_det_apply, d, hw] at this
      rw [this, hκ]; simp only; rw [← GeneralLinearGroup.val_det_apply, d]; ring
    refine ⟨fun a g => ?_, fun g => ?_⟩ <;> obtain ⟨Y, hY, E⟩ := this g
    · obtain ⟨a, rfl⟩ := e.surjective a
      have h1 := E a 1; have h2 := E 1 1
      simp only [e1, mul_one, mul_inv_cancel, map_one, one_mul, Units.val_one] at h1 h2
      rw [h1, h2]
    · convert conj_mem wm hY (inv_mem hu) using 1
      funext h
      simpa [e1, mul_assoc] using E 1 (u⁻¹ * h * u)
  · refine ⟨_, Submodule.subset_span ⟨_, c.wh.2 ⟨1, rfl⟩, _, conj_mem wm (H.2 g) hu, rfl⟩, fun a h l L => ?_⟩
    rw [lev_iff.1 L, hw, mul_assoc, H.1, hκ, GeneralLinearGroup.val_det_apply]; ring
theorem io_injective₃ : Function.Injective (io : Sp n (Fv F v) → GG v n) := fun _ _ e =>
  Subtype.ext (blockMatrix_inj₂ (congrArg Subtype.val e)).2
theorem w0_dec : ∃ α h, ∃ u ∈ BorelUnipotentRadicalSp v n, (∀ x, h * x = x * h) ∧ (w0 v 1 n)⁻¹ = DD α * io (u * h) * w1 v n := by
  obtain ⟨z, a, b, u, c, d, e⟩ := SymplecticLocalCoefficient.w0u F v 1 n _ _ w1_W (SymplecticLocalCoefficient.explicit_longWeylElement_holds F v 1 n)
  obtain ⟨α, h, rfl⟩ := M_dec a
  obtain ⟨u', x, y, y', rfl⟩ := exists_NQ_mul_io_of_mem_NB c
  have := pj_unipotent_mul_levi x (by simpa using Dio_M (a := 1) (h := y))
  rw [pj_eq_self_of_mem_leviSp d] at this
  rw [this] at e
  refine ⟨α⁻¹, h⁻¹, y⁻¹, inv_mem y', fun x => ?_, ?_⟩
  · have := b _ (by simpa using Dio_M (a := 1) (h := x))
    rw [← mul_assoc, ← DD_mul_io_comm, mul_assoc, mul_assoc, mul_right_inj, ← map_mul, ← map_mul] at this
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, io_injective₃ this, mul_inv_cancel_right]
  · rw [e, DD_mul_io_comm (a := α⁻¹), map_mul, map_inv, map_inv, map_inv]; group
theorem w0_conj {α h u} (hc : ∀ x, h * x = x * h) (e : (w0 v 1 n)⁻¹ = DD α * io (u * h) * w1 v n) (a x) :
    w0 v 1 n * (DD a * io x) * (w0 v 1 n)⁻¹ = DD a⁻¹ * io (u⁻¹ * x * u⁻¹⁻¹) := by
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, e, mul_assoc _ (w1 v n), ← mul_assoc (w1 v n), w1_D, inv_inv, mul_assoc _ (w1 v n),
    w1_mul_io_comm]
  have k : ∀ a b (x y : Sp n (Fv F v)), (DD a * io x * (DD b * io y) : GG v n) = DD (a * b) * io (x * y) := fun a b x y => by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (io x), ← DD_mul_io_comm]; group
  rw [← mul_assoc, k, ← mul_assoc (DD a), ← mul_assoc (DD α * _), k, mul_comm α, mul_assoc u, hc]
  congr 3; group
theorem arg_K (hψ : OddUnram v ψ) {m} {u : Sp m (Fv F v)} (h : u ∈ Kv m v) : ψ (genericCharacterArg 2⁻¹ u) = 1 := by
  have b := mem_integralSp_iff.1 h
  have s : ∀ (p : Fin m → Fin m → Prop) [∀ i j, Decidable (p i j)] (f : Fin m → Fin m → Fv F v), (∀ i j, ‖f i j‖ ≤ 1) →
      ‖∑ i, ∑ j, if p i j then f i j else 0‖ ≤ 1 := fun p _ f hf =>
    norm_sum_le_of_le_local _ _ zero_le_one fun i _ => norm_sum_le_of_le_local _ _ zero_le_one fun j _ => by split_ifs; exact hf i j; simp
  refine hψ.2.1 _ ?_
  rw [genericArgument_eq_sum]; refine norm_add_le_of_le_local (s _ _ fun _ _ => b _ _) ?_
  rw [norm_mul, norm_inv, hψ.1, inv_one, mul_one]; exact s _ _ fun _ _ => b _ _
theorem Dat.ne (D : Dat ψ 𝒲 W) {h u} (hu : u ∈ BorelUnipotentRadicalSp v n) (hc : ∀ x, h * x = x * h) : W (u * h) ≠ 0 := by
  rw [D.wm.2 W D.mem u hu]
  refine mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero _)) ?_
  simpa [rt] using sphOneSp v n ψ D.odd 𝒲 D.wm _ (D.wm.1.1 h W D.mem) (fun e => by
    simpa [rt, D.sph.1] using congrFun e h⁻¹) fun k hk => by rw [← rightTranslate_mul₂, ← hc, rightTranslate_mul₂, D.sph.2 k hk]
variable {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)} {α : (Fv F v)ˣ} {y : Sp n (Fv F v)}
theorem cut_int (D : Dat ψ 𝒲 W) (f1 : f.1 1 = 1) (e : (w0 v 1 n)⁻¹ = DD α * io y * w1 v n) (φ : MaximalParabolicRadical₂ v 1 n → ℂ)
    (hφ : ∀ u, u.1 ∈ Kv _ v → φ u = 1) : ∫ u, (cut 0 f hf).1.1 ((w0 v 1 n)⁻¹ * u.1) * φ u ∂dN v 1 n = κ α * W y := by
  have : ∀ u : MaximalParabolicRadical₂ v 1 n, (cut 0 f hf).1.1 ((w0 v 1 n)⁻¹ * u.1) * φ u =
      Set.indicator {u : MaximalParabolicRadical₂ v 1 n | u.1 ∈ Kv _ v} (fun _ => κ α * W y) u := fun u => by
    rw [cut_val, e, mul_assoc _ (w1 v n), ind_P (leviSp_le _ Dio_M), ind, propext (CC_w u.2)]
    by_cases h : u.1 ∈ Kv _ v
    · rw [if_pos h, Set.indicator_of_mem (show u ∈ {u : MaximalParabolicRadical₂ v 1 n | u.1 ∈ Kv _ v} from h), fK hf (mul_mem w1_K h), hφ u h,
        f.2.2.2.1, one_mul, mul_one, ← mul_one (io y), res_fix D (fun h x => hf _ (io_mem_Kv x)) 1 (by simp), f1, one_mul]
    · rw [if_neg h, Set.indicator_of_notMem (show u ∉ {u : MaximalParabolicRadical₂ v 1 n | u.1 ∈ Kv _ v} from h), zero_mul, zero_mul]
  simp only [this]
  rw [integral_indicator_const _ (show MeasurableSet {u : MaximalParabolicRadical₂ v 1 n | u.1 ∈ Kv _ v} from
    (isOpen_Kv.preimage continuous_subtype_val).measurableSet), measureReal_def]
  erw [(SymplecticLocalCoefficient.explicit_unipotentHaarMeasure_holds F v 1 n).2]; simp
theorem wf_cut (D : Dat ψ 𝒲 W) (f1 : f.1 1 = 1) (e : (w0 v 1 n)⁻¹ = DD α * io y * w1 v n) {Λ}
    (h : IsWF ψ (SU κ 𝒲 : Set (GG v n → ℂ)) Λ) : Λ (cut 0 f hf).1.1 = κ α * W y := by
  rw [(h _ (cut 0 f hf).1.2).2 ⟨{u | u.1 ∈ Kv _ v},
    SymplecticLocalCoefficient.isClosed_NQ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp, fun g hg => ?_⟩]
  · exact cut_int D f1 e _ fun u hu => by rw [arg_K D.odd hu]; rfl
  · obtain ⟨p, a, u, b, c, rfl⟩ := open_cell (by_contra fun m => hg (cut_sup le_rfl g m))
    exact ⟨p * (DD α * io y)⁻¹, mul_mem a (inv_mem (leviSp_le _ Dio_M)), ⟨u, b⟩, I_le c, by rw [e]; group⟩
theorem wf_val (D : Dat ψ 𝒲 W) {t} (s : SubFn (unramifiedPrincipalSeries v t) 𝒲) (hf : f ∈ fx (πS κ 𝒲) (Kv _ v)) (f1 : f.1 1 = 1)
    (e : (w0 v 1 n)⁻¹ = DD α * io y * w1 v n)
    {Λ} (h : IsWF ψ (SU κ 𝒲 : Set (GG v n → ℂ)) Λ) {Y : ℂ} (hy : Y = (xk n κ : ℂ)⁻¹) (h2 : qc v * Y ^ 2 - 1 ≠ 0) :
    Y * (Y ^ (2 * n) * (Y + 1) * Λ f.1) =
      (qc v)⁻¹ * ((qc v * Y - 1) * (Y + 1)) * (∏ c, (Y - (qc v)⁻¹ * so t c)) * (κ α * W y) := by
  have := finiteDimensional_iwahoriFixedVectors_piS (κ := κ) D.wm
  have k := congrArg (fun z : IwahoriFixedVectors (πS κ 𝒲) => Λ z.1.1) (key (hf := hf) D s f1 hy h2)
  have p := peel smooth_piS (Λ := Λ ∘ₗ (SU κ 𝒲).subtype) (fun u hu z => (h _ z.2).1 u hu) D.odd
    (f := ⟨f, fun k hk => hf k (I_le hk)⟩) hf Y
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, show 2 * (1 + n) - 2 = 2 * n by omega] at p
  simp only [Submodule.coe_smul, map_smul, smul_eq_mul, p, wf_cut D f1 e h] at k
  exact k
theorem borelFunctional_cut_zero_eq (D : Dat ψ 𝒲 W) {t} (s : SubFn (unramifiedPrincipalSeries v t) 𝒲) (hf : f ∈ fx (πS κ 𝒲) (Kv _ v)) (f1 : f.1 1 = 1)
    {t' x l} (B : IsBorelFunctional (πS κ 𝒲) (app x t') l) {Y : ℂ} (hy : Y = (xk n κ : ℂ)⁻¹) (h2 : qc v * Y ^ 2 - 1 ≠ 0) :
    Y * ((Y - (x : ℂ)⁻¹) * (∏ c, (Y - so t' c)) * l f) =
      (qc v)⁻¹ * ((qc v * Y - 1) * (Y + 1)) * (∏ c, (Y - (qc v)⁻¹ * so t c)) * l (cut 0 f hf).1 := by
  have := finiteDimensional_iwahoriFixedVectors_piS (κ := κ) D.wm
  have k := congrArg (fun z : IwahoriFixedVectors (πS κ 𝒲) => l z.1) (key (hf := hf) D s f1 hy h2)
  simp only [Submodule.coe_smul, map_smul, smul_eq_mul, borelFunctional_act _ B] at k
  simpa only [p0_eq, map_mul, map_prod, eval_lin₂, so_app, one_mul,
    Units.val_inv_eq_inv_val] using k
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open AutomorphicRepresentationsGL.BorelFunctionalSatake MeasureTheory LocalCoefficients.SymplecticLocalCoefficients₂ LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (GLv)
theorem fin_alg {ι : Type} [Fintype ι] {t : ι → ℂ} {X q C c l a a' φ φ' : ℂ} {N : ℕ} (hN : Fintype.card ι = N) (X0 : X ≠ 0)
    (q0 : q ≠ 0) (l0 : l ≠ 0) (p : φ ≠ 0) (p' : φ' ≠ 0) (h1 : 1 + X ≠ 0) (h2 : 1 - X ≠ 0) (h3 : q - X ≠ 0) (h4 : q * X - 1 ≠ 0)
    (h5 : ∏ i, (1 - t i * X) ≠ 0) (h6 : ∏ i, (1 - q⁻¹ * t i * X) ≠ 0) (h7 : ∏ i, (X - q⁻¹ * t i) ≠ 0)
    (e1 : X⁻¹ * (X⁻¹ ^ N * (X⁻¹ + 1) * a) = q⁻¹ * ((q * X⁻¹ - 1) * (X⁻¹ + 1)) * (∏ i, (X⁻¹ - q⁻¹ * t i)) * φ)
    (e2 : X⁻¹ * ((X⁻¹ - X) * (∏ i, (X⁻¹ - t i)) * (c * l)) =
      q⁻¹ * ((q * X⁻¹ - 1) * (X⁻¹ + 1)) * (∏ i, (X⁻¹ - q⁻¹ * t i)) * (φ * l))
    (e3 : X * (X ^ N * (X + 1) * a') = q⁻¹ * ((q * X - 1) * (X + 1)) * (∏ i, (X - q⁻¹ * t i)) * φ') :
    c * a' ≠ 0 ∧ (a = C * (c * a') → C = φ'⁻¹ * ((1 - X) / (1 - X⁻¹ * q⁻¹)) * ∏ i, (1 - t i * X) / (1 - t i * (X⁻¹ * q⁻¹))) := by
  have k : ∀ (f g : ι → ℂ) (z : ℂ), (∀ i, f i = z * g i) → ∏ i, f i = z ^ N * ∏ i, g i := fun f g z h => by
    simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hN]
  rw [Finset.prod_div_distrib, k (fun i => 1 - t i * (X⁻¹ * q⁻¹)) (fun i => X - q⁻¹ * t i) X⁻¹ fun i => by field_simp]
  rw [k (fun i => X⁻¹ - q⁻¹ * t i) (fun i => 1 - q⁻¹ * t i * X) X⁻¹ fun i => by field_simp] at e1 e2
  rw [k (fun i => X⁻¹ - t i) (fun i => 1 - t i * X) X⁻¹ fun i => by field_simp] at e2
  generalize ∏ i, (1 - t i * X) = A at *
  generalize ∏ i, (1 - q⁻¹ * t i * X) = B at *
  generalize ∏ i, (X - q⁻¹ * t i) = D at *
  rw [inv_pow] at *
  have y0 := pow_ne_zero N X0
  generalize X ^ N = Y at *
  have h1' : X + 1 ≠ 0 := by rwa [add_comm]
  have h8 : X * q - 1 ≠ 0 := by rwa [mul_comm]
  have f1 : a = (q - X) * B * φ / q := by field_simp at e1 ⊢; linear_combination e1
  have f2 : c = (q - X) * B * φ / (q * (1 - X) * A) := by
    field_simp at e2 ⊢; refine mul_left_cancel₀ h1 ?_; linear_combination e2
  have f3 : a' = (q * X - 1) * D * φ' / (q * X * Y) := by field_simp at e3 ⊢; linear_combination e3
  refine ⟨by rw [f2, f3]; simp [*], fun e => ?_⟩
  rw [f1, f2, f3] at e
  rw [show 1 - X⁻¹ * q⁻¹ = (X * q - 1) / (X * q) by field_simp]
  field_simp at e
  field_simp
  linear_combination -e
def kq {χ : Fv F v → ℂ} (q : IsQuasiCharacter₃ χ) : (Fv F v)ˣ →* ℂˣ :=
  MonoidHom.mk' (fun a => Units.mk0 (χ a) (q.ne a.ne_zero)) fun a b => Units.ext (q.mul _ _)
theorem ev_ne (r : ℂ) {g : ℂ → ℂ} (c : Continuous g) (h : g 0 ≠ 0) : ∀ᶠ s in lR, g (r * Xs v s) ≠ 0 := by
  have : Tendsto (fun s => g (r * Xs v s)) lR (𝓝 (g (r * 0))) :=
    (c.tendsto _).comp ((tendsto_Xs_nhdsNE_zero.mono_right nhdsWithin_le_nhds).const_mul r)
  exact this.eventually_ne (by simpa using h)
theorem IsUnramifiedLocalCharacter₂.pow {κ : (Fv F v)ˣ →* ℂˣ} (U : IsUnramifiedLocalCharacter₂ κ) {a : (Fv F v)ˣ} {m : ℤ} (h : ‖a.val‖ = qv v ^ (-m)) : κ a = κ (unif v) ^ m := by
  rw [← map_zpow, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  refine U _ ?_
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, h, norm_unif_zpow]
  exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ v) _).ne'
theorem pt_val [NeZero n] {ψ : AddChar (Fv F v) Circle} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W t} (D : Dat ψ 𝒲 W)
    (sb : SubFn (unramifiedPrincipalSeries v t) 𝒲) {κ1 κ2} (U1 : IsUnramifiedLocalCharacter₂ κ1) (U2 : IsUnramifiedLocalCharacter₂ κ2) {X : ℂ} (x1 : (xk n κ1 : ℂ) = X) (x2 : (xk n κ2 : ℂ) = X⁻¹)
    {α y} (e : (w0 v 1 n)⁻¹ = DD α * io y * w1 v n) (ω0 : W y ≠ 0)
    (I : ∀ f ∈ SU κ1 𝒲, (∀ g, Integrable (fun u : MaximalParabolicRadical₂ v 1 n => f ((w0 v 1 n)⁻¹ * u.1 * g)) (dN v 1 n)) ∧
      intertwiningIntegral f ∈ SU κ2 𝒲 ∧ ∀ g, intertwiningIntegral (rt g f) = rt g (intertwiningIntegral f)) {Λ Λ'} (w : IsWF ψ (SU κ1 𝒲 : Set (GG v n → ℂ)) Λ)
    (w' : IsWF ψ (SU κ2 𝒲 : Set (GG v n → ℂ)) Λ') (X0 : X ≠ 0) (n1 : qc v - X ^ 2 ≠ 0) (n2 : qc v * X ^ 2 - 1 ≠ 0)
    (n3 : 1 + X ≠ 0) (n4 : 1 - X ≠ 0) (n5 : qc v - X ≠ 0) (n6 : qc v * X - 1 ≠ 0) (n7 : ∏ i, (1 - so t i * X) ≠ 0)
    (n8 : ∏ i, (1 - (qc v)⁻¹ * so t i * X) ≠ 0) (n9 : ∏ i, (X - (qc v)⁻¹ * so t i) ≠ 0) :
    ∃ f ∈ SU κ1 𝒲, Λ' (intertwiningIntegral f) ≠ 0 ∧ ∀ C, Λ f = C * Λ' (intertwiningIntegral f) → C = (κ2 α * W y)⁻¹ * ((1 - X) / (1 - X⁻¹ * (qc v)⁻¹)) *
      ∏ i, (1 - so t i * X) / (1 - so t i * (X⁻¹ * (qc v)⁻¹)) := by
  obtain ⟨t', l, B, l0, pr⟩ := exL D sb
  have q0 := qc_ne (v := v)
  obtain ⟨f1, a1, b1⟩ := ex_fs D U1
  obtain ⟨f2, a2, b2⟩ := ex_fs D U2
  let A : SU κ1 𝒲 →ₗ[ℂ] SU κ2 𝒲 :=
    { toFun := fun f => ⟨intertwiningIntegral f.1, (I _ f.2).2.1⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => integral_add ((I _ f.2).1 g) ((I _ f'.2).1 g))
      map_smul' := fun c f => Subtype.ext (funext fun g => integral_const_mul c _) }
  have eq : ∀ g f, A (πS κ1 𝒲 g f) = πS κ2 𝒲 g (A f) := fun g f => Subtype.ext ((I _ f.2).2.2 g)
  have B2 := borelFunctional_comp_res (κ := κ2) _ B
  have B1 : IsBorelFunctional (πS κ1 𝒲) (app (xk n κ2) t') ((l ∘ₗ res) ∘ₗ A) :=
    ⟨fun u hu z => by rw [LinearMap.comp_apply, eq, B2.1 u hu]; rfl, fun μ z => by rw [LinearMap.comp_apply, eq, B2.2]; rfl⟩
  have rs : ∀ f : SU κ1 𝒲, (∀ h ∈ Kv n v, πS κ1 𝒲 (io h) f = f) → l (res (A f)) = (A f).1 1 * l ⟨W, D.mem⟩ := fun f hf => by
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg l (Subtype.ext (funext fun h => by
      simpa [res_val] using res_fix D (f := A f) (fun h x => by rw [← eq, hf h x]) 1 (by simp) h))
  have c1 : A f1 = (A f1).1 1 • f2 := sub_eq_zero.1 (K_one D (sub_mem (fun k hk => by rw [← eq, a1 k hk])
    (Submodule.smul_mem _ _ a2)) (by simp [b2]))
  have c2 : (A (cut 0 f1 a1).1).1 1 = κ1 α * W y := by
    have := cut_int (hf := a1) D b1 e (fun _ => 1) fun _ _ => rfl
    simp only [mul_one] at this
    refine Eq.trans ?_ this
    show intertwiningIntegral _ 1 = _
    simp only [intertwiningIntegral, mul_one]
  have n0 : qc v * X⁻¹ ^ 2 - 1 ≠ 0 := fun z => n1 (by
    field_simp at z; linear_combination z)
  have E1 := wf_val D sb a1 b1 e w (congrArg (·⁻¹) x1).symm n0
  have E3 := wf_val D sb a2 b2 e w' (Y := X) (by rw [x2, inv_inv]) n2
  have E2 := borelFunctional_cut_zero_eq D sb a1 b1 B1 (congrArg (·⁻¹) x1).symm n0
  simp only [LinearMap.comp_apply] at E2
  rw [rs _ fun h x => a1 _ (io_mem_Kv x), rs _ fun h x => Subtype.ext (funext fun g => by
    rw [πS_val, cut_val, cut_val, ind_eq (CC_mul_io_iff x), fK a1 (io_mem_Kv x)]), c2, x2, inv_inv, pr fun z => _ - z] at E2
  have F := fun C => fin_alg (C := C) (by simp [two_mul]) X0 q0 l0 (mul_ne_zero (Units.ne_zero _) ω0)
    (mul_ne_zero (Units.ne_zero _) ω0) n3 n4 n5 n6 n7 n8 n9 E1 E2 E3
  have c3 : Λ' (intertwiningIntegral f1.1) = (A f1).1 1 * Λ' f2.1 := by
    rw [← smul_eq_mul, ← map_smul]; exact congrArg (fun z : SU κ2 𝒲 => Λ' z.1) c1
  exact ⟨f1.1, f1.2, c3 ▸ (F 0).1, fun C h => (F C).2 (c3 ▸ h)⟩
theorem lcUnr : LcUnr := fun F _ _ v n ψ 𝒲 t ρ r hn hc wm odd ⟨W, mem, sph⟩ sb g ⟨y0, y1, y2⟩ hr => by
  have : NeZero n := ⟨hn.ne'⟩
  have D : Dat ψ 𝒲 W := ⟨odd, wm, mem, sph⟩
  obtain ⟨χ, q, ch⟩ := exists_quasiCharacter_isCharacterIsotypic g
  have d : ∀ a : (Fv F v)ˣ, (dg fun _ : Fin 1 => a).val.det = a := fun a => by simp [dg]
  have cu : ∀ a : (Fv F v)ˣ, ‖a.val‖ = 1 → χ a = 1 := fun a h => by
    have := y2 _ (diagonal_mem_integralGL_iff.2 fun _ => h)
    rw [ch.2, d] at this
    exact smul_left_injective ℂ y1 (this.trans (one_smul _ _).symm)
  obtain rfl : r = χ (unif v) := by
    have := hr y0
    rw [ch.2, show tμ 1 v 1 = dg fun _ => unif v by simp [tμ], d] at this
    exact (smul_left_injective ℂ y1 this).symm
  have r0 := q.ne (unif v).ne_zero
  generalize hr' : χ (unif v) = r at *
  have L : LcDat ψ ρ 𝒲 := ⟨hc, fun e => odd.2.2.elim fun x h => h.2 (by simp [e]), one_pos, g, generic_of_isCharacterIsotypic ch q, wm⟩
  obtain ⟨α, h, u, hu, hh, e⟩ := w0_dec (v := v) (n := n)
  obtain ⟨m, hm⟩ := exists_norm_zpow α.ne_zero
  have q0 := qc_ne (v := v)
  have ω0 := D.ne hu hh
  refine ⟨(W (u * h))⁻¹ * (r⁻¹ * (qc v ^ (1 + n))⁻¹) ^ m, m, (ev_lR.1 ?_).imp fun x hx => ⟨by simp [zpow_ne_zero, *], hx⟩⟩
  filter_upwards [ev_lR.2 (intertwining_convergence F v 1 n ψ ρ 𝒲 L), ev_lR.2 (lcCond F v 1 n ψ ρ 𝒲 L), ev_ne (v := v) r
    (g := fun X => (qc v - X ^ 2) * (qc v * X ^ 2 - 1) * (1 + X) * (1 - X) * (qc v - X) * (qc v * X - 1) *
      (∏ i, (1 - so t i * X)) * (∏ i, (1 - (qc v)⁻¹ * so t i * X)) * ∏ i, (X - (qc v)⁻¹ * so t i)) (by fun_prop)
    (by simp [q0, Finset.prod_eq_zero_iff])] with s I C nz
  simp only [mul_ne_zero_iff] at nz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := nz
  have X0 := mul_ne_zero r0 (residueCardNegPow_ne_zero (v := v) s)
  have un : ∀ z, IsUnramifiedLocalCharacter₂ (kq (q.tw z)) := fun z a h => Units.ext (by simp [kq, cu a h, h])
  have vu : ∀ z, (kq (q.tw z) (unif v) : ℂ) = r * Xs v z := fun z => by
    have := cpow_q (v := v) (-1) z
    rw [_root_.zpow_neg_one, ← norm_unif] at this
    simp [kq, hr', this]
  have xs : ∀ (k : ℤ), Xs v (s + k) = Xs v s * qc v ^ (-k) := fun k => by
    rw [Xs, Xs, neg_add, Complex.cpow_add _ _ qc0, ← Int.cast_neg, Complex.cpow_intCast]; rfl
  obtain ⟨κ1, U1, x1, S1⟩ : ∃ κ, IsUnramifiedLocalCharacter₂ κ ∧ (xk n κ : ℂ) = r * Xs v s ∧ InducedSectionsIdentity ψ ρ 𝒲 s = SU κ 𝒲 :=
    ⟨_, un _, by
      rw [xk, Units.val_mul, vu (s + (1 + n : ℤ)), xs]; simp [← zpow_natCast, mul_assoc, ← zpow_add₀ q0],
    sec_eq_SU wm q ch (e := .refl _) (one_mem _) rfl (by simp) fun a => by
      simp only [kq, MonoidHom.mk'_apply, Units.val_mk0, Equiv.refl_apply]; congr 2; push_cast; ring⟩
  obtain ⟨κ2, U2, x2, S2⟩ : ∃ κ, IsUnramifiedLocalCharacter₂ κ ∧ (xk n κ : ℂ) = (r * Xs v s)⁻¹ ∧ InducedSectionsLongWeyl ψ ρ 𝒲 s = SU κ 𝒲 :=
    ⟨(kq (q.tw (s + (-(1 + n) : ℤ))))⁻¹, fun a h => by simp [un _ a h], by
      rw [xk, Units.val_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, vu, xs]
      rw [neg_neg, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast, Nat.cast_add, Nat.cast_one]; field_simp,
    sec_eq_SU wm q ch (e := .inv _) (inv_mem hu) inv_one (w0_conj hh e) fun a => by
      simp only [Equiv.inv_apply, MonoidHom.inv_apply, map_inv, inv_inv]
      simp only [kq, MonoidHom.mk'_apply, Units.val_mk0]; congr 2; push_cast; ring⟩
  have k2 : (κ2 α : ℂ) = ((r * Xs v s)⁻¹ * (qc v ^ (1 + n))⁻¹) ^ (-m) := by
    rw [U2.pow (m := -m) (by rw [neg_neg, hm]), ← x2, xk]; simp [q0]
  obtain ⟨Λ, w⟩ := (induced_whittaker_functional_unique F v 1 n ψ ρ 𝒲 L (s + (n + ((1 : ℕ) + 1) / 2))).1.1
  obtain ⟨Λ', w'⟩ := (induced_whittaker_functional_unique F v 1 n ψ ρ 𝒲 L (s - (n + ((1 : ℕ) + 1) / 2))).2.1
  simp only [IntertwiningAndJacquetConvergeAt, WhittakerIntertwiningNonvanishing, LcAt, LcP] at I C
  rw [show Sec ψ ρ 𝒲 1 _ = _ from S1] at w
  rw [show Sec ψ ρ 𝒲 (w0 v 1 n) _ = _ from S2] at w'
  rw [S1, S2] at I C
  obtain ⟨f, hf, nz, this⟩ := pt_val D sb U1 U2 x1 x2 e ω0 (fun f hf => ⟨(I f hf).1, (I f hf).2.1, (I f hf).2.2.1⟩) w w' X0
    n1 n2 n3 n4 n5 n6 n7 n8 n9
  have := this _ (((C.2 ⟨Λ', w', f, hf, nz⟩).1 _).2 rfl Λ Λ' w w' _ hf)
  have s1 : (qv v : ℂ) ^ (-(1 - s)) = (Xs v s)⁻¹ * (qc v)⁻¹ := by
    rw [Xs, ← Complex.cpow_neg, neg_neg, neg_sub, Complex.cpow_sub _ _ qc0, Complex.cpow_one]; rfl
  rw [this, k2, s1, Complex.cpow_int_mul, eq_inv_of_mul_eq_one_left (residueCard_cpow_mul_negPow s), ← Xs]
  congr 1
  · simp only [mul_inv, _root_.zpow_neg, mul_zpow, inv_inv]; ring
  · exact Finset.prod_congr rfl fun a _ => by cases a <;> simp only [soEig, so, Option.elim, Sum.elim_inl, Sum.elim_inr] <;> ring
end LocalCoefficients.SymplecticLocalCoefficients
end
end
