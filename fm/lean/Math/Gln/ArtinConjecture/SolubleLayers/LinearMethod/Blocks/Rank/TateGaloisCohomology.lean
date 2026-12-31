import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.EulerCharacteristicTateDuality
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [HasQuad K] {δ χ ψ ψ' : Kˣ →ₜ* Cˣ} {k : Emb p K → ℕ}

theorem EulerCharacteristicDuality.exists_weil (u : ∃ u : Kˣ, ‖(u : K)‖ ≠ 1 ∧ ‖(χ u : C) - 1‖ < 1) : ∃ φ : K.fixingSubgroup →ₜ* C, ∀ w, φ (weilToGalois w) = χ (recip w) :=
  (exists_gal χ u).imp fun _ h w => h _ _ ((recip_eq_iff w _).1 rfl)

omit [IsUltrametricDist C] [CompleteSpace C] in
theorem EulerCharacteristicDuality.avoids_iff_ne {φ φ' : K.fixingSubgroup →ₜ* C} {κ : Kˣ → PadicAlgCl p} (h : ∀ w, φ (weilToGalois w) = χ (recip w))
    (h' : ∀ w, φ' (weilToGalois w) = algebraMap _ C (κ (recip w))) : Avoids χ κ ↔ φ ≠ φ' := by
  rw [avoids_iff, recip_surjective.exists]
  simp only [← h, ← h', isUnit_iff_ne_zero, ne_eq, sub_eq_zero, ← not_forall]
  exact not_congr ⟨fun e => DFunLike.ext' (denseRange_weilToGalois.equalizer (map_continuous φ) (map_continuous φ') (funext e)), fun e _ => e ▸ rfl⟩

omit [IsUltrametricDist C] [CompleteSpace C] in
theorem EulerCharacteristicDuality.cyclotomic_galK_eq_recip (w : weil K) : cyclotomicCharacterHom₂ K C (weilToGalois w) = algebraMap _ C ((mono 1 * absK : Kˣ → PadicAlgCl p) (recip w)) := by
  have p0 : (p : ℚ_[p]) ^ deg w.1 ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  have v : (cyc w.1 : ℤ_[p]).valuation = 0 := by
    have := PadicInt.valuation_mul (cyc w.1).ne_zero (cyc w.1)⁻¹.ne_zero; rw [Units.mul_inv, PadicInt.valuation_one] at this; omega
  refine congrArg (algebraMap (PadicAlgCl p) C) ?_
  simp only [Pi.mul_apply, mono, absK, Pi.one_apply, zpow_one]
  rw [← Algebra.norm_eq_prod_embeddings, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_zpow₀, ← map_mul, algNorm_recip,
    Padic.valuation_mul (PadicInt.coe_ne_zero.2 (cyc w.1).ne_zero) p0]
  exact congrArg (algebraMap ℚ_[p] _) (show ((cyc w.1 : ℤ_[p]) : ℚ_[p]) = _ by simp [v, p0])

open Classical in
theorem finrank_gal (hp : p ≠ 2) (u : ∃ u : Kˣ, ‖(u : K)‖ ≠ 1 ∧ ‖(χ u : C) - 1‖ < 1) (h0 : Avoids χ (mono 0)) :
    Module.finrank C (H χ) = Module.finrank ℚ_[p] K + if Avoids χ (mono 1 * absK) then 0 else 1 := by
  obtain ⟨φ, hφ⟩ := EulerCharacteristicDuality.exists_weil u
  have r (w : weil K) : EulerCharacteristicDuality.mat φ (weilToGalois w) = ofChar χ w := Matrix.ext fun _ _ => hφ w
  let f : cocycles (EulerCharacteristicDuality.mat φ) →ₗ[C] H χ := ⟨⟨fun z => ofGal _ z.1, fun a b => ofGal_add r a.2 b.2⟩, fun a z => ofGal_smul r z.2 a⟩
  let b : cocycles (EulerCharacteristicDuality.mat φ) := ⟨fun g _ => φ g - 1, EulerCharacteristicDuality.mem_mat.2 ⟨by fun_prop, fun a b => by rw [map_mul]; ring⟩⟩
  have ker : LinearMap.ker f = C ∙ b := Submodule.ext fun z => (ofGal_eq_zero r z.2).trans (Iff.trans
    ⟨fun ⟨v, h⟩ => ⟨v (), by ext g; simp [h, b, Matrix.mulVec, dotProduct]; ring⟩,
      by rintro ⟨v, rfl⟩; exact ⟨fun _ => v, fun g => by ext; simp [b, Matrix.mulVec, dotProduct]; ring⟩⟩ Submodule.mem_span_singleton.symm)
  have := EulerCharacteristicDuality.finite_cocycles φ
  have := f.finrank_range_add_finrank_ker
  rw [f.range_eq_top.2 fun x => let ⟨z, hz, e⟩ := exists_ofGal r x; ⟨⟨z, hz⟩, e⟩, finrank_top, ker, EulerCharacteristicDuality.finrank_char, finrank_span_singleton fun e =>
    (EulerCharacteristicDuality.avoids_iff_ne (φ' := 1) hφ (by simp [mono])).1 h0 (ContinuousMonoidHom.ext fun g => sub_eq_zero.1 (congrArg (·.1 g ()) e))] at this
  simp only [EulerCharacteristicDuality.avoids_iff_ne hφ EulerCharacteristicDuality.cyclotomic_galK_eq_recip, ne_eq, ite_not]
  split_ifs at this ⊢ <;> omega

theorem shift_dual (F : Frame K) (hp : p ≠ 2) (u : ∃ u : Kˣ, ‖(u : K)‖ ≠ 1 ∧ ‖(χ u : C) - 1‖ < 1) (h0 : Avoids χ (mono 0)) (h2 : Avoids χ (mono 1 * absK))
    (e : ∀ u, (χ u : C) * ψ u = algebraMap _ C (mono 1 u * absK u)) (h : Shift k δ χ) (h' : Shift k ψ ψ')
    (s : Function.Surjective (F.shift h)) : Function.Injective (F.shift h') := by
  obtain ⟨α, hα⟩ := EulerCharacteristicDuality.exists_weil u
  obtain ⟨β, hε⟩ : ∃ β : K.fixingSubgroup →ₜ* C, ∀ g, EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g = α g * β g :=
    have α0 (g) : α g ≠ 0 := ((Group.isUnit g).map α).ne_zero
    ⟨⟨⟨⟨fun g => EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g / α g, by simp⟩, fun a b => by simp only [map_mul, mul_div_mul_comm]⟩, (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C).continuous.div α.continuous α0⟩,
      fun g => (mul_div_cancel₀ _ (α0 g)).symm⟩
  have hβ (w : weil K) : β (weilToGalois w) = ψ (recip w) := mul_left_cancel₀ (χ (recip w)).ne_zero (by rw [e, ← hα, ← hε]; exact EulerCharacteristicDuality.cyclotomic_galK_eq_recip w)
  have rα (w : weil K) : EulerCharacteristicDuality.mat α (weilToGalois w) = ofChar χ w := Matrix.ext fun _ _ => hα w
  have rβ (w : weil K) : EulerCharacteristicDuality.mat β (weilToGalois w) = ofChar ψ w := Matrix.ext fun _ _ => hβ w
  refine (injective_iff_map_eq_zero _).2 fun y y0 => ?_
  obtain ⟨y, hy, rfl⟩ := exists_ofGal rβ y
  obtain ⟨t, ht⟩ := (cls_eq_zero ((F.isPeriod h').mem (gal_mem rβ hy))).1 (((F.isPeriod h').mul_cls (gal_mem rβ hy)).symm.trans y0)
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ((EulerCharacteristicDuality.avoids_iff_ne hα EulerCharacteristicDuality.cyclotomic_galK_eq_recip).1 h2)
  replace hb : β b - 1 ≠ 0 := sub_ne_zero.2 fun k => hb (by rw [hε, k, mul_one])
  refine (ofGal_eq_zero rβ hy).2 ⟨fun _ => y b () / (β b - 1), fun a => funext fun ⟨⟩ => mul_right_cancel₀ hb
    ((EulerCharacteristicDuality.duality hε hy (fun z hz => ?_) a b).trans (by simp [Matrix.mulVec, dotProduct]; field_simp))⟩
  obtain ⟨c, ec⟩ := s (ofGal _ z)
  obtain ⟨c, hc, rfl⟩ := Coh.exists_cls c
  obtain ⟨x, hx⟩ := (cls_eq_iff (gal_mem rα hz) ((F.isPeriod h).mem hc)).1 (ec.symm.trans ((F.isPeriod h).mul_cls hc))
  have hL (v : weil K) := F.isPeriod h v () ()
  generalize ∏ σ, F.ell C σ ^ k σ = l at ht hx hL
  obtain ⟨cy, my⟩ := EulerCharacteristicDuality.mem_mat.1 hy
  have cq : Continuous fun g => y g () * α g := cy.mul α.continuous
  obtain ⟨w, cw, hw⟩ := exists_gal_primitive (r := EulerCharacteristicDuality.mat (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C)) (ρ := EulerCharacteristicDuality.mat ((EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C).comp weilToGalois)) (fun _ => rfl)
    (q := fun a b _ => y a () * α a * z b ()) (continuous_pi fun _ => cq.fst'.mul (EulerCharacteristicDuality.mem_mat.1 hz).1.snd')
    (c := fun w _ => t () * c w () - (y (weilToGalois w) () * α (weilToGalois w)) • w.1 • x ())
    (continuous_pi fun _ => (continuous_const.mul (continuous_pi_iff.1 hc.1 ())).sub ((cq.comp weilToGalois.continuous).smul (continuous_subtype_val.smul continuous_const)))
    fun v w _ => by
      have a1 := congrFun₂ ht v ()
      have a2 := congrArg (v.1 • ·) (congrFun₂ hx w ())
      have a3 := hL v
      have a4 := congrArg (algebraMap C (Per p C)) (show (χ (recip v) : C) * ψ (recip v) = δ (recip v) * ψ' (recip v) by rw [h, h']; ring)
      simp only [cob_apply, tw_apply, hc.2, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique, PUnit.default_eq_unit, Matrix.of_apply,
        ofChar_apply, EulerCharacteristicDuality.mat_apply, ContinuousMonoidHom.comp_toFun, hε, map_mul, my, hα, hβ, map_add, Subgroup.coe_mul, mul_smul (α := Weil p),
        Algebra.smul_def (R := C), smul_sub, smul_mul', smul_algebraMap] at a1 a2 a3 a4 ⊢
      generalize algebraMap C (Per p C) = i at a1 a2 a3 a4 ⊢
      linear_combination v.1 • c w () * (i (δ (recip v)) * a1 + i (y (weilToGalois v) ()) * a3 + v.1 • t () * a4) + i (y (weilToGalois v) ()) * i (χ (recip v)) * a2
  exact ⟨(w · ()), continuous_pi_iff.1 cw (), fun a b => by simpa [Matrix.mulVec, dotProduct] using congrFun (hw a b) ()⟩

end ArtinSoluble.L.Blk.BlockBundleRank
