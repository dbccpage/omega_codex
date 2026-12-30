import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.SmoothDual
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F}
def it : GLv ι v →* GLv ι v where
  toFun a := ⟨(a⁻¹).valᵀ, a.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp only [_root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem invTranspose_val (g : GLv ι v) (a b) : (it g).val a b = (g⁻¹).val b a := rfl
theorem invTranspose_invTranspose₃ (g : GLv ι v) : it (it g) = g := Units.ext rfl
theorem continuous_invTranspose₃ : Continuous (it : GLv ι v → GLv ι v) :=
  cont_gl (fun i j => gl_inv_entry_cont j i) fun i j => gl_entry_cont j i
theorem norm_det_invTranspose (g : GLv ι v) : ‖(it g).val.det‖ = ‖g.val.det‖⁻¹ := by
  show ‖(g⁻¹).valᵀ.det‖ = _
  rw [det_transpose, Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
def du (ρ : Rp (GLv ι v)) : Rp (GLv ι v) := ⟨ρ.Y, ρ.π.comp it⟩
theorem good_dual₂ {ρ : Rp (GLv ι v)} (h : ρ.Good) : (du ρ).Good :=
  ⟨fun y => (h.1 y).preimage continuous_invTranspose₃, h.2.1, fun W hW => h.2.2 W fun g y hy => hW (it g) y hy⟩
theorem norm_det_it_cpow (g : GLv ι v) (z : ℂ) : (‖(it g).val.det‖ : ℂ) ^ z = (‖g.val.det‖ : ℂ) ^ (-z) := by
  rw [norm_det_invTranspose, Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_ne_zero.symm
theorem du_tw_eq_tw_neg (ρ : Rp (GLv ι v)) (z) : du (ρ.tw z) = (du ρ).tw (-z) :=
  congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g => congrArg (· • ρ.π (it g)) (norm_det_it_cpow g z))
theorem du_reidx_comm (e : ι' ≃ ι) (ρ : Rp (GLv ι v)) : du (reidx e ρ) = reidx e (du ρ) := rfl
def th (ρ : Rp (GLv (Fin n) v)) : Rp (GLv (Fin n) v) := reidx Fin.revPerm (du ρ)
theorem th_pi (ρ : Rp (GLv (Fin n) v)) (g) : (th ρ).π g = ρ.π (starGL g) := rfl
def rv (β : Blocks n) : Blocks n := ⟨β.r, fun a => (β.blk a.rev).rev,
  fun _ _ h => Fin.rev_le_rev.2 (β.mono (Fin.rev_le_rev.2 h)),
  fun i => let ⟨a, h⟩ := β.surj i.rev; ⟨a.rev, by simp [h]⟩⟩
def rf (β : Blocks n) (k : Fin β.r) : (rv β).B k ≃ β.B (Fin.revPerm.symm k) :=
  Fin.revPerm.subtypeEquiv fun a => by simp [rv, Fin.rev_eq_iff]
theorem rho_rv_eq_neg_rho_rev (β : Blocks n) (k : Fin β.r) : (rv β).rho k = -β.rho k.rev := by
  unfold Blocks.rho
  rw [← neg_div, neg_sub]
  congr 2
  · exact congrArg Nat.cast (Finset.card_bijective Fin.rev Fin.rev_bijective fun a => by simp [rv, Fin.lt_rev_iff])
  · exact congrArg Nat.cast (Finset.card_bijective Fin.rev Fin.rev_bijective fun a => by simp [rv, Fin.rev_lt_iff])
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)}
def rπ (π : ∀ i, Rp (GLv (β.B i) v)) (k : Fin (rv β).r) : Rp (GLv ((rv β).B k) v) := reidx (rf β k) (du (π _))
def NN (π : ∀ i, Rp (GLv (β.B i) v)) : (⨂[ℂ] i, (π i).Y) ≃ₗ[ℂ] ⨂[ℂ] k, (rπ π k).Y :=
  reindex ℂ (fun i => (π i).Y) Fin.revPerm
theorem ex1 {l} {p : GLv (Fin n) v} (h : β.HasLeviComponent l p) : ∃ l', (rv β).HasLeviComponent l' (starGL p) :=
  Blocks.exists_hasLeviComponent fun _ _ e => h.inv.1 _ _ (Fin.rev_lt_rev.1 e)
theorem ex2 {l} {p : GLv (Fin n) v} (h : (rv β).HasLeviComponent l p) : ∃ l', β.HasLeviComponent l' (starGL p) :=
  Blocks.exists_hasLeviComponent fun a b e => h.inv.1 _ _ (by simpa [rv] using e)
theorem key {l l'} {p : GLv (Fin n) v} (h : β.HasLeviComponent l p) (h' : (rv β).HasLeviComponent l' (starGL p)) (y) :
    NN π (act β π 0 l y) = act (rv β) (rπ π) 0 l' (NN π y) := by
  have e : ∀ k, rx (rf β k) (l' k) = it (l _) := fun k => Units.ext (Matrix.ext fun a b => by
    rw [reindexGL_val₅, ← h'.2, invTranspose_val, starGL_val, ← Pi.inv_apply, ← h.inv.2]; simp [rf])
  rw [act, act, ← Lc.map_smul', ← Lc.map_smul']
  refine (map_reindex (fun i => (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) • (π i).π (l i))
    Fin.revPerm y).symm.trans (congrArg (PiTensorProduct.map · (NN π y)) (funext fun k => ?_))
  show _ = (‖(l' k).val.det‖ : ℂ) ^ _ • (π _).π (it (rx (rf β k) (l' k)))
  rw [← det_reindexGL₂ (rf β k), e, invTranspose_invTranspose₃, norm_det_it_cpow, rho_rv_eq_neg_rho_rev]; simp
theorem fSmooth_comp_starGL {Y : Type} {f : GLv (Fin n) v → Y} (h : FSmooth f) : FSmooth (f ∘ starGL) :=
  smooth_of_eventually_rightTranslate_eq (mem_of_superset (starGL_cont.continuousAt.preimage_mem_nhds
    (h.mem_nhds (by rw [starGL_one]; exact rightTranslate_one₃ _))) fun g e => funext fun u => by
      simpa [rt, starGL_mul] using congrFun e (starGL u))
theorem S1 {f} (hf : f ∈ ParabolicInducedSpace (rv β) (rπ π) 0) : ((NN π).symm ∘ f) ∘ starGL ∈ ParabolicInducedSpace β π 0 :=
  mem_I.2 ⟨fSmooth_comp_starGL ((mem_I.1 hf).1.comp (NN π).symm), fun l p g h => by
    obtain ⟨l', h'⟩ := ex1 h
    simp only [Function.comp_apply]
    rw [starGL_mul, (mem_I.1 hf).2 l' _ _ h', LinearEquiv.symm_apply_eq, key h h', LinearEquiv.apply_symm_apply]⟩
theorem S2 {f} (hf : f ∈ ParabolicInducedSpace β π 0) : ((NN π) ∘ f) ∘ starGL ∈ ParabolicInducedSpace (rv β) (rπ π) 0 :=
  mem_I.2 ⟨fSmooth_comp_starGL ((mem_I.1 hf).1.comp (NN π)), fun l' p g h' => by
    obtain ⟨l, h⟩ := ex2 h'
    simp only [Function.comp_apply]
    rw [starGL_mul, (mem_I.1 hf).2 l _ _ h, key h (by rwa [starGL_starGL])]⟩
theorem quo_th {ρ : Rp (GLv (Fin n) v)} : Quo (ParabolicInducedSpace β π 0) ρ → Quo (ParabolicInducedSpace (rv β) (rπ π) 0) (th ρ) := fun ⟨T, a, b⟩ => by
  let S : (GLv (Fin n) v → ⨂[ℂ] k, (rπ π k).Y) →ₗ[ℂ] (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) :=
    LinearMap.funLeft ℂ _ starGL ∘ₗ (NN π).symm.toLinearMap.compLeft _
  have hS : ∀ f, S f = ((NN π).symm ∘ f) ∘ starGL := fun _ => rfl
  refine ⟨T ∘ₗ S, eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, rfl⟩ : y ∈ (ParabolicInducedSpace β π 0).map T := by simp [a]
    exact ⟨_, S2 hf, congrArg T (funext fun g => by simp [hS])⟩
  · refine Eq.trans (congrArg T (funext fun u => ?_)) (b (starGL g) _ (S1 hf))
    simp [hS, rt, starGL_mul]
theorem exists_dual {ρ : Rp (GLv ι v)} (h : ρ.Good) : ∃ ρ', Rp.Good ρ' ∧ IsDual ρ ρ' := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π h.1 h.2) h.2
  refine ⟨⟨_, LocalHarmonicAnalysis.Jac.sub ρ.π.dual _ (sd_inv ρ.π)⟩, ⟨sd_smooth _, i⟩, (sd ρ.π).subtype.flip, fun e => ?_, fun g y l => ?_⟩
  · obtain ⟨l, hl⟩ := @exists_ne _ i.1 0
    exact hl (Subtype.ext (LinearMap.ext fun y => LinearMap.congr_fun (LinearMap.congr_fun e y) l))
  · show l.1 (ρ.π g⁻¹ (ρ.π g y)) = l.1 y
    rw [LocalHarmonicAnalysis.Jac.pi_inv]
end
theorem twistParameter_real_eq_shift (t : ℝ) (φ : Par x) : twP t φ = shift t φ :=
  Multiset.map_congr rfl fun a _ => by simp [tw1, twistIrr_zero]
variable (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z3 : ZelevinskySquareIntegrable) (Z7 : ZelevinskyGenericUnlinked)
include W P Z3 Z7
theorem rec_dual_of_eq_singleton_zero {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (h : ρ.Good) {a} (e : rec' x _ ρ = {(a, 0)}) :
    rec' x _ (du ρ) = dualP (rec' x _ ρ) := by
  obtain ⟨δ, i⟩ := (Z3 x _ ρ ⟨⟨0, hn⟩⟩ h).2 ⟨a, e⟩
  have gp := (W.psi.std x).2
  have gδ := AutomorphicComparison.sq_good δ
  obtain ⟨_, ⟨Λ, hΛ, y, rfl⟩, h0⟩ := (Z7 x n _ _ gδ gp).2 (by
    rw [← rec_iso P h i, e]; intro a ha b hb p
    rw [Multiset.mem_singleton.1 ha, Multiset.mem_singleton.1 hb] at p; exact lt_irrefl _ (prec_lt p))
  obtain ⟨Q, d, S, H⟩ := LocalHarmonicAnalysis.GelfandKazhdan.exists_gelfandKazhdanData_GL (n := n) gp.1 gp.2
  have := gelfandKazhdan_invariant_bilinForm_of_unitary ⟨LocalHarmonicAnalysis.GelfandKazhdan.small_GL, LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v _ δ.smooth δ.irr, δ.ip_pos, δ.ip_symm, δ.ip_inv⟩ H
    (fun u _ => by simp [Complex.mul_conj, Circle.normSq_coe]) MeasureTheory.Measure.haar δ.irr (l := Λ) hΛ
    (by rintro rfl; exact h0 rfl)
  have d : IsDual (AutomorphicComparison.squareIntegrableRep δ) (th (AutomorphicComparison.squareIntegrableRep δ)) := by simp only [inv_inv] at this; exact this
  rw [rec_iso P h i, ← (isRec P x).dual _ _ (th _) gδ (good_reidx _ (good_dual₂ gδ)) d]
  refine Eq.trans ?_ (rec_reidx P Fin.revPerm (good_dual₂ gδ)).symm
  exact rec_iso P (good_dual₂ h) (let ⟨e, he⟩ := i; ⟨e, fun g => he _⟩)
theorem rec_dual_of_eq_singleton {ρ : Rp (GLv ι x.v)} (hn : Nonempty ι) (h : ρ.Good) {a} (e : rec' x _ ρ = {a}) :
    rec' x _ (du ρ) = {((locOf x).dual a.1, -a.2)} := by
  let o := (Fintype.equivFin ι).symm
  have g := good_reidx o h
  have e1 : rec' x _ ((reidx o ρ).tw (-a.2 : ℝ)) = {(a.1, 0)} := by
    rw [rec_tw W P g, rec_reidx P _ h, e, twistParameter_real_eq_shift]; simp [SymmetricPowerDeduction.Loc.shift]
  have := rec_dual_of_eq_singleton_zero W P Z3 Z7 Fintype.card_pos (good_tw g _) e1
  rw [e1, du_tw_eq_tw_neg, rec_tw W P (good_dual₂ g), du_reidx_comm, rec_reidx P _ (good_dual₂ h), ← Complex.ofReal_neg, twistParameter_real_eq_shift] at this
  have := congrArg (shift (-a.2)) this
  simpa [SymmetricPowerDeduction.Loc.shift, SymmetricPowerDeduction.Loc.dualP] using this
include Z
theorem rec_th {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : rec' x _ (th ρ) = dualP (rec' x _ ρ) := by
  obtain ⟨β, a, π, e, g, m⟩ := std W P ((isRec P x).dim _ ρ h |>.trans (Fintype.card_fin n))
  obtain ⟨ρ', g', q⟩ := ((Z x _ β π).2 a g (noPrec m)).1
  have q := quo_iso q ((isRec P x).inj _ _ _ g' h (by rw [(isRec P x).lang _ β π a ρ' g (noPrec m) g' q, e]))
  rw [(isRec P x).lang _ (rv β) (rπ π) (fun k => ((locOf x).dual (a k.rev).1, -(a k.rev).2)) (th ρ)
    (fun k => ⟨good_reidx _ (good_dual₂ (g _).1), (rec_reidx P _ (good_dual₂ (g _).1)).trans
      (rec_dual_of_eq_singleton W P Z3 Z7 (ne_B _ _) (g _).1 (g _).2)⟩)
    (noPrec fun i j hij => neg_le_neg (m (Fin.rev_le_rev.2 hij))) (good_reidx _ (good_dual₂ h)) (quo_th q), e]
  refine (Equiv.sum_comp Fin.revPerm fun k => ({((locOf x).dual (a k).1, -(a k).2)} : Par x)).trans ?_
  rw [AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing, SymmetricPowerDeduction.Loc.dualP, Multiset.map_map]; rfl
end AutomorphicRepresentationsGL.Red
namespace AutomorphicRepresentationsGL
theorem Red.dual_iso {H : Type} [Group H] {ρ σ τ : AutomorphicComparison.Rp H} : IsDual ρ σ → IsIsomorphicRep τ σ → IsDual ρ τ :=
  fun ⟨B, b0, hB⟩ ⟨e, he⟩ => ⟨B.compl₂ e.toLinearMap, fun z => b0 (LinearMap.ext₂ fun y w => by
    simpa using LinearMap.congr_fun (LinearMap.congr_fun z y) (e.symm w)), fun g y y' => by simp [he, hB]⟩
theorem gk (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z3 : ZelevinskySquareIntegrable) (Z7 : ZelevinskyGenericUnlinked) : GK := fun x n ρ ρ' h e => by
  obtain ⟨σ, g, d⟩ := Red.exists_dual h
  exact Red.dual_iso (Red.dual_iso d ((Lc.isRec P x).inj _ (Red.th ρ) _ (Lc.good_reidx _ (Red.good_dual₂ h)) g
    ((Red.rec_th W P Z Z3 Z7 h).trans ((Lc.isRec P x).dual _ _ _ h g d).symm))) e
end AutomorphicRepresentationsGL
