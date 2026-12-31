import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem sph_reidx (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} : (reidx e ρ).Sph ↔ ρ.Sph :=
  exists_congr fun y => and_congr_right fun _ => ⟨fun h k hk => by
    have := h (rx e.symm k) (mem_integralGLSubgroup.2 ⟨fun _ _ => (mem_integralGLSubgroup.1 hk).1 _ _, fun _ _ => (mem_integralGLSubgroup.1 hk).2 _ _⟩)
    rwa [reidx_pi, rx_rx_symm] at this,
  fun h k hk => h _ (mem_integralGLSubgroup.2 ⟨fun _ _ => (mem_integralGLSubgroup.1 hk).1 _ _, fun _ _ => (mem_integralGLSubgroup.1 hk).2 _ _⟩)⟩
theorem sph_iso {ρ ρ' : Rp (GLv ι x.v)} : IsIsomorphicRep ρ ρ' → ρ.Sph → ρ'.Sph := fun ⟨e, he⟩ ⟨y, a, b⟩ =>
  ⟨e y, by simpa using a, fun k hk => by rw [← he, b k hk]⟩
variable (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z7 : ZelevinskyGenericUnlinked) (B : SupercuspidalSupportUnique)
include W P
theorem rec_nu (h : Fintype.card ι = 1) (z) : rec' x ι ((triv _).tw z) = {un x z} := by
  rw [rec_tw W P good_triv, rec_triv W P h]; rfl
include Z Z7
theorem seg_sph {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (s : ρ.Sph) {a} (e : rec' x _ ρ = {a}) : (locOf x).unr a.1 := by
  obtain ⟨⟨a, j⟩, t⟩ := a
  have R := isRec P x
  have k : ∀ {m} {ρ' : Rp (GLv (Fin m) x.v)}, ρ'.Good → rec' x _ ρ' = {((a, j), t)} → ρ'.Sph := fun {m ρ'} g' e' => by
    have o : Fin m ≃ ι := Fintype.equivOfCardEq (by rw [← R.dim _ _ g', ← R.dim _ _ g, e, e'])
    exact sph_iso (R.inj _ _ _ (good_reidx o g) g' (by rw [rec_reidx P _ g, e, e'])) ((sph_reidx o).2 s)
  have u : IsUnramifiedIrreducible a := by
    obtain ⟨β, u, e, c, -⟩ := AutomorphicComparison.exists_blocks (Multiset.replicate (j + 1) ()) (fun _ => (locOf x).dim (a, 0))
      (fun _ => 0) (fun _ _ => (W.laws x).dim_pos _) rfl
    have hr : β.r = j + 1 := by simpa using (congrArg Multiset.card e).symm
    choose π g hπ using fun i => R.surj (β.B i) {((a, 0), t)} (by simp [SymmetricPowerDeduction.Loc.parameterDim, c])
    obtain ⟨ρ', g', q⟩ := (Z x _ β π).1 a t fun i => ⟨g i, hπ i⟩
    let i : Fin β.r := ⟨0, by omega⟩
    obtain ⟨b, -⟩ := β.surj i
    have s' := k g' (by rw [R.seg _ β π a t ρ' b.pos (fun i => ⟨g i, hπ i⟩) g' q, hr]; rfl)
    obtain ⟨T, q1, q2⟩ := q
    have := ne_B β i
    obtain ⟨c, z, h⟩ := sph_sc (g i) ((R.sc _ _ this (g i)).2 ⟨_, _, hπ i⟩) ((sph_ind g g' s' q1 q2).2 i)
    have := (hπ i).symm.trans ((rec_iso P (good_tw good_triv z) h).symm.trans (rec_nu W P c z))
    have h2 := unramified_unramifiedPoint (x := x) z
    rw [← Multiset.singleton_inj.1 this] at h2; exact h2.2
  refine ⟨by_contra fun j0 => ?_, u⟩
  obtain ⟨z, hz⟩ := exists_unramifiedPoint_eq u t
  have h : ∀ i : Fin (borel (j + 1)).r, ((triv (GLv ((borel (j + 1)).B i) x.v)).tw z).Good ∧
      rec' x _ ((triv (GLv ((borel (j + 1)).B i) x.v)).tw z) = {((a, 0), t)} :=
    fun i => ⟨good_tw good_triv z, hz ▸ rec_nu W P (card_borel i) z⟩
  obtain ⟨ρ', g', q⟩ := (Z x _ (borel _) _).1 _ _ h
  have e' : rec' x _ ρ' = {((a, j), t)} := R.seg _ (borel _) _ _ _ ρ' j.succ_pos h g' q
  obtain ⟨T, q1, q2⟩ := q
  obtain ⟨f, hf, f0, fK⟩ := (sph_ind (fun i => (h i).1) g' (k g' e') q1 q2).1
  have ev : ∀ g, f g = (‖g.val.det‖ : ℂ) ^ z • f 1 := fun g => by
    obtain ⟨l, p, k, hk, h, rfl⟩ := LA.exists_parabolic_mul_integral (borel (j + 1)) g
    rw [(mem_I.1 hf).2 l p k h, fK k hk, act_eq, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one, h.det,
      norm_prod, cpow_prod _ _ fun _ => norm_nonneg _]
    have : ∀ i, (((triv (GLv ((borel (j + 1)).B i) x.v)).tw z).tw (-rhoB (borel (j + 1)).r i + (borel (j + 1)).rho i)).π (l i)
        = (‖(l i).val.det‖ : ℂ) ^ z • 1 := fun i => by
      rw [rho_borel]
      exact (congrArg (· • _) (show (‖(l i).val.det‖ : ℂ) ^ (-rhoB (j + 1) i + rhoB (j + 1) i) = 1 by
        rw [neg_add_cancel, Complex.cpow_zero])).trans (one_smul ℂ _)
    simp only [this, Lc.map_smul', PiTensorProduct.map_one]; rfl
  have ln := (line g' f0 (c := fun g => (‖g.val.det‖ : ℂ) ^ z) fun g => by
    rw [← q2 g f hf, ← map_smul]; congr 1; funext u
    rw [Pi.smul_apply, rt, ev, ev u, smul_smul, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_comm]).2
  have gp := (W.psi.std x).2
  obtain ⟨_, ⟨Λ, hΛ, y, rfl⟩, h0⟩ := (Z7 x _ _ _ g' gp).2 (by
    rw [e']; intro a ha b hb p
    rw [Multiset.mem_singleton.1 ha, Multiset.mem_singleton.1 hb] at p; exact lt_irrefl _ (prec_lt p))
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h0
  have lt : (0 : Fin (j + 1)) < ⟨1, by have : j ≠ 0 := j0; omega⟩ := by simp [Fin.lt_def]
  refine gp.2 (DFunLike.ext _ _ fun c => Circle.ext ?_)
  have := hΛ _ (LocalHarmonicAnalysis.GelfandKazhdan.unitriangular_transvection lt c) (ρ'.π u y)
  rw [ln, LocalHarmonicAnalysis.GelfandKazhdan.supA_tv_eq_ite_mul, det_of_isUpperTriangular fun a b l => (LocalHarmonicAnalysis.GelfandKazhdan.unitriangular_transvection lt c a b l.le).trans (one_apply_ne l.ne'),
    Finset.prod_eq_one fun a _ => by simpa using LocalHarmonicAnalysis.GelfandKazhdan.unitriangular_transvection lt c a a le_rfl] at this
  exact (mul_right_cancel₀ hu (by simpa using this) : (1 : ℂ) = psi x c).symm
theorem sph_unr {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (s : ρ.Sph) : Unr (rec' x _ ρ) := by
  obtain ⟨β, a, π, e, g, m⟩ := std W P ((isRec P x).dim _ ρ h |>.trans (Fintype.card_fin n))
  obtain ⟨ρ', g', q⟩ := ((Z x _ β π).2 a g (noPrec m)).1
  obtain ⟨T, q1, q2⟩ := quo_iso q ((isRec P x).inj _ _ _ g' h (by rw [(isRec P x).lang _ β π a ρ' g (noPrec m) g' q, e]))
  rw [e, AutomorphicComparison.unr_sum]
  intro i b hb
  rw [Multiset.mem_singleton.1 hb]
  exact seg_sph W P Z Z7 (g i).1 ((sph_ind (fun i => (g i).1) h s q1 q2).2 i) (g i).2
include B
theorem unr_sph {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (u : Unr (rec' x _ ρ)) : ρ.Sph := by
  obtain ⟨β, a, π, e, g, m⟩ := std W P ((isRec P x).dim _ ρ h |>.trans (Fintype.card_fin n))
  have ua : ∀ i, (locOf x).unr (a i).1 := fun i => u _ (e ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩)
  choose z hz using fun i => exists_unramifiedPoint_eq (ua i).2 (a i).2
  have c : ∀ i, Fintype.card (β.B i) = 1 := fun i => by
    rw [← (isRec P x).dim _ _ (g i).1, (g i).2]; simpa [SymmetricPowerDeduction.Loc.parameterDim] using ((W.laws x).unr_dim _ (ua i)).1
  obtain ⟨σ, gσ, s, q⟩ := sph_sq (v := x.v) β z
  refine sph_iso ((isRec P x).inj _ _ _ gσ h ?_) s
  have := supp W P Z B β _ z σ (fun _ => good_triv) gσ q
  have e2 : ∑ i, rec' x _ ((triv (GLv (β.B i) x.v)).tw (z i)) = rec' x _ ρ := by
    rw [e]; exact Finset.sum_congr rfl fun i _ => by rw [rec_nu W P (c i), hz, ← (ua i).1]
  rwa [e2, sup_unr u, sup_unr (sph_unr W P Z Z7 gσ s)] at this
end AutomorphicRepresentationsGL.Red
namespace AutomorphicRepresentationsGL
theorem casselmanUnramifiedClassification_of_zelevinsky (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z7 : ZelevinskyGenericUnlinked) (B : SupercuspidalSupportUnique) : CasselmanUnramifiedClassification := fun x ι _ _ ρ g => by
  let e := (Fintype.equivFin ι).symm
  rw [← Red.sph_reidx e, ← Red.rec_reidx P e g]
  exact ⟨Red.sph_unr W P Z Z7 (Lc.good_reidx e g), Red.unr_sph W P Z Z7 B (Lc.good_reidx e g)⟩
end AutomorphicRepresentationsGL
