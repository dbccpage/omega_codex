import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.LocalRing
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TowerLinkDeterminant
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

structure IsAdd (e : Γ → ℤ_[p]) : Prop where
  cont : Continuous e
  map_mul : ∀ a b, e (a * b) = e a + e b

theorem IsAdd.one {e : Γ → ℤ_[p]} (h : IsAdd e) : e 1 = 0 := by
  have := h.map_mul 1 1
  rw [one_mul] at this
  simpa using this

theorem padicIntHom_eq (z : ℤ_[p]) : padicIntHom p Ω z = ((PadicInt.toZMod z).val : Ω) := by
  rw [← padicIntHom_unique ((ZMod.castHom (dvd_refl p) Ω).comp PadicInt.toZMod), RingHom.comp_apply, ZMod.castHom_apply, ZMod.natCast_val]

theorem univ_apply {R : Type} [CommRing R] (μ : Iwasawa R Γ) : Pt.univ R Γ μ = μ := rfl

include p in
theorem aug_of' (a : Γ) : aug Ω Γ (of Ω a) = 1 := by simp

section General
variable {R : Type} [CommRing R] [PComplete p R]

theorem moment_algebraMap_eq_zero {e : Γ → ℤ_[p]} (h : IsAdd e) (r : R) : measureIntegral (algebraMap R (Iwasawa R Γ) r) e = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, moment_smul_left _ h.cont, ← map_one (of R (G := Γ)), measureIntegral_of h.cont, h.one, map_zero, mul_zero]

theorem moment_mul_leibniz {e : Γ → ℤ_[p]} (h : IsAdd e) (μ ν : Iwasawa R Γ) :
    measureIntegral (μ * ν) e = measureIntegral μ e * aug R Γ ν + aug R Γ μ * measureIntegral ν e := by
  have := dvd_moment_mul_sub_sum (R := R) μ ν (f := e) (u := ![e, 1]) (v := ![1, e]) (c := 0) h.cont
    (Fin.forall_fin_two.2 ⟨h.cont, continuous_const⟩) (Fin.forall_fin_two.2 ⟨continuous_const, h.cont⟩) fun a b => by
      simp [Fin.sum_univ_two, h.map_mul]
  simpa [Fin.sum_univ_two, sub_eq_zero] using this
end General

theorem aug_padicIntHom (z : ℤ_[p]) : aug Ω Γ (padicIntHom p (Iwasawa Ω Γ) z) = padicIntHom p Ω z :=
  map_padicIntHom₂ (aug Ω Γ).toRingHom z

theorem moment_algebraMap {e : Γ → ℤ_[p]} (h : IsAdd e) (r : Ω) : measureIntegral (algebraMap Ω (Iwasawa Ω Γ) r) e = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, moment_smul_left _ h.cont, ← map_one (of Ω (G := Γ)), measureIntegral_of h.cont, h.one, map_zero, mul_zero]

theorem moment_of_sub_one {e : Γ → ℤ_[p]} (h : IsAdd e) (a : Γ) : measureIntegral (of Ω a - 1) e = padicIntHom p Ω (e a) := by
  have := moment_add_left (of Ω a - 1) 1 h.cont
  rw [sub_add_cancel, measureIntegral_of h.cont, ← map_one (algebraMap Ω (Iwasawa Ω Γ)), moment_algebraMap h, add_zero, map_one] at this
  exact this.symm

theorem moment_mul₂ {e : Γ → ℤ_[p]} (h : IsAdd e) (μ ν : Iwasawa Ω Γ) :
    measureIntegral (μ * ν) e = measureIntegral μ e * aug Ω Γ ν + aug Ω Γ μ * measureIntegral ν e := by
  have := dvd_moment_mul_sub_sum (R := Ω) μ ν (f := e) (u := ![e, 1]) (v := ![1, e]) (c := 0) h.cont
    (Fin.forall_fin_two.2 ⟨h.cont, continuous_const⟩) (Fin.forall_fin_two.2 ⟨continuous_const, h.cont⟩) fun a b => by
      simp [Fin.sum_univ_two, h.map_mul]
  simpa [Fin.sum_univ_two, sub_eq_zero] using this

include p in
theorem aug_mem_iff (μ : Iwasawa Ω Γ) : aug Ω Γ μ = 0 ↔ μ ∈ maximalIdeal (Iwasawa Ω Γ) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, Iwasawa.isUnit_iff (p := p), isUnit_iff_ne_zero, not_not]

include p in
theorem augIdeal_univ : augIdeal Ω (Set.univ : Set Γ) = maximalIdeal (Iwasawa Ω Γ) :=
  (ker_aug (p := p)).symm.trans (Ideal.ext fun μ => RingHom.mem_ker.trans (aug_mem_iff (p := p) μ))

include p in
theorem der_eq_zero (D : Iwasawa Ω Γ → Ω) (hadd : ∀ μ ν, D (μ + ν) = D μ + D ν)
    (hmul : ∀ μ ν, D (μ * ν) = D μ * aug Ω Γ ν + aug Ω Γ μ * D ν) (hof : ∀ a, D (of Ω a) = 0)
    (halg : ∀ r, D (algebraMap Ω _ r) = 0) (μ : Iwasawa Ω Γ) : D μ = 0 := by
  have key : ∀ ν ∈ Ideal.span ((fun a : Γ => of Ω a - 1) '' Set.univ), aug Ω Γ ν = 0 ∧ D ν = 0 := by
    intro ν hν
    induction hν using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, -, rfl⟩ := hx
      refine ⟨by simp [aug_of' (p := p)], ?_⟩
      have := hadd (of Ω a - 1) (algebraMap Ω _ 1)
      rw [halg, add_zero, map_one, sub_add_cancel, hof] at this
      exact this.symm
    | zero => exact ⟨map_zero _, by simpa using halg 0⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [hadd, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx => exact ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero], by rw [smul_eq_mul, hmul, hx.1, hx.2, mul_zero, mul_zero, add_zero]⟩
  have h1 : μ - algebraMap Ω _ (aug Ω Γ μ) ∈ augIdeal Ω (Set.univ : Set Γ) := by
    rw [← ker_aug (p := p), RingHom.mem_ker]; simp
  have := hadd (μ - algebraMap Ω _ (aug Ω Γ μ)) (algebraMap Ω _ (aug Ω Γ μ))
  rw [sub_add_cancel, (key _ h1).2, halg, add_zero] at this
  exact this

theorem aug_moment_univ_taylor {f : Γ → ℤ_[p]} (hf : IsAdd f) (ν : Iwasawa Ω Γ) :
    aug Ω Γ (measureIntegral ((Pt.univ Ω Γ).taylor ν) f) = measureIntegral ν f := by
  refine sub_eq_zero.1 (der_eq_zero (p := p) (fun ν => aug Ω Γ (measureIntegral ((Pt.univ Ω Γ).taylor ν) f) - measureIntegral ν f) (fun a b => ?_) (fun a b => ?_)
    (fun a => ?_) (fun r => ?_) ν)
  · simp only [map_add, moment_add_left _ _ hf.cont]; ring
  · simp only [map_mul, moment_mul_leibniz hf, Pt.aug_taylor, univ_apply, map_add]; ring
  · rw [Pt.taylor_of, Pt.coe_chr, univ_apply, ← Algebra.smul_def, moment_smul_left _ hf.cont, measureIntegral_of hf.cont, measureIntegral_of hf.cont, map_mul,
      aug_of' (p := p), aug_padicIntHom, one_mul, sub_self]
  · rw [Pt.taylor_algebraMap, moment_algebraMap_eq_zero hf, moment_algebraMap hf, map_zero, sub_zero]

theorem moment_moment_taylor {f e : Γ → ℤ_[p]} (hf : IsAdd f) (he : IsAdd e) (ν : Iwasawa Ω Γ) :
    measureIntegral (measureIntegral ((Pt.univ Ω Γ).taylor ν) f) e = measureIntegral ν (f * e) := by
  refine sub_eq_zero.1 (der_eq_zero (p := p) (fun ν => measureIntegral (measureIntegral ((Pt.univ Ω Γ).taylor ν) f) e - measureIntegral ν (f * e)) (fun a b => ?_)
    (fun a b => ?_) (fun a => ?_) (fun r => ?_) ν)
  · simp only [map_add, moment_add_left _ _ hf.cont, moment_add_left _ _ he.cont, moment_add_left _ _ (hf.cont.mul he.cont)]; ring
  · have h2 := dvd_moment_mul_sub_sum (R := Ω) a b (f := f * e) (u := ![f * e, f, e, 1]) (v := ![1, e, f, f * e])
      (c := 0) (hf.cont.mul he.cont)
      (by intro i; fin_cases i; exacts [hf.cont.mul he.cont, hf.cont, he.cont, continuous_const])
      (by intro i; fin_cases i; exacts [continuous_const, he.cont, hf.cont, hf.cont.mul he.cont])
      fun a b => by simp [Fin.sum_univ_four, hf.map_mul, he.map_mul]; ring
    simp [Fin.sum_univ_four, sub_eq_zero] at h2
    simp only [map_mul, moment_mul_leibniz hf, Pt.aug_taylor, univ_apply, moment_add_left _ _ he.cont, moment_mul₂ he, aug_moment_univ_taylor hf, h2]
    ring
  · rw [Pt.taylor_of, Pt.coe_chr, univ_apply, ← Algebra.smul_def, moment_smul_left _ hf.cont, measureIntegral_of hf.cont, moment_mul₂ he, measureIntegral_of he.cont,
      measureIntegral_of (hf.cont.mul he.cont), aug_padicIntHom, aug_of' (p := p), ← map_padicIntHom₂ (algebraMap Ω (Iwasawa Ω Γ)), moment_algebraMap he,
      Pi.mul_apply, map_mul]
    ring
  · rw [Pt.taylor_algebraMap, moment_algebraMap_eq_zero hf, moment_zero_left he.cont, Algebra.algebraMap_eq_smul_one,
      moment_smul_left _ (hf.cont.mul he.cont), ← map_one (of Ω (G := Γ)), measureIntegral_of (hf.cont.mul he.cont), Pi.mul_apply, hf.one, zero_mul,
      map_zero, mul_zero, sub_zero]

theorem sub_sum_mem {ι : Type} [Fintype ι] [DecidableEq ι] {J : Ideal (Iwasawa Ω Γ)} {B : Set Γ} (hB : augIdeal Ω B ≤ J)
    (e : ι → Γ → ℤ_[p]) (he : ∀ i, IsAdd (e i)) (g : ι → Γ) (hg : ∀ i j, PadicInt.toZMod (e i (g j)) = if i = j then 1 else 0)
    (H : ∀ φ : Γ →* Multiplicative (ZMod p), (∀ b ∈ B, φ b = 1) → ∀ a, (∀ i, PadicInt.toZMod (e i a) = 0) → φ a = 1)
    (μ : Iwasawa Ω Γ) (hμ : aug Ω Γ μ = 0) :
    μ - ∑ i, algebraMap Ω _ (measureIntegral μ (e i)) * (of Ω (g i) - 1) ∈ J ⊔ maximalIdeal (Iwasawa Ω Γ) ^ 2 := by
  set K := J ⊔ maximalIdeal (Iwasawa Ω Γ) ^ 2
  let q := Ideal.Quotient.mk K
  have hm : ∀ a : Γ, of Ω a - 1 ∈ maximalIdeal (Iwasawa Ω Γ) := fun a => (aug_mem_iff (p := p) _).1 (by simp [aug_of' (p := p)])
  let L : Γ →* Multiplicative (Iwasawa Ω Γ ⧸ K) := .mk' (fun a => .ofAdd (q (of Ω a - 1))) fun a b => by
    rw [← ofAdd_add, ← map_add]
    refine congrArg _ (Ideal.Quotient.eq.2 (Ideal.mem_sup_right ?_))
    rw [sq]
    convert Ideal.mul_mem_mul (hm a) (hm b) using 1
    rw [map_mul]; ring
  have hp : ∀ z : Iwasawa Ω Γ ⧸ K, p • z = 0 := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  let _ : Module (ZMod p) (Iwasawa Ω Γ ⧸ K) := AddCommGroup.zmodModule hp
  let bas := Module.Basis.ofVectorSpace (ZMod p) (Iwasawa Ω Γ ⧸ K)
  have hL : ∀ a, (∀ i, PadicInt.toZMod (e i a) = 0) → q (of Ω a - 1) = 0 := by
    intro a ha
    refine bas.forall_coord_eq_zero_iff.1 fun i => ?_
    have := H ((AddMonoidHom.toMultiplicative (bas.coord i).toAddMonoidHom).comp L) (fun b hb => ?_) a ha
    · exact congrArg Multiplicative.toAdd this
    · show Multiplicative.ofAdd ((bas.coord i).toAddMonoidHom (q (of Ω b - 1))) = 1
      rw [show q (of Ω b - 1) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_sup_left (hB (Ideal.subset_span ⟨b, hb, rfl⟩))), map_zero]
      rfl
  have hgen : ∀ a, q (of Ω a - 1) = ∑ i, q (algebraMap Ω _ (padicIntHom p Ω (e i a))) * q (of Ω (g i) - 1) := by
    intro a
    let k : ι → ℕ := fun i => (PadicInt.toZMod (e i a)).val
    let c := ∏ i, g i ^ k i
    let φ : ι → Γ →* Multiplicative (ZMod p) := fun i => .mk' (fun b => .ofAdd (PadicInt.toZMod (e i b))) fun x y => by
      rw [(he i).map_mul, map_add, ofAdd_add]
    have hc : ∀ i, PadicInt.toZMod (e i (a / c)) = 0 := fun i => by
      show (φ i (a / c)).toAdd = 0
      rw [map_div, map_prod, toAdd_div, toAdd_prod]
      simp [φ, hg, k, map_pow, -ZMod.natCast_val, ZMod.natCast_zmod_val, -PadicInt.val_toZMod_eq_zmodRepr]
    have e1 : L a = L c * L (a / c) := by rw [← map_mul, mul_div_cancel]
    have e2 : L (a / c) = 1 := congrArg Multiplicative.ofAdd (hL _ hc)
    rw [e2, mul_one] at e1
    have := congrArg Multiplicative.toAdd e1
    simp only [c, map_prod, map_pow, toAdd_prod, toAdd_pow] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    show k i • q (of Ω (g i) - 1) = _
    rw [padicIntHom_eq, map_natCast, map_natCast, nsmul_eq_mul]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have key : ∀ ν ∈ Ideal.span ((fun a : Γ => of Ω a - 1) '' Set.univ),
      aug Ω Γ ν = 0 ∧ q ν = q (∑ i, algebraMap Ω _ (measureIntegral ν (e i)) * (of Ω (g i) - 1)) := by
    intro ν hν
    induction hν using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, -, rfl⟩ := hx
      exact ⟨by simp [aug_of' (p := p)], by simp only [hgen a, map_sum, map_mul, moment_of_sub_one (he _)]⟩
    | zero => exact ⟨map_zero _, by simp [moment_zero_left, (he _).cont]⟩
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by
        simp only [map_add, hx.2, hy.2, moment_add_left _ _ (he _).cont, map_sum, map_mul, add_mul, Finset.sum_add_distrib]⟩
    | smul b x _ hx =>
      refine ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero], ?_⟩
      have h0 : q (b * x) = q (algebraMap Ω _ (aug Ω Γ b)) * q x := by
        rw [← map_mul]
        refine Ideal.Quotient.eq.2 (Ideal.mem_sup_right ?_)
        rw [← sub_mul, sq]
        exact Ideal.mul_mem_mul ((aug_mem_iff (p := p) _).1 (by simp)) ((aug_mem_iff (p := p) _).1 hx.1)
      rw [smul_eq_mul, h0, hx.2]
      simp only [moment_mul₂ (he _), hx.1, mul_zero, zero_add, map_mul, map_sum, Finset.mul_sum, mul_assoc]
  exact (key μ ((ker_aug (p := p)).le hμ)).2

include p in
theorem maximal_le_of_sup {J : Ideal (Iwasawa Ω Γ)} (h : maximalIdeal (Iwasawa Ω Γ) ≤ J ⊔ maximalIdeal (Iwasawa Ω Γ) ^ 2) :
    maximalIdeal (Iwasawa Ω Γ) ≤ J :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (by rw [smul_eq_mul, ← sq]; exact h)

theorem maximal_le₀ {J : Ideal (Iwasawa Ω Γ)} {B : Set Γ} (hB : augIdeal Ω B ≤ J)
    (H : ∀ φ : Γ →* Multiplicative (ZMod p), (∀ b ∈ B, φ b = 1) → ∀ a, φ a = 1) : maximalIdeal (Iwasawa Ω Γ) ≤ J := by
  refine maximal_le_of_sup (p := p) fun μ hμ => ?_
  simpa using sub_sum_mem (ι := Fin 0) hB ![] (fun i => i.elim0) ![] (fun i => i.elim0) (fun φ h a _ => H φ h a) μ ((aug_mem_iff (p := p) μ).2 hμ)

theorem maximal_le₁ {J : Ideal (Iwasawa Ω Γ)} {B : Set Γ} (hB : augIdeal Ω B ≤ J) {e : Γ → ℤ_[p]} (he : IsAdd e) {g : Γ}
    (hg : PadicInt.toZMod (e g) = 1) (H : ∀ φ : Γ →* Multiplicative (ZMod p), (∀ b ∈ B, φ b = 1) → ∀ a, PadicInt.toZMod (e a) = 0 → φ a = 1)
    {f : Iwasawa Ω Γ} (hf : f ∈ J) (hd : measureIntegral f e ≠ 0) : maximalIdeal (Iwasawa Ω Γ) ≤ J := by
  by_cases h0 : aug Ω Γ f = 0
  swap
  · exact le_top.trans (J.eq_top_of_isUnit_mem hf ((Iwasawa.isUnit_iff (p := p) f).2 (isUnit_iff_ne_zero.2 h0))).ge
  have T := fun μ h => sub_sum_mem (ι := Fin 1) hB ![e] (by simp [Fin.forall_fin_one, he]) ![g] (by simp [Fin.forall_fin_one, hg])
    (fun φ h a ha => H φ h a (ha 0)) μ h
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one] at T
  refine maximal_le_of_sup (p := p) fun μ hμ => ?_
  have h1 : of Ω g - 1 ∈ J ⊔ maximalIdeal _ ^ 2 := by
    have := Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral f e)⁻¹) (sub_mem (Ideal.mem_sup_left hf) (T f h0))
    rwa [sub_sub_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at this
  have := add_mem (T μ ((aug_mem_iff (p := p) μ).2 hμ)) (Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral μ e)) h1)
  rwa [sub_add_cancel] at this

theorem maximal_le₂ {J : Ideal (Iwasawa Ω Γ)} {B : Set Γ} (hB : augIdeal Ω B ≤ J) {e e' : Γ → ℤ_[p]} (he : IsAdd e) (he' : IsAdd e')
    {g g' : Γ} (h11 : PadicInt.toZMod (e g) = 1) (h12 : PadicInt.toZMod (e g') = 0) (h21 : PadicInt.toZMod (e' g) = 0)
    (h22 : PadicInt.toZMod (e' g') = 1)
    (H : ∀ φ : Γ →* Multiplicative (ZMod p), (∀ b ∈ B, φ b = 1) →
      ∀ a, PadicInt.toZMod (e a) = 0 → PadicInt.toZMod (e' a) = 0 → φ a = 1)
    {f f' : Iwasawa Ω Γ} (hf : f ∈ J) (hf' : f' ∈ J) (hd : measureIntegral f e ≠ 0) (hz : measureIntegral f e' = 0) (hd' : measureIntegral f' e' ≠ 0) :
    maximalIdeal (Iwasawa Ω Γ) ≤ J := by
  by_cases h0 : aug Ω Γ f = 0
  swap
  · exact le_top.trans (J.eq_top_of_isUnit_mem hf ((Iwasawa.isUnit_iff (p := p) f).2 (isUnit_iff_ne_zero.2 h0))).ge
  by_cases h0' : aug Ω Γ f' = 0
  swap
  · exact le_top.trans (J.eq_top_of_isUnit_mem hf' ((Iwasawa.isUnit_iff (p := p) f').2 (isUnit_iff_ne_zero.2 h0'))).ge
  have T := fun μ h => sub_sum_mem (ι := Fin 2) hB ![e, e'] (by simp [Fin.forall_fin_two, he, he']) ![g, g']
    (by simp [Fin.forall_fin_two, h11, h12, h21, h22]) (fun φ h a ha => H φ h a (ha 0) (ha 1)) μ h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at T
  refine maximal_le_of_sup (p := p) fun μ hμ => ?_
  have h1 : of Ω g - 1 ∈ J ⊔ maximalIdeal _ ^ 2 := by
    have := Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral f e)⁻¹) (sub_mem (Ideal.mem_sup_left hf) (T f h0))
    rwa [sub_sub_cancel, hz, map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at this
  have h2 : of Ω g' - 1 ∈ J ⊔ maximalIdeal _ ^ 2 := by
    have := Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral f' e')⁻¹)
      (sub_mem (sub_mem (Ideal.mem_sup_left hf') (T f' h0')) (Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral f' e)) h1))
    rwa [sub_sub_cancel, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul] at this
  have := add_mem (T μ ((aug_mem_iff (p := p) μ).2 hμ)) (add_mem (Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral μ e)) h1)
    (Ideal.mul_mem_left _ (algebraMap Ω _ (measureIntegral μ e')) h2))
  rwa [sub_add_cancel] at this

end ArtinAllFieldsProofs.TowerLinkDeterminant
