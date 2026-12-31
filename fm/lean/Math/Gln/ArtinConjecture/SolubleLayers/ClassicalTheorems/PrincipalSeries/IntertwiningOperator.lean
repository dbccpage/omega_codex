import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.Kirillov
import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.ClassicalResults.PS
open Jacquet
open C.Rec (Unif haar IsSchwartz)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [hp : Fact p.Prime] {K V : Type} [NormedField K] [AddCommGroup V] [Module ℂ_[p] V]
  (ρ : Representation ℂ_[p] (GL (Fin N) K) V) (ℓ : V →ₗ[ℂ_[p]] ℂ_[p]) (X : (Fin N → Kˣ) →* ℂ_[p]ˣ) (md : Kˣ →* ℂ_[p]ˣ) (i j : Fin N)

structure IsEig : Prop where
  el : ∀ k l, k < l → ∀ b v, ℓ (ρ (el k l b) v) = ℓ v
  diag : ∀ t v, ℓ (ρ (diag t) v) = X t * ℓ v

def cl : (Kˣ →* ℂ_[p]ˣ) ⧸ Subgroup.zpowers md := X.comp (MonoidHom.mulSingle (fun _ => Kˣ) i)

def cell : V →ₗ[ℂ_[p]] K → ℂ_[p] := .pi fun x => ℓ ∘ₗ ρ (Jacquet.refl i j (-1)) ∘ₗ ρ (el i j x)

theorem cell_apply (v x) : cell ρ ℓ i j v x = ℓ (ρ (Jacquet.refl i j (-1)) (ρ (el i j x) v)) := rfl

theorem exists_cl_swap (n : ℕ) : ∃ Y : (Fin N → Kˣ) →* ℂ_[p]ˣ, (∀ t, Y t = X (t ∘ Equiv.swap i j) / md (t j / t i) ^ n) ∧
    ∀ k, cl Y md k = cl X md (Equiv.swap i j k) := by
  refine ⟨X.comp (.mk' (· ∘ Equiv.swap i j) fun _ _ => rfl) / md.comp (Pi.evalMonoidHom (fun _ => Kˣ) j / Pi.evalMonoidHom (fun _ => Kˣ) i) ^ n,
    fun _ => rfl, fun k => QuotientGroup.eq.2 ⟨(if j = k then n else 0 : ℤ) - if i = k then n else 0, MonoidHom.ext fun s => ?_⟩⟩
  have : (Pi.mulSingle k s : Fin N → Kˣ) ∘ Equiv.swap i j = Pi.mulSingle (Equiv.swap i j k) s := by
    funext l; simp [Pi.mulSingle_apply, Equiv.swap_apply_eq_iff]
  simp [this, Pi.mulSingle_apply]
  split_ifs <;> simp

variable {ρ ℓ X md i j}

theorem cell_elementary_eq_translate (a : K) (v) : cell ρ ℓ i j (ρ (el i j a) v) = fun x => cell ρ ℓ i j v (x + a) := by
  funext x; simp [cell_apply, elementary_add]

namespace IsEig
variable (E : IsEig ρ ℓ X) (lt : i < j)
include E lt

theorem cell_diag (t v) :
    cell ρ ℓ i j (ρ (Jacquet.diag t) v) = (X (t ∘ Equiv.swap i j) : ℂ_[p]) • fun x => cell ρ ℓ i j v ((t j / t i : Kˣ) * x) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, cell_apply, ← E.diag, ← rep_mul]
  rw [← mul_assoc (Jacquet.diag _), diag_refl lt.ne (by simp), mul_assoc, diag_mul_elementary lt.ne]
  simp [Function.comp_def]

theorem cell_refl (v) (x : Kˣ) :
    cell ρ ℓ i j (ρ (Jacquet.refl i j (-1)) v) x = X (Pi.mulSingle i x⁻¹ * Pi.mulSingle j x) * cell ρ ℓ i j v (-(x : K)⁻¹) := by
  rw [cell_apply, cell_apply, ← E.diag, ← E.el i j lt (x : K)⁻¹, Jacquet.diag.map_mul, ← dg, ← dg]
  simp only [← rep_mul]
  have ne := lt.ne; have := x.ne_zero
  refine congrArg (fun g => ℓ (ρ g v)) (act_ext fun y m => ?_)
  simp only [act_mul, act_elementary₂ ne, act_diagonal_single, act_refl ne (neg_ne_zero.2 (one_ne_zero (α := K))), Units.val_inv_eq_inv_val]
  grind

theorem cell_zero {v} (h : ℓ v = 0) : cell ρ ℓ i j (ρ (Jacquet.refl i j (-1)) v) 0 = 0 := by
  have ne := lt.ne
  have : Jacquet.refl i j (-1 : K) * Jacquet.refl i j (-1) = dg i (-1) * dg j (-1) := act_ext fun y m => by
    simp only [act_mul, act_diagonal_single, act_refl ne (neg_ne_zero.2 (one_ne_zero (α := K))), Units.val_neg, Units.val_one]; grind
  rw [cell_apply, ← rep_mul, ← rep_mul, elementary_zero₂, mul_one, this, rep_mul, dg, dg, E.diag, E.diag, h]
  simp

theorem cell_apply_el_eq_of_ne (adj : i.1 + 1 = j) {k l} (h : k < l) (n : ¬ (k = i ∧ l = j)) (b v) :
    cell ρ ℓ i j (ρ (Jacquet.el k l b) v) = cell ρ ℓ i j v := by
  let P (f : V → ℂ_[p]) := ∀ k l, k < l → ¬ (k = i ∧ l = j) → ∀ b v, f (ρ (Jacquet.el k l b) v) = f v
  have key {f} (a c) (x : K) (e : a = i ∧ c = j ∨ a = j ∧ c = i) (hf : P f) : P fun v => f (ρ (Jacquet.el a c x) v) := fun k l h n b v => by
    have ac : a ≠ c := by omega
    dsimp only
    rw [← rep_mul]
    rcases eq_or_ne a l with rfl | al
    · rw [elementary_commutator_right h.ne ac (by omega), mul_assoc, elementary_comm (by omega) ac ac (by omega), rep_mul, rep_mul, hf _ _ h n, hf _ _ (by omega) (by omega)]
    rcases eq_or_ne c k with rfl | ck
    · rw [elementary_commutator_left h.ne ac al, mul_assoc, elementary_comm al ac al ac.symm, rep_mul, rep_mul, hf _ _ h n, hf _ _ (by omega) (by omega)]
    · rw [elementary_comm h.ne ac al ck, rep_mul, hf _ _ h n]
  funext x
  simp only [cell_apply, Jacquet.refl, rep_mul]
  have h1 := key (f := ℓ) j i (-(-1)⁻¹) (by simp) fun k l h _ => E.el k l h
  have h2 := key (f := ℓ ∘ ρ (Jacquet.el j i (-(-1)⁻¹))) i j (-1) (by simp) h1
  have h3 := key (f := ℓ ∘ ρ (Jacquet.el j i (-(-1)⁻¹)) ∘ ρ (Jacquet.el i j (-1))) j i (-(-1)⁻¹) (by simp) h2
  exact key (f := ℓ ∘ ρ (Jacquet.el j i (-(-1)⁻¹)) ∘ ρ (Jacquet.el i j (-1)) ∘ ρ (Jacquet.el j i (-(-1)⁻¹))) i j x (by simp) h3 k l h n b v

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (sm : Smooth ρ)
include sm

theorem schwartz {v} (h : ℓ v = 0) : IsSchwartz (cell ρ ℓ i j v) := by
  have := C.Rec.LF.proper p K
  have lc v : IsLocallyConstant (cell ρ ℓ i j v) :=
    ((sm.locallyConstant v).comp_continuous (continuous_elementary lt.ne)).comp fun v => ℓ (ρ (Jacquet.refl i j (-1)) v)
  obtain ⟨v, rfl⟩ := (ρ.apply_bijective (Jacquet.refl i j (-1))).2 v
  refine ⟨lc _, ?_⟩
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_inv₀_cobounded.neg.eventually ((lc v).eventually_eq _), Bornology.eventually_ne_cobounded 0] with x e x0
  refine (E.cell_refl lt v (.mk0 x x0)).trans ?_
  rw [Units.val_mk0, e]; simp [cell_apply, h]

variable (U : Unif p K) (hmd : ∀ (c : Kˣ) (m : ℤ), ‖(c : K)‖ = ‖U.π‖ ^ m → md c = ((p : ℂ_[p]) ^ U.f) ^ (-m))
  (gen : cl X md i ≠ cl X md j) {M : Submodule ℂ_[p] V} (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M) (ne : ∃ v ∈ M, ℓ v ≠ 0)
include hmd gen hM ne

theorem exists_haar : ∃ v ∈ M, ℓ v = 0 ∧ haar p K (cell ρ ℓ i j v) ≠ 0 := by
  by_contra! H
  obtain ⟨v, hv, v0⟩ := ne
  refine gen.symm (QuotientGroup.eq.2 ⟨(2 : ℕ), MonoidHom.ext fun a => ?_⟩)
  obtain ⟨m, hm⟩ := U.exists_zpow a.ne_zero
  have := special U (W := (M ⊓ LinearMap.ker ℓ).map (cell ρ ℓ i j)) (μ := fun x => X (Pi.mulSingle i x⁻¹ * Pi.mulSingle j x)) ?_ ?_ ?_ ?_ ?_ hm
  · rw [← hmd a m hm] at this
    have : (X (Pi.mulSingle i a))⁻¹ * X (Pi.mulSingle j a) * md a ^ 2 = 1 := Units.ext (by simpa [Pi.mulSingle_inv] using this)
    simp only [zpow_natCast]
    simpa using eq_inv_of_mul_eq_one_right this
  · rintro _ ⟨w, ⟨h1, h2 : ℓ w = 0⟩, rfl⟩ c c0 b
    refine (Submodule.smul_mem_iff _ (X (Pi.mulSingle j (.mk0 c c0) ∘ Equiv.swap i j)).ne_zero).1
      ⟨ρ (dg j (.mk0 c c0)) (ρ (Jacquet.el i j b) w), ⟨hM _ _ (hM _ _ h1), by simp [dg, E.diag, E.el i j lt, h2]⟩, ?_⟩
    simp [dg, E.cell_diag lt, cell_elementary_eq_translate, lt.ne]
  · obtain ⟨Y, hY, cY⟩ := exists_cl_swap X md i j 0
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 (show Y ≠ X from fun e => gen (by simpa [e] using cY i))
    obtain ⟨w, hw, w0⟩ : ∃ w ∈ M, cell ρ ℓ i j w 0 ≠ 0 := ⟨_, hM (Jacquet.refl i j (-1))⁻¹ v hv, by simpa [cell_apply]⟩
    have z : ℓ (ρ (Jacquet.diag t) w - (X t : ℂ_[p]) • w) = 0 := by simp [E.diag]
    refine ⟨_, ⟨_, ⟨sub_mem (hM _ _ hw) (M.smul_mem _ hw), z⟩, rfl⟩, E.schwartz lt sm z, ?_⟩
    simpa [E.cell_diag lt, sub_eq_zero, w0, hY, Units.ext_iff] using ht
  · rintro _ ⟨w, h, rfl⟩; exact H w h.1 h.2
  · have := ((sm.locallyConstant v).comp_continuous (continuous_diag.comp
      (((continuous_mulSingle i).comp continuous_inv).mul (continuous_mulSingle (A := fun _ => Kˣ) j)))).comp (ℓ · / ℓ v)
    simpa only [Function.comp_def, E.diag, mul_div_cancel_right₀ _ v0, Pi.mul_apply] using this
  · rintro _ ⟨w, h, rfl⟩ z
    exact ⟨_, ⟨_, ⟨hM _ _ h.1, by simpa [cell_apply] using z⟩, rfl⟩, E.cell_zero lt h.2, E.cell_refl lt w⟩

theorem exists_swap (adj : i.1 + 1 = j) : ∃ ℓ' Y, IsEig ρ ℓ' Y ∧ (∃ v ∈ M, ℓ' v ≠ 0) ∧ ∀ k, cl Y md k = cl X md (Equiv.swap i j k) := by
  obtain ⟨Y, hY, cY⟩ := exists_cl_swap X md i j 1
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 (show Y ≠ X from fun e => gen (by simpa [e] using cY i))
  obtain ⟨I, hI⟩ : ∃ I : V →ₗ[ℂ_[p]] ℂ_[p], ∀ v, I v = haar p K (cell ρ ℓ i j v) := ⟨haar p K ∘ₗ cell ρ ℓ i j, fun _ => rfl⟩
  have hd t v (h : ℓ v = 0) : I (ρ (Jacquet.diag t) v) = Y t * I v := by
    obtain ⟨m, hm⟩ := U.exists_zpow (t j / t i).ne_zero
    have := (E.schwartz lt sm h).haar_affine U hm 0
    simp only [add_zero] at this
    rw [hI, hI, E.cell_diag lt, map_smul, this, hY, pow_one, Units.val_div_eq_div_val, hmd _ _ hm]
    simp [mul_assoc]
  have he k l (h : k < l) b v : I (ρ (Jacquet.el k l b) v) = I v := by
    by_cases n : k = i ∧ l = j
    swap; rw [hI, hI, E.cell_apply_el_eq_of_ne lt adj h n]
    obtain ⟨rfl, rfl⟩ := n
    have h0 v (z : ℓ v = 0) : I (ρ (Jacquet.el k l b) v) = I v := by
      simpa [hI, cell_elementary_eq_translate] using (E.schwartz lt sm z).haar_affine U (c := 1) (j := 0) (by simp) b
    have add (n : ℕ) : I (ρ (Jacquet.el k l (n * b)) v) - I v = n * (I (ρ (Jacquet.el k l b) v) - I v) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := h0 (ρ (Jacquet.el k l (n * b)) v - v) (by simp [E.el k l h])
        simp only [map_sub] at this
        rw [add_comm n, Nat.cast_add, Nat.cast_one, one_add_mul, elementary_add, rep_mul]
        push_cast; linear_combination this + ih
    obtain ⟨n, hn⟩ := ((((continuous_elementary h.ne).tendsto' (0 * b) 1 (by simp)).comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (C.Rec.LF.norm_p_lt p K)).mul_const b)).eventually (sm v)).exists
    simp only [Function.comp] at hn
    simpa [hn, hp.out.ne_zero, sub_eq_zero] using add (p ^ n)
  refine ⟨I ∘ₗ ρ (Jacquet.diag s) - (X s : ℂ_[p]) • I, Y, ⟨fun k l h b v => ?_, fun t v => ?_⟩, ?_, cY⟩ <;>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  · rw [← rep_mul, diag_mul_elementary h.ne, rep_mul, he k l h, he k l h]
  · rw [← rep_mul, ((Commute.all s t).map Jacquet.diag).eq]
    simpa using hd t (ρ (Jacquet.diag s) v - (X s : ℂ_[p]) • v) (by simp [E.diag])
  · obtain ⟨v, hv, z, n⟩ := E.exists_haar lt sm U hmd gen hM ne
    refine ⟨v, hv, ?_⟩
    rw [hd s v z]
    simpa [hI, sub_eq_zero, n, Units.ext_iff] using hs

end IsEig
end ArtinSoluble.ClassicalResults.PS
