import Gln.GaussianModel.AllRanks.Base.Defs
import Gln.GaussianModel.MaassForms.Curve.Slopes

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe)

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve Ω G P} {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var} {ι κ : Type} [Finite ι] [Finite κ]
  {A B : Ω.Sub ι} {𝓐 𝓑 : Set (Ω.Sub ι)} {a b c e : ℝ}

omit [Complete Ω] [IsRich Ω] [Complete Ω'] [IsRich Ω'] in
theorem Base.on_emb_iff {F : SubField Ω} (σ : PartialFieldEmb F Ω') (a : F A) {S} : On S (σ A) ↔ On S A := by
  obtain ⟨A, rfl⟩ := F.exists_incl a
  exact (σ.after F.incl fun _ _ => F.incl_mem).on_iff.trans F.incl.on_iff.symm

theorem Base.oscLe_hom {α : Profile G} {l : G.Level G} (h : HalfOscillationLe v A α c) (ρ : v.Hom v' l) (a : v.Subbundle₃ A) (p : 0 < α.mass) :
    HalfOscillationLe v' (ρ.emb A) (l.profile α) (l.scale * c) := by
  have q := l.scale_pos
  refine .of_sections ((ρ.subbundle_emb_iff a.1).2 a) (by simpa using mul_pos q p) 0 (frequently_atTop.2 fun w => ?_)
  obtain ⟨T, m, T', m', le, k, o, o'⟩ := ρ.exists_frame A (max 1 (w / l.scale))
  rw [max_le_iff, div_le_iff₀' q, ← k.width] at le
  refine ⟨_, le.2, fun η z => ⟨T', m', rfl, ρ.emb.on a.1 o', v'.Γ T' (ρ.emb A), v'.const_Γ .., by simp, ?_⟩⟩
  have f : T.Over v.field v.pt := v.field_K m
  have := mul_le_mul_of_nonneg_left (h T m o) q.le
  rw [Frame.jets, k.unit f (by linarith), ← div_div, mul_div_cancel₀ _ q.ne'] at this
  rw [Frame.jets, ρ.Γ_eq m m' k ⟨a.1, o⟩ o', ← k.mark f a.1, ρ.emb.exc_apply_apply (v.const_le (v.const_Γ ..))
    (Maass.Descent.Oscillation.val_mark m ⟨a.1, o⟩ α v.pt).1]
  linarith

variable (v) in
def shifts (B : Ω.Sub ι) : Set (Ω.Sub ι) := {X | ∃ (τ : v.Hom v (.refl G)) (g : Equiv.Perm Site), perm g (τ.emb B) = X}

theorem perm_mem_shifts (g) (B : Ω.Sub ι) : perm g B ∈ shifts v B := ⟨.ofLe (.refl _) rfl, g, rfl⟩
theorem mem_shifts (B : Ω.Sub ι) : B ∈ shifts v B := by simpa only [perm_one] using perm_mem_shifts (v := v) 1 B

namespace UniformlyNearlyConstantOnCells

theorem mono (h : UniformlyNearlyConstantOnCells v 𝓑) (l : 𝓐 ⊆ 𝓑) : UniformlyNearlyConstantOnCells v 𝓐 := fun η p => (h η p).mono fun _ h B m => h B (l m)

theorem union (h : UniformlyNearlyConstantOnCells v 𝓐) (k : UniformlyNearlyConstantOnCells v 𝓑) : UniformlyNearlyConstantOnCells v (𝓐 ∪ 𝓑) := fun η p => by
  filter_upwards [h η p, k η p] with α h k B m using m.elim (h B) (k B)

theorem copies (h : UniformlyNearlyConstantOnCells v 𝓑) : UniformlyNearlyConstantOnCells v {X | ∃ B ∈ 𝓑, v.Subbundle₃ B ∧ ∃ g, perm g B = X} := fun η p => by
  filter_upwards [h η p, thin_mass_pos] with α h q
  rintro _ ⟨B, m, b, g, rfl⟩
  exact (h B m).perm b q g

protected theorem shifts (b : v.Subbundle₃ B) : UniformlyNearlyConstantOnCells v (shifts v B) := fun η p => by
  filter_upwards [v.jets_Γ_val b.1 p, thin_mass_pos] with α h q
  rintro _ ⟨τ, g, rfl⟩
  have h : HalfOscillationLe v B α (η * α.mass) := fun T m o => by simpa only [v.val_pt b.1] using h T m o v.pt
  exact HalfOscillationLe.perm (by simpa using Base.oscLe_hom h τ b q) ((τ.subbundle_emb_iff b.1).2 b) q g

end UniformlyNearlyConstantOnCells

theorem Base.least_hom (ρ : v.Hom v' (.refl G)) (f : v.field B) (p : 0 ≤ a) (h : ∀ X, v.Subbundle₃ X → c ≤ v.ht X + a * exc X B + b * rk X) {X : Ω'.Sub ι}
    (x : v'.Subbundle₃ X) : c ≤ v'.ht X + a * exc X (ρ.emb B) + b * rk X := by
  have := ρ.tilt_le (κ := Unit) (R := fun _ => B) (a := fun _ => a) (w := -b) (m := -c) (fun _ => f) (fun _ => p)
    (fun X x => by simp only [Fintype.sum_unique]; linarith [h X x]) x
  simp only [Fintype.sum_unique] at this
  linarith

theorem Base.target_hom (ρ : v.Hom v' (.refl G)) (f : v.Subbundle₃ B) (h : ∀ X, v.Subbundle₃ X → B ≤ X → v.ht B - v.ht X ≤ b * (rk X - rk B) + e) {X : Ω'.Sub ι}
    (x : v'.Subbundle₃ X) (l : ρ.emb B ≤ X) : v.ht B - v'.ht X ≤ b * (rk X - rk B) + e := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨w, w0, k⟩ := ((eventually_ge_atTop (-b)).and ((v.tendsto_h1 f).eventually_le_const p)).exists
  have := least_hom ρ f.1 (a := b + w) (b := -w) (c := v.ht B - w * rk B - e - ε) (by linarith) (fun X x => by
    have i := v.Subbundle₃.inf x f
    rw [Curve.Var.h1] at k
    have s := h _ (v.Subbundle₃.sup x f) le_sup_right
    rw [← exc] at s
    linear_combination s + k + v.ht_sup_inf x f + v.le_ht i w + v.h0_mono i.1 f.1 inf_le_right w - w * excess_eq_rank_sub_rank_inf₂ X B) x
  rw [excess_of_ge₂ l, ρ.emb.rk_eq f.1] at this
  linarith

theorem TargetLe.mono (h : TargetLe v B a) (l : a ≤ b) : TargetLe v B b :=
  ⟨h.1, fun _ x k => (h.2 x k).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono k)))⟩

protected theorem TargetLe.hom (h : TargetLe v B b) (ρ : v.Hom v' (.refl G)) : TargetLe v' (ρ.emb B) b :=
  ⟨(ρ.subbundle_emb_iff h.1.1).2 h.1, fun X x l => by
    simpa [ρ.ht_eq h.1.1, ρ.emb.rk_eq h.1.1] using Base.target_hom (b := b) (e := 0) ρ h.1 (fun X x l => by simpa using h.2 x l) x l⟩

protected theorem TargetLe.perm (h : TargetLe v B b) (g) : TargetLe v (perm g B) b :=
  ⟨by simpa using h.1, fun X x l => by simpa using h.2 (X := perm g⁻¹ X) (by simpa) (by simpa using (perm g⁻¹).le_iff.2 l)⟩

end Grand
