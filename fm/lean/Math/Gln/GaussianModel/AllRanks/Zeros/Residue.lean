import Gln.GaussianModel.AllRanks.Zeta.Root

noncomputable section
namespace Grand.Zero
open 𝔸 Zeta
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
variable {n o : ℕ} [HasField n] {s : ℂ} {X Y B B' : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup B'] [NormedSpace ℂ B'] {f : Root n s o} {𝓕 𝓖 : GA (frank n) (Fld n) → X} {v w : X}

def HasRes (f : Root n s o) (𝓕 : GA (frank n) (Fld n) → X) (v : X) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B) (e : B →L[ℂ] X) (F : GA (frank n) (Fld n) → B),
    f.Entire F ∧ (∀ γ, e (F γ) = 𝓕 γ) ∧ e (f.res F) = v

theorem hasRes {F : GA (frank n) (Fld n) → B} (h : f.Entire F) (e : B →L[ℂ] X) : HasRes f (fun γ => e (F γ)) (e (f.res F)) := ⟨B, _, _, ‹_›, e, F, h, fun _ => rfl, rfl⟩

theorem hasRes_zero {F : GA (frank n) (Fld n) → B} (h : f.Vanishes F) (e : B →L[ℂ] X) : HasRes f (fun γ => e (F γ)) 0 := by simpa [h.res_eq] using hasRes h.entire e

theorem hasRes_log {F : GA (frank n) (Fld n) → B} (h : f.Entire F) (e : B →L[ℂ] X) : HasRes f (fun γ => (Real.log (detNorm γ) : ℂ) • e (F γ)) (e (f.lead F)) := by
  simpa only [f.res_log, ← map_smul, Complex.coe_smul] using hasRes h.log e

namespace HasRes

theorem congr (h : HasRes f 𝓕 v) (e : ∀ γ, 𝓕 γ = 𝓖 γ) : HasRes f 𝓖 v := funext e ▸ h

theorem map (h : HasRes f 𝓕 v) (L : X →L[ℂ] Y) : HasRes f (fun γ => L (𝓕 γ)) (L v) := by
  obtain ⟨B, _, _, _, e, F, h, a, rfl⟩ := h
  exact (hasRes h (L ∘L e)).congr fun γ => congrArg L (a γ)

variable [ContinuousAdd X]

theorem add (h : HasRes f 𝓕 v) (k : HasRes f 𝓖 w) : HasRes f (fun γ => 𝓕 γ + 𝓖 γ) (v + w) := by
  obtain ⟨B, _, _, _, e, F, h, a, rfl⟩ := h
  obtain ⟨B', _, _, _, e', F', k, b, rfl⟩ := k
  have := hasRes ((h.map (.inl ℂ B B')).add (k.map (.inr ℂ B B'))) (e.coprod e')
  rw [Root.res_add (h.map _) (k.map _), Root.res_map h, Root.res_map k] at this
  simpa [a, b] using this

omit [ContinuousAdd X] in
theorem smul (h : HasRes f 𝓕 v) (c : ℂ) : HasRes f (fun γ => c • 𝓕 γ) (c • v) := by
  obtain ⟨B, _, _, _, e, F, h, a, rfl⟩ := h
  simpa [f.res_smul, a] using hasRes (h.smul c) e

theorem sub (h : HasRes f 𝓕 v) (k : HasRes f 𝓖 w) : HasRes f (fun γ => 𝓕 γ - 𝓖 γ) (v - w) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

variable [T1Space X]

theorem eq_zero (h : HasRes f 𝓕 v) (e' : B' →L[ℂ] X) {F' : GA (frank n) (Fld n) → B'} (b : ∀ γ, e' (F' γ) = 𝓕 γ)
    (z : ∀ L : B' →L[ℂ] ℂ, f.res (fun γ => L (F' γ)) = 0) : v = 0 := by
  obtain ⟨B, _, _, _, e, F, h, a, rfl⟩ := h
  let S := (e.coprod e').ker
  have : IsClosed (S : Set (B × B')) := (e.coprod e').isClosed_ker
  let q : B × B' →L[ℂ] _ ⧸ S := ⟨S.mkQ, continuous_quot_mk⟩
  suffices q (f.res F, 0) = 0 by simpa [S] using (Submodule.Quotient.mk_eq_zero S).1 this
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun L => (Root.res_map h (L ∘L q ∘L .inl ℂ B B')).symm.trans ?_
  exact (congrArg f.res (funext fun γ => congrArg L ((Submodule.Quotient.eq S).2 (by simp [S, a, b])))).trans (z (L ∘L q ∘L .inr ℂ B B'))

theorem unique (h : HasRes f 𝓕 v) (k : HasRes f 𝓕 w) : v = w :=
  sub_eq_zero.1 <| (h.sub k).eq_zero (0 : ℂ →L[ℂ] X) (F' := fun _ => 0) (by simp) fun _ => by simp [Root.res, moment]

end Grand.Zero.HasRes
