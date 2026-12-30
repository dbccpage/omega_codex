import Gln.GaussianModel.AllRanks.Base.Defs
import Gln.GaussianModel.AllRanks.Descent.Symmetry

namespace Grand.Descent.IsOver
open GaussianFoundations GaussianFoundations.Galois Maass

variable {τ : Scale} {L Ω : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] [Tensor Ω] [Complete Ω] [IsRich Ω]
  {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} {e : (Sht.line W n).Ext C} {v : C.Var}

@[simps] noncomputable def baseFlow (h : IsOver e v) : Base.Flow v where
  neutral := (Sht.consts W n).image e.emb
  rich := (Sht.rich_shtuka_constants W n).image _
  le_const := fun _ _ _ ⟨X, _, x⟩ => x ▸ h.const X
  le_old := h.const_eq ▸ le_baseConstants_of_swaps ((Sht.swaps W n).image e.emb)
  emb t := (h.flow t.log).emb
  emb_one a := by rw [Real.log_one, h.flow_zero a]
  emb_mul p q a := by rw [Real.log_mul p.ne' q.ne', h.flow_flow a]
  emb_neutral := by rintro _ _ t _ - ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact (h.flow_emb ..).trans (by simp)
  const _ := (h.flow _).const
  wide {t} p w := by simpa only [Far.flowLevel, Real.exp_log p] using (h.flow t.log).wide w

end Grand.Descent.IsOver
