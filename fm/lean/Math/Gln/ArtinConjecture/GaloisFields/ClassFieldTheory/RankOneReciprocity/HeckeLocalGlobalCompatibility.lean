import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.Main
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

theorem sub_one {k : Type} [Field k] (V : Submodule k (Fin 1 → k)) : V = ⊥ ∨ V = ⊤ := by
  have : IsSimpleModule k (Fin 1 → k) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
  exact eq_bot_or_eq_top V

theorem semisimple_of_rank_one₃ {p : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p 1) : RegularReciprocity.St.IsSemisimpleOver F ρ := by
  intro V _
  rcases sub_one V with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, fun g _ v hv => ?_, isCompl_top_bot⟩
    rw [Submodule.mem_bot] at hv ⊢
    simp [hv]

theorem irr_one {p : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p 1) : RegularReciprocity.St.Irr F ρ := fun V _ => sub_one V

theorem nil_one {k : Type} [Field k] {N : Matrix (Fin 1) (Fin 1) k} (h : IsNilpotent N) : N = 0 := by
  have h0 : N 0 0 = 0 := (h.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := k)).toRingHom).eq_zero
  ext i j
  fin_cases i; fin_cases j
  simpa using h0

theorem wd_one {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) : V.N = 0 := nil_one V.nil

open RegularReciprocity.St in
def RankOneMonodromyVanishes (p : ℕ) [Fact p.Prime] : Prop := ∀ {H ρ r N}, PadicHodge.IsWeilDeligneRepOf (p := p) (n := 1) H ρ r N → N = 0

theorem isWDp_of_semisimple_rank_one {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (hN : RankOneMonodromyVanishes p) {ι : Ql p ≃+* ℂ} {ρ : Rep p 1}
    {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {V : LocalCorrespondence.WD (lf v) 1} {s : ℂ}
    (h : RegularReciprocity.St.IsWeilDeligneAtP False ι ρ i V s) : RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V s := by
  intro j P hP
  obtain ⟨r, N, hw, ht, -⟩ := h j P hP
  refine ⟨r, N, hw, ht, fun _ => ⟨1, 1, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_, ?_⟩⟩
  · rw [hN hw, wd_one V]; simp
  · intro γ hγ w hw'
    have e := ht γ hγ w hw'
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.trace_fin_one, LocalCorrespondence.WD.tr] at e ⊢
    exact e

theorem belongs_one {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (hN : RankOneMonodromyVanishes p) (ι : Ql p ≃+* ℂ)
    {φ : RamanujanSelberg.G F 1 → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ρ : Rep p 1} (hCM : RegularReciprocity.St.IsTotallyRealOrCM F)
    (hRA : UnitaryTraceFormula.RegAlgTw ⟨1, one_pos, φ, h⟩ 0) (hS : ArtinGalois.Aut.Sph φ) (hR : DworkFamily.St.IsRep F ρ)
    (hA : RegularReciprocity.St.AttachedAlmostEverywhere ι φ 0 ρ) : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, φ, h⟩ ρ := by
  have R := RegularReciprocity.Top.reciprocity
  have hz : RegularReciprocity.St.LocalGlobalMonodromyZero := R.2.2.2.1.2.2.2.1
  have hs : RegularReciprocity.St.LocalGlobalSemisimpleAtP := R.2.2.2.1.2.2.1
  refine ⟨hS, hR, semisimple_of_rank_one₃ F ρ, fun a ε r hL v σ i hLoc hO => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have := hz p F ι ⟨1, one_pos, φ, h⟩ 0 hCM hRA hS ρ hR (semisimple_of_rank_one₃ F ρ) hA a ε r hL v σ i hLoc.2 hO hp
      (wd_one _) (fun _ _ _ _ => wd_one _)
    simpa using this
  · have := hs p F ι ⟨1, one_pos, φ, h⟩ 0 hCM hRA hS ρ hR (semisimple_of_rank_one₃ F ρ) hA a ε r hL v σ i hLoc.2 hO hp
    exact isWDp_of_semisimple_rank_one hN (by simpa using this)

end ArtinGaloisProofs.F8B_hecke
