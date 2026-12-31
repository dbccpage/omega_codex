import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Katz
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Basic
namespace ArtinAllFields
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O]

open AdicCompletionLimits Fld.Lev in
theorem Ends.PartI.theory_atLevel {D : Ends E O} (P : D.PartI) {F : Fld E} {S : F.Lev} (hS : S.Large) (n : ℕ) : D.theory.AtLevel S (n + 1) :=
  have h := P.atLevel hS n
  have h' := P.atLevel hS (n + 1)
  { T_map := fun _ _ => T_map h
    sheet_map := fun _ _ => sheet_map h
    hecke_map := fun _ _ hx hg _ => hecke_map h hx (onT h hg)
    mem_sheet := fun _ hx fl => by rw [T_eq_hat h hx]; exact mem_sheet h hx fl
    T_sup_eis := fun x hx => eq_of_forall_ge_iff fun K => by
      rw [sup_comm, sup_le_iff, sup_le_iff, Ideal.span_le]
      refine and_congr_right fun le => (T_le_iff P hS (fun _ => T_one P hS) hx le).trans ⟨?_, fun H j i l z => H ⟨i, j, l, z, rfl⟩⟩
      rintro H _ ⟨i, j, l, z, rfl⟩
      exact H j i l z
    T_flat := fun _ hx fl => T_flat h hx fl
    central := fun _ hx _ => central h hx
    hecke_deg := fun _ hx _ => hecke_deg h (onT h hx)
    hecke_bdd := fun _ hx _ => hecke_bdd h (onT h hx)
    eis := fun _ hx z => ⟨on_trunc P hS hx z, fun _ hw _ => hecke_eis h h' (onT h' hx) (onT h (on_trunc P hS hx z)) z hw⟩
    exists_katz := fun 𝔰 h𝔰 => let ⟨_, hθ⟩ := h.exists_katz 𝔰 h𝔰; (exists_katz P hS hθ).imp fun _ => And.left
    katz_eis := fun 𝔰 h𝔰 k => by
      obtain ⟨θ, η, hθ, hη, H⟩ := h.katz_eis 𝔰 h𝔰 k
      obtain ⟨θ', hθ', A⟩ := exists_katz P hS hθ
      obtain ⟨η', hη', A'⟩ := exists_katz P hS hη
      exact ⟨θ', η', hθ', hη', fun y hy le z => A.associated P hS A' (fun _ _ _ _ h => h.trunc.1)
        (((Pt.univ O _).pull (mulTw le_rfl (Fin.last _))).zp S.zeta) H (onT h' hy) (onT h (on_trunc P hS hy (le_sup_left.trans z))) le z⟩
    conj := fun g hg a b _ _ _ _ _ e hx hx' =>
      have A : IsAut S g := ⟨hg, a, b⟩
      ⟨(conj_eq h A e hx hx').1, (conj_eq h A e hx hx').2, fun o _ => conj_hecke h A e (onT h o) hx'⟩
    katz_conj := fun g hg a b c e 𝔰 h𝔰 h𝔰' => by
      have G : IsAut S g := ⟨hg, a, b⟩
      obtain ⟨θ, η, hθ, hη, H⟩ := h.katz_conj g hg a b c e 𝔰 h𝔰 h𝔰'
      obtain ⟨θ', hθ', A⟩ := exists_katz P hS hθ
      obtain ⟨η', hη', A'⟩ := exists_katz P hS hη
      refine ⟨θ', η', hθ', hη', fun y hy le => ?_⟩
      obtain rfl : c = torMap _ G.onH := e
      have near : S.Near (y.fst.pull (torMap _ G.onH)) := ⟨by rw [G.map_eis]; exact hy.1.1, G.nearby P hS h𝔰 h𝔰' hy le⟩
      simpa only [map_one, mul_one] using (A.associated P hS A' (fun _ _ _ _ h => by rw [G.map_eis]; exact h.1) 1 (I := ⊥)
        (fun y o le _ => by rw [map_one, mul_one]; exact (H y o le).symm) (onT h hy) ⟨near, (conj_eq h G rfl hy.1 near).1.trans (onT h hy).2⟩ le bot_le).symm }

open AdicCompletionLimits in
theorem Ends.PartI.theory {D : Ends E O} (P : D.PartI) : D.theory.ComplexesTheorems :=
  have U {F : Fld E} {S : F.Lev} (hS : S.Large) : D.theory.UpTo S := ⟨hS, P.theory_atLevel hS,
    fun _ hx => ⟨T_one P hS hx, sheet_one P hS hx, fun o _ hw _ => hecke_one P hS (onT (P.atLevel hS 0) o) hw⟩⟩
  { hypU := fun hS => BaseChange₃.hypU_of_full hS.toFull
    atLevel := P.theory_atLevel
    one := fun hS => (U hS).one
    level := fun hS hT le => Theory.Raises.lowers (fun _ _ _ _ _ hx un _ e h₀ =>
      raise P hS hT (BaseChange₃.hypU_of_full hS.toFull) (BaseChange₃.hypU_of_full hT.toFull) le hx un e (onT (P.atLevel hS _) h₀)) (U hS) (U hT) le }

theorem Ends.PartI.gives {D : Ends E O} (P : D.PartI) : D.Gives D.theory :=
  ⟨fun hS _ _ _ _ _ _ hx => AdicCompletionLimits.T_eq (P.atLevel hS _) hx, fun hS _ _ _ _ _ _ hx _ => AdicCompletionLimits.hecke_eq (P.atLevel hS _) hx⟩

theorem Ends.PartI.exists_theory {D : Ends E O} (h : D.PartI) : ∃ Th : Theory E O, Th.ComplexesTheorems ∧ D.Gives Th := ⟨_, h.theory, h.gives⟩

end ArtinAllFields
