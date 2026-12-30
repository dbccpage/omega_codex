import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.CharactersAndSystems

open NumberField Filter RamanujanSelberg Matrix

namespace GeneralLinearForms.MainStatements₂.GoodField₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.Pow (sym_one exterior_top alt_top rankOneSystem_eventuallyEq_iff)

theorem Powers.powers {K : Type} [Field K] [NumberField K] {M : GoodFieldModel.Model} {P : GoodFieldModel.RealPlace M} (x : Extra M P) (G : Good K) (m : CuspidalMembershipRules K) (f : Form K) (γ)
    (o : HasSatakeSystem f γ) : Cuspidal.Powers f.n γ := by
  have te := s_tensor s_char
  have dn := s_down s_char te
  have fo := s_form s_char te
  have sy := s_sym s_char te s_lie (s_casimir s_char te)
  have fu := s_full s_char te
  have ot := s_orth s_char te s_lie fo
  have tw := s_two s_char dn
  have fr := s_four s_char
  have c := s_char (M.H K)
  have D := dict x G m
  obtain ⟨φ, t⟩ := (aut (M := M) G γ).1 ((m.cu γ).1.1 ⟨f, o⟩).1
  obtain ⟨ρ, e⟩ := Link.ST.exists_rep (dim o t)
  have a : IsTraceOfSystemGoodField (trc ρ) γ := ⟨φ, t, (funext e).symm⟩
  have h := (D.eig _ ρ γ).2 a
  have i := (a.cu D).1 ⟨f, o⟩
  have pos := f.2
  have iS (k) : IsTraceOfSystemGoodField (pw true k ρ) (symmetricPowerSystem k γ) := is_via D c h (LanglandsGroupTheory.Forms.isFunctor_symmetric k)
  have iA (k) : IsTraceOfSystemGoodField (pw false k ρ) (exteriorPowerSystem k γ) := is_via D c h (LanglandsGroupTheory.Forms.isFunctor_exterior k)
  have S (k) := (iS k).cu D
  have A (k) := (iA k).cu D
  have dn := dn _ _ ρ pos
  have sy := sy _ _ ρ pos
  have fu := fu _ _ ρ pos i
  have fo := fo.2 _ _ ρ pos i
  have tw := tw _ _ ρ pos
  have du (ξ : M.H K → ℂ) (e) (b : IsTraceOfSystemGoodField ξ (ch e)) : SatakeSystemBackground.tw (cj γ) e =ᶠ[cofinite] γ ↔ star (trc ρ) * ξ = trc ρ := (a.star.tw b).eq D a
  have sd (j k) (h : j ≤ k) := dn.1 true j k h (by simp)
  have sc (l) (hl) (s) (n) := sy.2 n (finite (l := l) x a hl s)
  constructor <;> simp only [S, A, a.selfTw D, a.isAdjointLiftCuspidal_iff_irred₂ D G m, (iS _).selfTw D]
  · exact sd
  · exact fun j k p q => dn.1 false j k p fun _ => q
  · exact fun j k p => ⟨dn.2 j k p, dn.2 k j (by omega)⟩
  · exact fo.1
  · exact fu.1
  · exact fun l hl s k p => ⟨sd _ _ p, fun q => sy.1 (moves P a hl s) q k⟩
  · exact sc
  · exact fun l hl s p => have q := fu.2 (moves P a hl s) p
      ⟨q.1, fun n r δ z w => (IsTraceOfSystemGoodField.cu D ((D.eig _ (r.comp ρ) δ).1 ((h.and w).mono fun v y u f => y.2 _ (y.1 u f)))).2 ((c.schur _ _).1.2 (q.2 n r z))⟩
  · intro l e k hl s d p q
    obtain ⟨ξ, b, y⟩ := exists_isChar_trace_of_cuspidal D d.1
    have fo := fo.2 ξ ⟨y, (du ξ e b).1 d.2⟩ (by omega)
    rw [detIs D c h b]
    refine ⟨fun z => have w := dn.1 false 2 k p (fun _ => by omega) z; ⟨w, fun r => (fo w).2 k r.1 r.2 z⟩, fun ⟨w, r⟩ => ?_⟩
    obtain ⟨σ, V, eσ, O⟩ := (fo w).1
    have cp (g) : (σ g).val.charpoly = (ρ g).val.charpoly := by simpa [eσ] using Link.ST.roots_conj' (ρ g) V⁻¹
    have ep (j) : pw false j σ = pw false j ρ := funext fun g => by rw [pw, pw, via, via, cp]
    obtain ⟨u, cu, ua, us⟩ := moves P a hl s
    rw [← ep] at w ⊢
    exact ot _ _ σ pos ξ k O ⟨u, cu, ua, by rwa [Link.ST.scalar_iff_roots, cp, ← Link.ST.scalar_iff_roots]⟩ w (by omega) (by omega)
      fun z => r ⟨z.1, fun g => by rw [← z.2 g, ← alt_top, ← alt_top, ep]⟩
  · intro n
    have tw := tw n
    have up (k) (p : 1 ≤ k) (q : k ≠ 5) (z : Irred (pw true k ρ)) (w : k ≤ 3 → ¬ Twists (pw true k ρ)) : Irred (pw true (k + 1) ρ) :=
      by_contra fun y => ((tw k p z).2 y).elim q fun y => w y.1 y.2
    have six (z : Irred (pw true 6 ρ)) (k) (p : 6 ≤ k) : Irred (pw true k ρ) := by
      induction k, p using Nat.le_induction with
      | base => exact z
      | succ k p i => exact up k (by omega) (by omega) i (by omega)
    refine ⟨fun k p q => ⟨fun z => have w := sd k _ (by omega) z; ⟨w, fun y => (tw k p w).1 y z⟩, fun z => up k p (by omega) z.1 fun _ => z.2⟩,
      ⟨sd _ _ (by omega), fun z => up 4 (by omega) (by omega) z (by omega)⟩, fun k p => ⟨⟨sd _ _ p, fun z => six z k p⟩, fun l hl =>
        ⟨fun z => ⟨fun y => (fo.1 y).1 (sd _ _ (by omega) z), by_contra fun s => ?_⟩,
          fun z => sy.1 (moves P a hl z.2) (up 1 le_rfl (by omega) (by rwa [sym_one]) fun _ => by rw [sym_one]; exact z.1) k⟩⟩⟩
    obtain ⟨j, y, q⟩ := ((sc l hl s n.ge).and (eventually_ge_atTop 6)).exists
    exact y (six (sd _ _ p z) j q)
  · refine fun n => ⟨fun z => ⟨fun y => (fo.1 y).2 n.ge z, fun ⟨e, d, w⟩ => ?_⟩, fun z => by_contra fun y => (fr _ _ ρ pos n i y).elim z.1 fun ⟨ξ, p, q⟩ => ?_⟩
    · obtain ⟨ξ, b, y⟩ := exists_isChar_trace_of_cuspidal D d.1
      exact (fo.2 ξ ⟨y, (du ξ e b).1 d.2⟩ (by omega) z).2 2 (by omega) ((detIs D c h b 2).1 w) z
    · obtain ⟨e, b, y⟩ := of_char D p.1
      exact z.2 ⟨e, ⟨y, (du ξ e b).2 p.2⟩, (detIs D c h b 2).2 q⟩

theorem s_powers : St_powers := fun S _ _ _ G m => ⟨Powers.dict S.extra G m, Powers.powers S.extra G m⟩

end GeneralLinearForms.MainStatements₂.GoodField₂
