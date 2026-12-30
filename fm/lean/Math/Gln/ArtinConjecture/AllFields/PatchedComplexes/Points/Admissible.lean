import Gln.ArtinConjecture.AllFields.PatchedComplexes.Admissibility.Substitution
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

namespace At
variable (a : At Pa σ 𝔤 c) (s : σ.Seed)

structure Word where
  w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))
  val : End (OperatorCalculus.pi fun _ : ℕ => (Pa.ch (.id (S.Tor (n + 2)))).Y (S.ends (fun _ => true) _)) → a.R
  through : ∀ m, Through c (w m)
  here : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w
  there : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w
  defines : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val

theorem exists_word (H : IsReal Pa Th) : Nonempty (a.Word s) := by
  obtain ⟨w, h, h', t⟩ := (a.good fun _ => true).exists_word H.imports (a.isGoodPt_seed H s fun _ => true) a.sec
  obtain ⟨v, d⟩ := (a.good _).defines H.imports h
  exact ⟨w, v, t a.through, h, h', by rw [At.T, show head S (n + 2) (n + 2) = .id _ from DFunLike.ext _ _ fun _ => funext fun i => dif_pos i.2]; exact d⟩

variable {a s} (W : a.Word s)

def Word.Symm (r : a.R) : Prop := ∀ v i i' (ρ : a.R →+* a.R), ρ.comp a.pt = movedPointPullback a.pt (S.perm v (.swap i i')) →
  (∀ x, ρ x - x ∈ maximalIdeal a.R) → ∀ 𝔡 ≥ a.X (n + 2) ⊔ (a.X (n + 2)).map ρ,
    (∀ f ∈ Pa.fixedOps (.id _) (fun _ => true) (S.perm v (.swap i i')), ρ (W.val f) - W.val f ∈ 𝔡) → ρ r - r ∈ 𝔡

variable (H : IsReal Pa Th) (sm : a.Smooth s)
include H sm

theorem Word.subst {m : ℕ} {w : Fin m → Place p} {i φ} (h : Th.IsSubst (σ.δ.map s.φ) w i φ) (x) : ∃ r, a.Continues s (φ x) r ∧ W.Symm r := by
  have e (k) : φ (.X k) = (Th.hecke (σ.δ.map s.φ) (F.prime (w k))).coeff (i k) - (((1 - .X : Polynomial ℤ) ^ (n + 2)).coeff (i k) : ℤ) := by
    rw [h.var, Polynomial.coeff_sub, ← eq_intCast (Int.castRingHom s.X), ← Polynomial.coeff_map]; simp [-Polynomial.coeff_map]
  obtain ⟨U, v, k, hp⟩ := AdicRationalitySubstitution.subst H sm (mem_iff H sm) h _ fun k => AdicRationalitySubstitution.continues_sub (continues_hecke H sm W.here W.there W.defines (h.notMem k) (i k)) (e k)
  refine ⟨U x, k x, fun _ _ _ ρ _ res 𝔡 _ fix => AdicRationalitySubstitution.congr_mod hp (ρ.comp U) U (fun k => ?_) (fun _ => res _) x⟩
  rw [RingHom.comp_apply, v, map_sub, map_intCast, sub_sub_sub_cancel_right]
  exact fix _ (.inl ⟨_, h.notMem k, _, rfl⟩)

theorem Word.mass {θ : S.BoundedMeasures (σ.δ.map s.φ).centre} (hθ : Th.IsKatz θ) {γ} (ax : S.IsAxis γ) {U : OpenSubgroup S.LevelClassGroup}
    (hU : CommGroup.torsion S.LevelClassGroup ≤ U.toSubgroup) (i : ℕ) (g) :
    ∃ r, a.Continues s (((θ.weier γ ((σ.δ.map s.φ).fin U)).coeff i).coeff g) r ∧ W.Symm r := by
  obtain ⟨r, h, k⟩ := MeasureSequences.SequenceDivision.mass H sm W.here W.there W.defines hθ ax hU i g
  exact ⟨r, h, fun v i i' ρ e res 𝔡 ge fix => k _ ρ (MeasureSequences.SequenceDivision.push_swap v i i') (RingHom.congr_fun e) 𝔡 ge (fun l e => fix _ (MeasureSequences.SequenceDivision.zs_mem_fixedOps l e)) res⟩

theorem Word.adm {x : s.X} (h : x ∈ s.Adm) : ∃ r, a.Continues s x r ∧ W.Symm r := by
  have z (m : ℤ) : ∃ r, a.Continues s m r ∧ W.Symm r := ⟨m, by simpa using AdicRationalitySubstitution.continues_base a s m, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  have op {x y} : (∃ r, a.Continues s x r ∧ W.Symm r) → (∃ r, a.Continues s y r ∧ W.Symm r) →
      (∃ r, a.Continues s (x + y) r ∧ W.Symm r) ∧ ∃ r, a.Continues s (x * y) r ∧ W.Symm r := fun ⟨r, c, k⟩ ⟨r', c', k'⟩ => by
    refine ⟨⟨_, (AdicRationalitySubstitution.continues_op c c').1, ?_⟩, _, (AdicRationalitySubstitution.continues_op c c').2, ?_⟩ <;> intro v i i' ρ e res 𝔡 le fix <;> apply Ideal.Quotient.eq.1 <;>
      simp only [map_add, map_mul, Ideal.Quotient.eq.2 (k v i i' ρ e res 𝔡 le fix), Ideal.Quotient.eq.2 (k' v i i' ρ e res 𝔡 le fix)]
  induction h using Subring.closure_induction with
  | zero => simpa using z 0
  | one => simpa using z 1
  | add _ _ _ _ i k => exact (op i k).1
  | mul _ _ _ _ i k => exact (op i k).2
  | neg _ _ i => simpa using (op (z (-1)) i).2
  | mem x h =>
    rcases h with (⟨⟨w, i⟩ | ⟨w, g, i⟩, ok, -, rfl⟩ | ⟨_, _, _, _, h, x, rfl⟩) | ⟨_, _, _, i, g, hθ, ax, hU, rfl⟩
    · exact ⟨_, continues_hecke H sm W.here W.there W.defines ok i, fun _ _ _ _ _ _ _ _ fix => fix _ (.inl ⟨w, ok, i, rfl⟩)⟩
    · refine ⟨(S.locPoly (σ.δ.map a.f) w g).coeff i, by simpa only [AdicRationalitySubstitution.map_locPoly] using! AdicRationalitySubstitution.continues_base a s ((S.locPoly σ.δ w g).coeff i),
        fun v k k' ρ e _ 𝔡 _ _ => ?_⟩
      rw [AdicRationalitySubstitution.map_locPoly, show (σ.δ.map a.f).map ρ = (σ.δ.map a.f).pull (S.perm v (.swap k k')) from RingHom.ext fun x => (by rw [← a.base_eq]; exact RingHom.congr_fun e fun _ => x),
        AdicRationalitySubstitution.locPoly_perm, sub_self]
      exact 𝔡.zero_mem
    exacts [W.subst H sm h x, W.mass H sm hθ ax hU i g]

end At
end ArtinAllFields.CyclicPatchedModules
