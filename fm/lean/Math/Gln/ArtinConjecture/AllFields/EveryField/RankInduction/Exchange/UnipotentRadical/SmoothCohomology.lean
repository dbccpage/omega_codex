import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CocycleCoboundary
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
open Topology Filter Function _root_.ArtinAllFields.Ch
open Sh (IsSmoothRep)
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC)
open ArtinSoluble.Z.K (cob_map cob_cons cob_congr cob_add cob_sub)
variable {p k : ℕ} {R Q N V V' B : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace V] [MulAction Q V]
  [TopologicalSpace V'] [MulAction Q V'] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X X' Y Y' : Rep.{0} R Q}

variable [Module.Projective R X] (h : IsRad p ν) (nil : IsNilpotent (p : R)) (sm : IsSmoothRep X) (l : IsLevi ν Y) {φ : X → List Q → Y} (c : IsCoch (k + 1) X Y φ) (cl : ∀ x s, cob (φ x) s = 0)
include h nil sm l c cl

theorem IsRad.lowest (ex : ∀ i < k, ExactAt (sys ν X).Ch (i : ℕ)) (z : ∀ w ∈ DifferentialGrading.X k, d w = 0 → res ν φ w = 0) : IsBd k X Y φ := by
  have all {k} {Y : Rep R Q} {φ : X → List Q → Y} (l : IsLevi ν Y) (c : IsCoch (k + 1) X Y φ) (z : ∀ w ∈ DifferentialGrading.X (k : ℕ), d w = 0 → res ν φ w = 0)
      (w) (e : d w = 0) : res ν φ w = 0 := by
    have dg := (valid (ν := ν) (X := X)).isDifferentialGraded₂
    rw [← z _ (dg.part_mem k w) (by rw [dg.d_part, e, map_zero])]
    clear e
    induction w using Sys.Ch.ind with
    | add x y a b => simp [a, b]
    | of s x m =>
      rw [dg.part_apply (i := s.length - 1) _ (Sys.of_mem (by omega))]
      split_ifs
      · rfl
      · rw [c.res_of l, map_zero, c.len _ _ (by simp; omega)]
  induction k generalizing Y with
  | zero => exact c.isBd_zero l (all l c z)
  | succ k ih =>
    obtain ⟨Z, ψ, l', c', cl', b⟩ := h.shift nil sm l c cl (all l c z)
    have := ih l' (c := c') (cl := cl') (fun i l => ex i (by omega)) fun w m e => by
      obtain ⟨y, rfl⟩ := ex k (by omega) w m e
      exact c'.res_d l' cl' y
    simpa using b 1 (one_mem _) (by simpa)

theorem IsRad.kill {z} (m : z ∈ centre R ν) (ex : ∀ w, d w = 0 → ∃ w', d w' = (h.act X).asAlgebraHom z w) :
    IsBd k X Y fun x s => Y.ρ.asAlgebraHom (z ^ (k + 1)) (φ x s) := by
  have all {k} {Y : Rep R Q} {φ : X → List Q → Y} (l : IsLevi ν Y) (c : IsCoch k X Y φ) (cl : ∀ x s, cob (φ x) s = 0) (w) (e : d w = 0) :
      res ν (fun x s => Y.ρ.asAlgebraHom z (φ x s)) w = 0 := by
    have a (z) : Y.ρ.asAlgebraHom z (res ν φ w) = res ν φ ((h.act X).asAlgebraHom z w) := by
      induction z using MonoidAlgebra.induction_on with
      | of g => simp [c.res_act l h cl g e]
      | add _ _ a b => simp [a, b]
      | smul _ _ a => simp [a]
    have b : (res ν fun x s => Y.ρ.asAlgebraHom z (φ x s)) = Y.ρ.asAlgebraHom z ∘ₗ res ν φ :=
      Sys.hom_ext fun s _ x _ => by rw [(c.post (l.eqv m)).res_of l, LinearMap.comp_apply, c.res_of l]
    obtain ⟨y, k⟩ := ex w e
    rw [b, LinearMap.comp_apply, a, ← k, c.res_d l cl]
  induction k generalizing Y with
  | zero => simpa using (c.post (l.eqv m)).isBd_zero l (all l c cl)
  | succ k ih =>
    obtain ⟨Z, ψ, l', c', cl', b⟩ := h.shift nil sm l (c.post (l.eqv m)) (by simp [← lin_cob, cl]) (all l c cl)
    rw [pow_succ, map_mul]
    exact b _ (pow_mem m _) (ih l' (c := c') (cl := cl'))

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
