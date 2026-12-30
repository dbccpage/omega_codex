import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {X R : Type} [CommRing X] [CommRing R] {𝔰 𝔱 : Ideal (S.𝔸 O N)}

theorem over_mono {x : Pt O (S.Tor N) R} (le : 𝔱 ≤ 𝔰) (h : S.Over 𝔱 x) : S.Over 𝔰 x := ⟨h.1, fun a k => h.2 a fun m => k (le m)⟩

def shrink (θ : S.BoundedMeasures 𝔰) (le : 𝔱 ≤ 𝔰) : S.BoundedMeasures 𝔱 := ⟨θ.val, fun T _ _ _ _ y g a b => θ.val_map T y g (over_mono le a) (over_mono le b)⟩

theorem katz_shrink {θ : S.BoundedMeasures 𝔰} (h : Th.IsKatz θ) (le : 𝔱 ≤ 𝔰) (s : S.IsSeedPt 𝔱) : Th.IsKatz (shrink θ le) where
  seed := s
  reduce T k := (h.reduce T k).imp fun _ H _ _ y o => H y (over_mono le o)
  euler T k w a b φ c _ _ _ y on l := h.euler T k w a b φ c y on (l.trans le)
  cut T k L _ _ _ x a b ρ c ρ₀ d e f g l := h.cut T k L x a b ρ c ρ₀ d e f g (l.trans le)
  law x on l := h.law x on (l.trans le)

theorem weier_shrink (θ : S.BoundedMeasures 𝔰) (le : 𝔱 ≤ 𝔰) (γ) {y : Pt O (S.Tor N × S.LevelClassGroup) R} (h : S.Over 𝔱 y.fst) : (shrink θ le).weier γ y = θ.weier γ y := by
  have key {R' : Type} [CommRing R'] {g : R →+* R'} {z} (e : z = y.map g) (o : S.Over 𝔰 z.fst) : S.Over 𝔱 z.fst :=
    ⟨o.1, fun a k => e ▸ (h.2 a k).map g⟩
  refine congrArg Classical.epsilon (funext fun W => propext ⟨fun w => ⟨w.1, fun Q => (w.2 Q).trans ?_⟩, fun w => ⟨w.1, fun Q => (w.2 Q).trans (.symm ?_)⟩⟩) <;>
    exact ⟨fun H _ _ g z e o => H g z e (key e o), fun H _ _ g z e o => H g z e (over_mono le o)⟩

theorem over_fin [IsNoetherianRing R] {x : Pt O (S.Tor N) R} (h : S.Over 𝔰 x) (U : OpenSubgroup S.LevelClassGroup) : S.Over 𝔰 (x.fin U).fst := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  exact ⟨by rw [map_pt]; exact complete_of_finite h.1 (RingHom.finite_algebraMap.2 inferInstance), fun a k => (h.2 a k).map (algebraMap R _)⟩

theorem adm [IsLocalRing X] [IsLocalRing R] [IsNoetherianRing X] [IsNoetherianRing R] (P : Th.ComplexesTheorems) (hS : S.Large) {x : Pt O (S.Tor (n + 1)) X}
    (h : Th.IsPointOfSheet x) (g : X →+* R) (h' : Th.IsPointOfSheet (x.map g)) (V) : Th.Adm x V ≤ (Th.Adm (x.map g) V).comap g := by
  have hecke := (P.atLevel hS n).hecke_map x g h.near h'
  refine Subring.closure_le.2 fun f m => Subring.subset_closure ?_
  obtain (⟨v, ok, w, rfl⟩ | ⟨r, w, i, φ, s, f, rfl⟩) | ⟨θ, γ, U, i, c, k, ax, t, rfl⟩ := m
  · refine .inl (.inl ⟨v, ok, w, ?_⟩)
    cases v with
    | hecke w i => simp only [Theory.heckeVariableValue, hecke _ ok, Polynomial.coeff_map]
    | sym w a i => simp only [Theory.heckeVariableValue, ← Polynomial.coeff_map, locPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Pt.coe_chr_map]
  · refine .inl (.inr ⟨r, w, i, g.comp φ, ⟨s.notMem, fun k => ?_, fun f => (s.eis f).imp fun a m => ?_⟩, f, rfl⟩)
    · simp only [RingHom.comp_apply, s.var, hecke _ (s.notMem k), ← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_X]
    · rw [map_pt, RingHom.comp_apply, Pt.map_apply, ← g.map_sub]; exact Ideal.mem_map_of_mem g m
  · refine .inr ⟨_, γ, U, i, c, katz_shrink k (x.centre_map_le g) h'.near.seed, ax, t, ?_⟩
    rw [weier_shrink _ _ _ (over_fin (h'.near.over le_rfl) U)]
    have e : (x.map g).fin U = (x.fin U).map (MonoidAlgebra.mapRingHom _ g) := by
      rw [Pt.fin, Pt.germ_map]; exact RingHom.ext fun μ => proj_mapCoeff ..
    rw [e, EisensteinLadder.weier_map k.reduces (.refl S) ax (over_fin (h.near.over le_rfl) U) _ (e ▸ over_fin (h'.near.over (x.centre_map_le g)) U)]
    simp

end ArtinAllFields.EisensteinContinuation₃.Sh
