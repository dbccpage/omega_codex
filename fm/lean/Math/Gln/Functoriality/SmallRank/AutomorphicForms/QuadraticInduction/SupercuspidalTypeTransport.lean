import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.LocalLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Ld (gm IsNormPreservingLocalIso)
open SimpleTraceFormula
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {n : ℕ} {u : Pl F} {w : Pl L}
  {ι : Fv F u ≃+* Fv L w}
theorem gg (x : GLv (Fin n) w) : gm ι (gm ι.symm x) = x := AutomorphicRepresentationsGL.Ld.gm_gm x
theorem gg' (x : GLv (Fin n) u) : gm ι.symm (gm ι x) = x := AutomorphicRepresentationsGL.Ld.gm_gm (c := ι.symm) x
theorem gm_scal (z : (Fv F u)ˣ) : gm ι (GeneralLinearGroup.scalar (Fin n) z) =
    GeneralLinearGroup.scalar (Fin n) (Units.map ι.toRingHom.toMonoidHom z) :=
  Units.ext (Matrix.ext fun a b => by
    rw [AutomorphicRepresentationsGL.Ld.gm_val]; by_cases h : a = b <;> simp [h, GeneralLinearGroup.scalar])
theorem ell_gm {b : GLv (Fin n) u} (h : Ell b) : Ell (gm ι b) := by
  show Irreducible (gm ι b).val.charpoly
  have e : (gm ι b).val.charpoly = b.val.charpoly.map ι.toRingHom := Matrix.charpoly_map b.val ι.toRingHom
  rw [e]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv ι)).2 h
theorem map_mem_unipotentRadical (c : Fin n) {x : GLv (Fin n) u} (h : x ∈ MaximalUnipotentRadical u c) : gm ι x ∈ MaximalUnipotentRadical w c := by
  rw [← SpectralComparison.Loct.nc ι c]; exact ⟨x, h, rfl⟩
theorem cont_f (tp : IsNormPreservingLocalIso ι) : Continuous (gm ι : GLv (Fin n) u → GLv (Fin n) w) := (SpectralComparison.Loct.Th n ι tp.nrm).continuous
theorem cont_s (tp : IsNormPreservingLocalIso ι) : Continuous (gm ι.symm : GLv (Fin n) w → GLv (Fin n) u) :=
  (SpectralComparison.Loct.Th n ι tp.nrm).symm.continuous
def trS (tp : IsNormPreservingLocalIso ι) (t : SimpleSupercuspidalType u n) : SimpleSupercuspidalType w n where
  J := t.J.comap (gm ι.symm)
  χ x := t.χ (gm ι.symm x)
  g := gm ι t.g
  op := t.op.preimage (cont_s tp)
  cpt := by
    have e : ((t.J.comap (gm ι.symm) : Subgroup _) : Set (GLv (Fin n) w)) = gm ι '' (t.J : Set _) := by
      ext x
      constructor
      · exact fun h => ⟨gm ι.symm x, h, gg x⟩
      · rintro ⟨y, hy, rfl⟩
        show gm ι.symm (gm ι y) ∈ t.J
        rw [gg']; exact hy
    rw [e]; exact t.cpt.image (cont_f tp)
  mul := fun a ha b hb => by
    show t.χ (gm ι.symm (a * b)) = _
    rw [map_mul]; exact t.mul _ ha _ hb
  one := by
    have := (cont_s (n := n) tp).tendsto 1
    rw [map_one] at this
    exact this.eventually t.one
  le := fun a ha => by
    have h : gm ι (gm ι.symm a) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
      rw [← SpectralComparison.Loct.map_integralGLSubgroup_of_isometry ι tp.nrm]; exact ⟨_, t.le ha, rfl⟩
    rwa [gg] at h
  cen := fun z hz => by
    show gm ι.symm _ ∈ t.J
    rw [gm_scal (ι := ι.symm)]
    exact t.cen _ (by rw [← hz]; exact tp.symm.nrm _)
  nrm := fun a => by
    have e : gm ι.symm ((gm ι t.g)⁻¹ * a * gm ι t.g) = t.g⁻¹ * gm ι.symm a * t.g := by
      simp only [map_mul, map_inv, gg']
    refine ⟨?_, fun ha => ?_⟩
    · show gm ι.symm _ ∈ t.J ↔ gm ι.symm a ∈ t.J
      rw [e]; exact (t.nrm _).1
    · show t.χ (gm ι.symm _) = t.χ (gm ι.symm a)
      rw [e]; exact (t.nrm _).2 ha
  det := by rw [AutomorphicRepresentationsGL.Ld.gm_det, tp.nrm, t.det, tp.q]
  pow := by
    obtain ⟨z, hz⟩ := t.pow
    exact ⟨Units.map ι.toRingHom.toMonoidHom z, by rw [← map_pow, hz, gm_scal]⟩
  cusp := fun c hb x => by
    obtain ⟨y, hy, h1, h2⟩ := t.cusp c hb (gm ι.symm x)
    have e : gm ι.symm (x * gm ι y * x⁻¹) = gm ι.symm x * y * (gm ι.symm x)⁻¹ := by
      simp only [map_mul, map_inv, gg']
    refine ⟨gm ι y, map_mem_unipotentRadical c hy, ?_, ?_⟩
    · show gm ι.symm _ ∈ t.J
      rw [e]; exact h1
    · show t.χ (gm ι.symm _) ≠ 1
      rw [e]; exact h2
  ell := fun k hk a ha => by
    have := ell_gm (ι := ι) (t.ell k hk _ ha)
    rwa [map_mul, map_zpow, gg] at this
  int := fun x h => by
    obtain ⟨k, hk⟩ := t.int (gm ι.symm x) fun a ha e1 => by
      have e : gm ι.symm (x * gm ι a * x⁻¹) = gm ι.symm x * a * (gm ι.symm x)⁻¹ := by
        simp only [map_mul, map_inv, gg']
      have := h (gm ι a) (by show gm ι.symm _ ∈ t.J; rwa [gg']) (by show gm ι.symm _ ∈ t.J; rwa [e])
      have this' : t.χ (gm ι.symm (x * gm ι a * x⁻¹)) = t.χ (gm ι.symm (gm ι a)) := this
      rwa [e, gg'] at this'
    refine ⟨k, ?_⟩
    show gm ι.symm _ ∈ t.J
    simp only [map_mul, map_inv, map_zpow, gg']
    exact hk
theorem in_tr (tp : IsNormPreservingLocalIso ι) {t : SimpleSupercuspidalType u n} {ρ : Rp (GLv (Fin n) u)} {l : ℂ} (i : t.In ρ l) :
    (trS tp t).In (AutomorphicRepresentationsGL.Ld.pull ι.symm ρ) l := by
  obtain ⟨y, y0, h1, h2⟩ := i
  refine ⟨y, y0, fun a ha => h1 _ ha, ?_⟩
  show ρ.π (gm ι.symm (gm ι t.g)) y = l • y
  rw [gg']; exact h2
end
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {N : ℕ}
open SimpleTraceFormula.SpectralComparison in
theorem supercuspidal_of_simpleType (hn : 0 < N) {v : AutomorphicTensorProduct.Pl k} (t : SimpleSupercuspidalType v N) {ρ : Rp (GLv (Fin N) v)} (g : ρ.Good) {l : ℂ} (i : t.In ρ l) :
    AutomorphicRepresentationsGL.SC ρ := by
  obtain ⟨-, a, -⟩ := (((SimpleTraceFormula.simpleSupercuspidal_types k v N (SimpleTraceFormula.SpectralComparison.mv N v) hn).2 t).2.2 ρ g).2 l i
  exact a
theorem in_lift (gl : Glob) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (tp : IsNormPreservingLocalIso e) (hf : fd h w = 1) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (hN : 0 < N)
    (hex : IsExactAtSplitPlaces h {cf τ hN} {cf Tk hN}) {t : SimpleSupercuspidalType v N} {l : ℂ} (i : t.In (τ.loc v) l) : (trS tp t).In (Tk.loc w) l := by
  have c := InductionLocalClassLemmas.cl_eq_pull gl hs hf τ Tk hN hex
  have c' : cl (Tk.loc w) = cl (AutomorphicRepresentationsGL.Ld.pull e.symm (τ.loc v)) := by
    have e2 : localComponentClass τ v = cl (τ.loc v) := rfl
    rw [e2, BaseChangeAndInduction.pull_cl] at c
    exact c
  have g1 := (gl _ _ Tk w hN).1
  have g2 := (gl _ _ τ v hN).1
  have g3 : (AutomorphicRepresentationsGL.Ld.pull e.symm (τ.loc v)).Good := (good_pull_iff tp.symm).2 g2
  exact SpectralComparison.BaseChangeLocalConclusion.in_iso (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ g3 g1 c'.symm) (in_tr tp i)
end TotallyRealFunctoriality
