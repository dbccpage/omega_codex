import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixHypotheses

noncomputable section
namespace ArtinSoluble.R
open Iwasawa

variable {p : ℕ} [Fact p.Prime] {A A' B B' G T T' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']

section
variable (D : Setting p) {U : LimitField p} (hU : U ≤ D.K) {S₀ S : Set (Place p)} (h : S₀ ⊆ S)

theorem Setting.toTorus_cl {g : 𝔾 p} (hg : g ∈ U) : D.toTorus hU h (cl U S g) = D.toT S₀ ⟨g, hU hg⟩ := by
  change D.classGroupToMinusQuotient S₀ (Cl.map (K := D.K.toSubgroup) (L := U.toSubgroup) hU h (cl U S g)) = _
  rw [Cl.map_cl (K := D.K.toSubgroup) (L := U.toSubgroup) hU h hg, cl_of_mem (K := D.K.toSubgroup) (hU hg)]; rfl

@[simp] theorem Setting.toTorus_toCl (g : U.toSubgroup) : D.toTorus hU h (toCl _ S g) = D.toT S₀ ⟨g, hU g.2⟩ := by
  rw [← cl_coe, D.toTorus_cl hU h g.2]

end

omit [Fact p.Prime]
variable [CommGroup G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p G] [IsFiniteZpModule p T]
  [PComplete p A] (γ : G →ₜ* T) (e : Iwasawa A T →+* B) (ν : G →* Bˣ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, ν g = 1)

theorem twistAt_apply (x : Iwasawa A G) : twistAt γ e ν U hU x =
    evalLevel e ν U hU (proj U (prodEquiv A T G (push A (γ.prod (ContinuousMonoidHom.id G)) x))) := rfl

@[simp] theorem twistAt_of (g : G) : twistAt γ e ν U hU (of A g) = e (of A (γ g)) * ν g := by
  rw [twistAt_apply, push_of, prodEquiv_of, map_mul, map_mul, proj_algebraMap, proj_of, evalLevel_single, evalLevel_single]
  simp

@[simp] theorem twistAt_algebraMap (a : A) : twistAt γ e ν U hU (algebraMap A _ a) = e (algebraMap A _ a) := by
  rw [twistAt_apply, AlgHom.commutes, AlgEquiv.commutes, Iwasawa.algebraMap_apply (A := Iwasawa A T), proj_algebraMap,
    evalLevel_single]
  simp

theorem twistAt_congr {e e' : Iwasawa A T →+* B} {ν ν' : G →* Bˣ} (he : e = e') (hν : ν = ν') (U U' hU hU') :
    twistAt γ e ν U hU = twistAt γ e' ν' U' hU' := by
  subst he hν
  exact RingHom.ext fun x => by rw [twistAt_apply, twistAt_apply]; exact evalLevel_proj ..

theorem map_twistAt (f : B →+* B') (x : Iwasawa A G) : f (twistAt γ e ν U hU x) =
    twistAt γ (f.comp e) ((Units.map f.toMonoidHom).comp ν) U (fun g hg => by simp [hU g hg]) x := by
  rw [twistAt_apply, twistAt_apply, map_evalLevel]

theorem twistAt_mapCoeff [PComplete p A'] (f : A' →+* A) (x : Iwasawa A' G) :
    twistAt γ e ν U hU (mapCoeff G f x) = twistAt γ (e.comp (mapCoeff T f)) ν U hU x := by
  rw [twistAt_apply, twistAt_apply, push_mapCoeff, prodEquiv_mapCoeff, proj_mapCoeff]
  induction proj U (prodEquiv A' T G (push A' (γ.prod (ContinuousMonoidHom.id G)) x)) using Level.induction with
  | single g a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem map_twistAt_of_trivial (f : B →+* B') (hf : ∀ g, f (ν g) = 1) (x : Iwasawa A G) :
    f (twistAt γ e ν U hU x) = f (e (push A γ x)) := by
  have : twistAt γ (RingHom.id (Iwasawa A T)) 1 U (fun _ _ => rfl) = (push A γ).toRingHom := by
    have := PComplete.out (p := p) (A := A)
    have := Iwasawa.isAdicComplete T (Ideal.span {(p : A)}) (Ideal.mem_span_singleton_self _)
    refine ringHom_ext' (adicIdeal T (Ideal.span {(p : A)})) ?_ ?_ ?_ ?_ <;> simp [mem_adicIdeal]
  have h := congrArg (fun F : Iwasawa A G →+* Iwasawa A T => (f.comp e) (F x)) this
  refine Eq.trans ?_ h
  rw [map_twistAt, map_twistAt]
  exact RingHom.congr_fun (twistAt_congr γ rfl (by ext g; simp [hf]) _ _ _ _) x

end ArtinSoluble.R
