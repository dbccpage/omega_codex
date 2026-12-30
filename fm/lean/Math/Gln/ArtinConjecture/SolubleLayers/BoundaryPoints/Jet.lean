import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.D.Fam
open IsLocalRing
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Fam D}

variable (Y) in
def seedJet : Y.Jet := { A := Qp p, r := .id _ _, x := Y.x₀.toRingHom, x_O := Y.x₀.commutes, r_x := fun _ => rfl }

namespace Jet
variable (A : Y.Jet)

instance algebra_padicInt_jet : Algebra ℤ_[p] A.A := ((algebraMap (Qp p) A.A).comp (algebraMap ℤ_[p] _)).toAlgebra
instance : IsScalarTower ℤ_[p] (Qp p) A.A := .of_algebraMap_eq fun _ => rfl

theorem isNilpotent {a : A.A} (h : A.r a = 0) : IsNilpotent a :=
  have := IsArtinianRing.of_finite (Qp p) A.A
  Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 fun u => (u.map A.r).ne_zero h

theorem isUnit {a : A.A} (h : A.r a ≠ 0) : IsUnit a := by
  simpa using (A.isNilpotent (a := a - algebraMap _ _ (A.r a)) (by simp)).isUnit_add_right_of_commute
    (h.isUnit.map (algebraMap _ A.A)) (.all _ _)

theorem «extends» : Y.Extends A.x := fun m =>
  (Submonoid.closure_le (S := (IsUnit.submonoid _).comap A.x)).2
    (fun a h => A.isUnit ((A.r_x a).trans_ne ((map_ne_zero_iff _ Y.O_injective).2 h.1))) m.2

variable (Y) in
theorem exists_finite_padicInt_ringHom : ∃ j : ℤ_[p] →+* Y.O, (∀ z, algebraMap _ (Qp p) (j z) = algebraMap _ _ z) ∧ j.Finite ∧
    (algebraMap _ Y.𝕋).comp j = algebraMap _ _ := by
  obtain ⟨E, fd, e⟩ := Y.O_range
  have : ∀ z : ℤ_[p], ∃ a : Y.O, algebraMap _ (Qp p) a = algebraMap _ _ z := fun z =>
    e.ge ⟨E.algebraMap_mem z.1, (norm_algebraMap' _ z.1).trans_le z.2⟩
  choose j hj using this
  let J : ℤ_[p] →+* Y.O := ⟨⟨⟨j, Y.O_injective (by simp [hj])⟩, fun _ _ => Y.O_injective (by simp [hj])⟩,
    Y.O_injective (by simp [hj]), fun _ _ => Y.O_injective (by simp [hj])⟩
  refine ⟨J, hj, ?_, padicHom_unique (PComplete.mem_maximalIdeal p _) _ _⟩
  let _ := J.toAlgebra
  obtain ⟨N, fg, hN⟩ := P.exists_fg E
  have := Module.Finite.iff_fg.2 fg
  exact Module.Finite.of_injective ((AlgHom.mk (R := ℤ_[p]) (algebraMap Y.O (Qp p)) hj).toLinearMap.codRestrict N
    fun a => hN _ (e.le ⟨a, rfl⟩).1 (e.le ⟨a, rfl⟩).2) fun _ _ h => Y.O_injective congr($h.1)

theorem x_algebraMap (z : ℤ_[p]) : A.x (algebraMap _ _ z) = algebraMap _ _ z := by
  obtain ⟨j, h, -, e⟩ := exists_finite_padicInt_ringHom Y
  rw [← e, RingHom.comp_apply, A.x_O, h]; rfl

def xₐ : Y.𝕋 →ₐ[ℤ_[p]] A.A := ⟨A.x, A.x_algebraMap⟩

instance finite_range : Module.Finite ℤ_[p] A.xₐ.range := by
  obtain ⟨j, -, f, e⟩ := exists_finite_padicInt_ringHom Y
  let _ := j.toAlgebra
  have : Module.Finite ℤ_[p] Y.O := f
  have o : ∀ a, Y.origin (algebraMap _ _ a) = a := fun a => Y.O_injective (Y.x₀.commutes a)
  have k : ∀ a, A.r (A.x a) = 0 ↔ Y.origin a = 0 := fun a => A.r_x a ▸ map_eq_zero_iff _ Y.O_injective
  have := Module.finite_of_surjective_of_ker_le_nilradical
    (Ideal.Quotient.liftₐ (RingHom.ker A.xₐ) (AlgHom.mk (R := ℤ_[p]) Y.origin fun z => e ▸ o _)
      fun a (h : A.x a = 0) => (k a).1 (by simp [h])) (fun a => ⟨Ideal.Quotient.mk _ _, o a⟩)
    (Ideal.Quotient.mk_surjective.forall.2 fun a h => (A.isNilpotent ((k a).2 h)).imp fun n hn =>
      Ideal.Quotient.eq_zero_iff_mem.2 ((map_pow A.x a n).trans hn)) (IsNoetherian.noetherian _)
  exact .equiv (Ideal.quotientKerEquivRange A.xₐ).toLinearEquiv

theorem isRep (L : D.TotallyRealLayer) : (Y.rep L A.x).IsRep ℤ_[p] D.pR := by
  let _ := A.x.toAlgebra
  have : IsScalarTower ℤ_[p] Y.𝕋 A.A := .of_algebraMap_eq fun z => (A.x_algebraMap z).symm
  have h := (Y.isRep.res L.le).map ⟨IsLocalization.lift A.extends, IsLocalization.lift_eq _⟩
  rw [rep, dif_pos A.extends]
  exact ⟨PadicInt.p_nonunit, fun i j => (h.cont i j).restrict_padic A.xₐ fun r (e : A.x r = 0) x =>
    show A.x r * x = 0 by simp [e], h.unr⟩

theorem exists_pt {σ : Type} [Fintype σ] (ξ : P.Chars p σ) :
    ∃ f : Iwasawa Y.𝕋 (Multiplicative (σ → ℤ_[p])) →ₐ[ℤ_[p]] A.A, Module.Finite ℤ_[p] f.range ∧
      (∀ a, f (algebraMap _ _ a) = A.x a) ∧ ∀ g, f (Iwasawa.of _ g) = algebraMap (Qp p) _ (ξ g) := by
  let χ := (algebraMap (Qp p) A.A).toMonoidHom.comp ((Units.coeHom _).comp ξ.toMonoidHom)
  have c : IsCont ℤ_[p] χ := (P.isCont_char ξ).algebraMap A.A
  have : Module.Finite ℤ_[p] (Algebra.adjoin ℤ_[p] (Set.range χ)) :=
    (Module.Finite.iff_fg (N := (Algebra.adjoin ℤ_[p] (Set.range χ)).toSubmodule)).2 (by
      rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange χ, Submonoid.closure_eq]; exact c.fg_span)
  obtain ⟨B, _, m, m'⟩ : ∃ B : Subalgebra ℤ_[p] A.A, Module.Finite ℤ_[p] B ∧ (∀ a, A.x a ∈ B) ∧ ∀ g, χ g ∈ B :=
    ⟨A.xₐ.range ⊔ Algebra.adjoin ℤ_[p] (Set.range χ), Subalgebra.finite_sup _ _, fun a => Algebra.mem_sup_left ⟨a, rfl⟩,
      fun g => Algebra.mem_sup_right (Algebra.subset_adjoin ⟨g, rfl⟩)⟩
  have : IsAdicComplete ((maximalIdeal ℤ_[p]).map (algebraMap _ B)) B :=
    (IsAdicComplete.map_algebraMap_iff ..).2 (CA.isAdicComplete_of_finite _)
  have c' : IsCont ℤ_[p] (χ.codRestrict B m') := .of_injective B.val.toLinearMap Subtype.val_injective c
  let f := Iwasawa.eval (A.x.codRestrict B m) ((maximalIdeal ℤ_[p]).map (algebraMap _ B))
    (χ.codRestrict B m').toHomUnits fun n => by
      obtain ⟨O, hO, o, h1⟩ := mem_nhds_iff.1 (c'.eventually_mem_top n 1)
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o h1
      refine ⟨U.toOpenSubgroup, fun g hg => ?_⟩
      have := hO (hU hg)
      rwa [Set.mem_setOf, map_one, Ideal.smul_top_eq_map, Ideal.map_pow, ringJacobson_eq_maximalIdeal] at this
  have e : ∀ a, (f (algebraMap _ _ a)).1 = A.x a := fun a => congrArg Subtype.val (Iwasawa.eval_algebraMap (A.x.codRestrict B m) _ _ _ a)
  refine ⟨⟨B.val.toRingHom.comp f, fun z => ?_⟩, ?_, e, fun g => by simp [f, χ]⟩
  · rw [IsScalarTower.algebraMap_apply ℤ_[p] Y.𝕋]; exact (e _).trans (A.x_algebraMap z)
  · exact .of_injective (Subalgebra.inclusion (T := B) (by rintro _ ⟨a, rfl⟩; exact (f a).2)).toLinearMap
      (Subalgebra.inclusion_injective (by rintro _ ⟨a, rfl⟩; exact (f a).2))

def pt {σ : Type} [Fintype σ] (ξ : P.Chars p σ) : Iwasawa Y.𝕋 (Multiplicative (σ → ℤ_[p])) →ₐ[ℤ_[p]] A.A :=
  (A.exists_pt ξ).choose

instance {σ : Type} [Fintype σ] (ξ : P.Chars p σ) : Module.Finite ℤ_[p] (A.pt ξ).range := (A.exists_pt ξ).choose_spec.1

theorem isPoint {Y : Data D} (A : Y.Jet) {L} (𝒯 : Torus Y L) (ξ) :
    𝒯.IsPoint (A.pt ξ).toRingHom A.x fun g => algebraMap (Qp p) _ (ξ g) :=
  ⟨RingHom.ext (A.exists_pt ξ).choose_spec.2.1, (A.exists_pt ξ).choose_spec.2.2⟩

def quot (I : Ideal A.A) (r : A.A ⧸ I →ₐ[Qp p] Qp p) : Y.Jet where
  A := A.A ⧸ I
  isLocalRing := have := r.toRingHom.domain_nontrivial; .of_surjective' _ Ideal.Quotient.mk_surjective
  r := r
  x := (Ideal.Quotient.mk I).comp A.x
  x_O a := congrArg (Ideal.Quotient.mk I) (A.x_O a)
  r_x a := by
    simpa [sub_eq_zero] using ((A.isNilpotent (a := A.x a - algebraMap _ _ (Y.x₀ a)) (by simp [A.r_x])).map
      (r.comp (Ideal.Quotient.mkₐ _ I))).eq_zero

end Jet

theorem isRep_x₀ (Y : Fam D) (L : D.TotallyRealLayer) : (Y.rep L Y.x₀.toRingHom).IsRep ℤ_[p] D.pR := by
  have := Y.seedJet.isRep L
  rwa [show Y.seedJet.algebra_padicInt_jet = (inferInstance : Algebra ℤ_[p] (Qp p)) from Algebra.algebra_ext _ _ fun _ => rfl] at this

end ArtinSoluble.D.Fam
