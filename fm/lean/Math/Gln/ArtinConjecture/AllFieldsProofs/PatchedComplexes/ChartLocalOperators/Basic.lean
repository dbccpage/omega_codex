import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.ProductPermutationModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartLocalHeckeOperators
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem deep (h : IsChart p g η I) (j : ι) :
    ArtinAllFields.Loc.IsDeep R ((ArtinAllFields.Loc.units ((g j).w.adicCompletion K)).map (powMonoidHom (p ^ depth p (g j).w))) := by
  have hp : ((p ^ depth p (g j).w : ℕ) : R) = 0 := by
    have := Ideal.pow_mem_pow h.p_mem (depth p (g j).w)
    rw [h.deep j, Ideal.mem_bot] at this
    rw [Nat.cast_pow, this]
  refine ArtinAllFields.Loc.isDeep_powUnits (g j).w (n := p ^ depth p (g j).w) ?_ hp
  rw [← pow_add]
  exact (pow_dvd_pow p (by unfold depth; omega)).trans pow_padicValNat_dvd

theorem hecke_eq_id_of_mem {x : GA K N} (hx : x ∈ iwQ p N g) : hk N R (iwQ p N g) x = 𝟙 _ := by
  apply Rep.hom_ext
  apply DFunLike.coe_injective
  funext f
  rw [Aux.coe_hecke_hom, ArtinAllFields.Loc.hecke_eq_one_of_mem hx]
  rfl

theorem hecke_mul_of_monomial_at_prime (h : IsChart p g η I) (j : ι) {x y : GA K N} (hx : part {(g j).w} x = x) (hy : part {(g j).w} y = y)
    (mx : atPlace₂ (g j).w x ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K))
    (my : atPlace₂ (g j).w y ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K)) :
    hk N R (iwQ p N g) (x * y) = hk N R (iwQ p N g) x ≫ hk N R (iwQ p N g) y := by
  have dd := deep (R := R) h j
  apply Aux.hecke_eq_comp_of_linearMap_comp
  have ex : x = Aux.locHom (g j).w (atPlace₂ (g j).w x) := (hx.symm.trans (Aux.locHom_localComponent _ _).symm)
  have ey : y = Aux.locHom (g j).w (atPlace₂ (g j).w y) := (hy.symm.trans (Aux.locHom_localComponent _ _).symm)
  rw [ex, ey, ← map_mul]
  exact Aux.hecke_map_mul _ (fun a => (Aux.locHom_mem_iff h.inj j a).2) (fun a => (Aux.locHom_mem_iff h.inj j a).1)
    (Aux.exists_local_iwahori_coset_eq j) (fun a => ArtinAllFields.Loc.finite_orbit dd.toIsTame (ArtinAllFields.Loc.iwahori_le_maxCompact dd.toIsTame) le_rfl _)
    (ArtinAllFields.Loc.hecke_mul_of_mem_monomials dd mx my)

theorem hecke_mul_and_comm_of_ne (h : IsChart p g η I) {j j' : ι} (ne : j ≠ j') {x y : GA K N} (hx : part {(g j).w} x = x)
    (hy : part {(g j').w} y = y) :
    hk N R (iwQ p N g) (x * y) = hk N R (iwQ p N g) x ≫ hk N R (iwQ p N g) y ∧
      hk N R (iwQ p N g) x ≫ hk N R (iwQ p N g) y = hk N R (iwQ p N g) y ≫ hk N R (iwQ p N g) x := by
  have key : ∀ {i i' : ι}, i ≠ i' → ∀ {a b : GA K N}, part {(g i).w} a = a → part {(g i').w} b = b →
      hk N R (iwQ p N g) (a * b) = hk N R (iwQ p N g) a ≫ hk N R (iwQ p N g) b := by
    intro i i' n a b ha hb
    have nw : (g i).w ≠ (g i').w := h.inj.ne n
    have idem : ∀ (w : Pl K) (c : GA K N), part {w} (part {w} c) = part {w} c := fun w c => Aux.ext_localComponent fun v => by
      rcases eq_or_ne v w with rfl | e
      · rw [Aux.localComponent_part_self]
      · rw [Aux.localComponent_part_of_ne e, Aux.localComponent_part_of_ne e]
    have zero : ∀ {w w' : Pl K}, w ≠ w' → ∀ c : GA K N, part {w} (part {w'} c) = 1 := fun {w w'} e c => Aux.ext_localComponent fun v => by
      rcases eq_or_ne v w with rfl | e'
      · rw [Aux.localComponent_part_self, Aux.localComponent_part_of_ne e, map_one]
      · rw [Aux.localComponent_part_of_ne e', map_one]
    exact Aux.hecke_eq_comp_of_linearMap_comp (Aux.hecke_mul_of_two_factors (part {(g i).w}) (part {(g i').w}) (fun _ => Aux.part_singleton_mem_iwahoriLevel _) (fun _ => Aux.part_singleton_mem_iwahoriLevel _)
      (idem _) (idem _) (zero nw) (zero nw.symm) (fun _ c e => Aux.commute_part c e) (fun _ c e => Aux.commute_part c e) ha hb
      (Aux.finite_orbit h.inj i (deep (R := R) h i).toIsTame ha) (Aux.finite_orbit h.inj i' (deep (R := R) h i').toIsTame hb))
  have cm : Commute x y := hy ▸ Aux.commute_part y (by
    rw [← hx]
    refine Aux.ext_localComponent fun v => ?_
    rcases eq_or_ne v (g j').w with rfl | e
    · rw [Aux.localComponent_part_self, Aux.localComponent_part_of_ne (h.inj.ne ne.symm), map_one]
    · rw [Aux.localComponent_part_of_ne e, map_one])
  refine ⟨key ne hx hy, (key ne hx hy).symm.trans ?_⟩
  rw [cm.eq]
  exact key ne.symm hy hx

end ArtinAllFieldsProofs.ChartLocalHeckeOperators
