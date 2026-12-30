import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial IntermediateField

structure GoodExtensionData (j : Qb →+* ℂ) (B : Fam) : Type 1 where
  K : Subfield Qb
  σ : K →+* ℂ
  E : Fam
  g : Good (j.comp K.subtype) σ E B

theorem zornGaugeExtension_holds : ZornGaugeExtension := by
  classical
  intro Bs zc zr rat step m B sy j
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  have alg : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂
  let r : GoodExtensionData j B → GoodExtensionData j B → Prop := fun a b => ∃ h : a.K ≤ b.K, b.σ.comp (Subfield.inclusion h) = a.σ ∧
    Agree (j.comp a.K.subtype) a.E b.E
  have rf : ∀ a, r a a := fun a => ⟨le_rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  have ne : Nonempty (GoodExtensionData j B) := by
    obtain ⟨E, hE⟩ := rat m B sy
    let e := RingEquiv.ofBijective _ (algebraMap ℚ Qb).rangeRestrictField_bijective
    have := zr B E _ _ e.symm.toRingHom _ _ hE
    have e1 : (algebraMap ℚ ℂ).comp e.symm.toRingHom = j.comp (algebraMap ℚ Qb).fieldRange.subtype := by
      rw [Subsingleton.elim (algebraMap ℚ ℂ) ((j.comp (algebraMap ℚ Qb).fieldRange.subtype).comp e.toRingHom)]
      ext x; exact congrArg (fun y : (algebraMap ℚ Qb).fieldRange => j y.1) (e.apply_symm_apply x)
    exact ⟨⟨_, _, E, e1 ▸ this⟩⟩
  obtain ⟨a, ha⟩ := exists_maximal_of_nonempty_chains_bounded (r := r) (fun c hc hn => by
      have := hn.to_subtype
      obtain ⟨σ', E', g, H⟩ := zc Bs B Qb j c (fun a => a.1.K) (fun a => a.1.σ) (fun a => a.1.E) (fun a => a.1.g)
        (fun a b => by
          by_cases e : a.1 = b.1
          · obtain rfl := Subtype.ext e
            exact ⟨a, by rintro _ (rfl | rfl) <;> exact rf _⟩
          rcases hc a.2 b.2 e with t | t
          · exact ⟨b, by rintro _ (rfl | rfl); exacts [t, rf _]⟩
          · exact ⟨a, by rintro _ (rfl | rfl); exacts [rf _, t]⟩)
      exact ⟨⟨_, σ', E', g⟩, fun a ha => ⟨_, H ⟨a, ha⟩⟩⟩)
    (fun {a b c} ⟨h1, e1, g1⟩ ⟨h2, e2, g2⟩ => ⟨h1.trans h2, by rw [← e1, ← e2]; rfl, fun I _ s t p hp =>
      (g1 I s t hp).trans (g2 I (s.trans ⟨_, (Subfield.inclusion h1).injective⟩)
        (t.trans ⟨_, (Subfield.inclusion h1).injective⟩) hp)⟩)
  have top : ∀ x, x ∈ a.K := by
    by_contra! n
    have int : ∀ x : Qb, IsIntegral a.K x := fun x => (alg.isAlgebraic x).isIntegral.tower_top
    obtain ⟨α, hα, mn⟩ := (measure fun x : Qb => (minpoly a.K x).natDegree).wf.has_min {x | x ∉ a.K} n
    have fd := adjoin.finiteDimensional (int α)
    have az : Algebra.IsAlgebraic ℤ a.K⟮α⟯ := ⟨fun x =>
      (isAlgebraic_algHom_iff (a.K⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1
        ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (alg.isAlgebraic _))⟩
    obtain ⟨σ', E', e1, g, ag⟩ := step m B sy a.K a.K⟮α⟯ (j.comp a.K⟮α⟯.val.toRingHom) a.σ a.E (fun p hp lt => by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Qb p (degree_pos_of_irreducible hp).ne'
      rw [adjoin.finrank (int α)] at lt
      by_cases hk : x ∈ a.K
      · refine natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hp (x := ⟨x, hk⟩) ?_)
        exact (aeval_algebraMap_eq_zero_iff (B := Qb) (⟨x, hk⟩ : a.K) p).1 hx
      · exact absurd ((natDegree_le_of_dvd (minpoly.dvd _ _ hx) hp.ne_zero).trans_lt lt) (mn x hk)) a.g
    obtain ⟨h, -⟩ := ha ⟨a.K⟮α⟯.toSubfield, σ', E', g⟩ ⟨fun x hx => a.K⟮α⟯.algebraMap_mem ⟨x, hx⟩, e1, ag⟩
    exact hα (h (mem_adjoin_simple_self a.K α))
  let e : Qb →+* a.K := (RingHom.id Qb).codRestrict a.K top
  have g := zr B a.E _ _ e _ _ a.g
  have rg : ∀ x, ∃ y, j y = a.σ.comp e x := fun x => by
    have h1 : (minpoly ℚ x).map (algebraMap ℚ Qb) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (alg.isAlgebraic x).isIntegral)
    have : a.σ.comp e x ∈ (((minpoly ℚ x).map (algebraMap ℚ Qb)).map j).roots := by
      rw [mem_roots (Polynomial.map_ne_zero h1), Polynomial.map_map, IsRoot, eval_map,
        Subsingleton.elim (j.comp _) ((a.σ.comp e).comp (algebraMap ℚ Qb)), ← hom_eval₂, ← aeval_def, minpoly.aeval,
        map_zero]
    rw [(IsAlgClosed.splits _).roots_map] at this
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 this
    exact ⟨y, hy⟩
  choose s hs using rg
  let s' : Qb →+* Qb :=
    { toFun := s
      map_one' := j.injective (by rw [hs, map_one, map_one])
      map_zero' := j.injective (by rw [hs, map_zero, map_zero])
      map_mul' := fun x y => j.injective (by rw [map_mul, hs, hs, hs, map_mul])
      map_add' := fun x y => j.injective (by rw [map_add, hs, hs, hs, map_add]) }
  refine ⟨AlgEquiv.ofBijective s'.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _), a.E, ?_⟩
  have e2 : tw j (AlgEquiv.ofBijective s'.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _)) = a.σ.comp e :=
    RingHom.ext hs
  rw [e2]; exact g

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
