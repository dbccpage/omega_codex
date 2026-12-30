import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Extension

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvC

open CapConvA CapConvB

variable {K : Type} [Field K] {p : ℕ} {L : Type} [Field L] [Algebra (kF (K := K) p) L]

theorem fin_const [hp : Fact p.Prime] [CharP (HE.Cl K) p] (ka : Type) [Field ka] [Fintype ka]
    [CharP ka p] [Algebra ka K] (pi : L →+* HE.Cl K) (c : ka) :
    algebraMap ka (HE.Cl K) c ∈ Set.range pi := by
  obtain ⟨n, -, hn⟩ := FiniteField.card ka p
  have h1 : (c : ka) ^ (p ^ (n : ℕ)) = c := by rw [← hn]; exact FiniteField.pow_card c
  obtain ⟨c', hc'⟩ := const_range (pi.comp (algebraMap (kF (K := K) p) L)) (n := n) n.pos
    (algebraMap ka (HE.Cl K) c) (by rw [← map_pow, h1])
  exact ⟨_, hc'⟩

theorem alg_const [hp : Fact p.Prime] [CharP (HE.Cl K) p] (ka : Type) [Field ka] [Fintype ka]
    [CharP ka p] [Algebra ka K] (pi : L →+* HE.Cl K) {z : HE.Cl K} (hz : IsAlgebraic ka z) :
    ∃ c : kF (K := K) p, pi (algebraMap _ L c) = z := by
  let E1 := IntermediateField.adjoin ka {z}
  haveI : FiniteDimensional ka E1 :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.1 hz)
  haveI : Finite E1 := Module.finite_of_finite ka
  letI : Fintype E1 := Fintype.ofFinite E1
  haveI : CharP E1 p := (algebraMap E1 (HE.Cl K)).charP (algebraMap E1 (HE.Cl K)).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card E1 p
  let w : E1 := ⟨z, IntermediateField.mem_adjoin_simple_self ka z⟩
  have h1 : w ^ (p ^ (n : ℕ)) = w := by rw [← hn]; exact FiniteField.pow_card w
  have h2 : z ^ (p ^ (n : ℕ)) = z := congrArg Subtype.val h1
  exact const_range (pi.comp (algebraMap (kF (K := K) p) L)) (n := n) n.pos z h2

theorem alg_over [hp : Fact p.Prime] [CharP (HE.Cl K) p] (ka : Type) [Field ka] [Fintype ka]
    [CharP ka p] [Algebra ka K] (hK : B.IsFunField ka K) (pi : L →+* HE.Cl K)
    (hL : ∃ xL : L, Transcendental (kF (K := K) p) xL) (z : HE.Cl K) :
    ∃ P : L[X], P ≠ 0 ∧ P.eval₂ pi z = 0 := by
  obtain ⟨xK, -, halgK⟩ := hK.2.1
  obtain ⟨xL, hxL⟩ := hL
  have hKa : Algebra.IsAlgebraic (Algebra.adjoin ka {xK}) K :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halgK
  have htK : Algebra.trdeg ka K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk ka ({xK} : Set K)
    simpa using this
  have hCl0 : Algebra.trdeg K (HE.Cl K) = 0 := trdeg_eq_zero (R := K) (A := HE.Cl K)
  have hadd := trdeg_add_eq (A := HE.Cl K) ka K
  have htCl : Algebra.trdeg ka (HE.Cl K) ≤ 1 := by rw [← hadd, hCl0, add_zero]; exact htK
  set s0 := pi xL with hyp482
  have hs0 : Transcendental ka s0 := by
    intro halg
    obtain ⟨c, hc⟩ := alg_const ka pi halg
    apply hxL
    rw [hyp482] at hc
    rw [← pi.injective hc]
    exact isAlgebraic_algebraMap c
  have hind : AlgebraicIndependent ka (fun _ : Unit => s0) :=
    algebraicIndependent_unique_type_iff.2 hs0
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htCl)
  have halg := hb.isAlgebraic
  let Bs : Subalgebra ka (HE.Cl K) :=
    { pi.range with algebraMap_mem' := fun c => fin_const ka pi c }
  have hle : Algebra.adjoin ka (Set.range fun _ : Unit => s0) ≤ Bs :=
    Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact ⟨xL, rfl⟩)
  have hzB : IsAlgebraic Bs z := (halg.isAlgebraic z).tower_top_of_subalgebra_le hle
  obtain ⟨Q, hQ, hQz⟩ := hzB
  let f : L →+* Bs := pi.rangeRestrict
  have hf : Function.Surjective f := pi.rangeRestrict_surjective
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective f hf Q
  refine ⟨P, fun h => hQ (by rw [h, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_map] at hQz
  exact hQz

variable {A : Type} [Field A] [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A]
  [IsScalarTower L0 L A] {T : IntermediateField L A}

theorem aut_fixes_functionField_of_trivial_on_constants
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    {f : TowerAutomorphismGroup L0 T} (hf : f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (y : L) :
    f (algebraMap L T y) = algebraMap L T y := by
  have hle : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) ≤
      RingHom.eqLocusField ((f : T →+* T).comp (algebraMap L T)) (algebraMap L T) := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · exact hf c
    · show f (algebraMap L T (algebraMap L0 L z)) = algebraMap L T (algebraMap L0 L z)
      rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  exact hle (hgen ▸ Subfield.mem_top y)

theorem geometricGaloisSubgroup_fixes_embedding (pi : L →+* HE.Cl K)
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hlift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g)
    {g : HE.GK K} (hg : g ∈ GeometricGaloisSubgroup₅ K p) (y : L) : g (pi y) = pi y := by
  obtain ⟨e, he⟩ := hlift g
  have heF : e ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := by
    intro c
    refine he c c ?_
    have hle : kF (K := K) p ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
      Subfield.closure_le.2 (fun x hx => hg x hx)
    exact (hle c.2).symm
  exact (ha e g he y y (aut_fixes_functionField_of_trivial_on_constants hgen heF y)).symm

def Phi (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T]
    (hfix : ∀ g ∈ GeometricGaloisSubgroup₅ K p, ∀ y, g (pi y) = pi y) : IntermediateField L T :=
  Subfield.toIntermediateField
    ((IntermediateField.fixedField (GeometricGaloisSubgroup₅ K p)).toSubfield.comap (pe (T := T) pi))
    (fun y => by
      show pe pi (algebraMap L T y) ∈ IntermediateField.fixedField (GeometricGaloisSubgroup₅ K p)
      rw [pe_algebraMap]
      rintro ⟨g, hg⟩
      exact hfix g hg y)

theorem mem_phi (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T]
    (hfix : ∀ g ∈ GeometricGaloisSubgroup₅ K p, ∀ y, g (pi y) = pi y) {t : T} :
    t ∈ Phi (T := T) pi hfix ↔ ∀ g ∈ GeometricGaloisSubgroup₅ K p, g (pe pi t) = pe pi t := by
  show pe pi t ∈ IntermediateField.fixedField (GeometricGaloisSubgroup₅ K p) ↔ _
  constructor
  · intro h g hg; exact h ⟨g, hg⟩
  · rintro h ⟨g, hg⟩; exact h g hg

theorem phi_fin [hp : Fact p.Prime] [CharP (HE.Cl K) p] (ka : Type) [Field ka] [Fintype ka]
    [CharP ka p] [Algebra ka K] (hK : B.IsFunField ka K) (pi : L →+* HE.Cl K)
    (hL : ∃ xL : L, Transcendental (kF (K := K) p) xL) [IsGalois L T]
    (hfix : ∀ g ∈ GeometricGaloisSubgroup₅ K p, ∀ y, g (pi y) = pi y) : FiniteDimensional L (Phi (T := T) pi hfix) := by
  classical
  letI := pi.toAlgebra
  have halgL : ∀ w : HE.Cl K, IsAlgebraic L w := fun w => by
    obtain ⟨P, hP, hPw⟩ := alg_over ka hK pi hL w
    exact ⟨P, hP, by rw [aeval_def]; exact hPw⟩
  obtain ⟨sK, hsK⟩ := hK.1
  let M := IntermediateField.adjoin L ((algebraMap K (HE.Cl K)) '' (sK : Set K))
  haveI hfd : FiniteDimensional L M :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => isAlgebraic_iff_isIntegral.1 (halgL x))
  have hpiM : ∀ y : L, pi y ∈ M := fun y => M.algebraMap_mem y
  have hKin : ∀ k : K, algebraMap K (HE.Cl K) k ∈ M := by
    let S' : Subfield K := M.toSubfield.comap (algebraMap K (HE.Cl K))
    let I : IntermediateField ka K := Subfield.toIntermediateField S' (fun c => by
      show algebraMap K (HE.Cl K) (algebraMap ka K c) ∈ M
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨y, hy⟩ := fin_const ka pi c
      rw [← hy]; exact hpiM y)
    have hle : IntermediateField.adjoin ka (sK : Set K) ≤ I :=
      IntermediateField.adjoin_le_iff.2 (fun k hk =>
        IntermediateField.subset_adjoin L _ ⟨k, hk, rfl⟩)
    intro k
    have : k ∈ I := hle (hsK ▸ IntermediateField.mem_top)
    exact this
  let P : T →ₐ[L] HE.Cl K := IsAlgClosed.lift
  have hPpe : ∀ t, P t = pe pi t := fun _ => rfl
  haveI : Algebra.IsAlgebraic M (HE.Cl K) := ⟨fun w => (halgL w).tower_top M⟩
  haveI : IsAlgClosure M (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have himg : ∀ t ∈ Phi (T := T) pi hfix, pe pi t ∈ M := by
    intro t ht
    rw [mem_phi] at ht
    by_contra hz
    set z := pe pi t with hzdef
    have hsepL : IsSeparable L z := by
      have h1 : IsSeparable L t := Algebra.IsSeparable.isSeparable L t
      unfold IsSeparable at h1 ⊢
      rw [hzdef, ← hPpe, minpoly.algHom_eq P P.injective t]
      exact h1
    have hsep : IsSeparable M z := IsSeparable.tower_top M hsepL
    have hint : IsIntegral M z := hsep.isIntegral
    set q := minpoly M z with hq
    have hdeg : 1 < q.natDegree := by
      have h0 := minpoly.natDegree_pos hint
      rw [← hq] at h0
      by_contra h1
      have h2 : q.natDegree = 1 := by omega
      apply hz
      have := minpoly.mem_range_of_degree_eq_one M z (by rw [degree_eq_natDegree (minpoly.ne_zero hint), ← hq, h2]; rfl)
      obtain ⟨w, hw⟩ := this
      rw [← hw]; exact w.2
    have hsm : (q.map (algebraMap M (HE.Cl K))).Separable := Polynomial.Separable.map hsep
    have hcard : 1 < (q.map (algebraMap M (HE.Cl K))).roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsm), IsAlgClosed.card_roots_eq_natDegree,
        natDegree_map]; exact hdeg
    obtain ⟨z', hz'r0, hz'ne⟩ := Finset.exists_mem_ne hcard z
    have hz'r := Multiset.mem_toFinset.1 hz'r0
    have hqne : q.map (algebraMap M (HE.Cl K)) ≠ 0 := (Polynomial.map_ne_zero (minpoly.ne_zero hint))
    have hz'root : aeval z' q = 0 := by
      rw [mem_roots hqne, IsRoot, eval_map, ← aeval_def] at hz'r; exact hz'r
    have hmin : q = minpoly M z' :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hz'root (minpoly.monic hint)
    have horb : z' ∈ MulAction.orbit (HE.Cl K ≃ₐ[M] HE.Cl K) z :=
      (Normal.minpoly_eq_iff_mem_orbit (F := M) (E := HE.Cl K)).1 hmin.symm
    obtain ⟨σ, hσ⟩ := horb
    let σ' : HE.GK K := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun k => by
      have := σ.commutes ⟨_, hKin k⟩
      exact this)
    have hσ'F : σ' ∈ GeometricGaloisSubgroup₅ K p := by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := hx
      obtain ⟨c, hc⟩ := const_range (pi.comp (algebraMap (kF (K := K) p) L)) hn x hxn
      have := σ.commutes ⟨_, hpiM (algebraMap _ L c)⟩
      show σ x = x
      rw [← hc]; exact this
    have := ht σ' hσ'F
    apply hz'ne
    rw [← hσ]
    exact this
  let f : Phi (T := T) pi hfix →ₐ[L] M.toSubalgebra :=
    (P.comp (Phi (T := T) pi hfix).val).codRestrict M.toSubalgebra (fun t => himg t.1 t.2)
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (P.injective this)
  haveI : FiniteDimensional L M.toSubalgebra := hfd
  exact FiniteDimensional.of_injective f.toLinearMap hf

end CapConvC

end G
end PadicSections
