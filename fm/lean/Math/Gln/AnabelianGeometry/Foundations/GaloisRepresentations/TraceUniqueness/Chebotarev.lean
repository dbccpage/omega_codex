import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceUniqueness.ConjugateOfEqualTraces
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
noncomputable section
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem algebraMap_const_mem_valuationSubring₂ (s : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ s := by
  letI : Fintype ka := Fintype.ofFinite ka
  set x := algebraMap ka K c
  have hx : x ^ Fintype.card ka = x := by
    simp only [x, ← map_pow, FiniteField.pow_card]
  by_contra hxs
  rw [← s.valuation_le_one_iff, not_le] at hxs
  have h2 : 1 < Fintype.card ka := Fintype.one_lt_card
  have := lt_self_pow₀ hxs h2
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem existsUnique_trivialZeroRoots_of_unramified (hK : B.IsFunField ka K) (σ : Gal K l r) (V : P ka K) (hV : σ.Unr V) :
    ∃! a, σ.HasFrobeniusRootsAt V a := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨w, -, hw, g, hg⟩ := frobenius_element_exists p (CharP.char_is_prime ka p) ka K hK V.1 V.2.2
  refine ⟨(σ.ρ g⁻¹).val.charpoly.roots, ⟨hV, fun s hs h hh => ?_⟩, fun a ha => (ha.2 w hw g hg).symm⟩
  obtain ⟨c, rfl⟩ := InfinitelyManyPlacesLemmas.conj w s (hw.trans hs.symm)
  have h1 := hV _ hs _ (FrobeniusConjugation₂.frob_div _ _ _ (FrobeniusConjugation₂.frob_conj c g w hg) hh)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  have h2 : σ.ρ h⁻¹ = σ.ρ c * σ.ρ g⁻¹ * (σ.ρ c)⁻¹ := by
    rw [map_inv, ← h1]; simp [mul_assoc]
  rw [h2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv (σ.ρ c), Matrix.charpoly_units_conj]

theorem dense_setOf_of_forall_frobAt (hK : B.IsFunField ka K) {Q : GK K → Prop} (S : Set (P ka K)) (hS : S.Finite)
    (h : ∀ V : P ka K, V ∉ S → ∀ u, below u = V.1 → ∀ g, FrobAt g u → Q g) : Dense {x | Q x} := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  rw [dense_iff_inter_open]
  rintro U hU ⟨g₀, hg₀⟩
  have hV : IsOpen ((fun x => g₀ * x) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hNo, hNn, hNV⟩ := exists_open_normal_subgroup_subset _ hV (by simpa using hg₀)
  obtain ⟨u, -, hbu, ph, d, hd, hfr, hN⟩ := exists_frobenius_mem_coset p (CharP.char_is_prime ka p) hK N hNo hNn g₀
    (insert ⊤ ((fun V : P ka K => V.1) '' S)) ((hS.image _).insert _)
  refine ⟨ph, ?_, h ⟨below u, algebraMap_const_mem_valuationSubring₂ _, fun e => hbu (Or.inl e)⟩
    (fun e => hbu (Or.inr ⟨_, e, rfl⟩)) u rfl ph ⟨hfr.2.1, ?_⟩⟩
  · have h1 := hNV hN
    simpa using h1
  · rw [show Nat.card _ = p ^ d from hd]; exact hfr.2.2

theorem charpoly_eq_of_matchesAlmostEverywhere (hK : B.IsFunField ka K) (σ σ' : Gal K l r) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (h : MatchesAlmostEverywhere₃ σ A)
    (h' : MatchesAlmostEverywhere₃ σ' A) (g : GK K) : (σ.ρ g).val.charpoly = (σ'.ρ g).val.charpoly := by
  have hd := dense_setOf_of_forall_frobAt hK (Q := fun g => (σ.ρ g⁻¹).val.charpoly = (σ'.ρ g⁻¹).val.charpoly) _
    (Set.Finite.union h h') (by
      intro V hV u hu g hg
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hV
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic (σ.ρ g⁻¹).val),
        (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic (σ'.ρ g⁻¹).val),
        hV.1.2 u hu g hg, hV.2.2 u hu g hg])
  apply Polynomial.funext
  intro t
  have hc : ∀ τ : Gal K l r, Continuous fun g : GK K => (τ.ρ g⁻¹).val.charpoly.eval t := by
    intro τ
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub (τ.cont.comp continuous_inv)).matrix_det
  have := congrFun (Continuous.ext_on hd (hc σ) (hc σ') fun x hx => congrArg (Polynomial.eval t) hx) g⁻¹
  simpa only [inv_inv] using this

theorem galois_rep_unique_of_chebotarev : WeakChebotarevFunctionField → U0 := by
  intro _ ka K _ _ _ _ l _ sq r hK _ _ σ
  refine ⟨existsUnique_trivialZeroRoots_of_unramified hK σ, fun σ' A h h' => ⟨charpoly_eq_of_matchesAlmostEverywhere hK σ σ' A h h', fun ho => ?_⟩⟩
  refine exists_conj_of_span_eq_top_of_trace_eq σ.ρ σ'.ρ ho.2.2.1 fun g => ?_
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
    charpoly_eq_of_matchesAlmostEverywhere hK σ σ' A h h']
end PadicSections.G.PurityGeneralLinear
