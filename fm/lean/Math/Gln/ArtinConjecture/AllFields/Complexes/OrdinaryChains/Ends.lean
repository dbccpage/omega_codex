import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.HomotopyEquivalence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.Satake
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
namespace Side
variable {p n : ℕ} [Fact p.Prime] {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {X : Side p K} {S : Set (Pl K)} {b : Bool} {E : Set Bool}
  {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types} {tr : List (GeneralLinearOver K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R}

namespace IsStep
variable (h : X.IsStep S π χ 𝓘)
include h

theorem isCocycle (k : (X.cellSite n R S b).IsCocycle (deg K * n) tr) :
    (X.parSys S b π χ 𝓘).IsCocycle (X.leviSys S π χ 𝓘) (fun γ => (split b γ.1).2) (leviVertex₂ b) (deg K * n) (X.endCap S b tr) :=
  EndMap.isCocycle h k

theorem isCo_endCo (hb : b ∈ E) : (X.ends S π χ 𝓘 E).IsCo (X.endCo S b (X.cellTr n R S b) (X.leviSys S π χ 𝓘).of) := EndMap.isCo_endCo h hb

theorem toLevi_comp (b) : X.toLevi S b π χ 𝓘 {b} ∘ₗ (X.parSys S b π χ 𝓘).map _ id id =
    (X.parSys S b π χ 𝓘).cap _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) := EndMap.toLevi_comp h b

theorem isEquiv (b) : Ch.IsEquiv R (-(deg K * n : ℕ)) (X.endMap S b π χ 𝓘 {b}) := EndMap.isEquiv h b

theorem endMap_change {π' : Submodule R' (GA K n → W')} {χ'} (h' : X.IsStep S π' χ' 𝓘) (hb : b ∈ E) {φ : R →+* R'} (w : W →ₛₗ[φ] W')
    (hπ : ∀ f ∈ π, w ∘ f ∈ π') (hχ : ∀ x, χ' (part S x) = φ (χ (part S x))) (x) :
    X.endMap S b π' χ' 𝓘 E (change w _ _ x) = TensorProduct.map (change w _ _) (change φ.toSemilinearMap _ _) (X.endMap S b π χ 𝓘 E x) :=
  EndMap.endMap_change h h' hb w hπ hχ x

theorem endMap_hecke (hb : b ∈ E) {v} (hv : v ∉ S) (i : ℕ) : X.endMap S b π χ 𝓘 E ∘ₗ hecke v i _ =
    (∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ j • TensorProduct.map (hecke v j _) (hecke v (i - j) _)) ∘ₗ X.endMap S b π χ 𝓘 E := by
  have M (E) : (X.ends S π χ 𝓘 E).IsMap (X.ends S π χ 𝓘 E) id id (heckeP v i) :=
    HeckeOperators.isMap_rel X h.lev hv (X.isSupp_allow h.lev) (X.isSupp_allow h.lev) i
  generalize eT : (∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ j •
    TensorProduct.map (hecke v j (X.low S π 𝓘)) (hecke v (i - j) (X.one S χ))) = T
  suffices H : X.endMap S b π χ 𝓘 {b} ∘ₗ hecke v i _ = T ∘ₗ X.endMap S b π χ 𝓘 {b} by
    refine Sys.hom_ext fun s ne f m => ?_
    have := LinearMap.congr_fun H (Sys.of _ s f)
    have c := h.isCo_endCo (Set.mem_singleton b)
    simp only [LinearMap.comp_apply, endMap, toLevi, hecke] at this ⊢
    rw [(M {b}).map_of m, c.desc_of ((M {b}).sub s ne f m), c.desc_of m] at this
    rwa [(M E).map_of m, (h.isCo_endCo hb).desc_of ((M E).sub s ne f m), (h.isCo_endCo hb).desc_of m]
  obtain ⟨V, P, -, onto⟩ := h.shapiro b
  have c {s f} (m : f ∈ (X.parSys S b π χ 𝓘).sub s) := (LinearMap.congr_fun (h.toLevi_comp b) _).trans
    ((h.isCocycle (isCellTrace h.lev).cocycle).toIsCap.cap_of V h.kunneth.1 m)
  refine (LinearMap.cancel_right onto).1 (Sys.hom_ext fun s ne f m => ?_)
  by_cases sh : Shares s (endSub n K b)
  swap; · simp [show f = 0 by simpa [parSys, sh] using m]
  have mem {s f} (sh : Shares s (endSub n K b)) : f ∈ (X.parSys S b π χ 𝓘).sub s ↔ f ∈ coef S (cong p K _) (X.ind S π χ) ∧
    ∀ a, X.Allows (X.allow S (step n 𝓘 ∅)) (endSub n K b) a → f a = 0 := by simp [parSys, sh]
  obtain ⟨m1, m2⟩ := (mem sh).1 m
  have sph := HeckeOperators.sph_of h.lev hv m1.2.1
  have m' : heckeP v i f ∈ (X.parSys S b π χ 𝓘).sub s := (mem sh).2 ⟨HeckeOperators.heckeP_mem h.lev hv m1, fun a k => by
    rw [sph.heckeP R, HeckeOperators.hp_apply, Finset.sum_eq_zero fun Z _ => m2 _ (HeckeOperators.allows_mul_put X hv (X.isSupp_allow h.lev) k _), smul_zero]⟩
  simp only [LinearMap.comp_apply, endMap, hecke] at c ⊢
  rw [c m, P.map_of m, (M {b}).map_of (P.sub s ne f m), List.map_id, id, ← id_eq (heckeP v i f), ← P.map_of m', c m', ← eT]
  have t := ((h.range_cell b _).1 ⟨f, (mem (by simp [Shares])).2 ⟨m1, m2⟩, rfl⟩).1
  have tr : X.IsCellTrace S b (X.cellTr n R S b) := isCellTrace h.lev
  by_cases l : s.length - deg K * n = 0
  · simp only [l, List.take_zero, List.map_nil, Sys.of_nil, map_zero]
  exact HeckeOperators.alexanderWhitney_endCap₂ h.lev hv tr h.kunneth.2.1 sph (fun a _ => by
      simpa only [Pi.smul_apply, End.cellWt_eq, ← Units.smul_def, inv_smul_smul] using
        Lc.isSch_section_of_mem_tests (Submodule.smul_mem _ (End.wtHom n R X S b a)⁻¹.val t) a)
    (h.kunneth.1.sub_anti (by simp [l, ne]) (List.map_subset _ (List.take_subset _ _))
      ((h.isCocycle tr.cocycle).sub s _ (List.drop_subset _ _) (by rw [List.length_drop]; omega) f m))

end ArtinAllFields.Cx.Side.IsStep
