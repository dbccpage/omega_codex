import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois.ConstantCochains
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open GalAux
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] [Fintype n] [DecidableEq n]
  {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} (h : ∀ w, r (weilToGalois w) = ρ w) {z z' : K.fixingSubgroup → n → R}
include h

theorem gal_mem (hz : z ∈ cocycles r) : (fun w i => algebraMap R (Per p R) (z (weilToGalois w) i)) ∈ Z1 ρ :=
  show (fun w => cst p (z (weilToGalois w))) ∈ Z1 ρ from
    ⟨cst_emb.continuous.comp (hz.1.comp weilToGalois.continuous), fun v w => by simp only [map_mul, hz.2, map_add, tw_cst, h]⟩
theorem ofGal_add (hz : z ∈ cocycles r) (hz' : z' ∈ cocycles r) : ofGal ρ (z + z') = ofGal ρ z + ofGal ρ z' :=
  (congrArg (cls ρ) (by ext; simp)).trans (cls_add (gal_mem h hz) (gal_mem h hz'))
theorem ofGal_smul (hz : z ∈ cocycles r) (a : R) : ofGal ρ (a • z) = a • ofGal ρ z :=
  (congrArg (cls ρ) (by ext; simp [Algebra.smul_def])).trans (cls_smul a (gal_mem h hz))
theorem map_ofGal {f : R →+* S} {ρ' : ContinuousWeilRep K S n} (k : Over f ρ ρ') (hz : z ∈ cocycles r) :
    k.map (ofGal ρ z) = ofGal ρ' fun g i => f (z g i) := by simp only [ofGal, k.map_cls (gal_mem h hz), Per.map_algebraMap]

theorem exists_const (hz : z ∈ cocycles r) {x} (e : ∀ w i, cob ρ x w i = algebraMap R _ (z (weilToGalois w) i)) :
    ∃ v : n → R, ∀ i, x i = algebraMap R _ (v i) := by
  obtain ⟨Φ, pos, -⟩ := exists_isFrob K
  refine ⟨co 1 x, congrFun (const_of_compact h pos (isCompact_singleton (x := GalAux.pr x)) fun k => ?_)⟩
  rw [Set.mem_singleton_iff, ← sub_eq_zero, ← map_sub, ← cob_apply, show cob ρ x (Φ ^ k) = cst p (z (weilToGalois (Φ ^ k))) from funext (e _), pr_cst_eq_zero]
theorem ofGal_eq_zero (hz : z ∈ cocycles r) : ofGal ρ z = 0 ↔ ∃ v, ∀ g, z g = r g *ᵥ v - v := by
  have key (v w) : cob ρ (cst p v) w = cst p (r (weilToGalois w) *ᵥ v - v) := by rw [cob_apply, tw_cst, h, map_sub]
  refine (cls_eq_zero (gal_mem h hz)).trans ⟨fun ⟨x, e⟩ => ?_, fun ⟨v, e⟩ => ⟨cst p v, funext fun w => by rw [key, e]; rfl⟩⟩
  obtain ⟨v, hv⟩ := exists_const h hz (congrFun₂ e)
  obtain rfl : x = cst p v := funext hv
  exact ⟨v, fun g => denseRange_weilToGalois.induction_on g (isClosed_eq hz.1 (((map_continuous r).matrix_mulVec continuous_const).sub continuous_const))
    fun w => (cst_emb (p := p)).injective (by rw [← key, e]; rfl)⟩
theorem exists_ofGal (x : Coh ρ) : ∃ z ∈ cocycles r, ofGal ρ z = x := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  obtain ⟨z, cz, e, x, hx⟩ := main (q := fun _ _ => 0) continuous_const h hc.1 (by simp [hc.2])
  have hz : z ∈ cocycles r := ⟨cz, fun v w => (sub_eq_zero.1 (e v w)).symm⟩
  exact ⟨z, hz, ((cls_eq_iff hc (gal_mem h hz)).2 ⟨x, funext fun w => (sub_sub_cancel (c w) _).symm.trans (congrArg _ (hx w))⟩).symm⟩

theorem exists_gal_primitive {q : K.fixingSubgroup → K.fixingSubgroup → n → R} (hq : Continuous q.uncurry)
    {c : weil K → n → Per p R} (hc : Continuous c)
    (e : ∀ v w i, (c v + tw ρ v (c w) - c (v * w)) i = algebraMap R _ (q (weilToGalois v) (weilToGalois w) i)) :
    ∃ z : K.fixingSubgroup → n → R, Continuous z ∧ ∀ v w, z v + r v *ᵥ z w - z (v * w) = q v w :=
  (main hq h hc fun v w => funext (e v w)).imp fun _ k => ⟨k.1, k.2.1⟩

end ArtinSoluble.L.Blk
