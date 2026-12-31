import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.SelmerSummand
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.VolumeDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Matrix Lines Function Rep IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A O k ι σ τ : Type} [CommRing A] [CA.IsCNL A] [CommRing O] [Algebra A O] [CommRing k]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {S S' Z : Set (Place p)} {Q : ι → Marked p}
  {W : MatRep K.toSubgroup (ZMod p) O} {ℓ : ι → ZMod p → O} {E : ImagQuad p} {b : σ → K.toSubgroup → ZMod p → O}

def mat (c : τ → Chain K O (ZMod p)) (b : σ → K.toSubgroup → ZMod p → O) : Matrix τ σ O := of fun i j => Point.ev (c i) (b j)

variable (K Q ℓ) in
def inertiaFrobeniusChains : ι ⊕ ι → Chain K O (ZMod p) := Sum.elim (fun i => .single (inK K (Q i).τ) (ℓ i)) fun i => .single (inK K (Q i).φ) (ℓ i)

theorem ev_crd_eq_sf (a h) : Point.ev (inertiaFrobeniusChains K Q ℓ a) h = sf K Q ℓ h a := by cases a <;> exact Point.ev_single ..

theorem rows_eq (c : τ → Chain K O (ZMod p)) (J) : Point.rows Q ℓ c J = Sum.elim c (inertiaFrobeniusChains K Q ℓ ∘ Charts.sel J) :=
  congrArg (Sum.elim c) (funext fun i => by by_cases h : i ∈ J <;> simp [h, Charts.sel, inertiaFrobeniusChains])

theorem mat_map (f : O →+* k) (c : τ → Chain K O (ZMod p)) : (mat c b).map f = mat (fun i => (c i).map f) fun j g => f ∘ b j g := by
  ext i j
  simp only [mat, map_apply, of_apply, Point.ev_apply, Chain.map, map_finsuppSum, RingHom.map_dotProduct]
  rw [Finsupp.sum_mapRange_index (by simp)]

theorem cocycle_map [Algebra A k] (f : O →ₐ[A] k) {h} (m : h ∈ W.cocycles A S) : (fun g => f ∘ h g) ∈ (W.map f.toRingHom).cocycles A S :=
  IsContCocycle.map m (f.toLinearMap.compLeft (ZMod p)) fun _ _ => funext (f.toRingHom.map_mulVec _ _)

theorem frob (w : Place p) : w.IsFrob K (inK K.toSubgroup (Classical.epsilon (w.IsFrob K))) := by
  have := Classical.epsilon_spec (w.exists_isFrob K)
  rwa [inK_of_mem this.1]

theorem eul_unit (h : ∀ w ∈ Z, ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (1 - W φ).det) : IsUnit (Tr.eul W Z) :=
  finprod_mem_induction (s := Quotient.out ⁻¹' Z) IsUnit isUnit_one (fun _ _ => .mul) fun _ m => h _ m _ (frob _)

theorem eul_map (f : O →+* k) (h : IsPrimeSet K Z) : f (Tr.eul W Z) = Tr.eul (W.map f) Z :=
  (f.toMonoidHom.map_finprod_mem _ (System.finite_out h)).trans (finprod_mem_congr rfl fun _ _ => (f.map_det _).trans (by rw [_root_.map_sub, _root_.map_one]; rfl))

theorem eul_tower (h : IsLevel K S) (h' : IsLevel K S') (le : S ⊆ S') : Tr.eul W (S' \ pPlaces p) = Tr.eul W (S' \ S) * Tr.eul W (S \ pPlaces p) := by
  rw [← Set.diff_union_diff_cancel le h.2]
  exact finprod_mem_union ((Set.disjoint_sdiff_left.mono_right Set.diff_subset).preimage Quotient.out)
    (System.finite_out (h'.1.diff h.stable)) (System.finite_out (h.1.diff (isLevel_pPlaces _).stable))

variable [IsLocalRing O]

local instance instIsLocalHomResidueFieldRingHomAlgebraMap : IsLocalHom (algebraMap O (ResidueField O)) := inferInstanceAs (IsLocalHom (residue O))

theorem level (h : IsLevel K S) (h' : IsLevel K S') (le : S ⊆ S') (n : IsNew K S' Q) (hW : W.IsRep A S) (N : LModel A W S Q) (N' : LModel A W S' Q) :
    ∃ u : Oˣ, ∀ c, (∀ k, c k ∈ Point.closed W) → N'.det c = u * (Tr.eul W (S' \ S) * N.det c) := by
  classical
  have ps := h'.1.diff h.stable
  have := (System.finite_out ps).fintype
  have eT : (S' ∪ primes K Q) \ (S ∪ primes K Q) = S' \ S := Set.ext fun w => by
    have : w ∈ primes K Q → w ∉ S' := fun a => n.disjoint h'.stable a
    simp only [Set.mem_diff, Set.mem_union]; tauto
  have r : IsReps K (S' \ S) fun v : {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ S' \ S} => v.1.out := ⟨fun v => v.2, fun w m => by
    obtain ⟨g, e⟩ := Quotient.mk_out (s := MulAction.orbitRel K.toSubgroup (Place p)) w
    exact ⟨⟨⟦w⟧, Set.mem_of_eq_of_mem (s := S' \ S) e.symm (ps.stable g g.2 w m)⟩, _, g⁻¹.2, inv_smul_eq_iff.2 e.symm⟩,
    fun i j g m e => Subtype.ext ((Quotient.out_equiv_out (x := j.1) (y := i.1)).1 ⟨⟨g, m⟩, e⟩).symm⟩
  obtain ⟨_, u, P, hu⟩ := Selmer.presents_level (ArtinSoluble.Bundle.level h Q).stable (ArtinSoluble.Bundle.level h' Q).stable (PluckerModels.stable_tame h) (fun _ a => .inl a.1)
    (Set.union_subset_union_left _ le) ⟨_, N.mem⟩ (hW.mono Set.subset_union_left) ((congrArg (IsReps K.toSubgroup · _) eT).mpr r) (fun _ => frob _) N.presents
  rw [eT, Set.union_comm (S \ _), Set.diff_union_diff_cancel le h.2] at P
  obtain ⟨M, e⟩ := PluckerModels.exists_block (PluckerModels.stable_tame h) N (Set.diff_subset_diff_left le) P hu
  refine (PluckerModels.unique (PluckerModels.stable_tame h') N' M).imp fun v hv c hc => ?_
  rw [hv c fun k => Point.mem_closed'.1 (hc k), e, det_blockDiagonal, ← finprod_eq_prod_of_fintype, Tr.eul, ← finprod_subtype_eq_finprod_cond]; rfl

variable (A W Q ℓ b) in
structure IsBasis : Prop where
  mem : ∀ j, b j ∈ W.cocycles A (pPlaces p ∪ primes K Q)
  inv : ∃ D : Matrix σ (ι ⊕ ι) O, D * mat (inertiaFrobeniusChains K Q ℓ) b = 1
  span : ∀ (M : Type) [AddCommGroup M] [Module O M] [Module A M] [IsScalarTower A O M], ∀ h ∈ W.Z1 A (pPlaces p ∪ primes K Q) M,
    ∃ (c : σ → M) (x : ZMod p → M), ∀ g, h g = (fun n => ∑ j, b j g n • c j) + (mvec (W g) x - x)

theorem IsBasis.comp [Fintype τ] [DecidableEq τ] (h : IsBasis A Q W ℓ b) (e : τ ≃ σ) : IsBasis A Q W ℓ (b ∘ e) :=
  ⟨fun _ => h.mem _, h.inv.elim fun D k => ⟨D.submatrix e id, (congrArg (submatrix · e e) k).trans (submatrix_one_equiv e)⟩,
    fun M _ _ _ _ z m => (h.span M z m).elim fun c k => ⟨c ∘ e, by simpa only [← e.sum_comp, Function.comp_apply] using k⟩⟩

theorem IsBasis.sum [Algebra A k] [Algebra O k] [IsScalarTower A O k] (h : IsBasis A Q W ℓ b) {z} (m : z ∈ (W.base k).cocycles A (pPlaces p ∪ primes K Q)) :
    ∃ (c : σ → k) (x : _), z = ∑ j, c j • (fun g => algebraMap O k ∘ b j g) + cobd (W.base k).lin x := by
  obtain ⟨c, x, e⟩ := h.span k z ⟨fun g g' => (m.mul g g').trans (congrArg _ (matVec_map_algebraMap (R' := k) (W g) _)), m.cont, m.unr⟩
  refine ⟨c, x, funext fun g => (e g).trans (congrArg₂ (· + ·) ?_ (congrArg (· - x) (matVec_map_algebraMap (R' := k) (W g) x).symm))⟩
  ext; simp [Algebra.smul_def, mul_comm]

variable (L : W.Lined A E (pPlaces p) Z Q ℓ) (pt : (W.base (ResidueField O)).IsBundlePoint A (pPlaces p) Q fun i => algebraMap O _ ∘ ℓ i)
include L

include pt in
theorem exists_basis (le : K ≤ E.E) : ∃ b : ι ⊕ Fin (half K (ZMod p)) → _, IsBasis A Q W ℓ b := by
  obtain ⟨m, b, e, h1, h2, h3⟩ := L.bundle_basis L.odd pt
  refine ⟨_, IsBasis.comp ⟨h1, by simpa only [mat, ev_crd_eq_sf] using h2, h3⟩ (Fintype.equivFinOfCardEq ?_)⟩
  rw [e, Fintype.card_sum, Fintype.card_fin, half, ← Subgroup.relIndex_mul_index (show K.toSubgroup ≤ E.E.toSubgroup from le), E.index_eq]
  simp [mul_comm]

include pt in
theorem IsBasis.onto [Fintype τ] [DecidableEq τ] (h : IsBasis A Q W ℓ b) {c : τ → Chain K O (ZMod p)} (i : Rep.Indep A W c) : ∃ X : Matrix σ τ O, mat c b * X = 1 := by
  choose z m e using SelmerSummand.dual_class L pt i
  choose x y k using fun i => (h.sum (k := O) (m i) : ∃ (c : σ → O) (x : _), z i = ∑ j, c j • b j + cobd W.lin x)
  refine ⟨(of x)ᵀ, Matrix.ext fun j l => Eq.trans ?_ (e l j)⟩
  rw [show z l = ∑ j, x l j • b j + cobd W.lin (y l) from k l]
  simp [Point.mem_closed.1 (Point.cycles_le_closed (Point.mem_cycles_of_indep i j)), mul_apply, mat, mul_comm]

variable [IsDomain O] (lv : IsLevel K S)
  (reg : ∀ w ∈ S \ pPlaces p, localInv (W.base (ResidueField O)).lin w = ⊥ ∧ localInv ((W.base (ResidueField O)).tate A).lin w = ⊥)
  (un : ∀ w ∈ S \ pPlaces p, ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (1 - W φ).det)
include lv reg un

theorem IsBasis.det₀ {b : Fin (half K (ZMod p)) ⊕ ι → _} (h : IsBasis A Q W ℓ b) (N : LModel A W S Q) :
    ∃ u : Oˣ, ∀ c, (∀ k, c k ∈ Point.closed W) → N.det c = u * (mat c b).det := by
  have rep := L.rep.mono (lv.2.trans (Set.subset_union_left (t := primes K Q)))
  have cm {k : Type} [CommRing k] (f : O →+* k) {c} (m : c ∈ Point.closed W) : Chain.map f c ∈ Point.closed (W.map f) := by
    rw [Point.mem_closed'] at m ⊢
    rw [Chain.map, Finsupp.sum_mapRange_index (by simp)]
    ext i; simpa [Finsupp.sum, vecMul_sub, RingHom.map_vecMul] using congr(f ($m i))
  have fld (k : Type) [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k] : ∃ d, (∀ c, d (fun i => Chain.map (algebraMap O k) (c i)) = algebraMap O k (N.det c)) ∧
      Point.IsDet (W.base k) ((W.base k).selmerCocyclesTrivialOn A (S ∪ primes K Q) (S \ pPlaces p)) d := by
    obtain ⟨M, e⟩ := N.exists_map (ArtinSoluble.Bundle.level lv Q) (PluckerModels.stable_tame lv) (fun _ a => .inl a.1) rep (.id A) (algebraMap O k)
      fun a => (IsScalarTower.algebraMap_apply ..).symm
    refine ⟨_, e, Point.isDet (rep.base k) (lv.1.diff (isLevel_pPlaces _).stable) (fun w m => bot_unique fun x hx => ?_) M⟩
    have u := ((un w m _ (frob w)).map (algebraMap O k)).ne_zero
    rw [RingHom.map_det, _root_.map_sub, _root_.map_one] at u
    exact eq_zero_of_mulVec_eq_zero u (by rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hx _ (frob w).mem_D).symm)
  obtain ⟨d, dc, d1⟩ : ∃ d, (∀ k, d k ∈ Point.closed W) ∧ mat d b = 1 := by
    obtain ⟨D, e⟩ := h.inv
    refine ⟨fun k => ∑ a, D k a • inertiaFrobeniusChains K Q ℓ a, fun k => sum_mem fun a _ => Submodule.smul_mem _ _ ?_, by rw [← e]; ext; simp [mat, mul_apply, Point.ev]⟩
    have r (J i) := Point.rows_closed L.rep L.new L.line (c := Empty.elim) nofun J (.inr i)
    obtain i | i := a
    exacts [by simpa [rows_eq, Charts.sel] using r ∅ i, by simpa [rows_eq, Charts.sel] using r {i} i]
  have d2 {k : Type} [CommRing k] (f : O →+* k) : mat (fun i => (d i).map f) (fun j g => f ∘ b j g) = 1 := by simp [← mat_map, d1]
  obtain ⟨u, hu⟩ : IsUnit (N.det d) := by
    obtain ⟨Δ, e, i⟩ := fld (ResidueField O)
    refine (residue_ne_zero_iff_isUnit _).1 ((e d).symm.trans_ne ((i.ne_zero_iff _ fun k => cm _ (dc k)).2 fun z m z0 => ?_))
    obtain ⟨c, x, rfl⟩ := h.sum (SelmerSummand.lower m.1 ((L.rep.mono Set.subset_union_left).base _).unr
      fun w a => m.2 w ⟨a.1.resolve_right (a.2 ∘ .inr), a.2 ∘ .inl⟩)
    have d2 := Matrix.ext_iff.2 (d2 (algebraMap O (ResidueField O)))
    simp only [mat, of_apply] at d2
    simp only [_root_.map_add, map_sum, _root_.map_smul, d2, Point.mem_closed.1 (cm _ (dc _))] at z0
    obtain rfl : c = 0 := funext fun k => by simpa [Matrix.one_apply] using z0 k
    simp
  obtain ⟨Δ, e, i⟩ := fld (FractionRing O)
  refine ⟨u, fun c hc => IsFractionRing.injective O (FractionRing O) ?_⟩
  have := i.cross (fun j g => algebraMap O _ ∘ b j g) (fun j => ⟨MatRep.cocycles_mono (Set.union_subset_union_left _ lv.2)
    (cocycle_map (IsScalarTower.toAlgHom A O _) (h.mem j)), fun w m => by
      have z := h.mem j
      obtain ⟨x, hx⟩ := FittingLeadingForm.tame_trivial (k := ResidueField O) (E := O) residue_surjective (L.rep.mono Set.subset_union_left) m.2 (reg w m) ⟨z.mul, z.cont, z.unr⟩
      exact ⟨algebraMap O _ ∘ x, fun g k => funext fun n => by simp [show b j g = W g *ᵥ x - x from hx g k, RingHom.map_mulVec]⟩⟩)
    _ _ (fun k => cm _ (hc k)) fun k => cm _ (dc k)
  rw [← mat, ← mat, d2, e, e, det_one, mul_one, ← mat_map] at this
  rw [this, hu, _root_.map_mul, RingHom.map_det]; rfl

theorem IsBasis.det {b : Fin (half K (ZMod p)) ⊕ ι → _} (h : IsBasis A Q W ℓ b) (t : Tame K S) (n : IsNew K S Q) (lv' : IsLevel K S') (n' : IsNew K S' Q) (N : LModel A W S' Q) :
    ∃ u : Oˣ, ∀ c, (∀ k, c k ∈ Point.closed W) → N.det c = u * Tr.eul W (S' \ pPlaces p) * (mat c b).det := by
  have l := lv.union lv'.1
  have n₁ : IsNew K (S ∪ S') Q := { n with not_mem i := not_or.2 ⟨n.not_mem i, n'.not_mem i⟩ }
  obtain ⟨N₀⟩ := nonempty_lModel t n (L.rep.mono lv.2) L.line
  obtain ⟨N₁⟩ := nonempty_lModel ⟨t.odd, t.complex, l, t.tame.mono (Set.diff_subset_diff_left Set.subset_union_left)⟩ n₁ (L.rep.mono l.2) L.line
  obtain ⟨u, hu⟩ := h.det₀ L lv reg un N₀
  obtain ⟨v, hv⟩ := level lv l Set.subset_union_left n₁ (L.rep.mono lv.2) N₀ N₁
  obtain ⟨w, hw⟩ := level lv' l Set.subset_union_right n₁ (L.rep.mono lv'.2) N N₁
  obtain ⟨x, hx⟩ := eul_unit un
  obtain ⟨y, hy⟩ := eul_unit (Z := (S ∪ S') \ S') fun w m => un w ⟨m.1.resolve_right m.2, fun a => m.2 (lv'.2 a)⟩
  refine ⟨(x * w)⁻¹ * (u * v), fun c hc => ?_⟩
  rw [Units.val_mul, mul_assoc, mul_assoc (Units.val _), Units.eq_inv_mul_iff_mul_eq]
  have a := (eul_tower (W := W) lv l Set.subset_union_left).symm.trans (eul_tower lv' l Set.subset_union_right)
  have e := (hw c hc).symm.trans (hv c hc)
  rw [hu c hc] at e
  apply y.isUnit.mul_left_cancel
  simp only [Units.val_mul, hx, hy]
  linear_combination Tr.eul W (S \ pPlaces p) * e + u * v * (mat c b).det * a

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
