import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.ContinuousForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Comultiplication
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open Two.Aux
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]

section
variable {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] (E : Edge p G) (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup)

theorem comul_const (a : R) : E.comul R (algebraMap R _ a) = algebraMap (E.𝔸 R) _ (algebraMap R _ a) := by
  rw [IsScalarTower.algebraMap_apply R (Iwasawa R G) (E.𝔸 R), E.comul_algebraMap, Edge.comul₀_algebraMap, mapCoeff_algebraMap]

variable (R) in
def part : E.𝔸 R →ₗ[R] E.𝔸 R where
  toFun x := (proj U (E.comul R x)).coeff q
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' a x := by rw [Algebra.smul_def, Algebra.smul_def, (E.comul R).map_mul, comul_const, coeff_proj_algebraMap_mul]; rfl

theorem part_apply (x) : part R E U q x = (proj U (E.comul R x)).coeff q := rfl

theorem part_spec (f : R →+* Λ) [IsLocalHom f] (x) : part Λ E U q (E.spec f x) = E.spec f (part R E U q x) := by
  suffices (E.comul Λ).comp (E.spec f) = (mapCoeff G (E.spec f)).comp (E.comul R) by
    rw [part_apply, part_apply, ← coeff_proj_mapCoeff, ← RingHom.comp_apply, this, RingHom.comp_apply]
  refine Bdry.hom_ext (adicIdeal G (E.𝕀 Λ)) (fun a m => ?_) fun a => ?_
  · rw [mem_adicIdeal, RingHom.comp_apply, E.aug_comul]; exact (E.spec_mem_iff f).2 (Ideal.mem_map_of_mem _ m)
  have := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p (Iwasawa Λ G)) (F' := (Edge.comul₀ G Λ).comp (mapCoeff G f)) (F := (mapCoeff G (mapCoeff G f)).comp (Edge.comul₀ G R))
    (fun g => by rw [RingHom.comp_apply, Edge.aug_comul₀, mapCoeff_of]; exact of_mem Λ g) (by simp) (by simp) a
  simp only [RingHom.comp_apply] at this ⊢
  rw [(E.extends_spec f).eq, E.comul_algebraMap, E.comul_algebraMap, ← this, mapCoeff_mapCoeff, mapCoeff_mapCoeff]
  exact congrArg (mapCoeff G · _) (RingHom.ext fun a => ((E.extends_spec f).eq a).symm)

theorem twist_sub [Fintype (G ⧸ U.toSubgroup)] {η : G →* Rˣ} (hη) (h : ∀ u ∈ U, (η u).1 - 1 ∈ maximalIdeal R ^ e) (x) :
    E.twist η hη x - ∑ q, (η q.out).1 • part R E U q x ∈ E.𝕀 R ^ e := by
  have pm := PComplete.mem_maximalIdeal p R
  have ex (A : Type) [CommRing A] [Algebra R A] (I : Ideal A) [IsAdicComplete I A] (le : maximalIdeal R ≤ I.comap (algebraMap R A)) :
      ∃ f : Iwasawa A G →+* A, (∀ a, f (algebraMap A _ a) = a) ∧ ∀ g, f (of A g) = algebraMap R A (η g) :=
    ⟨eval (.id A) I ((Units.map (algebraMap R A).toMonoidHom).comp η) (.of_sub_one_mem (by simpa using le pm) fun g => by simpa using le (hη g)), by simp, by simp⟩
  have le := EF.Op.Weak.max_le R E
  obtain ⟨f, a, b⟩ := ex (E.𝔸 R) _ le
  obtain ⟨f₀, a₀, b₀⟩ := ex (Iwasawa R G) (maximalIdeal _) (map_nonunit _)
  have k (g) : f (of _ g) - 1 = algebraMap R _ (η g - 1) := by rw [b, map_sub, map_one]
  have e₁ : f.comp (mapCoeff G (algebraMap (Iwasawa R G) _)) = (algebraMap _ _).comp f₀ := ringHom_ext' (E.𝕀 R) (by simpa using le pm)
    (fun g => by rw [RingHom.comp_apply, mapCoeff_of, k]; exact le (hη g)) (fun _ => by simp only [RingHom.comp_apply, mapCoeff_algebraMap, a, a₀])
    fun _ => by simp only [RingHom.comp_apply, mapCoeff_of, b, b₀, ← IsScalarTower.algebraMap_apply]
  have e₂ := Edge.iwasawa_hom_ext _ pm (F := f₀.comp (Edge.comul₀ G R)) (F' := Edge.twist₀ η hη) (by simpa using hη) (by simp [a₀]) (by simp [a₀, b₀, mul_comm])
  rw [Bdry.hom_ext (F := E.twist η hη) (F' := f.comp (E.comul R)) (E.𝕀 R) (fun a m => (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem _ m)).1 (E.twist_sub_mem η hη _))
    fun a => by rw [(E.extends_twist η hη).eq, ← e₂, f.comp_apply, E.comul_algebraMap, ← f.comp_apply, e₁]; rfl]
  have := ((Iwasawa.ker_proj U).trans_le (augIdeal_le (I := (E.𝕀 R ^ e).comap f).2 fun g m => by
    rw [Ideal.mem_comap, map_sub, map_one, k]; exact map_mem_pow _ le (h g m)))
    (show proj U (E.comul R x - ∑ q, part R E U q x • of (E.𝔸 R) q.out) = 0 by ext q : 2; simp [part_apply, Finsupp.single_apply])
  simp only [Ideal.mem_comap, map_sub, map_sum, Algebra.smul_def, map_mul, a, b] at this
  simpa only [Algebra.smul_def, Algebra.commutes, RingHom.comp_apply] using this

variable {E U} (le : ∀ g ∈ E.D, g ∈ U)
include le

theorem part_map {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {E' : Edge p H} {κ} (hκ : E'.IsHom E κ) (top : E'.D = ⊤) (c : G) (x) :
    part R E U q (E.univ R c * Edge.map hκ (.id R) x) = if ↑c = q then E.univ R c * Edge.map hκ (.id R) x else 0 := by
  have k {A : Type} [CommRing A] [PComplete p A] (y) : (proj U (of A c * push A κ y)).coeff q = if ↑c = q then aug A H y else 0 := by
    have := (ker_aug.trans_le (augIdeal_le (I := RingHom.ker ((proj U).comp (push A κ))).2 fun g _ => by
      simp [(QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 (le _ (hκ.mem g (top.ge trivial))), MonoidAlgebra.one_def])) (show aug A H (y - algebraMap _ _ (aug A H y)) = 0 by simp)
    rw [RingHom.sub_mem_ker_iff, AlgHom.commutes, AlgHom.comp_apply] at this
    rw [map_mul, this, ← Algebra.commutes, ← Algebra.smul_def]; simp [Finsupp.single_apply]
  rw [part_apply, (E.comul R).map_mul, Edge.comul_map, ← push_mapCoeff, show (E.univ R c).1 = algebraMap _ _ (of R c) from rfl, E.comul_algebraMap, Edge.comul₀_of, RingHom.map_mul,
    mapCoeff_algebraMap, mapCoeff_of, mul_assoc, coeff_proj_algebraMap_mul, k, aug_mapCoeff, E'.aug_comul, mul_ite, mul_zero]

theorem isCts_part {ℓ : E.𝔸 R →ₗ[R] R} (c : IsCts ℓ) : IsCts (ℓ ∘ₗ part R E U q) := fun e => by
  have k (g) (m : g ∈ U) : proj U (Edge.comul₀ G R (of R g - 1)) = algebraMap _ _ (of R g - 1) := by
    simp only [map_sub, map_one, Edge.comul₀_of, map_mul, AlgHom.commutes, proj_of, (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 m, ← MonoidAlgebra.one_def, mul_one]
  have key (J : Ideal R) (s : Set G) (l : s ⊆ U) (a) (m : a ∈ J.map (algebraMap R _) ⊔ augIdeal R s) (q) : (proj U (Edge.comul₀ G R a)).coeff q ∈ J.map (algebraMap R _) ⊔ augIdeal R s := by
    refine coeff_mem_of_mem_map (Ideal.mem_comap (f := (proj U).toRingHom.comp (Edge.comul₀ G R)).1 (sup_le (α := Ideal _) (Ideal.map_le_iff_le_comap.2 fun a m => ?_) (augIdeal_le.2 fun g m => ?_) m)) q
    all_goals simp only [Ideal.mem_comap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    · rw [Edge.comul₀_algebraMap, AlgHom.commutes]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))
    · rw [k g (l m)]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (of_sub_one_mem_augIdeal m))
  refine ⟨(c e).1.imp fun n h x m => h _ ?_, fun x => ?_⟩
  swap
  · refine coeff_mem_of_mem_map ?_ q
    rw [Ideal.map_pow]
    refine map_mem_pow ((proj U).toRingHom.comp (E.comul R)) (Ideal.map_le_iff_le_comap.2 fun a m => ?_) m
    simp only [Ideal.mem_comap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← MonoidAlgebra.sum_coeff_single (proj U _)]
    refine Ideal.sum_mem _ fun q _ => ?_
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, E.comul_algebraMap, coeff_proj_mapCoeff]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (key _ _ (fun g m => le g m.1) a m q)))
  choose V h using fun q => (c e).2 (part R E U q x)
  obtain ⟨W, l⟩ := Finite.exists_ge V
  refine ⟨W ⊓ U, fun a m => Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [LinearMap.comp_apply, part_apply, (E.comul R).map_mul]
  refine MC.BoundaryRing₂.mul_zero_of ((Ideal.Quotient.mk (maximalIdeal R ^ e)).toAddMonoidHom.comp ℓ.toAddMonoidHom) (fun r s => Ideal.Quotient.eq_zero_iff_mem.2 ?_) q
  rw [E.comul_algebraMap, coeff_proj_mapCoeff]
  have := key ⊥ _ Set.inter_subset_right a (Ideal.mem_sup_right m) r
  rw [Ideal.map_bot, bot_sup_eq] at this
  exact h s _ (augIdeal_le.2 (fun g m => of_sub_one_mem_augIdeal (l s m.1)) this)
end

variable {𝒯 F} {η : 𝒯.G →* Rˣ} (hη : ∀ g, (η g).val - 1 ∈ maximalIdeal R)
include hη

theorem small_map {A : Type} [CommRing A] [IsLocalRing A] (f : R →+* A) [IsLocalHom f] (g) : ((Units.map f.toMonoidHom).comp η g).1 - 1 ∈ maximalIdeal A := by
  simpa using map_nonunit f _ (hη g)

theorem tw_eq : MC.tw η = Edge.twist₀ _ (small_map hη (algebraMap R (𝕆 R))) := by
  have e (g) : (((Units.map (algebraMap R (MC.𝔸 R 𝒯.G)).toMonoidHom).comp η * univChar (𝕆 R) 𝒯.G) g).1 = algebraMap (𝕆 R) _ (algebraMap R _ (η g)) * of _ g := by
    simp [← IsScalarTower.algebraMap_apply]
  rw [MC.tw]
  refine (ArtinAllFields.Pt.ofChr_eq _ ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun g => ?_⟩ (by simp) fun g => by rw [e]; simp).symm
  rw [e]; exact fun u => small_map hη (algebraMap R (𝕆 R)) g (by simpa using u.map (aug (𝕆 R) 𝒯.G))

set_option maxHeartbeats 500000 in
theorem ext_twist [Algebra (Z2 p) R] (unr : ∀ g ∈ 𝒯.E.D, η g = 1) {s} {φ : GL (Fin N) K → R} {Θ} (x : 𝒯.Ext F s φ Θ) :
    ∃ y : 𝒯.Ext F s φ (MC.tw η Θ), y.m.edge y.θ = 𝒯.E.twist _ (small_map hη (algebraMap R (𝕆 R))) (x.m.edge x.θ) := by
  have s₁ := small_map hη (algebraMap R (𝕆 R))
  have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
  have s₂ := small_map hη (PowerSeries.C (R := R))
  obtain ⟨τ, a, b⟩ : ∃ τ : MC.𝕀 R 𝒯.G →+* MC.𝕀 R 𝒯.G, (∀ a : PowerSeries R, τ (algebraMap _ _ a) = algebraMap _ _ a) ∧ ∀ g, τ (of _ g) = algebraMap _ _ (PowerSeries.C (η g).1) * of _ g :=
    ⟨Edge.twist₀ _ s₂, by simp, by simp⟩
  have e₁ := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (MC.inc R 𝒯.G).comp τ) (F' := (MC.tw η).comp (MC.inc R 𝒯.G))
    (by simpa [tw_eq hη, MC.inc] using s₁) (by simp [tw_eq hη, MC.inc, a]) (by simp [tw_eq hη, MC.inc, b])
  have e₂ := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (tw R 𝒯.d).comp τ) (F' := τ.comp (tw R 𝒯.d))
    (fun g => by simpa [tw_of, a, b, mul_sub] using add_mem (Ideal.mul_mem_left _ (MC.onePow R (𝒯.d g)).1 (s₂ g)) (onePow_mem R (𝒯.d g)))
    (by simp [a, tw_alg]) (by simp [a, b, tw_alg, tw_of, mul_left_comm])
  simp only [RingHom.comp_apply] at e₁ e₂
  have le : diagonalIdeal 𝒯.E R ≤ (diagonalIdeal 𝒯.E R).comap τ := sup_le (Ideal.map_le_iff_le_comap.2 fun r m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, show τ (algebraMap R _ r) = algebraMap R _ r from a (.C r)]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))
    (augIdeal_le.2 fun g m => Ideal.mem_comap.2 (Ideal.mem_sup_right (by simpa [b, unr g m.1] using of_sub_one_mem_augIdeal m)))
  obtain ⟨Φ, h⟩ : ∃ Φ : Two 𝒯.E R →+* Two 𝒯.E R, ∀ a, Φ (Two.of _ _ a) = Two.of _ _ (τ a) :=
    Bdry.exists_lift (I := diagonalIdeal 𝒯.E R) (T := elt 𝒯.E R) ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) ((Two.of 𝒯.E R).comp τ) (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem _ (le m))
      (by rw [RingHom.comp_apply, show τ (elt 𝒯.E R) = elt 𝒯.E R by simp [elt, a, b, unr _ 𝒯.E.γ_mem]]; exact isUnit_of_elt 𝒯 R)
  replace le {B : Type} [CommRing B] {φ : MC.𝕀 R 𝒯.G →+* B} {J} (h : (diagonalIdeal 𝒯.E R).map φ ≤ J) : (diagonalIdeal 𝒯.E R).map (φ.comp τ) ≤ J := by
    rw [← Ideal.map_map]; exact (Ideal.map_mono (Ideal.map_le_iff_le_comap.2 le)).trans h
  have fix : MC.tw η x.u = x.u := by
    obtain ⟨y, e⟩ := (MC.supp_range_iff 𝒯.E.incl).1 fun U q n => (x.supp U q n).imp fun g h => ⟨⟨⟨g, h.1⟩, rfl⟩, h.2⟩
    rw [← e, tw_eq hη]
    exact Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (Edge.twist₀ _ s₁).comp (push _ 𝒯.E.incl).toRingHom) (F' := (push _ 𝒯.E.incl).toRingHom) (by simp) (by simp)
      (fun g => by simp [unr g g.2]) y
  have k₁ (a) : MC.tw η (x.m.mc (Two.of _ _ a)) = MC.inc R _ (tw R 𝒯.d (τ a)) := by rw [mc_of, e₂, e₁]
  have k₂ (a) : 𝒯.E.twist _ s₁ (x.m.edge (Two.of _ _ a)) = algebraMap _ _ (MC.inc R _ (τ a)) := by rw [x.m.edge_of, (𝒯.E.extends_twist _ s₁).eq, e₁, tw_eq hη]; rfl
  refine ⟨⟨x.m, Φ x.θ, x.u, x.unit, x.supp, x.vec, (congrArg _ x.eq).trans ?_⟩, hom_eq (T := elt 𝒯.E R) (le (map_edge 𝒯.E R).le) (x.m.edge.comp Φ)
    ((𝒯.E.twist _ s₁).comp x.m.edge) (fun a => (congrArg x.m.edge (h a)).trans (x.m.edge_of _)) k₂ x.θ⟩
  rw [map_mul, fix]
  exact congrArg _ (hom_eq (T := elt 𝒯.E R) (le (map_mc R 𝒯.d_eq)) ((MC.tw η).comp x.m.mc) (x.m.mc.comp Φ) k₁ (fun a => (congrArg x.m.mc (h a)).trans (x.m.mc_of _)) x.θ)

end ArtinAllFields.EF.An.Diag
