import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.BoundaryFromTopDegree
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

namespace Dual
open ArtinSoluble.Z.K (cob_ofFn exists_ofFn)
open ArtinGalois.RelativeCycleDegree

theorem inConeFibre_ofFn {d} {σ : Fin d → X.Z} : Ok X (.ofFn σ) ↔ (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2 := by
  simp only [Ok, List.forall_mem_ofFn_iff]
  refine ⟨fun ⟨b, h⟩ => ⟨fun i => (h i).1, fun i j => (h i).2.trans (h j).2.symm⟩, fun h => ?_⟩
  rcases d with _ | d
  · exact ⟨QuotientGroup.mk 1, fun i => i.elim0⟩
  · exact ⟨_, fun i => ⟨h.1 i, h.2 i 0⟩⟩

theorem toFinset_ofFn {d} (σ : Fin d → X.Z) : (List.ofFn σ).toFinset = Finset.univ.image σ := by ext; simp

theorem inConeFibre_map (g) {s : List X.Z} : Ok X (s.map (X.vertexAction₂ g)) ↔ Ok X s := by
  have k (g) (s : List X.Z) : Ok X s → Ok X (s.map (X.vertexAction₂ g)) := fun ⟨b, h⟩ =>
    ⟨iK K N g • b, List.forall_mem_map.2 fun z hz => ⟨(ArtinGaloisProofs.StabilizerFiniteness.act_cone_iff X g).2 (h z hz).1, congrArg (iK K N g • ·) (h z hz).2⟩⟩
  exact ⟨fun h => by simpa [Function.comp_def, ← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, ArtinGaloisProofs.RelativeCycle.vertexAction_one] using k g⁻¹ _ h, k g s⟩

theorem sum_eq_zero {I} (u : Finset I) (w : I → ℤ) (v : I → A) (h : ∀ a ≠ 0, ∑ i ∈ u, w i * (if v i = a then 1 else 0) = 0) :
    ∑ i ∈ u, w i • v i = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := v) fun i => Finset.mem_image_of_mem v]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_smul]
  by_cases e : a = 0
  · simp [e]
  · rw [show ∑ i ∈ u with v i = a, w i = 0 by simpa [Finset.sum_filter] using h a e, zero_smul]

def extendToLists (F : Simplex₂ X → A) (s : List X.Z) : A := if h : s.length = Fintype.card X.ι then F fun i => s[i.1]'(i.2.trans_eq h.symm) else 0

@[simp] theorem lst_ofFn_eq (F : Simplex₂ X → A) (σ : Simplex₂ X) : extendToLists F (.ofFn σ) = F σ := by
  rw [extendToLists, dif_pos List.length_ofFn]; simp only [List.getElem_ofFn]

theorem adm_lst_of_cocycle {F : Simplex₂ X → A} (inv : ∀ g σ, F (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = F σ)
    (bdc : ∀ σ : Simplex₂ X, (∀ i, (σ i).1 ∈ X.cone) → (∀ i j, (σ i).2 = (σ j).2) → X.Bdc c (Finset.univ.image σ) → F σ = 0)
    (coc : ∀ τ : Fin (Fintype.card X.ι + 1) → X.Z, (∀ i, (τ i).1 ∈ X.cone) → (∀ i j, (τ i).2 = (τ j).2) →
      ∑ k : Fin _, (-1 : ℤ) ^ k.1 • F (fun i => τ (k.succAbove i)) = 0) : Adm X c (extendToLists F) where
  inv g s := by
    by_cases h : s.length = Fintype.card X.ι
    · obtain ⟨σ, rfl⟩ := exists_ofFn h
      rw [List.map_ofFn, lst_ofFn_eq, lst_ofFn_eq]; exact inv g σ
    · rw [extendToLists, extendToLists, dif_neg h, dif_neg (by rwa [List.length_map])]
  bdc s ok b := by
    by_cases h : s.length = Fintype.card X.ι
    · obtain ⟨σ, rfl⟩ := exists_ofFn h
      rw [lst_ofFn_eq]; exact bdc σ (inConeFibre_ofFn.1 ok).1 (inConeFibre_ofFn.1 ok).2 (toFinset_ofFn σ ▸ b)
    · exact dif_neg h
  coboundaryEqZero s ok h := by
    obtain ⟨σ, rfl⟩ := exists_ofFn h
    simpa only [cob_ofFn, lst_ofFn_eq] using coc σ (inConeFibre_ofFn.1 ok).1 (inConeFibre_ofFn.1 ok).2

def pair {I : Type} (f : I → ℂ) : (I →₀ ℤ) →+ ℂ := (Finsupp.linearCombination ℤ f).toAddMonoidHom

theorem pair_apply {I : Type} (f : I → ℂ) (D : I →₀ ℤ) : ∑ i ∈ D.support, (D i : ℂ) * f i = pair f D := by
  simp [pair, Finsupp.linearCombination_apply, Finsupp.sum]

@[simp] theorem pair_single {I : Type} (f : I → ℂ) (i) : pair f (.single i 1) = f i := by simp [pair]

variable (X c) in
def bounds : AddSubgroup (Simplex₂ X →₀ ℤ) where
  carrier := {D | ∃ P R, IsChainInConeComponent X P ∧ IsBoundarySimplexChain X c R ∧ ∀ f : Simplex₂ X → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
    pair f D = pair (fun τ => ∑ k : Fin _, (-1 : ℂ) ^ k.1 * f fun i => τ (k.succAbove i)) P + pair f R}
  zero_mem' := ⟨0, 0, nofun, nofun, fun _ _ => by simp only [map_zero, add_zero]⟩
  add_mem' := fun ⟨P, R, p, r, h⟩ ⟨P', R', p', r', h'⟩ => ⟨P + P', R + R',
    fun σ m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (p σ) (p' σ),
    fun σ m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (r σ) (r' σ),
    fun f hf => by simp only [map_add, h f hf, h' f hf]; ring⟩
  neg_mem' := fun ⟨P, R, p, r, h⟩ => ⟨-P, -R, by rwa [IsChainInConeComponent, Finsupp.support_neg], by rwa [IsBoundarySimplexChain, Finsupp.support_neg],
    fun f hf => by simp only [map_neg, h f hf]; ring⟩

theorem orient_comp {d} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) (π : Equiv.Perm (Fin d)) :
    X.orient o (σ ∘ π) = π.sign * X.orient o σ := by
  have := Matrix.det_permute' π (Matrix.of fun i j : Fin d => (σ j).1 (o i).1 (o i).2.1 (o i).2.2)
  refine (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) this).trans ?_
  rcases Int.units_eq_one_or π.sign with e | e <;> simp [e, Setup.orient, Left.sign_neg]

theorem openSimplexCone_comp {d} (σ : Fin d → X.Z) (π : Equiv.Perm (Fin d)) : X.openSimplexCone (σ ∘ π) = X.openSimplexCone σ := by
  ext y; constructor <;> rintro ⟨t, h, rfl⟩
  · exact ⟨t ∘ π.symm, fun _ => h _, Fintype.sum_equiv π _ _ (by simp)⟩
  · exact ⟨t ∘ π, fun _ => h _, (Equiv.sum_comp π fun i => t i • (σ i).1).symm⟩

theorem alt_simplexConeIntegral (o f) : Alt X (extendToLists (ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral X o f)) := fun σ ok => by
  have h := inConeFibre_ofFn.1 ok
  simp only [lst_ofFn_eq]
  refine ⟨fun n => ?_, fun π => ?_⟩
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 n
    have : X.orient o σ = 0 := by rw [Setup.orient, Matrix.det_zero_of_column_eq ne fun k => by simp only [Matrix.of_apply, e]]; simp
    rw [ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral, if_pos h, this, Int.cast_zero, zero_mul]
  · have : X.tag (σ ∘ π) = X.tag σ := by unfold Setup.tag; split; exacts [h.2 _ _, rfl]
    rw [ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral, ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral, if_pos h, if_pos ⟨fun _ => h.1 _, fun _ _ => h.2 _ _⟩, this, openSimplexCone_comp, orient_comp,
      Int.cast_mul, zsmul_eq_mul, mul_assoc]

theorem cob_ofFn_cast {d n} (e : d = n + 1) (h : List X.Z → A) (σ : Fin d → X.Z) :
    cob h (.ofFn σ) = ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.1 • h (.ofFn fun a => σ (e ▸ k.succAbove a)) := by
  subst e; exact cob_ofFn h σ

end Dual

theorem cyc_of_relCyc (std : X.Std) {D : Simplex₂ X →₀ ℤ} (ok : ∀ σ ∈ D.support, Ok X (.ofFn σ)) (h : ArtinGalois.RelativeCycleDegree.RelCyc X c D) : Cyc X c D := by
  refine ⟨ok, fun {A} _ f hf => ?_⟩
  have e := (Nat.sub_add_cancel (ArtinGaloisProofs.RelativeBoundarySplit.card_pos X)).symm
  simp only [ev, Dual.cob_ofFn_cast e, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Dual.sum_eq_zero _ _ _ fun a ha => ?_
  refine Eq.trans ?_ (h e (fun t => if Ok X (.ofFn t) ∧ f (.ofFn t) = a then 1 else 0) (fun g t => ?_) fun t b => ?_)
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun σ m => ?_
    have k := Dual.inConeFibre_ofFn.1 (ok σ m)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]; congr 2
    exact if_congr (and_iff_right (Dual.inConeFibre_ofFn.2 ⟨fun _ => k.1 _, fun _ _ => k.2 _ _⟩)).symm rfl rfl
  · simp only [List.ofFn_comp' t (X.vertexAction₂ g), Dual.inConeFibre_map, hf.inv]
  · exact if_neg fun k => ha (k.2.symm.trans (hf.bdc _ k.1 (by rwa [Dual.toFinset_ofFn])))

open ArtinGalois.RelativeCycleDegree in
theorem exists_bound (std : X.Std) {D : Simplex₂ X →₀ ℤ} (h : ∀ (A : Type) [AddCommGroup A] (f : List X.Z → A), Adm X c f → ev D f = 0) :
    ∃ P R, IsChainInConeComponent X P ∧ IsBoundarySimplexChain X c R ∧ ∀ f : Simplex₂ X → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) → chainPairing X D f = 0 + boundaryPairing X P f + chainPairing X R f := by
  simp only [chainPairing, boundaryPairing, Dual.pair_apply, zero_add]
  let q := QuotientAddGroup.mk' (Dual.bounds X c)
  have z {D} : q D = 0 ↔ D ∈ Dual.bounds X c := QuotientAddGroup.eq_zero_iff D
  refine z.1 (Eq.trans ?_ (h _ _ (Dual.adm_lst_of_cocycle (F := fun σ => q (.single σ 1)) (fun g σ => ?_) (fun σ a b d => ?_) fun τ a b => ?_)))
  · simp only [ev, Dual.lst_ofFn_eq, ← map_zsmul, ← map_sum, Finsupp.smul_single_one]
    exact congrArg q D.sum_single.symm
  · rw [← sub_eq_zero, ← map_sub]
    exact z.2 ⟨0, 0, nofun, nofun, fun f hf => by simp only [map_sub, map_zero, Dual.pair_single, hf, sub_self, add_zero]⟩
  · refine z.2 ⟨0, .single σ 1, nofun, fun ρ m => ?_, fun f _ => by rw [map_zero, zero_add]⟩
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset m); exact ⟨a, b, d⟩
  · simp only [← map_zsmul, ← map_sum]
    refine z.2 ⟨.single τ 1, 0, fun ρ m => ?_, nofun, fun f _ => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset m); exact ⟨a, b⟩
    · simp only [map_sum, map_zsmul, Dual.pair_single, map_zero, add_zero, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem Test.exists_adm (std : X.Std) (pos : 0 < c) {f} (h : Test X c f) (o) :
    ∃ I, Adm X c I ∧ Alt X I ∧ ∀ σ, I (.ofFn σ) = ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral X o f σ :=
  ⟨_, Dual.adm_lst_of_cocycle (ArtinGaloisProofs.RelativeBoundarySplit.intInv K N X o c f std pos h.cont h.inv h.short) (ArtinGaloisProofs.RelativeBoundarySplit.integral_boundarySimplex_eq_zero X o std h.short) fun τ a b => by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      ArtinGaloisProofs.RelativeBoundarySplit.intCoc K N X o c f std pos h.cont h.inv h.short τ a b, Dual.alt_simplexConeIntegral o f, Dual.lst_ofFn_eq _⟩

end ArtinSoluble.L.FE
