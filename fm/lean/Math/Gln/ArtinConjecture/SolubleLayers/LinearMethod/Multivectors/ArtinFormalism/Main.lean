import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.ResidualNonvanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Ratio
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioShapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
noncomputable section
namespace ArtinSoluble.L.Multivectors.Multivector
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

omit [Fact (IsLevel L.toSubgroup S)] in
theorem fin_of_res {ν : Ch L} {ξ : Chars (Cl L.toSubgroup S) C} (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) (f : IsOfFinOrder ν)
    (f₁ : IsOfFinOrder ν₁) (res : ∀ g : L₁.toSubgroup, whole ν ξ ⟨_, hL g g.2⟩ = algebraMap ℂ_[p] C (ν₁ g)) : IsOfFinOrder ξ := by
  obtain ⟨n, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (f.prod_mk f₁)
  have one {L : LimitField p} {ν : Ch L} (e : ν ^ n = 1) (g) : algebraMap ℂ_[p] C (ν g) ^ n = 1 := by
    simpa using congrArg (fun χ : Ch L => algebraMap ℂ_[p] C (χ g)) e
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨L₁.toSubgroup.normalCore.index * n, Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) pos,
    Chars.ext_val <| (toCl_surjective _ S).forall.2 fun g => ?_⟩
  have m := L₁.toSubgroup.normalCore_le (L₁.toSubgroup.normalCore.pow_index_mem (a⁻¹ * g * a⁻¹⁻¹))
  have := congrArg (· ^ n) (res ⟨_, m⟩)
  rw [show (⟨_, hL _ m⟩ : L.toSubgroup) = g ^ L₁.toSubgroup.normalCore.index from Subtype.ext (by dsimp only; rw [conj_pow]; simp [mul_assoc])] at this
  simp only [whole, mul_pow, one (ν := ν) (congrArg Prod.fst e), one (ν := ν₁) (congrArg Prod.snd e), one_mul] at this
  simpa [pow_mul] using this

theorem prim_of_sim {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {Θ Θ' : Bool → E.𝔸 Λ} (h : Sim E Θ Θ') (t)
    (k : (Θ t).Primitive) : (Θ' t).Primitive := by
  obtain ⟨b, u, hb, e⟩ := h
  have := IsUnit.mul_iff.1 (hb ▸ u.isUnit.map _ : IsUnit (b true * b false))
  rw [e, E.primitive_mul]
  exact ⟨E.primitive_of_isUnit (.map _ (by cases t; exacts [this.2, this.1])), k⟩

section
variable {ν : I → Ch L} (Z : ∀ k, Multivector C V 𝔏 X (ν k) ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁) {ξ : I → Chars (Cl L.toSubgroup S) C}

set_option maxHeartbeats 400000 in
theorem compare (hE : a ∈ B.LimitFieldOfE) (h₀ : a ∈ B.E₀) (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) (hS : ∀ w, a • w ∈ S → w ∈ S₁)
    (wide : ∀ k, Wide B X.S₀ (ν k) S) (wide₁ : Wide B X₁.S₀ ν₁ S₁) (prim : ∀ k, HasPrim V X (ν k) S) (prim₁ : HasPrim V X₁ ν₁ S₁)
    (hη : Above a η η₁) (inj : Function.Injective fun k => whole (ν k) (ξ k)) (card : Fintype.card I * L.toSubgroup.index = L₁.toSubgroup.index)
    (res : ∀ k (g : L₁.toSubgroup), whole (ν k) (ξ k) ⟨_, hL g g.2⟩ = algebraMap ℂ_[p] C (ν₁ g))
    (cross : Cross (edge B L S) (fun χ => ∏ k, (edge B L S).val ι (V.Θ X (ν k) S true) (χ * ξ k))
      fun χ => (edge B L₁ S₁).val ι₁ (V.Θ X₁ ν₁ S₁ true) (χ.comp (Cl.conj a hL hS))) : Matches a Z Z₁ (Cl.conj a hL hS) ξ := by
  classical
  have hp : p ≠ 2 := by linarith [B.seven_le]
  rintro χ χ' same δ hδ off _ rfl off₁ f hf x y
  obtain rfl := funext hδ
  have : Nonempty I := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul (card ▸ Subgroup.FiniteIndex.index_ne_zero)))
  have fin (k) := fin_of_res hL ((Z k).hasΘ S (wide k)).1.fix.fin (Z₁.hasΘ S₁ wide₁).1.fix.fin (res k)
  let μ (k) : L.toSubgroup →ₜ* Cˣ := 
    ContinuousMonoidHom.comp ⟨Units.map (algebraMap ℂ_[p] C).toMonoidHom, .units_map _ (continuous_algebraMap ℂ_[p] C)⟩ (ν k) * (ξ k).comp (toCl _ S)
  have hμ (k g) : (μ k g : C) = whole (ν k) (ξ k) g := rfl
  clear_value μ
  have cnt := PlacesOfLimitFields.count (B := B) hL μ (fun i j e => inj (funext fun g => by simp only [← hμ, e])) (fun i j g => Units.ext (by rw [hμ, hμ, res, res])) card
  let b (w : B.PrimesAboveP L₁) := B.pr L (w.emb * a⁻¹)
  choose s l using exists_link (B := B) (L₁ := L₁) L a
  choose j hj using fun w => PlacesOfLimitFields.exists_emb hL (l w)
  have hπ (w u) : Cl.conj a hL hS (localToClassGroup B L₁ S₁ w u) = localToClassGroup B L S (b w) (Blk.normAlong (j w) u) :=
    PlacesOfLimitFields.comp_eq hL (l w) (hj w) (toCl _ S) ((Cl.conj a hL hS).comp (toCl _ S₁)) (fun _ => rfl) u
  have this (w) : ∃ σ : Equiv.Perm (Fin W.N), ∀ i, Conj (s w) (ofChar (η (b w) (σ i))) (ofChar (η₁ w i)) := by
    choose σ h using hη _ w _ (l w)
    exact ⟨.ofBijective σ (Function.Injective.bijective_of_finite fun i i' e => by_contra fun n => by
      simpa [ArtinFormalismRatio.conj_unique (h i) (e ▸ h i') (by simp)] using Z₁.distinct w n), h⟩
  choose σ hσ using this
  let T (v : B.PrimesAboveP L) := Finset.univ.image fun k => B.comp v.emb (μ k)
  let q (v k) : T v := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have onto (v) : (q v).Surjective := fun m => (Finset.mem_image.1 m.2).imp fun _ h => Subtype.ext h.2
  let γ (v) (i : Fin W.N × T v) := twist (base W 1 η v i.1) (.id _) i.2.1
  have cp (c) : Blk.cp p A c = algebraMap C A (algebraMap ℂ_[p] C c) := UniformSpace.Completion.induction_on c
    (isClosed_eq (Blk.isHom_scalarMap p A).cont ((continuous_algebraMap C A).comp (continuous_algebraMap ℂ_[p] C))) fun c => by
      rw [Blk.cp_coe_eq_algebraMap, IsScalarTower.algebraMap_apply _ C A, IsScalarTower.algebraMap_apply _ ℂ_[p] C]; rfl
  have eγ (v i k) : γ v (i, q v k) = twist (base W (ν k) η v i) (localToClassGroup B L S v) (ξ k) := by
    ext u
    simp [γ, q, base, B.comp_apply, hμ, whole, cp]; ring
  have eδ (k) (χ : Chars _ C) (v i) : blk (base W (ν k) η) (localToClassGroup B L S) (χ * ξ k) v i = twist (γ v (i, q v k)) (localToClassGroup B L S v) χ := by
    rw [eγ, ← ArtinFormalismRatio.twist_mul, mul_comm]
  have cj (χ : Chars _ C) (w i m) : Conj (s w) (ofChar (twist (γ (b w) (σ w i, m)) (localToClassGroup B L S _) χ))
      (ofChar (blk (base W ν₁ η₁) (localToClassGroup B L₁ S₁) (χ.comp (Cl.conj a hL hS)) w i)) := by
    obtain ⟨k, rfl⟩ := onto _ m
    rw [← eδ]
    refine (l w).conj_blk hL (hσ w i) fun g => ?_
    rw [whole, whole, ← res k, whole, mul_comm χ]
    exact (mul_assoc ..).symm
  have ne (v) : Pairwise fun i j => ∃ u, IsUnit ((γ v i u : A) - γ v j u) := by
    rintro ⟨i, m⟩ ⟨i', m'⟩ n
    obtain rfl | ni := eq_or_ne i i'
    · obtain ⟨u, h⟩ := DFunLike.ne_iff.1 fun e : m.1 = m'.1 => n (by rw [Subtype.ext e])
      have := (base W 1 η v i u).isUnit.mul ((sub_ne_zero.2 (Units.val_injective.ne h)).isUnit.map (algebraMap C A))
      rw [map_sub, mul_sub] at this
      exact ⟨u, this⟩
    obtain ⟨w, rfl⟩ : ∃ w, b w = v := ⟨_, (PlacesOfLimitFields.placeProj_placeProj hL v.emb).trans v.prime_of_embedding_eq⟩
    obtain ⟨u, h⟩ := Z₁.base_ne w ((σ w).symm.injective.ne ni)
    obtain ⟨t, rfl⟩ := Blk.recip_surjective u
    have e (i m) : Conj (s w) (ofChar (γ (b w) (i, m))) (ofChar (base W ν₁ η₁ w ((σ w).symm i))) := by
      have : Conj _ _ (ofChar (twist _ (localToClassGroup B L₁ S₁ w) (1 : Chars _ C))) := cj 1 w ((σ w).symm i) m
      rwa [ArtinFormalismRatio.twist_one, ArtinFormalismRatio.twist_one, Equiv.apply_symm_apply] at this
    rw [← ArtinFormalismRatio.conj_val (e i m), ← ArtinFormalismRatio.conj_val (e i' m')] at h
    exact ⟨_, h⟩
  clear_value γ
  have e₀ (k) : blk (base W (ν k) η) (localToClassGroup B L S) (χ' * ξ k) = blk (base W (ν k) η) (localToClassGroup B L S) (χ * ξ k) := by ext v i u; simp [same]
  have e₁ : blk (base W ν₁ η₁) (localToClassGroup B L₁ S₁) (χ'.comp (Cl.conj a hL hS)) = blk (base W ν₁ η₁) (localToClassGroup B L₁ S₁) (χ.comp (Cl.conj a hL hS)) := by
    ext w i u; simp [hπ, same]
  have key := ArtinFormalismRatio.sum (b := b) (s := s) (n := W.top) hp (fun w => ⟨j w, hj w, PlacesOfLimitFields.side_comp (l w) h₀ (hj w)⟩) (fits_edge (B := B) (L := L) (S := S))
    (fun v => 𝔏.Fr v.K) (fun w => 𝔏₁.Fr w.K) (wide (Classical.arbitrary I)).full q onto (fun w => by rw [Fintype.card_coe]; exact (cnt _).1 w rfl)
    (fun v m => by simpa only [q, Subtype.ext_iff] using (cnt v).2 m m.2)
    (fun v ⟨i, m⟩ τ => by
      obtain ⟨k, rfl⟩ := onto v m
      rw [eγ, ArtinFormalismRatio.wt_twist, ArtinFormalismRatio.wt_fin _ _ (fin k), (Z k).base_wt (wide k)]; simp) ne σ cj eδ
    (fun k χ => (Z k).z S (χ * ξ k)) (fun χ => Z₁.z S₁ (χ.comp (Cl.conj a hL hS))) (fun _ => (Z₁.analytic S₁ wide₁).alt _)
    (fun k => ArtinFormalismRatio.holMulti hp ((Z k).analytic S (wide k)) (· * ξ k) (ξ k) (.id _) fun _ => mul_comm ..)
    (ArtinFormalismRatio.holMulti hp (Z₁.analytic S₁ wide₁) (·.comp (Cl.conj a hL hS)) 1 (Cl.conj a hL hS) fun _ => one_mul _)
    (.prod .univ fun k => ((Z k).isMult (wide k) (prim k)).translate (fin k))
    ((Z₁.isMult wide₁ prim₁).comp (isHom_conj B a hL hS).1 (fun g => Multiplicative.toAdd.injective (by rw [ell_conj, Base.sign, if_pos hE, one_smul]))
      fun w => ⟨b w, j w, hπ w⟩) cross (χ := χ) (χ' := χ') ⟨off, off₁⟩
    ⟨fun k => by rw [Set.mem_setOf, e₀]; exact off k, by rw [Set.mem_setOf, e₁]; exact off₁⟩ same e₁ f ?_ x y
  · refine .trans (congrArg _ (Finset.prod_congr rfl fun k _ => ?_)) key
    exact congrArg (fun δ => (Z k).z S (χ' * ξ k) δ (y.at δ)) (e₀ k).symm
  · refine fun ⟨w, i, n⟩ => Submodule.span_le.2 ?_ (hf ⟨w, i, n⟩)
    rintro _ ⟨v, s', k, i', n', h, l', rfl⟩
    obtain rfl : b w = v := PlacesOfLimitFields.placeProj_eq_of_link l'
    obtain ⟨i', rfl⟩ := (σ w).surjective i'
    obtain rfl : i' = i := ArtinFormalismRatio.inj_twist (loc := localToClassGroup B L₁ S₁) Z₁.base_ne w _ (ArtinFormalismRatio.conj_unique (cj χ w i' (q _ k)) (eδ k χ _ _ ▸ h) (PlacesOfLimitFields.unique (l w) l'))
    obtain ⟨c, e⟩ := ArtinFormalismRatio.pull_eq (cj χ w i' (q _ k)) h (eδ ..) (PlacesOfLimitFields.unique (l w) l')
    refine Set.mem_of_eq_of_mem (funext fun x => ?_) (Submodule.smul_mem _ c (Submodule.subset_span ⟨q _ k, n', rfl⟩))
    exact e (x _ · n')

end

variable {ν : Ch L} (Z : Multivector C V 𝔏 X ν ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁)

theorem frequently_isUnit (wide : Wide B X.S₀ ν S) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
    {π : Cl L.toSubgroup S →ₜ* G} (h : (edge B L S).IsHom E π) (hℓ : ∀ g, E.ℓ (π g) = (edge B L S).ℓ g)
    (prim : ∀ t, (Edge.map h (.id Λ) (V.Θ X ν S t)).Primitive) (χ : Chars (Cl L.toSubgroup S) C) : ∃ᶠ ψ : Chars G C in E.near C, ∀ t,
      IsUnit (Z.z S (χ * ψ.comp π) _ (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) t (blk (base W ν η) (localToClassGroup B L S) (χ * ψ.comp π)))) :=
  Z.frequently_unit wide h hℓ prim χ

end ArtinSoluble.L.Multivectors.Multivector
