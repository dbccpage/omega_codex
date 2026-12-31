import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.PadicPowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YRes1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial Filter Topology ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

omit [Fact p.Prime] in
theorem frob_diff {K : Subgroup (𝔾 p)} {w : Place p} {φ ψ : 𝔾 p} (h : w.IsFrob K φ) (h' : w.IsFrob K ψ) :
    φ⁻¹ * ψ ∈ w.I := by
  obtain ⟨-, φ₀, h0, e⟩ := h
  obtain ⟨-, ψ₀, h0', e'⟩ := h'
  exact Place.Aux.tr (Place.Aux.sy e)
    (Place.Aux.tr (Place.Aux.pow_congr (Place.Aux.frob_mem h0) ((Place.Aux.frob_iff h0).1 h0') _) e')

theorem le_of_closed {v : F.Prime} {K : Subgroup (Dec v)} (hK : IsClosed (K : Set (Dec v))) :
    IsClosed ((K.map ((F.G.subtype).comp (Dec v).subtype) : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
  have hG : IsClosed (F.G : Set (𝔾 p)) := F.K.isClosed
  have h1 : IsClosed ((Dec v : Subgroup F.G) : Set F.G) := (Place.isClosed_D v.place).preimage continuous_subtype_val
  have h2 := (hG.isClosedMap_subtype_val _ (h1.isClosedMap_subtype_val _ hK))
  rw [← Set.image_comp] at h2
  rw [Subgroup.coe_map]
  exact h2

theorem eq_top_of_mem {v : F.Prime} (hv : Deep v) {K : Subgroup (Dec v)} (hK : IsClosed (K : Set (Dec v)))
    (hf : ⟨frob v, frob_mem v⟩ ∈ K) (ht : ⟨tau v, tau_mem hv.not_wild⟩ ∈ K) : K = ⊤ := by
  refine (Subgroup.eq_top_iff' K).2 fun g => ?_
  obtain ⟨x, hx, e⟩ := hv.marked.toIsOver.D_le (le_of_closed hK) ⟨_, ht, rfl⟩ ⟨_, hf, rfl⟩ ⟨g.2, g.1.2⟩
  obtain rfl : x = g := Subtype.ext (Subtype.ext e)
  exact hx

theorem inertia_mem {v : F.Prime} (hv : Deep v) {K : Subgroup (Dec v)} (hK : IsClosed (K : Set (Dec v)))
    (ht : ⟨tau v, tau_mem hv.not_wild⟩ ∈ K) {g : Dec v} (hg : (g.1 : 𝔾 p) ∈ v.place.I) : g ∈ K := by
  obtain ⟨x, hx, e⟩ := (isTau_tau hv.not_wild).1.I_le hv.1 (le_of_closed hK) ⟨_, ht, rfl⟩ ⟨hg, g.1.2⟩
  obtain rfl : x = g := Subtype.ext (Subtype.ext e)
  exact hx

variable {R : Type} [CommRing R] [IsCNL R]

theorem ext_dec {v : F.Prime} (hv : Deep v) {M : Type} [Ring M] [Module R M] [Module.Finite R M] (U U' : Dec v →* M)
    (hU : IsCont R fun g => U g) (hU' : IsCont R fun g => U' g)
    (hf : U ⟨frob v, frob_mem v⟩ = U' ⟨frob v, frob_mem v⟩)
    (ht : U ⟨tau v, tau_mem hv.not_wild⟩ = U' ⟨tau v, tau_mem hv.not_wild⟩) : U = U' := by
  have h := eq_top_of_mem hv (K := U.eqLocus U') (hU.isClosed_eq hU') hf ht
  exact MonoidHom.ext fun g => (h.ge (Subgroup.mem_top g) : g ∈ U.eqLocus U')

theorem existsUnique_chart {n : ℕ} {c : R[X]} {η : Fin (n + 1) → R}
    (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1)) (hη : ∀ i, η i ∈ maximalIdeal R) (d : ℕ)
    {v : F.Prime} (hv : Deep v) (U : Dec v →* AdjoinRoot c) (hU : IsCont R fun g => U g)
    (hf : U ⟨frob v, frob_mem v⟩ = AdjoinRoot.root c)
    (ht : U ⟨tau v, tau_mem hv.not_wild⟩ = AdjoinRoot.mk c (1 + ∑ i, C (η i) * (X ^ d - 1) ^ i.1))
    {x y : Dec v} (hx : v.place.IsFrob F.G (x.1 : 𝔾 p)) (hy : (y.1 : 𝔾 p) ∈ v.place.I) :
    ∃! η' : Fin (n + 1) → R, (∀ i, η' i ∈ Ideal.span (Set.range η)) ∧ U y = 1 + ∑ i, η' i • (U x - 1) ^ i.1 := by
  have fin := hc.finite_adjoinRoot
  let I := Ideal.span (Set.range η)
  let I' : Ideal (AdjoinRoot c) := I.map (algebraMap R (AdjoinRoot c))
  have hI : I ≤ maximalIdeal R := Ideal.span_le.2 (Set.range_subset_iff.2 hη)
  have inI : ∀ g : Dec v, (g.1 : 𝔾 p) ∈ v.place.I → U g - 1 ∈ I' := fun g hg => by
    have key : g ∈ ((Ideal.Quotient.mk I').toMonoidHom.comp U).eqLocus 1 := by
      refine inertia_mem hv ?_ ?_ hg
      · exact (hU.map (Ideal.Quotient.mkₐ R I').toLinearMap).isClosed_eq (IsCont.const _)
      · show Ideal.Quotient.mk I' (U _) = 1
        rw [← map_one (Ideal.Quotient.mk I'), Ideal.Quotient.eq, ht, map_add, map_one, add_sub_cancel_left, map_sum]
        refine Ideal.sum_mem _ fun i _ => ?_
        rw [map_mul, AdjoinRoot.mk_C]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap R (AdjoinRoot c)) (Ideal.subset_span ⟨i, rfl⟩))
    rw [← Ideal.Quotient.eq, map_one]
    exact key
  obtain ⟨Y, hY⟩ : ∃ Y, Y = U x - 1 := ⟨_, rfl⟩
  have hYr : Y - (AdjoinRoot.root c - 1) ∈ I' := by
    let f : Dec v := ⟨frob v, frob_mem v⟩
    have hfx : ((f⁻¹ * x).1 : 𝔾 p) ∈ v.place.I := frob_diff (isFrob_frob v) hx
    have e : Y - (AdjoinRoot.root c - 1) = AdjoinRoot.root c * (U (f⁻¹ * x) - 1) := by
      have : U x = U f * U (f⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
      rw [hY, this, show U f = AdjoinRoot.root c from hf]; ring
    rw [e]
    exact I'.mul_mem_left _ (inI _ hfx)
  let L : (Fin (n + 1) → R) →ₗ[R] AdjoinRoot c := Fintype.linearCombination R fun i => Y ^ i.1
  have L_apply : ∀ a, L a = ∑ i, a i • Y ^ i.1 := fun a => Fintype.linearCombination_apply R _ a
  let pb := AdjoinRoot.powerBasis' hc
  have deg : pb.dim = n + 1 := natDegree_eq hc hc1
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) Module.Finite.fg_top (maximalIdeal_le_jacobson ⊥) ?_
    rw [← pb.basis.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [pb.basis.span_eq, pb.coe_basis, SetLike.mem_coe]
    dsimp only
    rw [← show AdjoinRoot.root c = pb.gen from rfl, ← sub_add_cancel (AdjoinRoot.root c) 1, add_pow]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have hm : m < n + 1 := lt_of_lt_of_le (Finset.mem_range.1 hm) (deg ▸ k.2)
    rw [← sub_sub_cancel (Y ^ m) ((AdjoinRoot.root c - 1) ^ m)]
    refine sub_mem (Submodule.mem_sup_left ⟨Pi.single ⟨m, hm⟩ 1, by simp [L]⟩) (Submodule.mem_sup_right ?_)
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ m) (Ideal.map_mono hI hYr)
  have hinj : Function.Injective L := by
    let e : AdjoinRoot c ≃ₗ[R] (Fin (n + 1) → R) :=
      pb.basis.equivFun.trans (LinearEquiv.funCongrLeft R R (finCongr deg.symm))
    have := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ L) (e.surjective.comp hsurj)
    exact Function.Injective.of_comp (f := e) (by simpa using this)
  obtain ⟨a, ha, e⟩ : ∃ a, (∀ i, a i ∈ I) ∧ L a = U y - 1 := by
    have : U y - 1 ∈ I • (⊤ : Submodule R (AdjoinRoot c)) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]; exact inI y hy
    rw [← LinearMap.range_eq_top.2 hsurj, LinearMap.range_eq_map, ← Submodule.map_smul''] at this
    obtain ⟨a, ha, e⟩ := this
    refine ⟨a, fun i => ?_, e⟩
    refine Submodule.smul_induction_on (p := fun b => b i ∈ I) ha (fun r hr b _ => ?_) (fun b b' h h' => I.add_mem h h')
    exact I.mul_mem_right _ hr
  refine ⟨a, ⟨ha, ?_⟩, fun a' h => hinj ?_⟩
  · rw [← hY, ← L_apply, e]; ring
  · rw [L_apply a', hY, e, h.2, add_sub_cancel_left]

end ArtinAllFieldsProofs.YRes1
