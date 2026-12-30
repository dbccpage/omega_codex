import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli.GaloisActionOnHomology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torelli
open Filter Topology Function Descent Density Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Matrix
open AnabelianReciprocityLaw.DeRham (LocalGroup AxSenTate)
open scoped commutatorElement

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g : ℕ} [Fact p.Prime]

theorem exists_normal_card_eq {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] (ne : N ≠ ⊥) :
    ∃ K ≤ N, K.Normal ∧ Nat.card K = p := by
  obtain ⟨z, fix, ne⟩ := (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N
    ((hG.to_subgroup N).card_eq_or_dvd.resolve_left (mt Subgroup.card_eq_one.1 ne)) (a := 1) smul_one
  let w := z.1 ^ (orderOf z.1 / p)
  have central : Subgroup.zpowers w ≤ .center G := Subgroup.zpowers_le.2 <| pow_mem (Subgroup.mem_center_iff.2 fun a =>
    mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (fix (ConjAct.toConjAct a)))) _
  refine ⟨.zpowers w, Subgroup.zpowers_le.2 (pow_mem z.2 _), ⟨fun x hx a => ?_⟩, ?_⟩
  · rwa [Subgroup.mem_center_iff.1 (central hx) a, mul_inv_cancel_right]
  · rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos _).ne' (hG.dvd_orderOf (mod_cast ne.symm))]

variable {P : ProfiniteGrp.{0}}

theorem chiefSeries_induction (hP : IsProPGroup p P) {q : OpenNormalSubgroup P → Prop} {V₀ : OpenNormalSubgroup P} (top : q V₀)
    (step : ∀ V ≤ V₀, ∀ W ≤ V, W.toSubgroup.relIndex V.toSubgroup = p → q V → q W) (W : OpenNormalSubgroup P) (le : W ≤ V₀) :
    q W := by
  induction h : W.toSubgroup.index using Nat.strong_induction_on generalizing W with | _ m ih
  obtain rfl | lt := le.eq_or_lt
  · exact top
  let π := QuotientGroup.mk' W.toSubgroup
  have ker : π.ker = W.toSubgroup := QuotientGroup.ker_mk' _
  have onto : Surjective π := QuotientGroup.mk'_surjective _
  have := V₀.isNormal'.map π onto
  obtain ⟨K, sub, normal, card⟩ := exists_normal_card_eq (hP W) (N := V₀.toSubgroup.map π) fun e =>
    lt.not_ge (((Subgroup.map_eq_bot_iff _).1 e).trans ker.le)
  have low : W.toSubgroup ≤ K.comap π := ker.ge.trans (K.ker_le_comap π)
  let V : OpenNormalSubgroup P := ⟨⟨K.comap π, Subgroup.isOpen_mono low W.isOpen⟩, normal.comap π⟩
  have high : V ≤ V₀ := (Subgroup.comap_mono sub).trans (Subgroup.comap_map_eq_self (ker.trans_le le)).le
  have index : W.toSubgroup.relIndex V.toSubgroup = p := by
    simpa only [ker, K.map_comap_eq_self_of_surjective onto, card] using (K.comap π).relIndex_ker π
  refine step V high W low index (ih _ ?_ V high rfl)
  rw [← h, ← Subgroup.relIndex_mul_index (K := V.toSubgroup) low, index]
  exact lt_mul_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Fact.out : p.Prime).one_lt

variable {H : Subgroup P} {β : P → ℂ_[p]} {α : MulAut P}

theorem apply_eq_of_invariant (hH : IsOpen (H : Set P)) (index : H.index = 2) (hβ : IsCharacter H β)
    (invariant : ∀ x, ∀ y ∈ H, β (x * y * x⁻¹) = β y) {y : P} (hy : y ∈ H) (fix : FixesClass α y) : β (α y) = β y := by
  let K : Subgroup P := ⟨⟨⟨{x | x ∈ H ∧ β x = 0}, fun h h' => ⟨mul_mem h.1 h'.1, by simp [hβ.2 _ h.1 _ h'.1, h.2, h'.2]⟩⟩,
    H.one_mem, hβ.map_one⟩, fun h => ⟨inv_mem h.1, by simp [hβ.map_inv h.1, h.2]⟩⟩
  have mem (x : P) {z} (hz : z ∈ H) : ⁅x, z⁆ ∈ K :=
    have := (H.normal_of_index_eq_two index).conj_mem z hz x
    ⟨mul_mem this (inv_mem hz), by rw [commutatorElement_def, hβ.2 _ this _ (inv_mem hz), invariant x z hz, hβ.map_inv hz, add_neg_cancel]⟩
  have le : commutator P ≤ K := Subgroup.commutator_le.2 fun x _ z _ => by
    by_cases hz : z ∈ H
    · exact mem x hz
    by_cases hx : x ∈ H
    · simpa using inv_mem (mem z hx)
    · simpa [commutatorElement_def, mul_assoc] using mem x ((H.mul_mem_iff_of_index_two index).2 (iff_of_false hz hx))
  have := Subgroup.topologicalClosure_minimal _ le
    (hβ.1.preimage_isClosed_of_isClosed (H.isClosed_of_isOpen hH) (isClosed_singleton (x := 0))) fix
  simpa [this.2] using hβ.2 _ this.1 y hy

variable [RiemannExistence] (Y : Curve p (PadicAlgCl p) P) (hP : IsProSurfaceGroup p g P)

def HasScalarMembers : Prop := ∀ ψ : Character p P, IsOpen (ψ.ker : Set P) → ψ ≠ 1 → IsScalarAt Y ψ

include hP

theorem HasScalarMembers.exists_apply_eq (scalar : HasScalarMembers Y) (hH : IsOpen (H : Set P)) (index : H.index = 2) {a : P}
    (ha : a ∉ H) (hα : α ∈ torelli Y) (keep : ∀ y, y ∈ H ↔ α y ∈ H) :
    ∃ t : ℂ_[p], ∀ β, IsCharacter H β → ∀ y ∈ H, β (α y) = β y + t * (β y - β (a * y * a⁻¹)) := by
  classical
  have mul := @Subgroup.mul_mem_iff_of_index_two _ _ H index
  obtain ⟨ψ, rfl, sign⟩ : ∃ ψ : Character p P, ψ.ker = H ∧ ∀ x ∉ H, ψ x = -1 :=
    ⟨.mk' (fun x => if x ∈ H then 1 else -1) fun x y => by by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [mul, hx, hy],
      Subgroup.ext fun x => by by_cases h : x ∈ H <;> simp [h], by simp +contextual⟩
  have fixes : FixesCharacter ψ α := ⟨hα.1.elim fun _ h => h.2 ▸ Y.continuous_aut _,
    fun y => ψ.eq_iff.2 (mul.2 (inv_mem_iff.trans (keep y)))⟩
  obtain ⟨c, hc⟩ := scalar ψ hH (fun e => ha (by simp [e])) α hα
  refine ⟨(algebraMap _ _ c - 1) / 2, fun β hβ y hy => ?_⟩
  have conj {x z} (h : x ∈ ψ.ker ↔ z ∈ ψ.ker) {y} (hy : y ∈ ψ.ker) : β (x * y * x⁻¹) = β (z * y * z⁻¹) := by
    simpa [mul_assoc] using fixesCohomology_conj (mul.2 (h.trans inv_mem_iff.symm)) β hβ _ (ψ.normal_ker.conj_mem y hy z)
  let f (s : ℂ_[p]) := β + s • β ∘ MulAut.conj a
  have char (s) : IsCharacter ψ.ker (f s) := hβ.add (((actsOn_conj _ a).isCharacter hβ).smul s)
  have odd {s} (hs : s * s = 1) {x} (hx : x ∉ ψ.ker) {y} (hy : y ∈ ψ.ker) : f s (x * y * x⁻¹) = s * f s y := by
    have : β (a * (x * y * x⁻¹) * a⁻¹) = β y := by
      simpa [mul_assoc] using fixesCohomology_conj (mul.2 (iff_of_false ha hx)) β hβ y hy
    simp only [f, Pi.add_apply, Pi.smul_apply, Function.comp_apply, MulAut.conj_apply, smul_eq_mul, this, conj (iff_of_false hx ha) hy]
    linear_combination -β (a * y * a⁻¹) * hs
  have plus := apply_eq_of_invariant hH index (char 1) (fun x y hy => by
    by_cases hx : x ∈ ψ.ker
    exacts [fixesCohomology_conj hx _ (char 1) y hy, (odd (one_mul 1) hx hy).trans (one_mul _)]) hy (hα.2 y)
  obtain ⟨B, hB⟩ := Filtration.exists_linearMap Y hP hH (char (-1)) fun x y hy => by
    by_cases hx : ψ x = 1
    · simpa [hx] using fixesCohomology_conj (M := ψ.ker) hx _ (char (-1)) y hy
    · simpa [sign x hx] using odd (s := -1) (by simp) hx hy
  have minus : f (-1) (α y) = algebraMap _ _ c * f (-1) y := by
    rw [← hB _ ((keep y).1 hy), ← memberAction_memberClass fixes, hc, ← hB y hy, ← Algebra.smul_def, ← B.map_smul]
    rfl
  simp only [f, Pi.add_apply, Pi.smul_apply, Function.comp_apply, MulAut.conj_apply, smul_eq_mul] at plus minus
  linear_combination (plus + minus) / 2

variable (hg : 2 ≤ g) {V W : OpenNormalSubgroup P}
include hg

omit [RiemannExistence] in
variable (V) in
theorem eventually_mem_torelli_of_fixesCohomology : ∀ᶠ σ in 𝓝 1, FixesCohomology p V.toSubgroup (localAut Y σ) →
    localAut (Y.restrict V.toOpenSubgroup) σ ∈ torelli (Y.restrict V.toOpenSubgroup) := by
  filter_upwards [eventually_mem_galois (P := .of V.toSubgroup) (Y.restrict V.toOpenSubgroup)] with σ mem fix
  refine ⟨⟨σ, mem, rfl⟩, fun y => by_contra fun h => ?_⟩
  obtain ⟨ε, ne⟩ := (hP.of_isOpen (V := V.toSubgroup) (by omega) V.isOpen).exists_ne_one_iff.2 h
  have iso := AddMonoidHomClass.isometry_of_norm _ (norm_padic (p := p) (C := ℂ_[p]))
  obtain ⟨β, hβ⟩ : ∃ β : P → ℂ_[p], ∀ x : V.toSubgroup, β x = padic ℂ_[p] (ε x).toAdd :=
    (Subtype.val_injective.surjective_comp_right _).imp fun _ => congrFun
  have := fix β ⟨continuousOn_iff_continuous_domRestrict.2 ((iso.continuous.comp ε.continuous).congr fun x => (hβ x).symm),
    fun x hx z hz => by rw [hβ ⟨x, hx⟩, hβ ⟨z, hz⟩, ← map_add, ← toAdd_mul, ← map_mul, ← hβ]; rfl⟩ y y.2
  rw [← Y.coe_restrict_aut mem, hβ, hβ] at this
  rw [map_mul, map_inv] at ne
  exact ne (mul_inv_eq_one.2 (iso.injective this))

theorem eventually_fixesCohomology (tate : AxSenTate p) (le : W ≤ V) (index : W.toSubgroup.relIndex V.toSubgroup = 2)
    (scalar : HasScalarMembers (P := .of V.toSubgroup) (Y.restrict V.toOpenSubgroup)) :
    ∀ᶠ σ in characterKernels p, FixesCohomology p V.toSubgroup (localAut Y σ) → FixesCohomology p W.toSubgroup (localAut Y σ) := by
  obtain ⟨e, b, dual⟩ := Y.exists_isDualBasis hP.1 W.toOpenSubgroup
  obtain ⟨a, ha, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 index
  have ht := isHodgeTateGerm Y dual hP hg tate
  have conj := actsOn_conj W.toSubgroup
  have involution : complexify (homologyMatrix e b (MulAut.conj a.1)) * complexify (homologyMatrix e b (MulAut.conj a.1)) = 1 := by
    rw [← map_mul, ← homologyMatrix_mul dual (conj _) (conj _), ← map_mul, (homologyMatrix_eq_one dual (conj _)).2, map_one]
    exact fixesCohomology_conj (M := W.toSubgroup) (a := a.1 * a.1) (Subgroup.mul_self_mem_of_index_two index a)
  refine (ht.isHodgeTateCharacter_det tate).eventually_eq_one.mp (.filter_mono inf_le_left ?_)
  filter_upwards [((continuous_complexify.tendsto' 1 1 (map_one _)).comp ht.tendsto).eventually (eventually_eq_one_of_det involution),
    eventually_mem_torelli_of_fixesCohomology Y hP hg V, eventually_actsOn Y W, Descent.eventually_mem_iff ((isLocalAction Y).1 W),
    (isGaloisCover_restrict Y V).map_aut] with σ one mem acts keep coe det fix
  obtain ⟨t, h⟩ := scalar.exists_apply_eq (P := .of V.toSubgroup) _ (hP.of_isOpen (by omega) V.isOpen)
    (H := W.toSubgroup.subgroupOf V.toSubgroup) (W.isOpen.preimage continuous_subtype_val) index ha (mem fix)
    fun y : V.toSubgroup => (keep y).trans (congrArg (· ∈ W.toSubgroup) (coe y)).to_iff.symm
  rw [← homologyMatrix_eq_one dual acts, ← map_eq_one_iff _ complexify_injective]
  refine one t ((matrix_eq_iff dual).2 fun β hβ => ?_) ((RingHom.map_det ..).symm.trans ((congrArg _ det).trans (map_one _)))
  rw [Function.comp_apply, vecMul_homologyMatrix dual acts hβ, vecMul_add, vecMul_smul, vecMul_sub, vecMul_one,
    vecMul_homologyMatrix dual (conj _) hβ]
  exact funext fun j => (congrArg β (coe ⟨e j, le (dual.mem j)⟩).symm).trans <| h (fun y : V.toSubgroup => β y)
    ⟨hβ.1.comp continuous_subtype_val.continuousOn fun _ => id, fun x hx y hy => hβ.2 _ hx _ hy⟩ ⟨e j, le (dual.mem j)⟩ (dual.mem j)

end MainClauses.AnabelianReciprocity.ProP.Two.Torelli
