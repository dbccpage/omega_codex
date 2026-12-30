import Gln.AnabelianGeometry.CoveringTowers.Algebra.CohenMacaulay
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Basic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Lattices
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Monad

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix Lattices

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] {F : TraceFamily ρ T} {O : Type} [Monoid O]

namespace Symmetry

variable (F) in
def automorphism (γ : G) : Iwasawa p T ≃+* Iwasawa p T where
  __ := Iwasawa.map p (F.act γ)
  invFun := Iwasawa.map p (F.act γ⁻¹)
  left_inv := Iwasawa.map_leftInverse (F.act_inv_act γ)
  right_inv := Iwasawa.map_leftInverse (F.act_act_inv γ)

theorem hasCoprimeDiscriminants_map (o : F.Order O) {T' ι : Type} [CommGroup T'] [TopologicalSpace T']
    [DecidableEq ι] [Finite ι] {x : ι → T'} (hx : IsBasis p x) {i j : ι} (hij : j ≠ i) {f : T →ₜ* T'}
    (hf : Function.Surjective f) :
    HasCoprimeDiscriminants (Index n) fun z => Iwasawa.map p f (o.trace z) := by
  have := hx.isFree
  intro a ha
  have key (t : T') : ∃ k : ℕ, a ∣ (Iwasawa.of p t - 1) ^ k := by
    obtain ⟨t, rfl⟩ := hf t
    obtain ⟨k, hk⟩ := o.discriminant (Iwasawa.of_sub_one_mem t)
    have := (Ideal.span_le (I := (Ideal.span {a}).comap (Iwasawa.map p f))).2
      (Set.range_subset_iff.2 fun z => Ideal.mem_span_singleton.2
        ((ha z).trans (discriminant_comp (Iwasawa.map p f).toRingHom o.trace z).dvd)) hk
    exact ⟨k, by simpa [Ideal.mem_span_singleton, Iwasawa.map_of] using this⟩
  obtain ⟨k, hk⟩ := key (x i)
  obtain ⟨l, hl⟩ := key (x j)
  refine ((hx.prime_of_span hx.span_of_sub_one i).irreducible.isRelPrime_iff_not_dvd.2 fun h => ?_).pow hk hl
  exact hx.notMem_span_insert_image hx.span_of_sub_one (s := {i}) hij
    (Ideal.mem_of_dvd _ h (Ideal.subset_span (.inr ⟨i, rfl, rfl⟩)))

theorem hasCoprimeDiscriminants (o : F.Order O) : HasCoprimeDiscriminants (Index n) o.trace := by
  simpa only [Iwasawa.map_id, AlgHom.id_apply] using hasCoprimeDiscriminants_map o
    (IsBasis.of_equiv F.equiv) (i := .inl 0) (j := .inr 0) Sum.inr_ne_inl (f := .id T)
    Function.surjective_id

theorem not_free (o : F.Order O) (r : O →* Matrix (Index n) (Index n) (Iwasawa p T)) :
    ¬ ∀ z, (r z).trace = o.trace z := by
  intro hr
  have := F.isFree
  have hd := hasCoprimeDiscriminants o
  have hd' := hasCoprimeDiscriminants_map o (IsBasis.of_equiv (.refl (PlaneGroup p))) (i := 0) (j := 1)
    one_ne_zero F.toPlane_surjective
  let α (γ : G) := (Iwasawa.map p (F.act γ)).mapMatrix (m := Index n)
  let π := (Iwasawa.map p F.toPlane).mapMatrix (m := Index n)
  let ε := (Iwasawa.augmentation p T).mapMatrix (m := Index n)
  let ε' := (Iwasawa.augmentation p (PlaneGroup p)).mapMatrix (m := Index n)
  have hU (γ : G) : ∃ U : (Matrix (Index n) (Index n) (Iwasawa p T))ˣ,
      ∀ z, SemiconjBy U.1 (α γ (r z)) (r (o.act γ z)) :=
    (exists_matrix (automorphism F γ) (r' := r.comp (o.act γ).toMonoidHom) hd hr
      fun z => (hr _).trans (o.trace_act γ z)).imp fun _ h z => (h z).symm
  choose U hU using hU
  let V (γ : G) : GL (Index n) ℤ_[p] := Units.map ε.toMonoidHom (U γ)
  have hcenter {u : GL (Index n) ℤ_[p]} : u ∈ Subgroup.center _ ↔ ∃ c : ℤ_[p], u.1 = c • 1 := by
    simp only [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, Set.mem_range, scalar_apply,
      smul_one_eq_diagonal, eq_comm]
  let f : G →* GL (Index n) ℤ_[p] ⧸ Subgroup.center _ := .mk' (fun γ => (V γ : _ ⧸ _)) fun γ δ => by
    obtain ⟨c, hc⟩ := exists_eq_smul hd hr (U (γ * δ)).isUnit (v := U γ * α γ (U δ)) fun z => by
      obtain ⟨z, rfl⟩ := (o.act (γ * δ)).surjective z
      refine ⟨_, (hU _ z).symm, ?_⟩
      rw [show α (γ * δ) (r z) = α γ (α δ (r z)) from Matrix.ext fun _ _ => F.map_act_mul γ δ _,
        map_mul o.act]
      exact ((hU γ _).mul_left ((hU δ z).map (α γ))).symm
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq, hcenter]
    refine ⟨Iwasawa.augmentation p T c, (Units.inv_mul_eq_iff_eq_mul _).2 ?_⟩
    have h := congrArg ε hc
    rw [map_mul, show ε (α γ (U δ)) = ε (U δ) from
      Matrix.ext fun _ _ => Iwasawa.augmentation_map _ _] at h
    rw [mul_smul_one]
    exact h.trans (Matrix.ext fun _ _ => map_mul (Iwasawa.augmentation p T) _ _)
  have hker {γ : G} : γ ∈ f.ker ↔ V γ ∈ Subgroup.center _ := QuotientGroup.eq_one_iff _
  obtain ⟨P, hP⟩ := exists_matrix (.refl _) (r := π.toMonoidHom.comp r) (r' := o.rep) hd'
    (fun z => by rw [← hr, AddMonoidHom.map_trace]; rfl) o.trace_rep
  replace hP (z) : SemiconjBy P.1 (π (r z)) (o.rep z) := (hP z).symm
  have hW {γ : G} {A} (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) (hγ : ρ.hom γ = block 1 A) :
      ∃ c : ℤ_[p], A * ε' P = c • (ε' P * V γ) := by
    obtain ⟨u, hu, hu'⟩ := o.symmetry γ 1 A det_one hA hγ
    have h₁ (z) : SemiconjBy u (o.rep z) (o.rep (o.act γ z)) :=
      ((hu' z).trans (congrArg _ (Matrix.ext fun _ _ =>
        Iwasawa.map_eq_self (f := planeMap 1) (fun x => one_mulVec x.toAdd) _))).symm
    have h₂ (z) : π (α γ (r z)) = π (r z) := Matrix.ext fun i j =>
      (Iwasawa.map_map _ _ _).trans (congrArg (Iwasawa.map p · (r z i j))
        (ContinuousMonoidHom.ext (F.toPlane_act_of_block_one hγ)))
    obtain ⟨c, hc⟩ := exists_eq_smul hd' o.trace_rep (P.isUnit.mul ((U γ).isUnit.map π)) (v := u * P)
      fun z => by
        obtain ⟨z, rfl⟩ := (o.act γ).surjective z
        refine ⟨_, ((hP _).mul_left ((hU γ z).map π)).symm, ?_⟩
        rw [h₂]
        exact ((h₁ z).mul_left (hP z)).symm
    refine ⟨Iwasawa.augmentation p _ c, ?_⟩
    rw [← show ε' (π (U γ)) = V γ from Matrix.ext fun _ _ => Iwasawa.augmentation_map _ _,
      ← show ε' u = A from hu, ← map_mul, ← map_mul, hc]
    exact Matrix.ext fun _ _ => map_mul (Iwasawa.augmentation p _) _ _
  have hneg : -1 ∈ symplecticGroup (Fin n) ℤ_[p] := SymplecticGroup.neg_mem (one_mem _)
  obtain ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one hneg)
  have hγf : γ ∈ f.ker := by
    obtain ⟨c, hc⟩ := hW hneg hγ
    refine hker.2 (inv_mem_iff.1 (hcenter.2 ⟨-c, Units.inv_eq_of_mul_eq_one_left ?_⟩))
    refine (P.isUnit.map ε').mul_left_cancel ?_
    rw [smul_one_mul, mul_smul_comm, neg_smul, ← hc, neg_one_mul, neg_neg, mul_one]
  let i : Fin n := ⟨0, F.genus⟩
  obtain ⟨δ, hδf, hδ⟩ := exists_mem_eq_block_transvection ρ f.ker.toSubmonoid 1
    (fun γ _ _ z hz => f.normal_ker.conj_mem z hz γ) ⟨γ, hγf, hγ⟩ (Pi.single (.inl i) 1)
  obtain ⟨c, hc⟩ := hW (Symplectic.transvection_mem _ _) hδ
  obtain ⟨c', hc'⟩ := hcenter.1 (hker.1 hδf)
  rw [hc', mul_smul_one, smul_smul, ← smul_one_mul] at hc
  have := congrFun₂ ((P.isUnit.map ε').mul_right_cancel hc) (.inl i) (.inr i)
  simp [Symplectic.transvection, vecMulVec_apply, J] at this

theorem augmentationIdeal_le {ι : Type} {a : ι → Iwasawa p T}
    (ha : ∀ γ i, Iwasawa.map p (F.act γ) (a i) ∈ Ideal.span (Set.range a))
    (hx : F.coordinate 0 ∈ Ideal.span (Set.range a)) :
    Iwasawa.augmentationIdeal p T ≤ Ideal.span (Set.range a) := by
  have := F.isFree
  let s := F.equiv.symm (.ofAdd (Pi.single (.inl 0) 1))
  have hs : Iwasawa.of p s - 1 ∈ Ideal.span (Set.range a) := by
    have hu : IsUnit (1 + Iwasawa.of p s⁻¹) := isUnit_of_map_unit (Iwasawa.augmentation p T) _ (by
      rw [map_add, map_one, Iwasawa.augmentation_of, one_add_one_eq_two]
      exact F.isUnit_two)
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, add_mul, one_mul, mul_sub, ← map_mul, inv_mul_cancel,
      map_one, mul_one, sub_add_sub_cancel]
    exact hx
  rw [← (IsBasis.of_equiv F.equiv).span_of_sub_one, Ideal.span_le, Set.range_subset_iff]
  intro i
  obtain ⟨A, hA, hAi⟩ := Symplectic.exists_mulVec_eq (R := ℤ_[p]) (v := Pi.single (.inl 0) 1)
    (w := Pi.single i 1) ⟨.inl 0, by simp⟩ ⟨i, by simp⟩
  obtain ⟨γ, rfl⟩ := ρ.full A hA
  have h := (Ideal.span_le (I := (Ideal.span (Set.range a)).comap (Iwasawa.map p (F.act γ)))).2
    (Set.range_subset_iff.2 (ha γ)) hs
  rwa [Ideal.mem_comap, map_sub, map_one, Iwasawa.map_of,
    show F.act γ s = F.equiv.symm (.ofAdd (Pi.single i 1)) from F.ext_equiv (by
      simpa only [F.equiv_act, s, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd] using hAi)] at h

theorem exists_semilinear (o : F.Order O) {M : Type} [AddCommGroup M] [Module (Iwasawa p T) M]
    [Module.Finite (Iwasawa p T) M] [Module.IsReflexive (Iwasawa p T) M]
    {r : O →* Module.End (Iwasawa p T) M} (hr : ∀ z, HasTrace (r z) (o.trace z)) (γ : G) :
    ∃ φ : M →ₛₗ[(automorphism F γ : Iwasawa p T →+* Iwasawa p T)] M, Function.Bijective φ ∧
      ∀ z v, φ (r z v) = r (o.act γ z) (φ v) := by
  have := F.isFree
  obtain ⟨Ω, _, i, r₀, hi, h₀⟩ := o.isTrace
  refine exists_bijective _ (r' := r.comp (o.act γ).toMonoidHom) (hasCoprimeDiscriminants o)
    (hi (by rw [← h₀, map_one, trace_one, map_natCast])) hr fun z => ?_
  have := hr (o.act γ z)
  rwa [o.trace_act] at this

theorem hasTrace_conj {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) {f : Module.End R M} {t : R} (h : HasTrace f t) :
    HasTrace (e.conjRingEquiv f) t := by
  refine .trans ?_ ((LinearMap.trace_conj' _ (e.baseChange R (FractionRing R) M N)).trans h)
  congr 1
  ext v
  rfl

end Symmetry

open Symmetry in
theorem TraceFamily.Order.hasModule (o : F.Order O)
    (h : HasMonad n (Iwasawa.augmentationIdeal p T) F.coordinate o.trace) : F.HasModule := by
  have := F.isFree
  obtain ⟨r, hr⟩ | ⟨a, b, hab, r, hr, hI, hx, ha, hb⟩ := h
  · exact (not_free o r hr).elim
  have depth {I : Ideal (Iwasawa p T)} {k : ℕ} (h : k ≤ I.height) : HasDepthGE (Iwasawa p T) I k :=
    let ⟨_, hm, hx⟩ := (IsCohenMacaulay.of_isRegularLocalRing _).exists_isRegularFamily h
    hx.hasDepthGE_of_mem hm (by simp)
  have := Homology.isReflexive hab (depth ha)
  have haI := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (hI i).1)
  have hbI := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (hI i).2)
  choose φ hφ _ using exists_semilinear o hr
  have stable (γ : G) := Homology.apply_mem_span hab (automorphism F γ) (depth ha)
    (fun β => depth (by rwa [Set.range_comp, ← Ideal.map_span, β.height_map]))
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' haI) (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hbI)
    (φ γ) (hφ γ)
  obtain ⟨K, -, -, ⟨e⟩⟩ := Crowell.exists_of_homology (d := n + 1 + (n + 1)) (by have := F.genus; omega)
    ((IsBasis.of_equiv F.equiv).reindex finSumFinEquiv.symm) (z := a) (x := b) (by simp; omega) hab
    (haI.antisymm (augmentationIdeal_le (fun γ i => (stable γ i).1) (hx 0).1))
    (hbI.antisymm (augmentationIdeal_le (fun γ i => (stable γ i).2) (hx 0).2))
    (Homology.mk hab) (Homology.mk_surjective hab) (Homology.mk_eq_zero hab)
  obtain ⟨r', hr'⟩ : ∃ r' : O →* Module.End (Iwasawa p T) K.module, ∀ z, HasTrace (r' z) (o.trace z) :=
    ⟨e.conjRingEquiv.toMonoidHom.comp r, fun z => hasTrace_conj e (hr z)⟩
  refine ⟨K, r'.comp o.of, fun ν => o.trace_of ν ▸ hr' _, fun γ => ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := exists_semilinear o hr' γ
  exact ⟨.ofBijective ψ hψ, ψ.map_smulₛₗ, fun ν v => (hψ' _ v).trans (by rw [o.act_of]; rfl)⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian
