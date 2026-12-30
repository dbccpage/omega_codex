import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open ProPGrothendieck.FW

namespace Embed
variable {k F F' L : Type} [Field k] [Field F] [Field F'] [Field L] [Algebra k F] [Algebra k F']
  [Algebra k L] (e : F ≃ₐ[k] F')

def comapPlace (V : Pl k F') : Pl k F :=
  ⟨V.1.comap (e : F →+* F'), fun c => by simpa using V.2.1 c, fun h => V.2.2 <|
    top_unique fun x _ => by simpa using h.ge (ValuationSubring.mem_top (e.symm x))⟩

theorem mem_comapPlace (V : Pl k F') (x : F) : x ∈ (comapPlace e V).1 ↔ e x ∈ V.1 := Iff.rfl

def placeEquiv : Pl k F ≃ Pl k F' where
  toFun := comapPlace e.symm
  invFun := comapPlace e
  left_inv V := Subtype.ext <| SetLike.ext fun x => by
    rw [mem_comapPlace, mem_comapPlace, e.symm_apply_apply]
  right_inv V := Subtype.ext <| SetLike.ext fun x => by
    rw [mem_comapPlace, mem_comapPlace, e.apply_symm_apply]

theorem isEquiv_valuation_comapPlace (V : Pl k F') :
    (comapPlace e V).1.valuation.IsEquiv (V.1.valuation.comap (e : F →+* F')) :=
  Valuation.isEquiv_of_val_le_one fun x =>
    (ValuationSubring.valuation_le_one_iff _ x).trans (V.1.valuation_le_one_iff (e x)).symm

variable (k F) in
abbrev principal : AddSubgroup (Pl k F →₀ ℤ) :=
  .closure {D | ∃ f ≠ 0, ∀ V t, Un V t → V.1.valuation f = V.1.valuation t ^ D V}

theorem principal_le_comap : principal k F ≤
    (principal k F').comap (Finsupp.domCongr (M := ℤ) (placeEquiv e)).toAddMonoidHom := by
  rw [AddSubgroup.closure_le]
  rintro D ⟨f, hf, hD⟩
  refine AddSubgroup.subset_closure ⟨e f, (map_ne_zero e).2 hf, fun V t ht => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective t
  have hV := isEquiv_valuation_comapPlace e V
  have h := hD (comapPlace e V) t ⟨hV.lt_one_iff_lt_one.2 ht.1, fun a ha =>
    (hV a t).2 (ht.2 (e a) (hV.lt_one_iff_lt_one.1 ha))⟩
  rw [← map_zpow₀, hV.eq_iff, map_zpow₀] at h
  exact h

def classEquiv : Pic k F ≃+ Pic k F' :=
  QuotientAddGroup.congr (principal k F) (principal k F') (Finsupp.domCongr (placeEquiv e)) <|
    le_antisymm (AddSubgroup.map_le_iff_le_comap.2 (principal_le_comap e)) fun D hD =>
      ⟨_, principal_le_comap e.symm hD, (Finsupp.domCongr (placeEquiv e)).apply_symm_apply D⟩

def torsionEquiv : To k F ≃+ To k F' :=
  ((classEquiv e).addSubgroupMap _).trans (.addSubgroupCongr (classEquiv e).map_torsion)

theorem coe_torsionEquiv {x : To k F} {D : Pl k F →₀ ℤ} (h : x.1 = D) :
    (torsionEquiv e x).1 = (D.mapDomain (placeEquiv e) : Pl k F' →₀ ℤ) := by
  rw [← Finsupp.equivMapDomain_eq_mapDomain]
  exact congrArg (classEquiv e) h

theorem pushforward_congr_target {a : F →+* L} {a' : F' →+* L} (ha : ∀ z, a' z = a (e.symm z))
    {y : To k L} {x : To k F} (h : Ph a y x) : Ph a' y (torsionEquiv e x) := by
  obtain ⟨D, r, hr, hy, hx⟩ := h
  refine ⟨D, placeEquiv e ∘ r, fun W => SetLike.ext fun z => ?_, hy, ?_⟩
  · rw [ValuationSubring.mem_comap, ha]
    exact SetLike.ext_iff.1 (hr W) (e.symm z)
  · rw [coe_torsionEquiv e hx, Finsupp.mapDomain_comp]

theorem pushforward_congr_source {a : L →+* F} {y : To k F} {x : To k L} (h : Ph a y x) :
    Ph ((e : F →+* F').comp a) (torsionEquiv e y) x := by
  obtain ⟨D, r, hr, hy, hx⟩ := h
  refine ⟨_, r ∘ (placeEquiv e).symm, fun W => hr _, coe_torsionEquiv e hy, ?_⟩
  rw [hx, ← Finsupp.mapDomain_comp, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem exists_correspondence {ψ : To k F →+ To k F} (h : Co ψ) :
    ∃ ψ' : To k F' →+ To k F', Co ψ' ∧ ∀ x, ψ' (torsionEquiv e x) = torsionEquiv e (ψ x) := by
  obtain ⟨L, _, _, n, a, c, m, hL, h⟩ := h
  have back (a : F →ₐ[k] L) {y : To k L} {x : To k F'}
      (hx : Ph (a.comp e.symm.toAlgHom).toRingHom y x) :
      Ph a.toRingHom y ((torsionEquiv e).symm x) :=
    pushforward_congr_target e.symm (fun z => by simp) hx
  refine ⟨(torsionEquiv e).toAddMonoidHom.comp (ψ.comp (torsionEquiv e).symm.toAddMonoidHom),
    ⟨L, inferInstance, inferInstance, n, a.comp e.symm.toAlgHom,
      fun i => (c i).comp e.symm.toAlgHom, m, hL, fun y x z hx hz => ?_⟩, fun x => by simp⟩
  simp [h y _ _ (back a hx) fun i => back (c i) (hz i)]

variable (k F) in
theorem exists_algEquiv_subfield : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω)
    (C : IntermediateField k Ω) (_ : F ≃ₐ[k] C), Algebra.IsAlgebraic C Ω := by
  let ι := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  exact ⟨_, _, _, inferInstance, _, ι.equivFieldRange, .ringHom_of_comp_eq ι.equivFieldRange
    (RingHom.id (AlgebraicClosure F)) ι.equivFieldRange.injective Function.surjective_id rfl⟩

theorem exists_basis {X : Fam k} [Unique (Fin X.r)] {ℓ w : ℕ} [Fact ℓ.Prime] {A : Type}
    [AddCommGroup A] {b : (Fin w → ℚ_[ℓ]) →+ X.T} (hb : Fam.Bs b) (d : To k (X.F default) ≃+ A) :
    ∃ b' : (Fin w → ℚ_[ℓ]) →+ A, (∀ v, b' v = d (b v default)) ∧
      (∀ v, b' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b'.range := by
  let t : X.T ≃+ A := (AddEquiv.piUnique _).trans d
  refine ⟨t.toAddMonoidHom.comp b, fun _ => rfl, fun v => t.map_eq_zero_iff.trans (hb.1 v),
    fun x n hx => ?_⟩
  obtain ⟨v, hv⟩ := hb.2 (t.symm x) n (by rw [← map_nsmul, hx, map_zero])
  exact ⟨v, t.eq_symm_apply.1 hv⟩

end Embed

open Embed in
theorem IsCorrespondenceTrace.exists_subfield {k Γ : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
    {g : Γ → RingAut k} {f : Γ → ℚ_[ℓ]} (h : IsCorrespondenceTrace g f) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F) (C : IntermediateField k F)
      (J : Finset C) (w : ℕ) (b : (Fin w → ℚ_[ℓ]) →+ To k C) (ψ : To k C →+ To k C)
      (N : Module.End ℚ_[ℓ] (Fin w → ℚ_[ℓ])),
      C.FG ∧ Algebra.trdeg k C = 1 ∧ Algebra.IsAlgebraic C F ∧
      IntermediateField.adjoin k (J : Set C) = ⊤ ∧
      (∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ (∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range) ∧ Co ψ ∧
      (∀ v, b (N v) = ψ (b v)) ∧
      ∀ γ, ∃ (s : RingAut C) (M : Module.End ℚ_[ℓ] (Fin w → ℚ_[ℓ])),
        (∀ c, s (algebraMap k C c) = algebraMap k C (g γ c)) ∧ (∀ z ∈ J, s z = z) ∧
        (∀ v, Ph s.symm.toRingHom (b v) (b (M v))) ∧ Commute N M ∧
        f γ = LinearMap.trace _ _ (N * M) := by
  classical
  obtain ⟨X, w, b, φ, N, hr, hb, ⟨ψ, hψ, hφ⟩, hN, h⟩ := h
  have : Unique (Fin X.r) := (finCongr hr).unique
  obtain ⟨F, _, _, _, C, e, hC⟩ := exists_algEquiv_subfield k (X.F default)
  obtain ⟨ψ', hψ', hψe⟩ := exists_correspondence e (hψ default default)
  obtain ⟨b', ht, hker, hrange⟩ := exists_basis hb (torsionEquiv e)
  have hJ : IntermediateField.adjoin k (((X.J default).image e : Finset C) : Set C) = ⊤ := by
    rw [← e.fieldRange_eq_top, AlgHom.fieldRange_eq_map, ← (X.gen default).1,
      IntermediateField.adjoin_map, Finset.coe_image]
    rfl
  refine ⟨F, inferInstance, inferInstance, inferInstance, C, _, w, b', ψ', N,
    IntermediateField.essFiniteType_iff.1 (IntermediateField.fg_top_iff.1 ⟨_, hJ⟩),
    e.trdeg_eq.symm.trans (X.gen default).2, hC, hJ, hker, hrange, hψ', fun v => ?_, fun γ => ?_⟩
  · simp only [ht, hψe, hN v, hφ, Fintype.sum_unique]
  · obtain ⟨u, M, hu, hM, hf⟩ := h γ
    obtain ⟨s, hs, hsJ, hsu⟩ := hu.2 default
    refine ⟨e.symm.toRingEquiv.trans (s.trans e.toRingEquiv), M, fun c => ?_,
      Finset.forall_mem_image.2 fun z hz => ?_, fun v => ?_, hf⟩
    · change e (s (e.symm _)) = _
      rw [e.symm.commutes, hs, e.commutes]
    · change e (s (e.symm _)) = _
      rw [e.symm_apply_apply, hsJ z hz]
    · simp only [ht, hM v]
      exact pushforward_congr_target e (fun _ => by rfl) (pushforward_congr_source e (hsu (b v)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
