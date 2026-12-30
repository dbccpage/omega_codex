import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.SemidirectProduct

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.CuspidalExtension (Mx AddedCusp)

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {g : ℕ} {Δ E P E₂ : Type} [Group Δ]
  [TopologicalSpace Δ] [Group E] [TopologicalSpace E] [Group P] [TopologicalSpace P] [Group E₂]
  [TopologicalSpace E₂] {M : Mx (cyclotomic Γ) g 0 Δ E} {U : AddedCusp M (MonoidHom.id E) P E₂}

namespace Pullback

theorem mem_cyc [IsTopologicalGroup P] (c : Multiplicative ℤ_[p] →* P) (hc : Continuous c)
    (u : ℤ_[p]) : c (ofAdd u) ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (c (ofAdd 1)) := by
  refine PadicInt.denseRange_intCast.induction_on u
    ((Subgroup.isClosed_topologicalClosure _).preimage (hc.comp continuous_ofAdd)) fun n => ?_
  rw [← zsmul_one, ofAdd_zsmul, map_zpow]
  exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)

theorem weights {T : Subgroup E} (hW : IsHodgeTateOver U T) {E' : Type} [Group E']
    [TopologicalSpace E'] (π : E' →* Γ) (ι : E' →* E₂) (hι : Continuous ι)
    (hT : ∀ e, U.N.π (ι e) ∈ T) (hπ : ∀ e, M.π (U.N.π (ι e)) = π e) (η : P ≃ₜ* π.ker)
    (hη : ∀ y : π.ker, U.N.j (η.symm y) = ι y) : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V hV φ hφ
  let V' := V.comap η.toMonoidHom
  let a : V' →* V := η.toMonoidHom.subgroupComap V
  have hmem (y : π.ker) : η.symm y ∈ V' ↔ y ∈ V := by
    change η (η.symm y) ∈ V ↔ _
    rw [η.apply_symm_apply]
  let b : V →* V' := (η.symm.toMonoidHom.comp V.subtype).codRestrict V' fun y => (hmem y).2 y.2
  have ha : Continuous a := (η.continuous.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := (η.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have h := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] b)
    (hW V' (hV.preimage η.continuous) (φ ∘ a) ⟨hφ.1.comp ha, fun u v => by simp [hφ.2]⟩)
  rw [show LinearMap.funLeft ℂ_[p] ℂ_[p] b (φ ∘ a) = φ from
    funext fun u => congrArg φ (Subtype.ext (η.apply_symm_apply u.1))] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨ψ, ⟨hψ, k, O, hk, hO, hψO⟩, rfl⟩
  refine ⟨⟨hψ.1.comp hb, fun u v => by simp [hψ.2]⟩, k, O.comap ι, hk, hO.preimage hι,
    fun e he u y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := hψO (ι e) he (hT e) (b u) (η.symm y) (by
    rw [hη, hy, map_mul, map_mul, map_inv, ← hη]
    rfl)
  rw [hπ] at h₂
  exact ⟨(hmem y).1 h₁, h₂⟩

end Pullback

theorem exists_pullback [Pf E] [Pf P] [Pf E₂] (hg : 2 ≤ g) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    {s : Γ →* E} (hs : Continuous s) (hπ : ∀ σ, M.π (s σ) = σ) (hW : IsHodgeTateOver U s.range) :
    ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (π : E' →* Γ)
      (α β : Fin g → π.ker) (x : Fin 1 → π.ker) (f : E' →* E), AbsoluteGrothendieck.MarkedGraphOfGroups.Hyp p π α β x ∧
      Continuous f ∧ Function.Surjective f ∧ (∀ e, M.π (f e) = π e) ∧ f (x 0) = 1 ∧
      ∀ σ, ∃ e, f e = s σ ∧ ∃ y ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (x 0), e * x 0 * e⁻¹ = y := by
  let A := s.range.comap U.N.π.toMonoidHom
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen hΓ).isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((isCompact_range hs).isClosed.preimage U.N.π.continuous).isCompact
  let π : A →* Γ := M.π.toMonoidHom.comp (U.N.π.toMonoidHom.comp A.subtype)
  let f : A →* E := U.f.toMonoidHom.comp A.subtype
  have hf (e : A) : M.π (f e) = π e := U.base e
  have hj (q : P) : U.N.π (U.N.j q) = 1 := (U.N.ex _).2 ⟨q, rfl⟩
  have hjA (q : P) : U.N.j q ∈ A := ⟨1, s.map_one.trans (hj q).symm⟩
  let j : P →* π.ker :=
    (U.N.j.toMonoidHom.codRestrict A hjA).codRestrict π.ker
      fun q => (congrArg M.π (hj q)).trans (map_one _)
  have hjc : Continuous j := (U.N.j.continuous.subtype_mk _).subtype_mk _
  have hjb : Function.Bijective j := by
    refine ⟨fun a b h => U.N.inj (congrArg (·.1.1) h), fun y => ?_⟩
    obtain ⟨σ, hσ⟩ := y.1.2
    obtain rfl : σ = 1 := (hπ σ).symm.trans ((congrArg M.π hσ).trans y.2)
    exact ((U.N.ex _).1 (hσ.symm.trans s.map_one)).imp fun q h => Subtype.ext (Subtype.ext h)
  let η : P ≃ₜ* π.ker := ⟨.ofBijective j hjb, hjc,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Equiv.ofBijective j hjb) hjc⟩
  let c : Multiplicative ℤ_[p] →* π.ker := j.comp (U.N.S.c 0).toMonoidHom
  have hc : Continuous c := hjc.comp (U.N.S.c 0).continuous
  have lift (σ : Γ) : ∃ e : A, π e = σ ∧ f e = s σ ∧
      e * c (ofAdd 1) * e⁻¹ = c (ofAdd (cyclotomic Γ σ : ℤ_[p])) := by
    obtain ⟨e, h₁, h₂, h₃⟩ := U.pt (s σ)
    rw [MonoidHom.id_apply, hπ] at h₃
    exact ⟨⟨e, σ, h₁.symm⟩, (congrArg M.π h₁).trans (hπ σ), h₂, Subtype.ext h₃⟩
  choose l hlπ hlf hlc using lift
  refine ⟨A, _, inferInstance, {}, π, fun i => j (U.N.S.a i), fun i => j (U.N.S.b i),
    fun i => j (U.N.S.c i (ofAdd 1)), f, ⟨hΓ,
      M.π.continuous.comp (U.N.π.continuous.comp continuous_subtype_val), fun σ => ⟨_, hlπ σ⟩,
      AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.proP_of_continuous_mulEquiv η.toMulEquiv hjc fun N hN _ => U.N.S.pro ⟨N, hN⟩,
      AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.tw_mark η.toMulEquiv hjc η.symm.continuous ⟨le_rfl, by omega, U.N.S.one, U.N.S.univ⟩,
      ?_, Pullback.weights hW π A.subtype continuous_subtype_val (·.2) (fun _ => rfl) η
        fun y => congrArg (·.1.1) (η.apply_symm_apply y)⟩,
    U.f.continuous.comp continuous_subtype_val, fun e => ?_, hf, ?_,
    fun σ => ⟨l σ, hlf σ, _, Pullback.mem_cyc c hc _, hlc σ⟩⟩
  · refine Fin.forall_fin_one.2 ⟨c, hc, rfl, fun e => ⟨⟨e * (l (π e))⁻¹, ?_⟩, ?_⟩⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hlπ, mul_inv_cancel]
    · change e * c (ofAdd 1) * e⁻¹ =
        e * (l (π e))⁻¹ * c (ofAdd (cyclotomic Γ (π e) : ℤ_[p])) * (e * (l (π e))⁻¹)⁻¹
      rw [← hlc]
      group
  · obtain ⟨d, hd⟩ := (M.ex (e * (s (M.π e))⁻¹)).1 (by simp [hπ])
    obtain ⟨q, rfl⟩ := U.onto d
    refine ⟨j q * l (M.π e), ?_⟩
    rw [map_mul, hlf, show f (j q) = _ from U.fj q, hd, inv_mul_cancel_right]
  · have : U.φ (U.N.S.c 0 (ofAdd 1)) = 1 :=
      U.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
    exact (U.fj _).trans (by rw [this, map_one])

end MainClauses.AnabelianReciprocity.PadicSection.Point
