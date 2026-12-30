import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.FreeQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.L.Vec (CoefficientExtension₂.U)
open ArtinAllFields.EF
open ArtinAllFields.EF.MC (unitLog₂ fixingCyclotomicCharacter)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem nonempty_torus : Nonempty (Companions₂.Torus K) := by
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨φ, sur, hU, hunit, -, fac⟩ := exists_model (K := K)
  let N : Subgroup (Multiplicative ℤ_[p] × CoefficientExtension₂.U K) := ⨅ l : Multiplicative ℤ_[p] × CoefficientExtension₂.U K →ₜ* Multiplicative ℤ_[p], l.toMonoidHom.ker
  have hN {x} : x ∈ N ↔ ∀ l : Multiplicative ℤ_[p] × CoefficientExtension₂.U K →ₜ* Multiplicative ℤ_[p], l x = 1 := by
    simp [N, Subgroup.mem_iInf]
  have : IsClosed (N : Set (Multiplicative ℤ_[p] × CoefficientExtension₂.U K)) := by
    rw [Subgroup.coe_iInf]; exact isClosed_iInter fun l => isClosed_singleton.preimage l.continuous
  obtain ⟨G, iG, iT, iZ, iF, q, qs, qk⟩ : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G)
      (_ : IsMulTorsionFree G) (q : Multiplicative ℤ_[p] × CoefficientExtension₂.U K →ₜ* G), Function.Surjective q ∧ ∀ x, q x = 1 ↔ x ∈ N := by
    refine ⟨(Multiplicative ℤ_[p] × CoefficientExtension₂.U K) ⧸ N, inferInstance, inferInstance, inferInstance, ?_,
      ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩, QuotientGroup.mk'_surjective N, fun x => QuotientGroup.eq_one_iff x⟩
    refine ⟨fun n hn a b e => ?_⟩
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    refine QuotientGroup.eq.2 (hN.2 fun l => ?_)
    have k : a⁻¹ * b ∈ {x | x ^ n ∈ N} := by
      simpa [mul_pow, inv_pow] using QuotientGroup.eq.1 e
    have := hN.1 k l
    rw [map_pow] at this
    exact (pow_eq_one_iff_left hn).1 this
  clear_value N
  let π : K.fixingSubgroup →ₜ* G := q.comp φ
  obtain ⟨d₀, hd₀⟩ := fac _ (⟨unitLog₂.comp fixingCyclotomicCharacter, continuous_ulog_cycK⟩ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p])
  obtain ⟨d, hd⟩ : ∃ d : G →* Multiplicative ℤ_[p], ∀ x, d (q x) = d₀ x :=
    ⟨q.toMonoidHom.liftOfSurjective qs ⟨d₀.toMonoidHom, fun x h => hN.1 ((qk x).1 h) d₀⟩,
      fun x => MonoidHom.liftOfRightInverse_comp_apply q.toMonoidHom _ _ ⟨d₀.toMonoidHom, _⟩ x⟩
  let ℓ : G →ₜ* Multiplicative ℚ_[p] :=
    ⟨(AddMonoidHom.toMultiplicative PadicInt.Coe.ringHom.toAddMonoidHom).comp d,
      (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)).comp (IsFiniteZpModule.continuous (p := p) d)⟩
  have πu {u : Kˣ} {s : K.fixingSubgroup} (e : artin K u = QuotientGroup.mk s) : onUnits π u = π s := ArtinSoluble.L.onUnits_eq π e
  have dπ (g) : d (π g) = unitLog₂ (fixingCyclotomicCharacter g) := (hd _).trans (hd₀ g).symm
  have ℓd (x) : (ℓ x).toAdd = ((d x).toAdd : ℚ_[p]) := rfl
  have ℓu {u : Kˣ} (h : ‖(u : K)‖ = 1) : (ℓ (onUnits π u)).toAdd = Vec.logNorm (u : K) := by
    rw [πu (artin_eq_mk_art u), ℓd, dπ, ulog_cycK_eq_logNorm_of_norm_eq_one h (artin_eq_mk_art u)]
  let D₀ : Subgroup G := (q.toMonoidHom.comp (MonoidHom.inr _ _)).range
  have hD₀ : IsFiniteZpModule p D₀ := IsFiniteZpModule.of_surjective (p := p) (G := CoefficientExtension₂.U K)
    ⟨(q.toMonoidHom.comp (MonoidHom.inr _ _)).rangeRestrict,
      (q.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩ (MonoidHom.rangeRestrict_surjective _)
  have mem₀ (u : Kˣ) (h : ‖(u : K)‖ = 1) : onUnits π u ∈ D₀ :=
    ⟨(φ (art K u)).2, by rw [πu (artin_eq_mk_art u)]; exact congrArg q (Prod.ext (hunit u _ (artin_eq_mk_art u) h).1.symm rfl)⟩
  have top : IsFiniteZpModule p (⊤ : Subgroup G) :=
    IsFiniteZpModule.of_surjective (p := p) (G := G) ⟨Subgroup.topEquiv.symm.toMonoidHom, continuous_id.subtype_mk _⟩ (fun x => ⟨x.1, Subtype.ext rfl⟩)
  obtain ⟨ℓU, ⟨u₀, ne⟩, hℓU⟩ := Vec.CoefficientExtension₂.exists_ℓ p K
  have ne₀ : ℓ (onUnits π u₀.1) ≠ 1 := fun k => ne (Multiplicative.toAdd.injective (by
    rw [hℓU]; exact (ℓu (Pow.norm_of_sub_one u₀.2)).symm.trans (by rw [k])))
  let E : Edge p G := .of ℓ ⊤ top ⟨_, trivial, ne₀⟩
  let E₀ : Edge p G := .of ℓ D₀ hD₀ ⟨_, mem₀ _ (Pow.norm_of_sub_one u₀.2), ne₀⟩
  have ker (u : Kˣ) (h : ‖(u : K)‖ = 1) : ℓ (onUnits π u) = 1 ↔ Vec.logNorm (u : K) = 0 := by
    rw [← ℓu h]; exact (toAdd_eq_zero).symm
  let S₀ : Vec.Site K E₀ := ⟨onUnits π, mem₀, ker⟩
  have inj : An.Faithful S₀.π := fun u h k => by
    have k : φ (art K u) ∈ N := (qk _).1 ((πu (artin_eq_mk_art u)).symm.trans k)
    exact (hunit u _ (artin_eq_mk_art u) h).2 (finOrder_of_kill _ fun l => hN.1 k (l.comp (ContinuousMonoidHom.snd _ _)))
  have onto₀ (g : G) (hg : g ∈ E₀.D) : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ S₀.π u = g := by
    obtain ⟨x, rfl⟩ : g ∈ (q.toMonoidHom.comp (MonoidHom.inr _ _)).range := hg
    exact ⟨x.1, Pow.norm_of_sub_one x.2, (πu (artin_eq_mk_art _)).trans (congrArg q (hU x))⟩
  exact ⟨{
    G := G
    π := π
    onto := qs.comp sur
    ker := fun g h l => (fac _ l).elim fun m hm => (hm g).trans (hN.1 ((qk _).1 h) m)
    E := E
    top := rfl
    d := d
    d_π := dπ
    ℓ_eq := fun x => (ℓd x).symm
    S := ⟨onUnits π, fun _ _ => trivial, ker⟩
    π_eq := rfl
    E₀ := E₀
    S₀ := S₀
    alone := ⟨inj, onto₀⟩
    ℓ₀ := rfl
    π₀ := rfl }⟩

end ArtinAllFieldsProofs.TorusCharacters
