import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.FiniteQuotientSurjectivity

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem exists_sum_foxRho_eq_locallyConstant (hP : ProP p Γ) {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)}
    (hS : SurfSys p ⊤ g a b) (r : Representation (ZMod p) Γ (LocallyConstant Γ (ZMod p)))
    (hr : ∀ (z y : Γ) (f : LocallyConstant Γ (ZMod p)), r z f y = f (y * z))
    (f : LocallyConstant Γ (ZMod p)) :
    ∃ φ : Fin (g + g) → LocallyConstant Γ (ZMod p),
      ∑ i, r.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) (φ i) = f := by
  classical
  obtain ⟨N₀, hN₀n, hN₀o, hf⟩ := exists_openNormal_invariant_of_isLocallyConstant f f.isLocallyConstant
  obtain ⟨N, hNn, hNo, hNle, n, hnN₀, hnN⟩ := exists_openNormal_lt p hS N₀ hN₀o
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP p hP N hNo
  have hfin₀ : Finite (Γ ⧸ N₀) := N₀.quotient_finite_of_isOpen hN₀o
  letI : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  letI : Fintype (Γ ⧸ N₀) := Fintype.ofFinite _
  let π : Γ ⧸ N →* Γ ⧸ N₀ := QuotientGroup.map N N₀ (MonoidHom.id Γ) (fun x hx => hNle hx)
  have hπ : ∀ y : Γ, π (QuotientGroup.mk y) = QuotientGroup.mk y := fun _ => rfl
  have hπs : Function.Surjective π := by
    intro v
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨QuotientGroup.mk y, hπ y⟩
  let F₀ : Γ ⧸ N₀ → ZMod p := fun v => f (Quotient.out v)
  have hFy : ∀ y : Γ, F₀ (π (QuotientGroup.mk y)) = f y := by
    intro y
    rw [hπ]
    show f (Quotient.out (QuotientGroup.mk y : Γ ⧸ N₀)) = f y
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N₀ y
    rw [hh, hf y h h.2]
  have hdvd : p ∣ Nat.card π.ker := by
    rcases (hpg.to_subgroup π.ker).card_eq_or_dvd with h | h
    · exfalso
      have hb : π.ker = ⊥ := Subgroup.card_eq_one.mp h
      have hm : (QuotientGroup.mk n : Γ ⧸ N) ∈ π.ker := by
        rw [MonoidHom.mem_ker, hπ]
        exact (QuotientGroup.eq_one_iff n).mpr hnN₀
      rw [hb, Subgroup.mem_bot] at hm
      exact hnN ((QuotientGroup.eq_one_iff n).mp hm)
    · exact h
  have hsum : ∑ u, F₀ (π u) = 0 := by
    rw [sum_comp_surjective_eq_card_ker_smul π hπs F₀, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
  obtain ⟨φ, hφ⟩ := exists_sum_foxRho_eq_on_finite_quotient p hP hS N hNo (fun u => F₀ (π u)) hsum
  let ι : (Γ ⧸ N → ZMod p) →ₗ[ZMod p] LocallyConstant Γ (ZMod p) :=
    { toFun := fun ψ => ⟨fun y => ψ (QuotientGroup.mk y), (isLocallyConstant_quotient_mk_of_isOpen N hNo).comp ψ⟩
      map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
      map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
  let r' : Representation (ZMod p) Γ (Γ ⧸ N → ZMod p) :=
    (rightRegularFunctionRep p (Γ ⧸ N)).comp (QuotientGroup.mk' N)
  have h1 : ∀ (y : Γ) ψ, r y (ι ψ) = ι (r' y ψ) := fun y ψ =>
    LocallyConstant.ext fun z => by
      rw [hr]
      rfl
  have h2 : ∀ i ψ, r.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) (ι ψ) =
      ι (r'.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) ψ) := by
    intro i ψ
    obtain ⟨x, z, hxz⟩ := foxRho_eq_single_sub_single p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i
    rw [hxz]
    simp only [map_sub, Representation.asAlgebraHom_single_one, LinearMap.sub_apply, h1]
  refine ⟨fun i => ι (φ i), ?_⟩
  have hφ' : ∑ i, r'.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) (φ i) =
    fun u => F₀ (π u) := hφ
  rw [Finset.sum_congr rfl (fun i _ => h2 i (φ i)), ← map_sum, hφ']
  exact LocallyConstant.ext fun y => hFy y
end

theorem foxDerivativesOfRelator_locallyConstant : Fox_Cut p := by
  intro Γ _ _ _ _ _ _ g a b hP hS
  refine ⟨g + g, surfaceGeneratorList (fun j => (a j : Γ)) (fun j => (b j : Γ)),
    relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)), ?_, ?_, ?_⟩
  · refine eq_top_of_isClosed_of_surface_generators_mem p hP hS _ (Subgroup.isClosed_topologicalClosure _) (fun j => ?_) (fun j => ?_)
    · exact Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨finSumFinEquiv (.inl j), surfaceGenerator_inl _ _ j⟩)
    · exact Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨finSumFinEquiv (.inr j), surfaceGenerator_inr _ _ j⟩)
  · intro M _ _ r hr m
    refine ⟨exists_crossedHom_of_fox_relation p hP hS r hr m, ?_⟩
    rintro ⟨c, -, hc, hce⟩
    have h := crossedHom_fox_relation_eq_zero p hS r c hc
    simp only [hce] at h
    exact h
  · exact fun r hr f => exists_sum_foxRho_eq_locallyConstant p hP hS r hr f

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
