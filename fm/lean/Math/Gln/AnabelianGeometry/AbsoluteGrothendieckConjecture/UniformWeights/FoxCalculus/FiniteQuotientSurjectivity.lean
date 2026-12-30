import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.OpenNormalSubgroups

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem foxRho_eq_single_sub_single {Γ : Type} [Group Γ] {g : ℕ} (A B : Fin g → Γ) (i : Fin (g + g)) :
    ∃ x z : Γ, relatorFoxDeriv p A B i = MonoidAlgebra.single x 1 - MonoidAlgebra.single z 1 := by
  unfold relatorFoxDeriv
  generalize finSumFinEquiv.symm i = s
  cases s with
  | inl j => exact ⟨_, _, rfl⟩
  | inr j => exact ⟨_, _, rfl⟩

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem exists_sum_foxRho_eq_on_finite_quotient (hP : ProP p Γ) {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b)
    (N : Subgroup Γ) [N.Normal] (hNo : IsOpen (N : Set Γ)) [Fintype (Γ ⧸ N)]
    (F : Γ ⧸ N → ZMod p) (hF : ∑ u, F u = 0) :
    ∃ φ : Fin (g + g) → (Γ ⧸ N → ZMod p),
      ∑ i, Representation.asAlgebraHom ((rightRegularFunctionRep p (Γ ⧸ N)).comp (QuotientGroup.mk' N))
        (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) (φ i) = F := by
  classical
  set A : Fin g → Γ := fun j => (a j : Γ) with hA
  set B : Fin g → Γ := fun j => (b j : Γ) with hB
  let r' : Representation (ZMod p) Γ (Γ ⧸ N → ZMod p) := (rightRegularFunctionRep p (Γ ⧸ N)).comp (QuotientGroup.mk' N)
  have hr' : ∀ y (ψ : Γ ⧸ N → ZMod p) u, r' y ψ u = ψ (u * QuotientGroup.mk y) := fun _ _ _ => rfl
  have hsm : HasOpenStabilizers p r' := fun ψ => (isLocallyConstant_quotient_mk_of_isOpen N hNo) {u : Γ ⧸ N | rightRegularFunctionRep p (Γ ⧸ N) u ψ = ψ}
  let D : (Fin (g + g) → (Γ ⧸ N → ZMod p)) →ₗ[ZMod p] (Γ ⧸ N → ZMod p) :=
    ∑ i, (r'.asAlgebraHom (relatorFoxDeriv p A B i)).comp (LinearMap.proj i)
  have hD : ∀ φ, D φ = ∑ i, r'.asAlgebraHom (relatorFoxDeriv p A B i) (φ i) := by
    intro φ
    simp [D]
  let sL : (Γ ⧸ N → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun ψ => ∑ u, ψ u
      map_add' := fun ψ ψ' => by simp [Finset.sum_add_distrib]
      map_smul' := fun c ψ => by simp [Finset.mul_sum] }
  have hsr : ∀ y (ψ : Γ ⧸ N → ZMod p), ∑ u, r' y ψ u = ∑ u, ψ u := fun y ψ =>
    Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk y : Γ ⧸ N)) ψ
  have hle : LinearMap.range D ≤ LinearMap.ker sL := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker, hD]
    show ∑ u, (∑ i, r'.asAlgebraHom (relatorFoxDeriv p A B i) (φ i)) u = 0
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨x, z, hxz⟩ := foxRho_eq_single_sub_single p A B i
    rw [hxz, map_sub, Representation.asAlgebraHom_single_one,
      Representation.asAlgebraHom_single_one]
    simp only [LinearMap.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib, hsr, sub_self]
  have hsurj : Function.Surjective sL := fun c => ⟨Pi.single 1 c, by simp [sL]⟩
  have hS1 : Module.finrank (ZMod p) (LinearMap.ker sL) + 1 = Fintype.card (Γ ⧸ N) := by
    have h := LinearMap.finrank_range_add_finrank_ker sL
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at h
    omega
  have hRK := LinearMap.finrank_range_add_finrank_ker D
  rw [Module.finrank_pi_fintype] at hRK
  simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hRK
  have hq : Fintype.card (Γ ⧸ N) = N.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  obtain ⟨g', a', b', hS', hge⟩ := exists_surfSys_open_riemannHurwitz p hP hS N hNo
  have hK : Module.finrank (ZMod p) (LinearMap.ker D) ≤ g' + g' + (Fintype.card (Γ ⧸ N) - 1) := by
    have hc : ∀ φ : LinearMap.ker D, ∃ c : Γ → (Γ ⧸ N → ZMod p), IsLocallyConstant c ∧
        (∀ y z, c (y * z) = c y + r' y (c z)) ∧
        ∀ i, c (surfaceGeneratorList A B i) = (φ : Fin (g + g) → (Γ ⧸ N → ZMod p)) i := by
      intro φ
      exact exists_crossedHom_of_fox_relation p hP hS r' hsm φ (by rw [← hD]; exact φ.2)
    choose c hcl hcc hce using hc
    have hc1 : ∀ φ, c φ 1 = 0 := by
      intro φ
      have h := hcc φ 1 1
      simp only [one_mul, map_one, Module.End.one_apply, left_eq_add] at h
      exact h
    have hmul : ∀ φ, ∀ n ∈ N, ∀ z, c φ (n * z) 1 = c φ n 1 + c φ z 1 := by
      intro φ n hn z
      rw [hcc, Pi.add_apply, hr', one_mul, (QuotientGroup.eq_one_iff n).mpr hn]
    have hmul' : ∀ φ (o y : Γ), c φ (o * y) 1 = c φ o 1 + c φ y (QuotientGroup.mk o) := by
      intro φ o y
      rw [hcc, Pi.add_apply, hr', one_mul]
    let Ψ : LinearMap.ker D → (Fin g' → ZMod p) × (Fin g' → ZMod p) ×
        ({u : Γ ⧸ N | u ≠ 1} → ZMod p) :=
      fun φ => (fun j => c φ (a' j) 1, fun j => c φ (b' j) 1, fun u => c φ (Quotient.out u.1) 1)
    have hinj : Function.Injective Ψ := by
      intro φ φ' he
      simp only [Ψ, Prod.mk.injEq] at he
      obtain ⟨hea, heb, heu⟩ := he
      let χ : LinearMap.ker D → (N →* Multiplicative (ZMod p)) := fun φ =>
        { toFun := fun n => Multiplicative.ofAdd (c φ n 1)
          map_one' := by
            show Multiplicative.ofAdd (c φ 1 1) = 1
            rw [hc1]
            rfl
          map_mul' := fun n m => by
            show Multiplicative.ofAdd (c φ ((n : Γ) * m) 1) = _
            rw [hmul φ n n.2]
            rfl }
      have hχl : ∀ φ, IsLocallyConstant (χ φ) := fun φ =>
        ((hcl φ).comp_continuous continuous_subtype_val).comp
          (fun v : Γ ⧸ N → ZMod p => Multiplicative.ofAdd (v 1))
      have hpg : IsPGroup p (Multiplicative (ZMod p)) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
      obtain ⟨t, -, hu⟩ := hS'.2.2 (Multiplicative (ZMod p)) hpg (fun j => χ φ (a' j))
        (fun j => χ φ (b' j)) (by rw [prod_commutator_map (χ φ) a' b', hS'.2.1, map_one])
      have e1 := hu (χ φ) ⟨hχl φ, fun _ => rfl, fun _ => rfl⟩
      have e2 := hu (χ φ') ⟨hχl φ', fun j => by
        show Multiplicative.ofAdd (c φ' (a' j) 1) = Multiplicative.ofAdd (c φ (a' j) 1)
        rw [congrFun hea j], fun j => by
        show Multiplicative.ofAdd (c φ' (b' j) 1) = Multiplicative.ofAdd (c φ (b' j) 1)
        rw [congrFun heb j]⟩
      have hN : ∀ n ∈ N, c φ n 1 = c φ' n 1 := fun n hn => by
        have h : Multiplicative.ofAdd (c φ n 1) = Multiplicative.ofAdd (c φ' n 1) :=
          DFunLike.congr_fun (e1.trans e2.symm) ⟨n, hn⟩
        exact Multiplicative.ofAdd.injective h
      have hall : ∀ y, c φ y 1 = c φ' y 1 := by
        intro y
        set o := Quotient.out (QuotientGroup.mk y : Γ ⧸ N) with ho_def
        have ho : (QuotientGroup.mk o : Γ ⧸ N) = QuotientGroup.mk y := QuotientGroup.out_eq' _
        have hyo : y * o⁻¹ ∈ N := by
          have h1 : o⁻¹ * y ∈ N := QuotientGroup.eq.mp ho
          have h2 := (inferInstance : N.Normal).conj_mem _ h1 o
          simpa [mul_assoc] using h2
        have key : ∀ ψ, c ψ y 1 = c ψ (y * o⁻¹) 1 + c ψ o 1 := fun ψ => by
          have h := hmul ψ _ hyo o
          rwa [inv_mul_cancel_right] at h
        rw [key φ, key φ', hN _ hyo]
        congr 1
        by_cases h1 : (QuotientGroup.mk y : Γ ⧸ N) = 1
        · have hoN : o ∈ N := by rw [← QuotientGroup.eq_one_iff, ho, h1]
          exact hN o hoN
        · exact congrFun heu ⟨QuotientGroup.mk y, h1⟩
      have hcall : c φ = c φ' := by
        funext y u
        have h1 := hmul' φ (Quotient.out u) y
        have h2 := hmul' φ' (Quotient.out u) y
        rw [QuotientGroup.out_eq'] at h1 h2
        have e3 : c φ y u = c φ (Quotient.out u * y) 1 - c φ (Quotient.out u) 1 := by
          rw [h1]; ring
        rw [e3, hall, hall, h2]
        ring
      apply Subtype.ext
      funext i
      rw [← hce φ i, ← hce φ' i, hcall]
    have hcard := Nat.card_le_card_of_injective Ψ hinj
    haveI : Fintype (LinearMap.ker D) := Fintype.ofFinite _
    have h1 : Nat.card (LinearMap.ker D) = p ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h2 : Nat.card ((Fin g' → ZMod p) × (Fin g' → ZMod p) × ({u : Γ ⧸ N | u ≠ 1} → ZMod p)) =
        p ^ (g' + g' + (Fintype.card (Γ ⧸ N) - 1)) := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      rw [Nat.card_eq_fintype_card (α := ↥{u : Γ ⧸ N | u ≠ 1}), Set.card_ne_eq, pow_add, pow_add, mul_assoc]
    rw [h1, h2] at hcard
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard
  have hge' : g' + Fintype.card (Γ ⧸ N) = 1 + Fintype.card (Γ ⧸ N) * g := by rw [hq]; exact hge
  have hfin : Module.finrank (ZMod p) (LinearMap.ker sL) ≤
      Module.finrank (ZMod p) (LinearMap.range D) := by
    have e : (g + g) * Fintype.card (Γ ⧸ N) =
        Fintype.card (Γ ⧸ N) * g + Fintype.card (Γ ⧸ N) * g := by ring
    rw [e] at hRK
    generalize Fintype.card (Γ ⧸ N) * g = t at hRK hge'
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle hfin
  have hFm : F ∈ LinearMap.ker sL := LinearMap.mem_ker.mpr hF
  rw [← heq] at hFm
  obtain ⟨φ, hφ⟩ := hFm
  exact ⟨φ, by rw [← hD]; exact hφ⟩
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
