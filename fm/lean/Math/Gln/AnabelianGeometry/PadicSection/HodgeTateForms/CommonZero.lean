import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms

namespace Pigeonhole
open Module

variable {K : Type} [Field K]

theorem exists_submodule {C G E : Type} [Field C] [Algebra K C] [Group G] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (α : G →* (C ≃ₐ[K] C)) (C₀ : Submodule K C) [FiniteDimensional K C₀]
    (hC₀ : ∀ x, (∀ σ, α σ x = x) → x ∈ C₀) (χ : G → E) :
    ∃ S : Submodule K C, FiniteDimensional K S ∧ finrank K S ≤ finrank K C₀ * finrank K E ∧
      ∀ (x : C) (φ : E →ₗ[K] C), (∀ σ, α σ x = φ (χ σ)) → x ∈ S := by
  classical
  let _ : MulSemiringAction G C := .compHom C α
  have : SMulCommClass G K C := ⟨fun σ a x => map_smul (α σ) a x⟩
  let F : IntermediateField K C := FixedPoints.intermediateField G
  let S : Submodule F C :=
    { carrier := {x | ∃ φ : E →ₗ[K] C, ∀ σ, α σ x = φ (χ σ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨φ + ψ, by simp [hφ, hψ]⟩
      smul_mem' := fun a x ⟨φ, hφ⟩ => ⟨a.1 • φ, fun σ =>
        (map_mul (α σ) a.1 x).trans (congrArg₂ _ (a.2 σ) (hφ σ))⟩ }
  have hS : Module.rank F S ≤ finrank K E := by
    refine rank_le fun s hs => ?_
    have hind : LinearIndepOn F id (s.image Subtype.val : Set C) := by
      rw [Finset.coe_image]
      exact LinearIndepOn.id_image (hs.map' S.subtype S.ker_subtype)
    have hart := FixedPoints.linearIndependent_smul_of_linearIndependent G C hind
    choose φ hφ using fun x : S => x.2
    let ev : (E →ₗ[K] C) →ₗ[C] G → C :=
      { toFun φ σ := φ (χ σ), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hli : LinearIndependent C fun x : s => φ x := by
      refine .of_comp ev ?_
      convert LinearIndependent.comp hart (fun x : s => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩)
        fun x y h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)) using 1
      exact funext fun x => funext fun σ => (hφ x σ).symm
    simpa [finrank_linearMap_self] using hli.fintype_card_le_finrank
  have : Free F S := .of_divisionRing F S
  have : IsScalarTower K F S := ⟨fun a b x => Subtype.ext (smul_assoc a b x.1)⟩
  have : FiniteDimensional F S := rank_lt_aleph0_iff.1 (hS.trans_lt Cardinal.natCast_lt_aleph0)
  have hF : F.toSubalgebra.toSubmodule ≤ C₀ := fun x hx => hC₀ x hx
  have : FiniteDimensional K F := Submodule.finiteDimensional_of_le hF
  have hfin : FiniteDimensional K S := Module.Finite.trans F S
  refine ⟨S.restrictScalars K, hfin, ?_, fun x φ h => ⟨φ, h⟩⟩
  exact (finrank_mul_finrank K F S).ge.trans
    (Nat.mul_le_mul (Submodule.finrank_mono hF) (finrank_le_of_rank_le hS))

theorem exists_common_zero_of_scalar {C G E U : Type} [Field C] [Algebra K C] [Group G] [Field E]
    [Algebra K E] [FiniteDimensional K E] [AddCommGroup U] [Module K U] [Module E U] [IsScalarTower K E U]
    [FiniteDimensional K U] (α : G →* (C ≃ₐ[K] C)) (C₀ : Submodule K C) [FiniteDimensional K C₀]
    (hC₀ : ∀ x, (∀ σ, α σ x = x) → x ∈ C₀) (χ : G → E) {n : ℕ} (ℓ : Fin n → U →ₗ[K] C)
    (hℓ : ∀ i σ u, ℓ i (χ σ • u) = α σ (ℓ i u)) (h : n * finrank K C₀ < finrank E U) :
    ∃ u ≠ 0, ∀ i, ℓ i u = 0 := by
  obtain ⟨S, _, hS, hmem⟩ := exists_submodule α C₀ hC₀ χ
  let f : U →ₗ[K] Fin n → S := .pi fun i => (ℓ i).codRestrict S fun u =>
    hmem _ (ℓ i ∘ₗ (LinearMap.toSpanSingleton E U u).restrictScalars K) fun σ => (hℓ i σ u).symm
  have hlt : finrank K (Fin n → S) < finrank K U := calc
    _ = n * finrank K S := by simp [finrank_pi_fintype]
    _ ≤ finrank K E * (n * finrank K C₀) := (Nat.mul_le_mul_left n hS).trans_eq (by ring)
    _ < finrank K E * finrank E U := Nat.mul_lt_mul_of_pos_left h finrank_pos
    _ = _ := finrank_mul_finrank K E U
  obtain ⟨u, hu, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (f.ker_ne_bot_of_finrank_lt hlt)
  exact ⟨u, h₀, fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hu) i)⟩

variable {A V : Type} [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V] [Module A V]
  [IsScalarTower K A V] [FiniteDimensional K V] [CharZero K]

theorem exists_isMaximal {c : End K V} (hc : c ≠ 1) (hfin : IsOfFinOrder c)
    (hA : ∀ (a : A) x, c (a • x) = a • c x) :
    ∃ I : Ideal A, I.IsMaximal ∧ ∃ x ∈ Submodule.torsionBySet A V I, c x ≠ x := by
  let d : V →ₗ[A] V := ⟨c.toAddHom, hA⟩ - .id
  have : IsArtinian A V := isArtinian_of_tower K inferInstance
  obtain ⟨N, hN, hle⟩ := (eq_bot_or_exists_atom_le (LinearMap.range d)).resolve_left fun h =>
    hc (LinearMap.ext fun x => sub_eq_zero.1 (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) x))
  have := isSimpleModule_iff_isAtom.2 hN
  obtain ⟨x, hx, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  refine ⟨N.annihilator, IsSimpleModule.annihilator_isMaximal, x,
    (Submodule.mem_torsionBySet_iff _ _).2 fun a => Submodule.mem_annihilator.1 a.2 x hx, fun hfix => ?_⟩
  obtain ⟨y, hy : c y - y = x⟩ := hle hx
  have hpow (m : ℕ) : (c ^ m) y = y + (m : K) • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', End.mul_apply, ih, map_add, map_smul, hfix, eq_add_of_sub_eq hy, Nat.cast_succ]
      module
  obtain ⟨m, hm, h₁⟩ := hfin.exists_pow_eq_one
  simpa [h₁, hm.ne', h₀] using hpow m

theorem exists_subrepresentation [FiniteDimensional K A] {Γ : Type} [Group Γ] (ρ : Representation K Γ V)
    {c : Γ} (hc : ρ c ≠ 1) (hfin : IsOfFinOrder (ρ c)) (hA : ∀ γ (a : A) x, ρ γ (a • x) = a • ρ γ x) :
    ∃ (E U : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : AddCommGroup U)
      (_ : Module K U) (_ : Module E U) (_ : IsScalarTower K E U) (χ : A → E) (ι : U →ₗ[K] V)
      (ρ' : Representation E Γ U), Function.Injective ι ∧ (∀ a u, ι (χ a • u) = a • ι u) ∧
        (∀ γ u, ι (ρ' γ u) = ρ γ (ι u)) ∧ ρ' c ≠ 1 := by
  obtain ⟨I, hI, x, hx, hcx⟩ := exists_isMaximal hc hfin (hA c)
  let U := Submodule.torsionBySet A V I
  let ρ' : Representation (A ⧸ I) Γ U :=
    { toFun γ :=
        { toFun u := ⟨ρ γ u, (Submodule.mem_torsionBySet_iff _ _).2 fun a => by
            rw [← hA, (Submodule.mem_torsionBySet_iff _ _).1 u.2 a, map_zero]⟩
          map_add' u u' := Subtype.ext (map_add (ρ γ) u.1 u'.1)
          map_smul' := by
            rintro ⟨a⟩ u
            exact Subtype.ext (hA γ a u) }
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }
  have hfd : FiniteDimensional K (A ⧸ I) := inferInstance
  have htower : IsScalarTower K (A ⧸ I) U := inferInstance
  exact ⟨A ⧸ I, U, Ideal.Quotient.field I, (inferInstance : Algebra K (A ⧸ I)), hfd, inferInstance,
    inferInstance, (inferInstance : Module (A ⧸ I) U), htower, Ideal.Quotient.mk I,
    U.subtype.restrictScalars K, ρ', Subtype.val_injective, fun _ _ => rfl, fun _ _ => rfl,
    fun h => hcx (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩))⟩

end Pigeonhole

theorem exists_common_zero {K C V G Γ : Type} [Field K] [CharZero K] [Field C] [Algebra K C]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Group Γ] (α : G →* (C ≃ₐ[K] C))
    (C₀ : Submodule K C) [FiniteDimensional K C₀] (hC₀ : ∀ x, (∀ σ, α σ x = x) → x ∈ C₀)
    (τ : Representation K G V) (hτ : ∀ σ σ', Commute (τ σ) (τ σ')) (ρ : Representation K Γ V)
    (hρ : ∀ σ γ, Commute (τ σ) (ρ γ)) {c : Γ} (hc : ρ c ≠ 1) (hfin : IsOfFinOrder (ρ c)) {n : ℕ}
    (ℓ : Fin n → V →ₗ[K] C) (hℓ : ∀ i σ w, ℓ i (τ σ w) = α σ (ℓ i w))
    (large : ∀ (E U : Type) [Field E] [CharZero E] [AddCommGroup U] [Module E U] [FiniteDimensional E U]
      (ρ' : Representation E Γ U), (∀ γ, ρ γ = 1 → ρ' γ = 1) → ρ' c ≠ 1 →
      n * Module.finrank K C₀ < Module.finrank E U) :
    ∃ w ≠ 0, ∀ i, ℓ i w = 0 := by
  let A := Algebra.adjoin K (Set.range τ)
  have hcomm (f : Module.End K V) (h : ∀ σ, Commute (τ σ) f) (a : A) : Commute f a.1 :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (Set.forall_mem_range.2 fun σ => (h σ).symm)
  let _ : CommRing A := { A.toRing with
    mul_comm a b := Subtype.ext (hcomm a (fun σ => hcomm _ (hτ · σ) a) b) }
  obtain ⟨E, U, _, _, _, _, _, _, _, χ, ι, ρ', hι, hχ, hρ', hc'⟩ :=
    Pigeonhole.exists_subrepresentation (A := A) ρ hc hfin fun γ a =>
      LinearMap.congr_fun (hcomm _ (hρ · γ) a).eq
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : FiniteDimensional K U := .of_injective ι hι
  have : FiniteDimensional E U := .right K E U
  obtain ⟨u, h₀, hu⟩ := Pigeonhole.exists_common_zero_of_scalar α C₀ hC₀
    (fun σ => χ ⟨τ σ, Algebra.subset_adjoin ⟨σ, rfl⟩⟩) (fun i => ℓ i ∘ₗ ι)
    (fun i σ u => (congrArg (ℓ i) (hχ _ u)).trans (hℓ i σ (ι u)))
    (large E U ρ' (fun γ h => LinearMap.ext fun u => hι (by simp [hρ', h])) hc')
  exact ⟨ι u, (map_ne_zero_iff ι hι).2 h₀, hu⟩

end MainClauses.AnabelianReciprocity.PadicSection.Forms
