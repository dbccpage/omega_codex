import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Inertia
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Rank
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.CommonZero
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.AxSenTate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)
open Module (finrank)

section LinearAlgebra
variable {K H : Type} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem finrank_comap_le (f : Module.End K H) (N : Submodule K H) :
    finrank K (N.comap f) ≤ finrank K N + finrank K (LinearMap.ker f) := by
  have h := (f.domRestrict (N.comap f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq _ (LinearMap.ker _)] at h
  rw [← h]
  refine add_le_add (Submodule.finrank_mono (Submodule.map_comap_le _ _)) (Submodule.finrank_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem exists_coeff_eq_zero {C G Γ : Type} [CharZero K] [Field C] [Algebra K C] [Group G] [Group Γ]
    (α : G →* (C ≃ₐ[K] C)) (C₀ : Submodule K C) [FiniteDimensional K C₀]
    (hC₀ : ∀ x, (∀ σ, α σ x = x) → x ∈ C₀) (τ : Representation K G H) (ρ : Representation K Γ H)
    (hρ : ∀ σ γ, Commute (τ σ) (ρ γ)) (ω : H →ₗ[K] PowerSeries C)
    (hω : ∀ σ x i, coeff i (ω (τ σ x)) = α σ (coeff i (ω x))) (hker : ∀ γ x, ω x = 0 → ω (ρ γ x) = 0)
    (hτ : ∀ σ σ' x, ω (τ (σ * σ') x - τ (σ' * σ) x) = 0) {c : Γ} (hc : ¬ ∀ x, ω (ρ c x - x) = 0)
    (hfin : ∃ m > 0, ρ (c ^ m) = 1) {n : ℕ} (e : Fin n → ℕ)
    (large : ∀ (E U : Type) [Field E] [CharZero E] [AddCommGroup U] [Module E U] [FiniteDimensional E U]
      (ρ' : Representation E Γ U), (∀ γ, ρ γ = 1 → ρ' γ = 1) → ρ' c ≠ 1 → n * finrank K C₀ < finrank E U) :
    ∃ x, ω x ≠ 0 ∧ ∀ i, coeff (e i) (ω x) = 0 := by
  let N := LinearMap.ker ω
  let τ' := τ.quotient N fun σ x (hx : ω x = 0) => show ω (τ σ x) = 0 by ext; simp [hω, hx]
  let ρ' := ρ.quotient N hker
  have one (γ) (h : ρ γ = 1) : ρ' γ = 1 := by
    ext x
    exact congrArg N.mkQ (LinearMap.congr_fun h x)
  obtain ⟨m, hm, hcm⟩ := hfin
  obtain ⟨w, h₀, hw⟩ := exists_common_zero α C₀ hC₀ τ'
    (fun σ σ' => by
      rw [commute_iff_eq, ← map_mul, ← map_mul]
      ext x
      exact (Submodule.Quotient.eq N).2 (hτ σ σ' x)) ρ'
    (fun σ γ => by
      rw [commute_iff_eq]
      ext x
      exact congrArg N.mkQ (LinearMap.congr_fun (hρ σ γ) x)) (c := c)
    (fun h => hc fun x => (Submodule.Quotient.eq N).1 (LinearMap.congr_fun h (N.mkQ x)))
    (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [← map_pow, one _ hcm]⟩)
    (fun i => (coeff (R := C) (e i)).restrictScalars K ∘ₗ N.liftQ ω le_rfl)
    (by rintro i σ ⟨x⟩; exact hω σ x _)
    fun E U _ _ _ _ _ ρ'' h => large E U ρ'' fun γ hγ => h γ (one γ hγ)
  obtain ⟨x, rfl⟩ := N.mkQ_surjective w
  exact ⟨x, fun h => h₀ ((Submodule.Quotient.mk_eq_zero N).2 h), hw⟩

end LinearAlgebra

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g : ℕ}

structure HasBettiNumbers (Y : X.Cover) (g : ℕ) : Prop where
  rank_eq : Module.rank ℚ_[p] (X.cohomology p (Y ⊔ X.geometric)) = (2 * g : ℕ)
  invariants : ∀ γ ∈ X.geometric.fixingSubgroup, (∀ f ∈ Y, γ f ∈ Y) →
    (∀ i : ℕ, 0 < i → i < 5 → γ ^ i ∉ Y.fixingSubgroup) →
    ∀ N : Submodule ℚ_[p] (X.cohomology p (Y ⊔ X.geometric)), (∀ c ∈ N, conjugation X γ c.1 = c.1) →
      5 * finrank ℚ_[p] N ≤ 2 * g + 8

variable {Γ : Subgroup X.Galois} {γ c : Γ} (hY : IsHeisenbergCover X Y v g Γ γ c)

def IsHeisenbergCover.action : Representation ℚ_[p] Γ (X.cohomology p (Y ⊔ X.geometric)) :=
  (twistedAction Y).comp (Γ.subtype.codRestrict (preserving Y) fun σ => hY.apply_mem _ σ.2)

variable (hB : HasBettiNumbers Y g) (hP : PRankAtMost X Y v g) {D : ResidueDisc Y v z} {t : X.Ω}
  {ω : X.cohomology p (Y ⊔ X.geometric) →ₗ[ℚ_[p]] PowerSeries ℂ_[p]}
include hY hB hP

theorem IsHodgeTateMap.not_forall_eq_zero (hω : IsHodgeTateMap D g t ω) :
    ¬ ∀ x, ω ((hY.action γ - 1) ((hY.action c - 1) x)) = 0 := by
  intro h
  have := Module.finite_of_rank_eq_nat hB.rank_eq
  have inv (σ : Γ) (ho : ∀ i : ℕ, 0 < i → i < 5 → σ.1 ^ i ∉ Y.fixingSubgroup) :
      5 * finrank ℚ_[p] (LinearMap.ker (hY.action σ - 1)) ≤ 2 * g + 8 := by
    refine hB.invariants _ (hY.le σ.2) (hY.apply_mem _ σ.2) ho _ fun x hx => ?_
    have e : cyclotomic X σ.1 • conjugation X σ.1 x.1 - x.1 = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    rwa [cyclotomic_of_mem_geometric (hY.le σ.2), one_smul, sub_eq_zero] at e
  have hker : finrank ℚ_[p] (LinearMap.ker ω) ≤ g := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine finrank_le_genus hP D (Submodule.map_subtype_le _ _) ?_
    rintro _ ⟨x, hx, rfl⟩ hi
    exact (hω.eq_zero_iff x hi).1 hx
  have h₁ := finrank_comap_le (hY.action γ - 1) (LinearMap.ker ω)
  have h₂ := finrank_comap_le (hY.action c - 1) ((LinearMap.ker ω).comap (hY.action γ - 1))
  rw [show ((LinearMap.ker ω).comap (hY.action γ - 1)).comap (hY.action c - 1) = ⊤ from
    Submodule.eq_top_iff'.2 h, finrank_top, Module.finrank_eq_of_rank_eq hB.rank_eq] at h₂
  have := inv γ fun i h h' => (hY.order_ge i h h').1
  have := inv c fun i h h' => (hY.order_ge i h h').2
  have := hY.genus_gt
  omega

variable (hC : CartierStep) (hD : HasResidueDiscs Y v) (hz : X.IsRational Y z)
include hC hD hz

theorem IsHodgeTateMap.exists_coeff_eq_zero (hω : IsHodgeTateMap D g t ω) :
    ∃ x, ω x ≠ 0 ∧ ∀ i ≤ Nat.log p (2 * g), coeff (p ^ i - 1) (ω x) = 0 := by
  have := Module.finite_of_rank_eq_nat hB.rank_eq
  have := D.isEtale.finite
  obtain ⟨C₀, _, hdim, hC₀⟩ := exists_submodule_fixed D.isEtale hz
  let G := Y.fixingSubgroup ⊓ MulAction.stabilizer X.Galois z
  let ι : G →* preserving Y := G.subtype.codRestrict _ fun σ => mem_preserving σ.2.1
  have hρ (σ : G) (δ : Γ) : Commute (twistedAction Y (ι σ)) (hY.action δ) :=
    commute_twistedAction (hY.le δ.2) fun f hf =>
      (apply_eq_of_fixing σ.2.1 (hY.apply_mem _ δ.2 f hf)).trans
        (congrArg δ.1 (apply_eq_of_fixing σ.2.1 hf).symm)
  have new {T : Module.End ℚ_[p] (X.cohomology p (Y ⊔ X.geometric))} (h : Commute T (hY.action γ)) (x) :
      (ω ∘ₗ (hY.action γ - 1)) (T x) = ω (T ((hY.action γ - 1) x)) :=
    congrArg ω (LinearMap.congr_fun (h.sub_right (.one_right T)) x).symm
  have one (δ : Γ) (h : δ.1 ∈ Y.fixingSubgroup) : hY.action δ = 1 := twistedAction_eq_one h (hY.le δ.2)
  obtain ⟨m, hm, -, hcm⟩ := Y.fixingSubgroup.exists_pow_mem_of_index_ne_zero
    (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne') c.1
  obtain ⟨x, h₀, hx⟩ := Forms.exists_coeff_eq_zero ((complexAction X).comp G.subtype) C₀
    (fun x h => hC₀ x fun σ h₁ h₂ => h ⟨σ, h₁, h₂⟩) ((twistedAction Y).comp ι) hY.action hρ
    (ω ∘ₗ (hY.action γ - 1))
    (fun σ x i => (congrArg (coeff i) (new (hρ σ γ) x)).trans (hω.equivariant σ.1 σ.2.1 σ.2.2 _ _ rfl i))
    (fun δ x h => (new (commute_twistedAction (hY.le γ.2) (hY.central _ δ.2)) x).trans
      (hω.twistedAction_eq_zero hY.good _ h))
    (fun σ σ' => hω.new_comm hC hY hD (σ := ι σ) (τ := ι σ') σ.2.1 σ'.2.1) (c := c)
    (hω.not_forall_eq_zero hY hB hP) ⟨m, hm, one _ hcm⟩ (fun i : Fin (Nat.log p (2 * g) + 1) => p ^ i.1 - 1)
    fun E U _ _ _ _ _ ρ h hc =>
      (Nat.mul_le_mul_left _ hdim).trans_lt (hY.large E U ρ (fun δ hδ => h δ (one δ hδ)) hc)
  exact ⟨_, h₀, fun i hi => hx ⟨i, Nat.lt_succ_of_le hi⟩⟩

theorem IsHeisenbergCover.exists_form (hZ : ZerosStep) : ∃ t ∈ (⊥ : X.Cover), IsParameter z t ∧
    ∃ (P : PowerSeries ℂ_[p]) (n : ℕ), IsLogarithmicLimit z t P ∧ P.order = n ∧ ∀ i, n + 1 ≠ p ^ i := by
  obtain ⟨D⟩ := hD.nonempty z hz.isPlace
  obtain ⟨t, hF, ht, ω, hω⟩ := exists_isHodgeTateMap hZ hY.good hD D
  obtain ⟨x, h₀, hx⟩ := hω.exists_coeff_eq_zero hY hB hP hC hD hz
  obtain ⟨a, ha, h⟩ := exists_smul_integral x
  have h₁ : ω (a • x) ≠ 0 := by rwa [ω.map_smul, smul_ne_zero_iff_right ha]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (mt PowerSeries.order_eq_top.1 h₁)
  refine ⟨t, hF, ht, _, n, hω.limit _ h, hn.symm, fun i hi => ?_⟩
  obtain ⟨hlead, hlow⟩ := PowerSeries.order_eq_nat.1 hn.symm
  have hg : n < 2 * g - 1 := not_le.1 fun hg =>
    h₁ (hω.eq_zero_of_coeff _ fun j hj => hlow j (hj.trans_le hg))
  have hcoeff := hx i (Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt (by omega))
  rw [← hi, Nat.add_sub_cancel] at hcoeff
  exact hlead (by rw [ω.map_smul, PowerSeries.coeff_smul, hcoeff, smul_zero])

end MainClauses.AnabelianReciprocity.PadicSection.Forms
