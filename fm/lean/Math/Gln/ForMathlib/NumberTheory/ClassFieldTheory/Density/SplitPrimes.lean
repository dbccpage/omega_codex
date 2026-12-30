import Gln.ForMathlib.GroupTheory.RelIndex
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.Basic
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Basic

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain Filter AlgebraicNumberTheory GroupIndex
open scoped Classical Pointwise IsMulCommutative

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem isArithFrobAt_restrictScalars_iff_of_primeNorm_eq (W : NonzeroPrime M) (τ : Gal(M/L)) (h : primeNorm (W.under (𝓞 L)) = primeNorm (W.under (𝓞 K))) :
    IsArithFrobAt (𝓞 K) (τ.restrictScalars K) W.asIdeal ↔ IsArithFrobAt (𝓞 L) τ W.asIdeal := by
  have e := primeNorm_eq_under_pow_inertiaDeg (K := K) (W.under (𝓞 L))
  have h2 := two_le_primeNorm (W.under (𝓞 K))
  rw [under_under_eq, h] at e
  exact (isArithFrobAt_restrictScalars_iff W τ).trans
    (and_iff_right (pow_right_injective₀ (by linarith) (by linarith) ((pow_one _).trans e)).symm)

theorem orderOf_eq_inertiaDeg_and_unique_of_smul_eq [IsGalois L M] (W : NonzeroPrime M) (hv : Algebra.IsUnramifiedIn (𝓞 M) (W.under (𝓞 L)).asIdeal) (τ : Gal(M/L))
    (hτ : ∀ ρ : Gal(M/L), ρ ∈ Subgroup.zpowers τ) (hs : τ • W.asIdeal = W.asIdeal) :
    orderOf τ = W.asIdeal.inertiaDeg (𝓞 L) ∧ ∀ W' : NonzeroPrime M, W'.under (𝓞 L) = W.under (𝓞 L) → W' = W := by
  obtain ⟨τ', hτ'⟩ := exists_isArithFrobAt (K := L) W
  obtain ⟨h1, h2, h3⟩ := orderOf_eq_inertiaDeg_of_isArithFrobAt W hv τ' hτ'
  have htop : MulAction.stabilizer Gal(M/L) W.asIdeal = ⊤ := by
    rw [eq_top_iff]
    exact fun ρ _ => (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hs)) (hτ ρ)
  have hτtop : Subgroup.zpowers τ = ⊤ := eq_top_iff.2 fun ρ _ => hτ ρ
  have e : orderOf τ' = orderOf τ := by
    rw [← Nat.card_zpowers τ', ← Nat.card_zpowers τ, ← h2, htop, hτtop]
  have eG : orderOf τ' = Nat.card Gal(M/L) := by
    rw [← Nat.card_zpowers τ', ← h2, htop, Subgroup.card_top]
  refine ⟨e ▸ h1, fun W' hW' => ?_⟩
  rw [← eG] at h3
  have hpos : 0 < orderOf τ' := orderOf_pos τ'
  have h1c := Nat.eq_of_mul_eq_mul_left hpos (h3.trans (mul_one _).symm)
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h1c
  exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨W', hW'⟩ ⟨W, rfl⟩)

section
variable [IsGalois K M]

theorem card_isArithFrobAt_mul_orderOf (W₀ : NonzeroPrime M) (hv : Algebra.IsUnramifiedIn (𝓞 M) (W₀.under (𝓞 K)).asIdeal) (σ : Gal(M/K))
    (h₀ : IsArithFrobAt (𝓞 K) σ W₀.asIdeal) :
    Nat.card {W : NonzeroPrime M // W.under (𝓞 K) = W₀.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ W.asIdeal} * orderOf σ
      = Nat.card (Subgroup.centralizer {σ}) := by
  let C := Subgroup.centralizer {σ}
  have hst := (orderOf_eq_inertiaDeg_of_isArithFrobAt W₀ hv σ h₀).2.1
  have hσ : MulAction.stabilizer Gal(M/K) W₀.asIdeal ≤ C := by
    rw [hst, Subgroup.zpowers_le]
    simp [C, Subgroup.mem_centralizer_iff]
  have hs : Nat.card (MulAction.stabilizer C W₀.asIdeal) = orderOf σ := by
    rw [← Nat.card_zpowers σ, ← hst,
      show MulAction.stabilizer C W₀.asIdeal = (MulAction.stabilizer Gal(M/K) W₀.asIdeal).subgroupOf C
        from Subgroup.ext fun _ => Iff.rfl]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hσ).toEquiv
  have mem : ∀ W : {W : NonzeroPrime M // W.under (𝓞 K) = W₀.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ W.asIdeal},
      W.1.asIdeal ∈ MulAction.orbit C W₀.asIdeal := by
    rintro ⟨W, hW, hWF⟩
    obtain ⟨g, rfl⟩ := exists_gal_smul_eq_of_under_eq hW
    have := (h₀.conj g).mul_inv_mem_inertia hWF
    rw [show (g • W₀.asIdeal).inertia Gal(M/K) = ⊥ from (isUnramifiedIn_under_iff_inertia_eq_bot (g • W₀)).1 (hW.symm ▸ hv),
      Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact ⟨⟨g, Subgroup.mem_centralizer_iff.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact this.symm⟩, rfl⟩
  have bij : Function.Bijective fun W => (⟨W.1.asIdeal, mem W⟩ : MulAction.orbit C W₀.asIdeal) := by
    constructor
    · intro a b hab
      exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val hab))
    · rintro ⟨I, ⟨g, hg⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [mul_inv_eq_iff_eq_mul]
        exact (Subgroup.mem_centralizer_iff.1 hg σ rfl).symm
      exact ⟨⟨g • W₀, under_gal_smul g W₀, by simpa only [hc, asIdeal_gal_smul] using h₀.conj g⟩, rfl⟩
  rw [Nat.card_eq_of_bijective _ bij, ← hs, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup C W₀.asIdeal)

theorem card_under_isFrobeniusAbove [IsGalois L M] (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal) (τ : Gal(M/L))
    (hτ : ∀ ρ : Gal(M/L), ρ ∈ Subgroup.zpowers τ) :
    (Nat.card {w : NonzeroPrime L // (w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) ∧ Algebra.IsUnramifiedIn (𝓞 M) w.asIdeal ∧ IsFrobeniusAbove w τ} : ℂ) =
      (((Nat.card (Subgroup.centralizer {τ.restrictScalars K}) : ℝ) / orderOf τ : ℝ) : ℂ) *
        primeIndicator (fun v => Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (τ.restrictScalars K)) v := by
  let σ := τ.restrictScalars K
  let A := {W : NonzeroPrime M // W.under (𝓞 K) = v ∧ IsArithFrobAt (𝓞 K) σ W.asIdeal}
  let B := {w : NonzeroPrime L // (w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) ∧ Algebra.IsUnramifiedIn (𝓞 M) w.asIdeal ∧ IsFrobeniusAbove w τ}
  have key : Nat.card B = Nat.card A := by
    refine (Nat.card_eq_of_bijective (fun W : A => (⟨W.1.under (𝓞 L), ?_⟩ : B)) ⟨?_, ?_⟩).symm
    · obtain ⟨W, rfl, hW⟩ := W
      obtain ⟨hf, hF⟩ := (isArithFrobAt_restrictScalars_iff W τ).1 hW
      exact ⟨⟨under_under_eq W, hf⟩, isUnramifiedIn_under_of_tower K W hv, W, rfl, hF⟩
    · rintro ⟨W, rfl, hW⟩ ⟨W', hW'v, hW'⟩ hab
      have := W.isPrime
      have hs : τ • W.asIdeal = W.asIdeal :=
        (MulAction.mem_stabilizer_iff.1 hW.mem_stabilizer : σ • W.asIdeal = W.asIdeal)
      exact Subtype.ext ((orderOf_eq_inertiaDeg_and_unique_of_smul_eq W (isUnramifiedIn_under_of_tower K W hv) τ hτ hs).2 W' (congrArg Subtype.val hab).symm).symm
    · rintro ⟨w, ⟨hwv, hf⟩, hu, W, hW, hF⟩
      subst hW
      have hWv : W.under (𝓞 K) = v := (under_under_eq W).symm.trans hwv
      exact ⟨⟨W, hWv, (isArithFrobAt_restrictScalars_iff W τ).2 ⟨hf, hF⟩⟩, rfl⟩
  change (Nat.card B : ℂ) = _
  rw [key, primeIndicator_apply]
  split_ifs with hh
  · obtain ⟨-, W₀, hW₀, hF⟩ := hh
    subst hW₀
    have := card_isArithFrobAt_mul_orderOf W₀ hv σ hF
    rw [mul_one, ← this, orderOf_restrictScalars K τ]
    have : (orderOf τ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (orderOf_pos τ).ne'
    push_cast
    field_simp
    rfl
  · have : IsEmpty A := ⟨fun W => hh ⟨hv, W.1, W.2.1, W.2.2⟩⟩
    simp

end

theorem hasBoundedErrorDensity_split [IsGalois K L] : HasBoundedErrorDensity (fun v : NonzeroPrime K => Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) (1 / Module.finrank K L) := by
  have h := HasBoundedErrorDensity.of_card_under_eq K (fun _ : NonzeroPrime L => True) 1 hasBoundedErrorDensity_true
    (fun v => Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) (Module.finrank K L)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') ?_
  · exact h
  filter_upwards [eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := L))] with v hv
  simp only [and_true, primeIndicator_apply]
  split_ifs with hs
  · obtain ⟨-, w₀, hw₀, hF⟩ := hs
    subst hw₀
    obtain ⟨hd, -, hcard⟩ := orderOf_eq_inertiaDeg_of_isArithFrobAt w₀ hv 1 hF
    rw [orderOf_one, one_mul, IsGalois.card_aut_eq_finrank] at hcard
    rw [mul_one, ← hcard]
    push_cast
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun w => ⟨And.left, fun hw => ⟨hw, ?_⟩⟩))
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) w
    obtain ⟨h1, -, h3⟩ := orderOf_eq_inertiaDeg_of_isArithFrobAt w (hw.symm ▸ hv) σ hσ
    rw [hw, hcard, IsGalois.card_aut_eq_finrank] at h3
    exact h1.symm.trans (Nat.eq_of_mul_eq_mul_right Module.finrank_pos (h3.trans (one_mul _).symm))
  · have : IsEmpty {w : NonzeroPrime L // w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1} := by
      refine ⟨fun w => hs ⟨hv, w.1, w.2.1, ?_⟩⟩
      obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) w.1
      have h1 := (orderOf_eq_inertiaDeg_of_isArithFrobAt w.1 (w.2.1.symm ▸ hv) σ hσ).1
      rw [w.2.2, orderOf_eq_one_iff] at h1
      exact h1 ▸ hσ
    simp

theorem closure_isFrobeniusAbove_eq_top [IsGalois K L] (T : Set (NonzeroPrime K)) (hT : T.Finite) :
    Subgroup.closure {σ : Gal(L/K) | ∃ v, v ∉ T ∧ IsFrobeniusAbove v σ} = ⊤ := by
  set S := {σ : Gal(L/K) | ∃ v, v ∉ T ∧ IsFrobeniusAbove v σ} with hS
  set H := Subgroup.closure S with hH
  have hnorm : H.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hle : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      rw [hH, Subgroup.closure_le]
      rintro σ ⟨v, hv, hσ⟩
      exact Subgroup.subset_closure ⟨v, hv, IsFrobeniusAbove.conj v σ g hσ⟩
    exact hle hn
  let F := IntermediateField.fixedField H
  have hF : HasBoundedErrorDensity (fun v : NonzeroPrime K => Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(F/K))) 1 := by
    refine HasBoundedErrorDensity.congr (fun _ => True) _ 1 ?_ hasBoundedErrorDensity_true
    filter_upwards [eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := L)),
      hT.eventually_cofinite_notMem] with v hv hvT
    have hfr := isFrobeniusAbove_frobeniusElement (L := L) v
    have hmem : frobeniusElement L v ∈ H := Subgroup.subset_closure ⟨v, hvT, hfr⟩
    have h1 : (frobeniusElement L v).restrictNormal F = 1 := by
      have : frobeniusElement L v ∈ (AlgEquiv.restrictNormalHom F).ker := by
        rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
        exact hmem
      exact MonoidHom.mem_ker.1 this
    have := IsFrobeniusAbove.restrictNormal (L := F) v (frobeniusElement L v) hfr
    exact iff_of_true trivial ⟨((isUnramifiedIn_tower_iff (L := F) (M := L) v).1 hv).1, h1 ▸ this⟩
  have h1 := HasBoundedErrorDensity.unique _ _ _ hF hasBoundedErrorDensity_split
  have h2 : Module.finrank K F = 1 := by
    have := eq_div_iff (Nat.cast_ne_zero.2 (Module.finrank_pos (R := K) (M := F)).ne' : (Module.finrank K F : ℝ) ≠ 0) |>.1 h1
    rw [one_mul] at this
    exact_mod_cast this
  apply Subgroup.eq_top_of_card_eq
  rw [← IntermediateField.finrank_fixedField_eq_card H, IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank K F L, h2, one_mul]

theorem map_artinMap_coprimeIdeals [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : (coprimeIdeals m).map (artinMap L) = ⊤ := by
  have hT : ({v : NonzeroPrime K | v.asIdeal ∣ m} ∪ {v : NonzeroPrime K | ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}).Finite :=
    (Ideal.finite_factors hm).union finite_setOf_not_isUnramifiedIn
  rw [eq_top_iff, ← closure_isFrobeniusAbove_eq_top _ hT, Subgroup.closure_le]
  rintro σ ⟨v, hv, hσ⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hv
  exact ⟨ofPrime v, ofPrime_mem_coprimeIdeals m v hv.1,
    (artinMap_ofPrime v).trans ((isFrobeniusAbove_iff_frobeniusElement_eq v hv.2 σ).1 hσ)⟩

theorem relIndex_ker_artinMap [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    ((artinMap L).ker ⊓ coprimeIdeals m).relIndex (coprimeIdeals m) = Module.finrank K L := by
  rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_ker, map_artinMap_coprimeIdeals m hm, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

theorem hasBoundedErrorDensity_of_cyclic {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (τ : Gal(M/L)) (hτ : ∀ ρ : Gal(M/L), ρ ∈ Subgroup.zpowers τ)
    (h : HasBoundedErrorDensity (fun w : NonzeroPrime L => Algebra.IsUnramifiedIn (𝓞 M) w.asIdeal ∧ IsFrobeniusAbove w τ) (1 / Module.finrank L M)) :
    HasBoundedErrorDensity (fun v : NonzeroPrime K => Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (τ.restrictScalars K))
      ((Nat.card {ρ : Gal(M/K) // IsConj (τ.restrictScalars K) ρ} : ℝ) / Nat.card Gal(M/K)) := by
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have hord : orderOf τ = Module.finrank L M :=
    (orderOf_eq_card_of_forall_mem_zpowers hτ).trans (IsGalois.card_aut_eq_finrank L M)
  have hC : (0 : ℝ) < Nat.card (Subgroup.centralizer {τ.restrictScalars K}) := Nat.cast_pos.2 Nat.card_pos
  have ho : (0 : ℝ) < orderOf τ := Nat.cast_pos.2 (orderOf_pos τ)
  have h' := HasBoundedErrorDensity.of_card_under_eq K _ _ h (fun v => Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (τ.restrictScalars K))
    ((Nat.card (Subgroup.centralizer {τ.restrictScalars K}) : ℝ) / orderOf τ) (div_pos hC ho).ne' ?_
  · convert h' using 1
    rw [← hord, ← card_isConj_mul_card_centralizer (τ.restrictScalars K)]
    have : (0 : ℝ) < Nat.card {ρ : Gal(M/K) // IsConj (τ.restrictScalars K) ρ} :=
      Nat.cast_pos.2 (@Nat.card_pos _ ⟨⟨_, IsConj.refl _⟩⟩ _)
    push_cast
    field_simp
  · filter_upwards [eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := M))] with v hv
    exact card_under_isFrobeniusAbove v hv τ hτ

end ClassFieldTheory
