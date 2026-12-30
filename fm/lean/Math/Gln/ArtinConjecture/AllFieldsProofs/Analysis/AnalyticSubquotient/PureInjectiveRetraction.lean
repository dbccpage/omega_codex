import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.CompatibleRetractions
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.ProjectiveLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction

theorem free_of_flat_of_isNilpotent {A W : Type} [CommRing A] [IsLocalRing A] (h : IsNilpotent (IsLocalRing.maximalIdeal A))
    [AddCommGroup W] [Module A W] [Module.Flat A W] : Module.Free A W := by
  classical
  have nak : ∀ N : Submodule A W,
      (⊤ : Submodule A W) ≤ N ⊔ (IsLocalRing.maximalIdeal A) • ⊤ → N = ⊤ := by
    intro N hN
    obtain ⟨n, hn⟩ := h
    have key : ∀ m : ℕ, (⊤ : Submodule A W) ≤ N ⊔ (IsLocalRing.maximalIdeal A) ^ m • ⊤ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc (⊤ : Submodule A W) ≤ N ⊔ (IsLocalRing.maximalIdeal A) ^ m • ⊤ := ih
          _ ≤ N ⊔ (IsLocalRing.maximalIdeal A) ^ m • (N ⊔ (IsLocalRing.maximalIdeal A) • ⊤) :=
              sup_le_sup_left (Submodule.smul_mono le_rfl hN) _
          _ = N ⊔ ((IsLocalRing.maximalIdeal A) ^ m • N ⊔
                (IsLocalRing.maximalIdeal A) ^ (m + 1) • ⊤) := by
              rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
          _ ≤ N ⊔ (IsLocalRing.maximalIdeal A) ^ (m + 1) • ⊤ := by
              rw [← sup_assoc]; exact sup_le_sup_right (sup_le le_rfl Submodule.smul_le_right) _
    have := key n
    rw [hn] at this
    simpa using this
  let mk : W →ₗ[A] TensorProduct A (IsLocalRing.ResidueField A) W :=
    TensorProduct.mk A (IsLocalRing.ResidueField A) W 1
  let B := Module.Basis.ofVectorSpace (IsLocalRing.ResidueField A)
    (TensorProduct A (IsLocalRing.ResidueField A) W)
  have hmk : Function.Surjective mk :=
    TensorProduct.mk_surjective A W (IsLocalRing.ResidueField A) Ideal.Quotient.mk_surjective
  choose v hv using fun i => hmk (B i)
  have hli : LinearIndependent A v := by
    apply Module.IsLocalRing.linearIndependent_of_flat v
    have : (TensorProduct.mk A (IsLocalRing.ResidueField A) W 1 ∘ v) = B := funext hv
    rw [this]; exact B.linearIndependent
  have hsp : Submodule.span A (Set.range v) = ⊤ := by
    apply nak
    have hmap : (Submodule.span A (Set.range v)).map mk = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, ← Submodule.restrictScalars_span A
        (IsLocalRing.ResidueField A) Ideal.Quotient.mk_surjective,
        Submodule.restrictScalars_eq_top_iff]
      have : (mk ∘ v) = B := funext hv
      rw [this, B.span_eq]
    intro w _
    have hw : mk w ∈ (Submodule.span A (Set.range v)).map mk := by rw [hmap]; trivial
    obtain ⟨p, hp, hpw⟩ := hw
    have hker : w - p ∈ LinearMap.ker mk := by
      rw [LinearMap.mem_ker, map_sub, hpw, sub_self]
    have hker' : w - p ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A W) := by
      have := LinearMap.ker_tensorProductMk (I := IsLocalRing.maximalIdeal A) (Q := W)
      exact this ▸ hker
    have : w = p + (w - p) := by abel
    rw [this]
    exact Submodule.add_mem_sup hp hker'
  exact Module.Free.of_basis (Module.Basis.mk hli (by rw [hsp]))

theorem exists_extend_of_sat {O V W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a : O)
    [AddCommGroup V] [Module O V] [AddCommGroup W] [Module O W] (tf : ∀ w : W, a • w = 0 → w = 0)
    [IsAdicComplete (Ideal.span {a}) W] {M : Submodule O V} (sat : ∀ v, a • v ∈ M → v ∈ M) (Z : M →ₗ[O] W) :
    ∃ Z' : V →ₗ[O] W, ∀ t : M, Z' t = Z t := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact ⟨0, fun t => Subsingleton.elim _ _⟩
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (tf w (zero_smul _ _))
  have hu : ¬ IsUnit a := by
    intro h
    exact not_subsingleton W (SubAlgExt.subsingleton_of_isUnit (W := W) h)
  have sat' := SubAlgExt.sat_pow sat
  have hflat : Module.Flat O (V ⧸ M) := SubAlgExt.flat_quot ha hu sat
  have proj : ∀ n : ℕ, Module.Projective (O ⧸ Ideal.span {a ^ (n + 1)})
      (TensorProduct O (O ⧸ Ideal.span {a ^ (n + 1)}) (V ⧸ M)) := by
    intro n
    have hnu : ¬ IsUnit (a ^ (n + 1)) := by
      rwa [isUnit_pow_iff (Nat.succ_ne_zero n)]
    have := SubAlgExt.isLocalRing_quot hnu
    have : Module.Free (O ⧸ Ideal.span {a ^ (n + 1)})
        (TensorProduct O (O ⧸ Ideal.span {a ^ (n + 1)}) (V ⧸ M)) :=
      free_of_flat_of_isNilpotent (SubAlgExt.isNilpotent_maximalIdeal_quot (pow_ne_zero _ ha))
    infer_instance
  have killed : ∀ n k : ℕ, k ≤ n + 1 →
      ∀ y : W ⧸ (Ideal.span {a} ^ k • ⊤ : Submodule O W), a ^ (n + 1) • y = 0 := by
    intro n k hk y
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) (n + 1))
  have fmk : ∀ {m n : ℕ} (h : m ≤ n) (w : W),
      Submodule.factorPow (Ideal.span {a}) W h (Submodule.Quotient.mk w) = Submodule.Quotient.mk w :=
    fun h w => Submodule.factor_mk _ w
  have step : ∀ (n : ℕ) (g : V →ₗ[O] W ⧸ (Ideal.span {a} ^ n • ⊤ : Submodule O W)),
      (∀ m : M, g m = Submodule.Quotient.mk (Z m)) →
      ∃ g' : V →ₗ[O] W ⧸ (Ideal.span {a} ^ (n + 1) • ⊤ : Submodule O W),
        (∀ m : M, g' m = Submodule.Quotient.mk (Z m)) ∧
        Submodule.factorPow (Ideal.span {a}) W (Nat.le_succ n) ∘ₗ g' = g := by
    intro n g hg
    have := proj n
    obtain ⟨e, he⟩ := SubAlgExt.exists_extend_mod (a ^ (n + 1)) (sat' (n + 1)) (killed n (n + 1) le_rfl)
      ((Ideal.span {a} ^ (n + 1) • ⊤ : Submodule O W).mkQ ∘ₗ Z)
    let d := Submodule.factorPow (Ideal.span {a}) W (Nat.le_succ n) ∘ₗ e - g
    have hd : M ≤ LinearMap.ker d := by
      intro v hv
      rw [LinearMap.mem_ker]
      have h1 := he ⟨v, hv⟩
      have h2 := hg ⟨v, hv⟩
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at h1
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, h1, h2, fmk, sub_self]
    have hsurj : Function.Surjective (Submodule.factorPow (Ideal.span {a}) W (Nat.le_succ n)) :=
      Submodule.factor_surjective _
    obtain ⟨h, hh⟩ := SubAlgExt.lift_of_projective (a ^ (n + 1)) (killed n n (Nat.le_succ n))
      (killed n (n + 1) le_rfl) _ hsurj (M.liftQ d hd)
    refine ⟨e - h ∘ₗ M.mkQ, ?_, ?_⟩
    · intro m
      have hm0 : M.mkQ (m : V) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact m.2
      have h1 := he m
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at h1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hm0, map_zero, sub_zero, h1]
    · refine LinearMap.ext fun v => ?_
      have h3 := LinearMap.congr_fun hh (M.mkQ v)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply] at h3
      rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, Submodule.mkQ_apply, h3]
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply]
      abel
  have h0 : ∀ m : M, (0 : V →ₗ[O] W ⧸ (Ideal.span {a} ^ 0 • ⊤ : Submodule O W)) m =
      Submodule.Quotient.mk (Z m) := by
    intro m
    rw [LinearMap.zero_apply, eq_comm, Submodule.Quotient.mk_eq_zero, pow_zero, Ideal.one_eq_top,
      Submodule.top_smul]
    trivial
  choose F hF1 hF2 using step
  let G : ∀ n : ℕ, {g : V →ₗ[O] W ⧸ (Ideal.span {a} ^ n • ⊤ : Submodule O W) //
      ∀ m : M, g m = Submodule.Quotient.mk (Z m)} :=
    fun n => Nat.rec (motive := fun n => {g : V →ₗ[O] W ⧸ (Ideal.span {a} ^ n • ⊤ : Submodule O W) //
        ∀ m : M, g m = Submodule.Quotient.mk (Z m)})
      ⟨0, h0⟩ (fun n g => ⟨F n g.1 g.2, hF1 n g.1 g.2⟩) n
  have hG : ∀ n, Submodule.factorPow (Ideal.span {a}) W (Nat.le_succ n) ∘ₗ (G (n + 1)).1 = (G n).1 :=
    fun n => hF2 n (G n).1 (G n).2
  have hcomp : ∀ {m n : ℕ} (hle : m ≤ n),
      Submodule.factorPow (Ideal.span {a}) W hle ∘ₗ (G n).1 = (G m).1 := by
    intro m n hle
    induction n, hle using Nat.le_induction with
    | base =>
      refine LinearMap.ext fun v => ?_
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ ((G m).1 v)
      rw [LinearMap.comp_apply, ← hw, Submodule.mkQ_apply, fmk]
    | succ n hmn ih =>
      refine LinearMap.ext fun v => ?_
      rw [← ih, ← hG n]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ ((G (n + 1)).1 v)
      simp only [LinearMap.comp_apply, ← hw, Submodule.mkQ_apply, fmk]
  refine ⟨IsAdicComplete.lift (Ideal.span {a}) (fun n => (G n).1) hcomp, fun t => ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})]
  intro n
  rw [SModEq, IsAdicComplete.mk_lift]
  exact (G n).2 t

theorem exists_compatible_retractions {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W] [Module.Flat Λ W]
    {w : W} (h : w ∉ IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W)) :
    ∃ r : ∀ n : ℕ, W →ₗ[Λ] Λ ⧸ (IsLocalRing.maximalIdeal Λ ^ n • ⊤ : Submodule Λ Λ),
      (∀ n, r n w = Submodule.Quotient.mk 1) ∧
      ∀ {m n : ℕ} (hle : m ≤ n), AdicCompletion.transitionMap (IsLocalRing.maximalIdeal Λ) Λ hle ∘ₗ r n = r m := by
  refine SubAlgRet.exists_compatible (fun n => ?_) h
  have : Nontrivial (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.2 fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top (top_le_iff.1 (htop ▸ Ideal.pow_le_self n.succ_ne_zero))
  have : IsLocalRing (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact free_of_flat_of_isNilpotent (SubAlgRet.isNilpotent_maximalIdeal_quotient n)

theorem exists_retraction {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [AddCommGroup W] [Module Λ W] [Module.Flat Λ W] {w : W} (h : w ∉ IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W)) :
    ∃ r : W →ₗ[Λ] Λ, r w = 1 := by
  obtain ⟨r, h1, hc⟩ := exists_compatible_retractions h
  refine ⟨(AdicCompletion.ofLinearEquiv (IsLocalRing.maximalIdeal Λ) Λ).symm.toLinearMap ∘ₗ
    AdicCompletion.lift (IsLocalRing.maximalIdeal Λ) r (fun hle => hc hle), ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine AdicCompletion.ext fun n => ?_
  simp [h1]

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction
