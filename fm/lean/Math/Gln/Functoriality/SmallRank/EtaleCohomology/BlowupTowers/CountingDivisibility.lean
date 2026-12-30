import Mathlib.GroupTheory.Coset.Card
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Data.Set.Card
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.ProetalePresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ClopenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteAlgebraLocalDecomposition
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.StalkVanishingComposition
section
noncomputable section
namespace EtaleDuality
namespace FiniteSetCountingDivisibility

variable {Γ T W : Type} [Group Γ] [Finite Γ] (act : Γ → T → T)
  (h_mul : ∀ a b c, act (a * b) c = act a (act b c)) (h_one : ∀ c, act 1 c = c)
  (h_st : ∀ c c', ∃! γ, act γ c = c')

omit [Group Γ] in
include h_st in
theorem finite_T (c₀ : T) : Finite T :=
  Finite.of_surjective (fun γ => act γ c₀) fun c => (h_st c₀ c).exists

omit [Finite Γ] in
include h_mul h_one in
theorem act_bij (a : Γ) : Function.Bijective (act a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨act a⁻¹, fun c => ?_, fun c => ?_⟩
  · rw [← h_mul, inv_mul_cancel, h_one]
  · rw [← h_mul, mul_inv_cancel, h_one]

theorem exists_least (𝓔 : Set (Set T)) [Finite T] (h_inter : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ∩ E' ∈ 𝓔) (c₀ : T)
    (D : Set T) (hD : D ∈ 𝓔) (hc : c₀ ∈ D) : ∃ M ∈ 𝓔, c₀ ∈ M ∧ ∀ E ∈ 𝓔, c₀ ∈ E → M ⊆ E := by
  classical
  have hex : ∃ n, ∃ E ∈ 𝓔, c₀ ∈ E ∧ E.ncard = n := ⟨_, D, hD, hc, rfl⟩
  obtain ⟨M, hM, hcM, hn⟩ := Nat.find_spec hex
  refine ⟨M, hM, hcM, fun E hE hcE => ?_⟩
  have h1 := Nat.find_min' hex ⟨M ∩ E, h_inter M hM E hE, ⟨hcM, hcE⟩, rfl⟩
  have h2 : M ∩ E = M := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hn ▸ h1) (Set.toFinite M)
  intro x hx; rw [← h2] at hx; exact hx.2

include h_mul h_one h_st in
theorem core (𝓔 : Set (Set T)) (h_inter : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ∩ E' ∈ 𝓔)
    (h_tr : ∀ E ∈ 𝓔, ∀ γ, act γ ⁻¹' E ∈ 𝓔) (π : T → W) (Fs : Set W) (hD : π ⁻¹' Fs ∈ 𝓔) (c₀ : T)
    (hc₀ : π c₀ ∈ Fs) (hdeg : ∀ E ∈ 𝓔, E ⊆ π ⁻¹' Fs → ∀ w ∈ Fs, ∀ w' ∈ Fs,
      Nat.card {c // c ∈ E ∧ π c = w} = Nat.card {c // c ∈ E ∧ π c = w'}) :
    Nat.card Fs ∣ Nat.card Γ := by
  classical
  have := finite_T act h_st c₀
  obtain ⟨M, hM, hcM, hmin⟩ := exists_least 𝓔 h_inter c₀ _ hD hc₀
  have hMD : M ⊆ π ⁻¹' Fs := hmin _ hD hc₀
  have hstab : ∀ a, act a c₀ ∈ M → ∀ c ∈ M, act a c ∈ M := fun a ha c hc =>
    hmin _ (h_tr M hM a) ha hc
  have hpre : ∀ a, act a c₀ ∈ M → act a ⁻¹' M = M := by
    intro a ha
    have hb := act_bij act h_mul h_one a
    refine (Set.eq_of_subset_of_ncard_le (fun c hc => hstab a ha c hc) ?_ (Set.toFinite _)).symm
    exact (Set.ncard_preimage_of_injective_subset_range hb.1 (by rw [hb.2.range_eq]; exact Set.subset_univ _)).le
  let K : Subgroup Γ :=
    { carrier := {a | act a c₀ ∈ M}
      one_mem' := by simp only [Set.mem_ofPred_eq, h_one]; exact hcM
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, h_mul] at *; exact hstab a ha _ hb
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        have : act a (act a⁻¹ c₀) ∈ M := by rw [← h_mul, mul_inv_cancel, h_one]; exact hcM
        rw [← hpre a ha]; exact this }
  have hKM : Nat.card K = Nat.card M := Nat.card_congr (Equiv.ofBijective
    (fun a : K => (⟨act a c₀, a.2⟩ : M))
    ⟨fun a b h => Subtype.ext ((h_st c₀ _).unique rfl (congrArg Subtype.val h).symm),
      fun c => by
        obtain ⟨a, ha, -⟩ := h_st c₀ c.1
        exact ⟨⟨a, show act a c₀ ∈ M from ha ▸ c.2⟩, Subtype.ext ha⟩⟩)
  have hKΓ : Nat.card K ∣ Nat.card Γ := Subgroup.card_subgroup_dvd_card K
  set e := Nat.card {c // c ∈ M ∧ π c = π c₀} with he
  have exists_place_above₆ : ∀ w ∈ Fs, Nat.card {c // c ∈ M ∧ π c = w} = e := fun w hw => hdeg M hM hMD w hw _ hc₀
  have he1 : 0 < e := Nat.card_pos_iff.mpr ⟨⟨⟨c₀, hcM, rfl⟩⟩, inferInstance⟩
  have hne : ∀ w : Fs, Nonempty {c // c ∈ M ∧ π c = w} := fun w =>
    (Nat.card_pos_iff.mp ((exists_place_above₆ w w.2).symm ▸ he1)).1
  have : Finite Fs := Finite.of_injective (fun w : Fs => (Classical.choice (hne w)).1) (fun w w' h => by
    have h1 := (Classical.choice (hne w)).2.2
    have h2 := (Classical.choice (hne w')).2.2
    exact Subtype.ext (h1.symm.trans ((congrArg π h).trans h2)))
  have := Fintype.ofFinite Fs
  let g : M → Fs := fun c => ⟨π c.1, hMD c.2⟩
  have hsig : Nat.card M = ∑ w : Fs, Nat.card {c : M // g c = w} := by
    rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv g).symm
  have hterm : ∀ w : Fs, Nat.card {c : M // g c = w} = e := fun w => by
    rw [← exists_place_above₆ w.1 w.2]
    exact Nat.card_congr
      { toFun := fun c => ⟨c.1.1, c.1.2, congrArg Subtype.val c.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
  have hcount : Nat.card M = Nat.card Fs * e := by
    rw [hsig, Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact (Dvd.intro e hcount.symm).trans (hKM ▸ hKΓ)
end FiniteSetCountingDivisibility
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
def IsStrictLocalizationAt {κ : Type} [Field κ] {A : Type} [CommRing A] (x : A →+* κ) (R : Type) [CommRing R] [IsLocalRing R] (s : A →+* R)
    (r : IsLocalRing.ResidueField R →+* κ) : Prop :=
  SH R ∧ IsProEt (specMapOfRingHom₂ s) ∧ (r.comp (IsLocalRing.residue R)).comp s = x
def StrictLocalizationExistsUnique : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃A : Type⦄ [CommRing A] (x : A →+* κ),
  (∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (s : A →+* R) (r : IsLocalRing.ResidueField R →+* κ), IsStrictLocalizationAt x R s r) ∧
  ∀ ⦃R R' : Type⦄ [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (s : A →+* R) (s' : A →+* R') (r r'),
    IsStrictLocalizationAt x R s r → IsStrictLocalizationAt x R' s' r' →
    ∃ θ : R ≃+* R', θ.toRingHom.comp s = s' ∧ (r'.comp (IsLocalRing.residue R')).comp θ.toRingHom = r.comp (IsLocalRing.residue R)
def StrictLocalizationEtale : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃A B : Type⦄ [CommRing A] [CommRing B] (p : A →+* B), p.Etale →
  ∀ (x : B →+* κ) ⦃R : Type⦄ [CommRing R] [IsLocalRing R] (s : B →+* R) (r), IsStrictLocalizationAt x R s r → IsStrictLocalizationAt (x.comp p) R (s.comp p) r
def StDepth : Prop := (∀ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] (I : Ideal R) (a₁ a₂ : R), a₁ ∈ I → a₂ ∈ I →
    IsSMulRegular R a₁ → IsSMulRegular (R ⧸ Ideal.span {a₁}) a₂ →
    ∀ W : (Sp R).Opens, (W : Set (Sp R)) = (PrimeSpectrum.zeroLocus (I : Set R))ᶜ →
    ∀ e : Γ(Sp R, W), IsIdempotentElem e → e = 0 ∨ e = 1) ∧
  (∀ ⦃A R : Type⦄ [CommRing A] [CommRing R] (s : A →+* R), IsProEt (specMapOfRingHom₂ s) → s.Flat) ∧
  (∀ ⦃A R : Type⦄ [CommRing A] [CommRing R] [Algebra A R] [Module.Flat A R] (a₁ a₂ : A), IsSMulRegular A a₁ →
    IsSMulRegular (A ⧸ Ideal.span {a₁}) a₂ → IsSMulRegular R (algebraMap A R a₁) ∧
    IsSMulRegular (R ⧸ Ideal.span {algebraMap A R a₁}) (algebraMap A R a₂))
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TensorProduct
noncomputable section
namespace EtaleDuality
namespace EtaleHenselLifting

theorem spm_comp_spm₂ {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] (f : X →+* Y) (g : Y →+* Z) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  rw [← Spec.map_comp]
  rfl

theorem specMap_injective₉ {X Y : Type} [CommRing X] [CommRing Y] {f g : X →+* Y} (h : specMapOfRingHom₂ f = specMapOfRingHom₂ g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_specMap_eq₂ {X Y : Type} [CommRing X] [CommRing Y] (l : Sp Y ⟶ Sp X) : ∃ f : X →+* Y, specMapOfRingHom₂ f = l :=
  ⟨(Spec.preimage l).hom, by
    change Spec.map (CommRingCat.ofHom (Spec.preimage l).hom) = l
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩

theorem etale_hom_eq {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [IsLocalRing L]
    (g : A →+* B) (hg : g.Etale) (φ₁ φ₂ : B →+* L) (h : φ₁.comp g = φ₂.comp g)
    (hr : (IsLocalRing.residue L).comp φ₁ = (IsLocalRing.residue L).comp φ₂) : φ₁ = φ₂ := by
  let _ := g.toAlgebra
  let _ := (φ₁.comp g).toAlgebra
  have : Algebra.Etale A B := hg
  let f₁ : B →ₐ[A] L := { φ₁ with commutes' := fun a => rfl }
  let f₂ : B →ₐ[A] L := { φ₂ with commutes' := fun a => (RingHom.congr_fun h a).symm }
  obtain ⟨t, ht2, ht1⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified A B)
  let Φ : B ⊗[A] B →ₐ[A] L := Algebra.TensorProduct.productMap f₁ f₂
  have hres : ∀ u : B ⊗[A] B, IsLocalRing.residue L (Φ u) =
      IsLocalRing.residue L (φ₁ (Algebra.TensorProduct.lmul' A u)) := by
    intro u
    induction u with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have e : IsLocalRing.residue L (φ₂ b) = IsLocalRing.residue L (φ₁ b) :=
        (RingHom.congr_fun hr b).symm
      simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul]
      change IsLocalRing.residue L (φ₁ a) * IsLocalRing.residue L (φ₂ b) = _
      rw [e]
  have hu : IsUnit (Φ t) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hres, ht1]
    simp
  ext b
  have e := congrArg Φ (ht2 b)
  simp only [map_mul, map_sub, map_zero, Φ, Algebra.TensorProduct.productMap_apply_tmul, map_one,
    one_mul, mul_one] at e
  have e' := hu.mul_left_eq_zero.mp e
  exact (sub_eq_zero.mp e').symm

theorem etale_lift {κ A B L : Type} [Field κ] [CommRing A] [CommRing B] [CommRing L]
    [HenselianLocalRing L] [IsSepClosed (IsLocalRing.ResidueField L)]
    (g : A →+* B) (hg : g.Etale) (a : A →+* L) (r : IsLocalRing.ResidueField L →+* κ) (y : B →+* κ)
    (hy : y.comp g = (r.comp (IsLocalRing.residue L)).comp a) :
    ∃ φ : B →+* L, φ.comp g = a ∧ (r.comp (IsLocalRing.residue L)).comp φ = y := by
  let _ := g.toAlgebra
  let _ := a.toAlgebra
  let _ := (y.comp g).toAlgebra
  have : Algebra.Etale A B := hg
  let u : L →ₐ[A] κ := { r.comp (IsLocalRing.residue L) with
    commutes' := fun c => (RingHom.congr_fun hy c).symm }
  let v : B →ₐ[A] κ := { y with commutes' := fun c => rfl }
  let w : L ⊗[A] B →ₐ[A] κ := Algebra.TensorProduct.productMap u v
  let ι : L →+* L ⊗[A] B := algebraMap L (L ⊗[A] B)
  have hE : Etale (specMapOfRingHom₂ ι) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change (algebraMap L (L ⊗[A] B)).Etale
    rw [RingHom.etale_algebraMap]
    infer_instance
  have hw : ∀ c, w (ι c) = r (IsLocalRing.residue L c) := by
    intro c
    change w (c ⊗ₜ[A] 1) = _
    simp only [w, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    rfl
  let y₀ : Sp (L ⊗[A] B) := ⟨RingHom.ker w.toRingHom, RingHom.ker_isPrime _⟩
  have hy₀ : (specMapOfRingHom₂ ι) y₀ = (specMapOfRingHom₂ (IsLocalRing.residue L)) default := by
    rw [specMap_residue_apply₂]
    apply PrimeSpectrum.ext
    ext c
    change w (ι c) = 0 ↔ c ∈ IsLocalRing.maximalIdeal L
    rw [hw, map_eq_zero, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨l, hl, hl₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (specMapOfRingHom₂ ι) (specMapOfRingHom₂ (IsLocalRing.residue L)) y₀ hy₀
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_sec_res (specMapOfRingHom₂ ι) l hl
  obtain ⟨l', rfl⟩ := exists_specMap_eq₂ l
  obtain ⟨σ', rfl⟩ := exists_specMap_eq₂ σ
  have e₁ : σ'.comp ι = RingHom.id L := by
    apply specMap_injective₉
    rw [← spm_comp_spm₂, hσ₁]
    exact (Spec.map_id _).symm
  have e₂ : (IsLocalRing.residue L).comp σ' = l' := by
    apply specMap_injective₉
    rw [← spm_comp_spm₂]
    exact hσ₂
  have e₃ : l'.comp ι = IsLocalRing.residue L := by
    apply specMap_injective₉
    rw [← spm_comp_spm₂]
    exact hl
  have e₄ : ∀ c, l' c = 0 ↔ w c = 0 := by
    intro c
    have hb : (default : Sp (IsLocalRing.ResidueField L)).asIdeal = ⊥ :=
      @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime _)
    have h1 : c ∈ ((specMapOfRingHom₂ l') default).asIdeal ↔ l' c ∈ (default : Sp (IsLocalRing.ResidueField L)).asIdeal :=
      Iff.rfl
    rw [hl₂, hb, Ideal.mem_bot] at h1
    exact h1.symm
  have e₅ : ∀ c, r (l' c) = w c := by
    intro c
    obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective (l' c)
    have : l' (c - ι d) = 0 := by
      rw [map_sub, ← RingHom.comp_apply l' ι, e₃, hd, sub_self]
    have h0 := (e₄ _).mp this
    rw [map_sub, hw, sub_eq_zero] at h0
    rw [h0, ← hd]
  refine ⟨σ'.comp Algebra.TensorProduct.includeRight.toRingHom, ?_, ?_⟩
  · ext c
    have : (1 : L) ⊗ₜ[A] (g c) = ι (a c) := by
      change (1 : L) ⊗ₜ[A] (algebraMap A B c) = (algebraMap A L c) ⊗ₜ[A] (1 : B)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    change σ' ((1 : L) ⊗ₜ[A] (g c)) = _
    rw [this, ← RingHom.comp_apply σ' ι, e₁]
    rfl
  · ext b
    have h1 := e₅ ((1 : L) ⊗ₜ[A] b)
    have h2 : IsLocalRing.residue L (σ' ((1 : L) ⊗ₜ[A] b)) = l' ((1 : L) ⊗ₜ[A] b) :=
      RingHom.congr_fun e₂ _
    change r (IsLocalRing.residue L (σ' ((1 : L) ⊗ₜ[A] b))) = y b
    rw [h2, h1]
    simp [w, u, v]

end EtaleHenselLifting
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
def StGal : Prop := ∀ ⦃S₀ S C B S' : SmallScheme₂⦄ (g : S ⟶ S₀) (b : B ⟶ S₀) [IsFinite b] (q : C ⟶ B) (f : S' ⟶ S)
  (k : S' ⟶ B) (hk : k ≫ b = f ≫ g) [IsOpenImmersion (pullback.lift k f hk)]
  [IsClosedImmersion (pullback.lift k f hk)] (U₀ : S₀.Opens) (U : S.Opens), (U : Set S) = g ⁻¹' U₀ →
  Etale (b ∣_ U₀) → Etale ((q ≫ b) ∣_ U₀) → IsFinite ((q ≫ b) ∣_ U₀) → b ⁻¹' U₀ ⊆ Set.range q →
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (σ : Γ → (C ⟶ C)), (∀ γ, σ γ ≫ q ≫ b = q ≫ b) → σ 1 = 𝟙 C →
  (∀ γ γ', σ (γ * γ') = σ γ' ≫ σ γ) →
  (∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ b = y.x ≫ q ≫ b → ∃! γ, y.x ≫ σ γ = y') →
  (∀ e : Γ(S, U), IsIdempotentElem e → e = 0 ∨ e = 1) →
  (∀ e : Γ(S', f ⁻¹ᵁ U), IsIdempotentElem e → e = 0 ∨ e = 1) →
  ((U : Set S).Nonempty → (f ⁻¹ᵁ U : Set S').Nonempty) →
  IsFinite f ∧ Etale (f ∣_ U) ∧
    ∀ y : GPt S, y.pt ∈ U → Nat.card {z : Sp y.Ω ⟶ S' // z ≫ f = y.x} ∣ Nat.card Γ
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
noncomputable section
namespace EtaleDuality
namespace PreconnectedOfIdempotents

theorem empty_of_eq {X : SmallScheme₂} (A : X.Opens) (h : (1 : Γ(X, A)) = 0) : (A : Set X) = ∅ := by
  by_contra hne
  have : Nonempty A := Set.nonempty_iff_ne_empty.mpr hne |>.to_subtype
  exact one_ne_zero h

theorem preconnectedSpace_of_idempotent_trivial {X : SmallScheme₂} (V : X.Opens) (h : ∀ e : Γ(X, V), IsIdempotentElem e → e = 0 ∨ e = 1) :
    PreconnectedSpace V := by
  rw [preconnectedSpace_iff_clopen]
  intro A hA
  let A' : X.Opens := ⟨Subtype.val '' A, V.isOpen.isOpenMap_subtype_val A hA.isOpen⟩
  let B' : X.Opens := ⟨Subtype.val '' Aᶜ, V.isOpen.isOpenMap_subtype_val _ hA.compl.isOpen⟩
  have hsup : A' ⊔ B' = V := by
    ext x; simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, A', B', Opens.mem_mk, Set.mem_image,
      Set.mem_compl_iff]
    constructor
    · rintro (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> exact a.2
    · intro hx; by_cases hxA : (⟨x, hx⟩ : V) ∈ A
      · exact Or.inl ⟨_, hxA, rfl⟩
      · exact Or.inr ⟨_, hxA, rfl⟩
  have hinf : A' ⊓ B' = ⊥ := by
    ext x; simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, A', B', Opens.mem_mk, Set.mem_image,
      Set.mem_compl_iff, Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb (Subtype.ext hab ▸ ha)
  have h' : ∀ e : Γ(X, A' ⊔ B'), IsIdempotentElem e → e = 0 ∨ e = 1 := by rw [hsup]; exact h
  let F := X.sheaf
  have hsub : Subsingleton (F.obj.obj (op (A' ⊓ B'))) := by
    change Subsingleton Γ(X, A' ⊓ B'); rw [hinf]; infer_instance
  let p := (F.objSupIsoProdEqLocus A' B').inv
  have hmem : ((1 : F.obj.obj (op A')), (0 : F.obj.obj (op B'))) ∈ RingHom.eqLocus
      ((F.obj.map (homOfLE (inf_le_left : A' ⊓ B' ≤ A')).op).hom.comp (RingHom.fst _ _))
      ((F.obj.map (homOfLE (inf_le_right : A' ⊓ B' ≤ B')).op).hom.comp (RingHom.snd _ _)) :=
    Subsingleton.elim _ _
  let z := (⟨_, hmem⟩ : RingHom.eqLocus _ _)
  have hz : z * z = z := by ext <;> simp [z]
  have hidem : IsIdempotentElem (p z) := by
    change p z * p z = p z; rw [← map_mul, hz]
  rcases h' _ hidem with h0 | h1
  · left
    have := TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst F A' B' z
    rw [h0] at this
    have hA' := empty_of_eq A' (this.symm.trans (map_zero _))
    ext a; simp only [Set.mem_empty_iff_false, iff_false]; intro ha
    have : (a.1 : X) ∈ (A' : Set X) := ⟨a, ha, rfl⟩
    rw [hA'] at this; exact this
  · right
    have := TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd F A' B' z
    rw [h1] at this
    have hB' := empty_of_eq B' ((map_one _).symm.trans this)
    ext a; simp only [Set.mem_univ, iff_true]; by_contra ha
    have : (a.1 : X) ∈ (B' : Set X) := ⟨a, ha, rfl⟩
    rw [hB'] at this; exact this

end PreconnectedOfIdempotents
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace SectionCardinality

theorem algHom_pi_card {Ω P : Type} [Field Ω] [Finite P] :
    Nat.card ((P → Ω) →ₐ[Ω] Ω) = Nat.card P := by
  classical
  have := Fintype.ofFinite P
  refine (Nat.card_congr (Equiv.ofBijective (fun p : P => Pi.evalAlgHom Ω (fun _ => Ω) p) ⟨?_, ?_⟩)).symm
  · intro p p' h
    by_contra hne
    have := congrArg (fun χ : (P → Ω) →ₐ[Ω] Ω => χ (Pi.single p 1)) h
    simp [Pi.single_apply, Ne.symm hne] at this
  · intro χ
    have hs : ∑ p, χ (Pi.single p 1) = 1 := by
      rw [← map_sum, ← map_one χ]
      congr 1
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.symm ▸ one_ne_zero : ∑ p, χ (Pi.single p (1 : Ω)) ≠ 0)
    have h1 : χ (Pi.single p 1) = 1 := by
      have hi : χ (Pi.single p 1) * χ (Pi.single p 1) = χ (Pi.single p 1) := by
        rw [← map_mul]; congr 1; funext i; by_cases h : i = p <;> simp [Pi.single_apply, h]
      have := mul_right_cancel₀ hp (hi.trans (one_mul _).symm)
      exact this
    refine ⟨p, ?_⟩
    ext x
    have hx : x * Pi.single p 1 = x p • Pi.single p 1 := by
      funext i; by_cases h : i = p <;> simp [Pi.single_apply, h]
    have := congrArg χ hx
    rw [map_mul, map_smul, h1, mul_one, smul_eq_mul, mul_one] at this
    simpa using this.symm

theorem sec_card_spec {Ω : Type} [Field Ω] [IsAlgClosed Ω] {A : CommRingCat.{0}} (φ : CommRingCat.of Ω ⟶ A)
    [IsFinite (Spec.map φ)] [Etale (Spec.map φ)] :
    Nat.card {s : Sp Ω ⟶ Spec A // s ≫ Spec.map φ = 𝟙 _} = (Spec.map φ).finrank (IsLocalRing.closedPoint Ω) := by
  have hfin : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp inferInstance
  have het : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance
  have hfl : φ.hom.Flat := Flat.SpecMap_iff.mp inferInstance
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank hfin hfl]
  have key : ∀ ψ : A ⟶ CommRingCat.of Ω, Spec.map ψ ≫ Spec.map φ = 𝟙 _ ↔ φ ≫ ψ = 𝟙 _ := by
    intro ψ; rw [← Spec.map_comp, ← Spec.map_id]; exact Spec.map_injective.eq_iff
  have e0 : {ψ : A ⟶ CommRingCat.of Ω // φ ≫ ψ = 𝟙 _} ≃ {s : Sp Ω ⟶ Spec A // s ≫ Spec.map φ = 𝟙 _} :=
    Equiv.ofBijective (fun ψ => ⟨Spec.map ψ.1, (key ψ.1).2 ψ.2⟩)
      ⟨fun a b h => Subtype.ext (Spec.map_injective (congrArg Subtype.val h)), fun s => by
        obtain ⟨ψ, hψ⟩ := Spec.map_surjective s.1
        exact ⟨⟨ψ, (key ψ).1 (hψ ▸ s.2)⟩, Subtype.ext hψ⟩⟩
  rw [← Nat.card_congr e0]
  algebraize [φ.hom]
  have e1 : {ψ : A ⟶ CommRingCat.of Ω // φ ≫ ψ = 𝟙 _} ≃ (A →ₐ[Ω] Ω) :=
    { toFun := fun ψ => ⟨ψ.1.hom, fun r => (by simpa using congrArg (fun f => f.hom r) ψ.2 : ψ.1.hom (φ.hom r) = r)⟩
      invFun := fun χ => ⟨CommRingCat.ofHom χ.toRingHom, by ext r; exact χ.commutes r⟩
      left_inv := fun ψ => rfl
      right_inv := fun χ => rfl }
  rw [Nat.card_congr e1]
  let e2 := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω A
  have : IsArtinianRing A := isArtinian_of_tower Ω inferInstance
  have : Finite (PrimeSpectrum A) := inferInstance
  have := Fintype.ofFinite (PrimeSpectrum A)
  rw [← Nat.card_congr (e2.symm.arrowCongr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω)), algHom_pi_card]
  change Nat.card _ = (algebraMap Ω A).finrank _
  rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  simp [e2.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem sec_card {Ω : Type} [Field Ω] [IsAlgClosed Ω] {P : SmallScheme₂} (q : P ⟶ Sp Ω) [IsFinite q] [Etale q] :
    Nat.card {s : Sp Ω ⟶ P // s ≫ q = 𝟙 _} = q.finrank (IsLocalRing.closedPoint Ω) := by
  have : IsAffine P := isAffine_of_isAffineHom q
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (P.isoSpec.inv ≫ q)
  have : IsFinite (Spec.map φ) := hφ ▸ inferInstance
  have : Etale (Spec.map φ) := hφ ▸ inferInstance
  have e : {s : Sp Ω ⟶ P // s ≫ q = 𝟙 _} ≃ {s : Sp Ω ⟶ Spec Γ(P, ⊤) // s ≫ Spec.map φ = 𝟙 _} :=
    { toFun := fun s => ⟨s.1 ≫ P.isoSpec.hom, by rw [hφ]; simp [s.2]⟩
      invFun := fun s => ⟨s.1 ≫ P.isoSpec.inv, by rw [Category.assoc, ← hφ]; exact s.2⟩
      left_inv := fun s => by ext1; simp
      right_inv := fun s => by ext1; simp }
  rw [Nat.card_congr e, sec_card_spec]
  erw [hφ, Scheme.Hom.finrank_comp_left_of_isIso]
end SectionCardinality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace GeometricFibreCardinality

theorem fib_card {Z V : SmallScheme₂} (p : Z ⟶ V) [IsFinite p] [Etale p] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (v : Sp Ω ⟶ V) : Nat.card {z : Sp Ω ⟶ Z // z ≫ p = v} = p.finrank (v (IsLocalRing.closedPoint Ω)) := by
  have e : {z : Sp Ω ⟶ Z // z ≫ p = v} ≃ {s : Sp Ω ⟶ pullback p v // s ≫ pullback.snd p v = 𝟙 _} :=
    { toFun := fun z => ⟨pullback.lift z.1 (𝟙 (Sp Ω)) (by rw [Category.id_comp]; exact z.2),
        pullback.lift_snd _ _ _⟩
      invFun := fun s => ⟨s.1 ≫ pullback.fst p v, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]⟩
      left_inv := fun z => Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun s => by
        ext1; apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · rw [pullback.lift_snd, s.2] }
  rw [Nat.card_congr e, SectionCardinality.sec_card]
  exact Scheme.Hom.finrank_pullback_snd p v _

theorem fib_card_eq {Z V : SmallScheme₂} (p : Z ⟶ V) [IsFinite p] [Etale p] [PreconnectedSpace V]
    {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] (v : Sp Ω ⟶ V) (v' : Sp Ω' ⟶ V) :
    Nat.card {z : Sp Ω ⟶ Z // z ≫ p = v} = Nat.card {z : Sp Ω' ⟶ Z // z ≫ p = v'} := by
  rw [fib_card, fib_card]
  exact p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

theorem fib_nonempty {Z V : SmallScheme₂} (p : Z ⟶ V) [IsFinite p] [Etale p] [PreconnectedSpace V] (z₀ : Z)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (v : Sp Ω ⟶ V) : Nonempty {z : Sp Ω ⟶ Z // z ≫ p = v} := by
  have h := fib_card p v
  rw [p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ (p z₀)] at h
  have h1 := p.one_le_finrank_map z₀
  have : 0 < Nat.card {z : Sp Ω ⟶ Z // z ≫ p = v} := by omega
  exact (Nat.card_pos_iff.mp this).1

theorem spec_field_eq_closedPoint₂ {Ω : Type} [Field Ω] (t : Sp Ω) : t = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _

theorem range_fieldPoint_eq_singleton {Ω : Type} [Field Ω] {X : SmallScheme₂} (x : Sp Ω ⟶ X) : Set.range x = {x (IsLocalRing.closedPoint Ω)} := by
  ext a; constructor
  · rintro ⟨t, rfl⟩; rw [spec_field_eq_closedPoint₂ t]; rfl
  · rintro rfl; exact ⟨_, rfl⟩

end GeometricFibreCardinality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace RestrictionPullbackSquares

theorem isPullback_restrict {P B S S₀ : SmallScheme₂} {fst : P ⟶ B} {snd : P ⟶ S} {b : B ⟶ S₀} {g : S ⟶ S₀}
    (sq : IsPullback fst snd b g) (U₀ : S₀.Opens) :
    ∃ fst' : (snd ⁻¹ᵁ (g ⁻¹ᵁ U₀)).toScheme ⟶ (b ⁻¹ᵁ U₀).toScheme,
      IsPullback fst' (snd ∣_ (g ⁻¹ᵁ U₀)) (b ∣_ U₀) (g ∣_ U₀) := by
  have sq1 := isPullback_morphismRestrict snd (g ⁻¹ᵁ U₀)
  have sq4 := isPullback_morphismRestrict b U₀
  have big : IsPullback ((snd ⁻¹ᵁ (g ⁻¹ᵁ U₀)).ι ≫ fst) (snd ∣_ (g ⁻¹ᵁ U₀)) b ((g ⁻¹ᵁ U₀).ι ≫ g) :=
    sq1.flip.paste_horiz sq
  rw [← morphismRestrict_ι g U₀] at big
  refine ⟨sq4.lift ((snd ∣_ (g ⁻¹ᵁ U₀)) ≫ g ∣_ U₀) ((snd ⁻¹ᵁ (g ⁻¹ᵁ U₀)).ι ≫ fst) ?_, ?_⟩
  · rw [Category.assoc, ← big.w, Category.assoc]
  · refine IsPullback.of_right ?_ (sq4.lift_fst _ _ _) sq4.flip
    rw [sq4.lift_snd]; exact big

theorem morphismRestrict_baseChange {P B S S₀ : SmallScheme₂} {fst : P ⟶ B} {snd : P ⟶ S} {b : B ⟶ S₀} {g : S ⟶ S₀}
    (sq : IsPullback fst snd b g) (U₀ : S₀.Opens) (Q : MorphismProperty SmallScheme₂) [Q.IsStableUnderBaseChange]
    (h : Q (b ∣_ U₀)) : Q (snd ∣_ (g ⁻¹ᵁ U₀)) := by
  obtain ⟨fst', sq'⟩ := isPullback_restrict sq U₀
  exact MorphismProperty.of_isPullback sq' h

theorem range_homOfLE {X : SmallScheme₂} {Vx O : X.Opens} (hle : O ≤ Vx) :
    Set.range (X.homOfLE hle) = {t : Vx.toScheme | Vx.ι t ∈ O} := by
  ext t; constructor
  · rintro ⟨o, rfl⟩
    rw [Set.mem_ofPred_eq, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact o.2
  · intro ht
    obtain ⟨o, ho⟩ : Vx.ι t ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact ht
    refine ⟨o, Vx.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ho]

theorem isClosedImmersion_homOfLE {X : SmallScheme₂} {Vx O : X.Opens} (hle : O ≤ Vx)
    (hcl : IsOpen ((Vx : Set X) \ O)) : IsClosedImmersion (X.homOfLE hle) := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [range_homOfLE, ← isOpen_compl_iff]
  convert hcl.preimage Vx.ι.continuous using 1
  ext t
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe]
  have : Vx.ι t ∈ Vx := by
    have := Set.mem_range_self (f := Vx.ι) t
    rwa [Scheme.Opens.range_ι] at this
  tauto
end RestrictionPullbackSquares
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace OpenPullbackLift
variable {X S : SmallScheme₂} (pX : X ⟶ S) (V : S.Opens)

def openToBaseOpen (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) : O.toScheme ⟶ V.toScheme := X.homOfLE hO ≫ pX ∣_ V

@[reassoc] theorem openToBaseOpen_comp_incl (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) : openToBaseOpen pX V O hO ≫ V.ι = O.ι ≫ pX := by
  rw [openToBaseOpen, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

theorem isFinite_etale_openToBaseOpen (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hcl : IsOpen ((pX ⁻¹ᵁ V : Set X) \ O))
    [IsFinite (pX ∣_ V)] [Etale (pX ∣_ V)] : IsFinite (openToBaseOpen pX V O hO) ∧ Etale (openToBaseOpen pX V O hO) := by
  have := RestrictionPullbackSquares.isClosedImmersion_homOfLE hO hcl
  exact ⟨by rw [openToBaseOpen]; infer_instance, by rw [openToBaseOpen]; infer_instance⟩

def pointLiftToOpen {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S) (hy : y (IsLocalRing.closedPoint Ω) ∈ V) : Sp Ω ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι y (by rw [GeometricFibreCardinality.range_fieldPoint_eq_singleton, Scheme.Opens.range_ι]; simpa using hy)

@[reassoc] theorem pointLiftToOpen_comp_incl {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S) (hy : y (IsLocalRing.closedPoint Ω) ∈ V) :
    pointLiftToOpen V y hy ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _

theorem exists_pt (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hcl : IsOpen ((pX ⁻¹ᵁ V : Set X) \ O))
    [IsFinite (pX ∣_ V)] [Etale (pX ∣_ V)] [PreconnectedSpace V.toScheme] (x₀ : X) (hx₀ : x₀ ∈ O)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ S) (hy : y (IsLocalRing.closedPoint Ω) ∈ V) :
    ∃ c : Sp Ω ⟶ X, c ≫ pX = y ∧ c (IsLocalRing.closedPoint Ω) ∈ O := by
  obtain ⟨h1, h2⟩ := isFinite_etale_openToBaseOpen pX V O hO hcl
  obtain ⟨⟨c', hc'⟩⟩ := GeometricFibreCardinality.fib_nonempty (openToBaseOpen pX V O hO) ⟨x₀, hx₀⟩ (pointLiftToOpen V y hy)
  refine ⟨c' ≫ O.ι, ?_, ?_⟩
  · rw [Category.assoc, ← openToBaseOpen_comp_incl pX V O hO, reassoc_of% hc', pointLiftToOpen_comp_incl]
  · have key : ∀ t, (c' ≫ O.ι) t ∈ O := fun t => by
      rw [Scheme.Hom.comp_apply]
      have := Set.mem_range_self (f := O.ι) (c' t)
      rwa [Scheme.Opens.range_ι] at this
    exact key _

end OpenPullbackLift
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FiniteOverOpenNeighbourhood
variable {X Y S S' : SmallScheme₂} (pX : X ⟶ S) (pY : Y ⟶ S) (r : X ⟶ Y) (hr : r ≫ pY = pX) (ι : S' ⟶ Y)
  [IsOpenImmersion ι] (f : S' ⟶ S) (hf : ι ≫ pY = f) (V : S.Opens)

omit [IsOpenImmersion ι] in
theorem ι_mem (O : X.Opens) (o : O.toScheme) : O.ι o ∈ O := by
  have := Set.mem_range_self (f := O.ι) o
  rwa [Scheme.Opens.range_ι] at this

omit [IsOpenImmersion ι] in
theorem mem_O {Ω : Type} [Field Ω] (O : X.Opens) (c' : Sp Ω ⟶ O.toScheme) (t : Sp Ω) : (c' ≫ O.ι) t ∈ O := by
  rw [Scheme.Hom.comp_apply]; exact ι_mem O _

def openLiftToImage (O : X.Opens) (hι : ∀ x ∈ O, r x ∈ Set.range ι) : O.toScheme ⟶ S' :=
  IsOpenImmersion.lift ι (O.ι ≫ r) (by
    rintro _ ⟨o, rfl⟩; rw [Scheme.Hom.comp_apply]; exact hι _ (ι_mem O o))

@[reassoc] theorem hS_ι (O : X.Opens) (hι : ∀ x ∈ O, r x ∈ Set.range ι) : openLiftToImage r ι O hι ≫ ι = O.ι ≫ r :=
  IsOpenImmersion.lift_fac _ _ _

include hr hf in
theorem hS_range (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι) :
    Set.range (openLiftToImage r ι O hι) ⊆ Set.range (f ⁻¹ᵁ V).ι := by
  rintro _ ⟨o, rfl⟩
  rw [Scheme.Opens.range_ι]
  show f (openLiftToImage r ι O hι o) ∈ V
  rw [← hf, ← Scheme.Hom.comp_apply, hS_ι_assoc, hr, Scheme.Hom.comp_apply]
  exact hO (ι_mem O o)

def openLiftToPreimage (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι) :
    O.toScheme ⟶ (f ⁻¹ᵁ V).toScheme :=
  IsOpenImmersion.lift (f ⁻¹ᵁ V).ι (openLiftToImage r ι O hι) (hS_range pX pY r hr ι f hf V O hO hι)

@[reassoc] theorem openLiftToPreimage_comp_incl (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι) :
    openLiftToPreimage pX pY r hr ι f hf V O hO hι ≫ (f ⁻¹ᵁ V).ι = openLiftToImage r ι O hι := IsOpenImmersion.lift_fac _ _ _

theorem openLiftToPreimage_comp_restrict (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι) :
    openLiftToPreimage pX pY r hr ι f hf V O hO hι ≫ f ∣_ V = OpenPullbackLift.openToBaseOpen pX V O hO := by
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, openLiftToPreimage_comp_incl_assoc, OpenPullbackLift.openToBaseOpen_comp_incl, ← hf,
    hS_ι_assoc, hr]

theorem isFinite_etale_openLiftToPreimage (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι)
    (hcl : IsOpen ((pX ⁻¹ᵁ V : Set X) \ O)) [IsFinite (pX ∣_ V)] [Etale (pX ∣_ V)] [IsFinite f]
    [Etale (f ∣_ V)] : IsFinite (openLiftToPreimage pX pY r hr ι f hf V O hO hι) ∧ Etale (openLiftToPreimage pX pY r hr ι f hf V O hO hι) := by
  obtain ⟨h1, h2⟩ := OpenPullbackLift.isFinite_etale_openToBaseOpen pX V O hO hcl
  have h1' : IsFinite (openLiftToPreimage pX pY r hr ι f hf V O hO hι ≫ f ∣_ V) := by rw [openLiftToPreimage_comp_restrict]; exact h1
  have h2' : Etale (openLiftToPreimage pX pY r hr ι f hf V O hO hι ≫ f ∣_ V) := by rw [openLiftToPreimage_comp_restrict]; exact h2
  exact ⟨IsFinite.of_comp _ (f ∣_ V), Etale.of_comp _ (f ∣_ V)⟩

end FiniteOverOpenNeighbourhood
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FibreDegreeEquality
open FiniteOverOpenNeighbourhood
variable {X Y S S' : SmallScheme₂} (pX : X ⟶ S) (pY : Y ⟶ S) (r : X ⟶ Y) (hr : r ≫ pY = pX) (ι : S' ⟶ Y)
  [IsOpenImmersion ι] (f : S' ⟶ S) (hf : ι ≫ pY = f) (V : S.Opens)

theorem range_subset_preimage_open {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S) (hyV : y (IsLocalRing.closedPoint Ω) ∈ V)
    (z : Sp Ω ⟶ S') (hz : z ≫ f = y) : Set.range z ⊆ Set.range (f ⁻¹ᵁ V).ι := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Opens.range_ι]
  show f (z t) ∈ V
  rw [← Scheme.Hom.comp_apply, hz, GeometricFibreCardinality.spec_field_eq_closedPoint₂ t]; exact hyV

theorem fib_equiv (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι)
    {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S) (hyV : y (IsLocalRing.closedPoint Ω) ∈ V)
    (z : Sp Ω ⟶ S') (hz : z ≫ f = y) :
    Nat.card {c : {c : Sp Ω ⟶ X // c ≫ pX = y} // c.1 (IsLocalRing.closedPoint Ω) ∈ O ∧ c.1 ≫ r = z ≫ ι} =
    Nat.card {c' : Sp Ω ⟶ O.toScheme // c' ≫ openLiftToPreimage pX pY r hr ι f hf V O hO hι =
      IsOpenImmersion.lift (f ⁻¹ᵁ V).ι z (range_subset_preimage_open f V y hyV z hz)} := by
  set zW := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι z (range_subset_preimage_open f V y hyV z hz)
  have hzW : zW ≫ (f ⁻¹ᵁ V).ι = z := IsOpenImmersion.lift_fac _ _ _
  have E1 : ∀ c' : Sp Ω ⟶ O.toScheme, c' ≫ openLiftToPreimage pX pY r hr ι f hf V O hO hι = zW ↔ c' ≫ O.ι ≫ r = z ≫ ι := by
    intro c'
    rw [← hS_ι r ι O hι, ← openLiftToPreimage_comp_incl_assoc pX pY r hr ι f hf V O hO hι, ← hzW, Category.assoc]
    constructor
    · intro h; rw [reassoc_of% h]
    · intro h; exact (cancel_mono ((f ⁻¹ᵁ V).ι ≫ ι)).mp (by simpa only [Category.assoc] using h)
  symm
  exact Nat.card_congr
    { toFun := fun c' => ⟨⟨c'.1 ≫ O.ι, by
          have h1 : c'.1 ≫ O.ι ≫ pX = (c'.1 ≫ O.ι ≫ r) ≫ pY := by simp only [Category.assoc]; rw [hr]
          rw [Category.assoc, h1, (E1 c'.1).mp c'.2, Category.assoc, hf, hz]⟩,
        mem_O O c'.1 _, by rw [Category.assoc]; exact (E1 c'.1).mp c'.2⟩
      invFun := fun c => ⟨IsOpenImmersion.lift O.ι c.1.1 (by
          rw [GeometricFibreCardinality.range_fieldPoint_eq_singleton, Scheme.Opens.range_ι, Set.singleton_subset_iff]; exact c.2.1),
        (E1 _).mpr (by rw [IsOpenImmersion.lift_fac_assoc]; exact c.2.2)⟩
      left_inv := fun c' => Subtype.ext ((cancel_mono O.ι).mp (IsOpenImmersion.lift_fac _ _ _))
      right_inv := fun c => Subtype.ext (Subtype.ext (IsOpenImmersion.lift_fac _ _ _)) }

include hr hf in
theorem deg_eq (O : X.Opens) (hO : O ≤ pX ⁻¹ᵁ V) (hι : ∀ x ∈ O, r x ∈ Set.range ι)
    (hcl : IsOpen ((pX ⁻¹ᵁ V : Set X) \ O)) [IsFinite (pX ∣_ V)] [Etale (pX ∣_ V)] [IsFinite f]
    [Etale (f ∣_ V)] [PreconnectedSpace (f ⁻¹ᵁ V).toScheme]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ S) (hyV : y (IsLocalRing.closedPoint Ω) ∈ V)
    (z z' : Sp Ω ⟶ S') (hz : z ≫ f = y) (hz' : z' ≫ f = y) :
    Nat.card {c : {c : Sp Ω ⟶ X // c ≫ pX = y} // c.1 (IsLocalRing.closedPoint Ω) ∈ O ∧ c.1 ≫ r = z ≫ ι} =
    Nat.card {c : {c : Sp Ω ⟶ X // c ≫ pX = y} // c.1 (IsLocalRing.closedPoint Ω) ∈ O ∧ c.1 ≫ r = z' ≫ ι} := by
  obtain ⟨h1, h2⟩ := isFinite_etale_openLiftToPreimage pX pY r hr ι f hf V O hO hι hcl
  rw [fib_equiv pX pY r hr ι f hf V O hO hι y hyV z hz, fib_equiv pX pY r hr ι f hf V O hO hι y hyV z' hz']
  exact GeometricFibreCardinality.fib_card_eq _ _ _

end FibreDegreeEquality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace RelativePullbackSurjective
variable {S₀ S C B : SmallScheme₂} (g : S ⟶ S₀) (b : B ⟶ S₀) (q : C ⟶ B)

def baseChangeMap₂ : pullback (q ≫ b) g ⟶ pullback b g :=
  pullback.map (q ≫ b) g b g q (𝟙 S) (𝟙 S₀) (by rw [Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc] theorem rrMap_comp_fst : baseChangeMap₂ g b q ≫ pullback.fst b g = pullback.fst (q ≫ b) g ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc] theorem rrMap_comp_snd : baseChangeMap₂ g b q ≫ pullback.snd b g = pullback.snd (q ≫ b) g := by
  rw [baseChangeMap₂, pullback.lift_snd, Category.comp_id]

def baseChangeEndo₂ (s : C ⟶ C) (hs : s ≫ q ≫ b = q ≫ b) : pullback (q ≫ b) g ⟶ pullback (q ≫ b) g :=
  pullback.map (q ≫ b) g (q ≫ b) g s (𝟙 S) (𝟙 S₀) (by rw [Category.comp_id, hs])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc] theorem baseChangeEndo_fst (s : C ⟶ C) (hs : s ≫ q ≫ b = q ≫ b) :
    baseChangeEndo₂ g b q s hs ≫ pullback.fst (q ≫ b) g = pullback.fst (q ≫ b) g ≫ s := pullback.lift_fst _ _ _

@[reassoc] theorem baseChangeEndo_snd (s : C ⟶ C) (hs : s ≫ q ≫ b = q ≫ b) :
    baseChangeEndo₂ g b q s hs ≫ pullback.snd (q ≫ b) g = pullback.snd (q ≫ b) g := by
  rw [baseChangeEndo₂, pullback.lift_snd, Category.comp_id]

theorem baseChangeEndo_comp (s t : C ⟶ C) (hs : s ≫ q ≫ b = q ≫ b) (ht : t ≫ q ≫ b = q ≫ b)
    (hst : (s ≫ t) ≫ q ≫ b = q ≫ b) : baseChangeEndo₂ g b q (s ≫ t) hst = baseChangeEndo₂ g b q s hs ≫ baseChangeEndo₂ g b q t ht := by
  apply pullback.hom_ext
  · rw [baseChangeEndo_fst, Category.assoc, baseChangeEndo_fst, baseChangeEndo_fst_assoc]
  · rw [baseChangeEndo_snd, Category.assoc, baseChangeEndo_snd, baseChangeEndo_snd]

theorem baseChangeEndo_id (h : 𝟙 C ≫ q ≫ b = q ≫ b) : baseChangeEndo₂ g b q (𝟙 C) h = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [baseChangeEndo_fst, Category.comp_id, Category.id_comp]
  · rw [baseChangeEndo_snd, Category.id_comp]

theorem baseChangeEndo_congr (s t : C ⟶ C) (hs : s ≫ q ≫ b = q ≫ b) (ht : t ≫ q ≫ b = q ≫ b) (h : s = t) :
    baseChangeEndo₂ g b q s hs = baseChangeEndo₂ g b q t ht := by subst h; rfl

theorem pullbackRightPullbackFstIso_comp_baseChangeMap : (pullbackRightPullbackFstIso b g q).hom ≫ baseChangeMap₂ g b q = pullback.snd q (pullback.fst b g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, rrMap_comp_fst, pullbackRightPullbackFstIso_hom_fst_assoc, pullback.condition]
  · rw [Category.assoc, rrMap_comp_snd, pullbackRightPullbackFstIso_hom_snd]

theorem rr_surj (w : ↥(pullback b g)) (hw : pullback.fst b g w ∈ Set.range q) : ∃ x, baseChangeMap₂ g b q x = w := by
  obtain ⟨c, hc⟩ := hw
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := pullback.fst b g) c w hc
  refine ⟨(pullbackRightPullbackFstIso b g q).hom z, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullbackRightPullbackFstIso_comp_baseChangeMap, hz]

end RelativePullbackSurjective
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FibreSetCardinality
open RelativePullbackSurjective
variable {S₀ S C B S' : SmallScheme₂} (g : S ⟶ S₀) (b : B ⟶ S₀) (q : C ⟶ B)

theorem st_T {Γ : Type} (σ : Γ → (C ⟶ C)) (hσb : ∀ γ, σ γ ≫ q ≫ b = q ≫ b)
    (hst : ∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ b = y.x ≫ q ≫ b → ∃! γ, y.x ≫ σ γ = y')
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ S) (c c' : Sp Ω ⟶ pullback (q ≫ b) g)
    (hc : c ≫ pullback.snd _ _ = y) (hc' : c' ≫ pullback.snd _ _ = y) :
    ∃! γ, c ≫ baseChangeEndo₂ g b q (σ γ) (hσb γ) = c' := by
  have hcond : (c' ≫ pullback.fst _ _) ≫ q ≫ b = (c ≫ pullback.fst _ _) ≫ q ≫ b := by
    rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, hc, hc']
  obtain ⟨γ, hγ, hu⟩ := hst ⟨Ω, c ≫ pullback.fst _ _⟩ (c' ≫ pullback.fst _ _) hcond
  have key : ∀ γ, c ≫ baseChangeEndo₂ g b q (σ γ) (hσb γ) = c' ↔ (c ≫ pullback.fst _ _) ≫ σ γ = c' ≫ pullback.fst _ _ := by
    intro γ; constructor
    · intro h; rw [← h]; simp only [Category.assoc, baseChangeEndo_fst]
    · intro h; apply pullback.hom_ext
      · rw [Category.assoc, baseChangeEndo_fst, ← Category.assoc, h]
      · rw [Category.assoc, baseChangeEndo_snd, hc, hc']
  exact ⟨γ, (key γ).mpr hγ, fun γ' h => hu γ' ((key γ').mp h)⟩

variable (f : S' ⟶ S) (k : S' ⟶ B) (hk : k ≫ b = f ≫ g)

theorem mem_Fs [IsOpenImmersion (pullback.lift k f hk)] {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S)
    (c : Sp Ω ⟶ pullback (q ≫ b) g) (hc : c ≫ pullback.snd _ _ = y) :
    (∃ z : Sp Ω ⟶ S', z ≫ f = y ∧ z ≫ pullback.lift k f hk = c ≫ baseChangeMap₂ g b q) ↔
      baseChangeMap₂ g b q (c (IsLocalRing.closedPoint Ω)) ∈ Set.range (pullback.lift k f hk) := by
  constructor
  · rintro ⟨z, -, hz⟩
    have key : ∀ t, pullback.lift k f hk (z t) = baseChangeMap₂ g b q (c t) := fun t => by
      rw [← Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply]
    exact ⟨_, key _⟩
  · intro h
    have hr : Set.range (c ≫ baseChangeMap₂ g b q) ⊆ Set.range (pullback.lift k f hk) := by
      rintro _ ⟨t, rfl⟩; rw [Scheme.Hom.comp_apply, GeometricFibreCardinality.spec_field_eq_closedPoint₂ t]; exact h
    refine ⟨IsOpenImmersion.lift _ _ hr, ?_, IsOpenImmersion.lift_fac _ _ _⟩
    calc IsOpenImmersion.lift _ _ hr ≫ f
        = IsOpenImmersion.lift _ _ hr ≫ pullback.lift k f hk ≫ pullback.snd b g := by rw [pullback.lift_snd]
      _ = y := by rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, rrMap_comp_snd, hc]

theorem card_Fs [IsOpenImmersion (pullback.lift k f hk)] {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S) :
    Nat.card {z : Sp Ω ⟶ S' // z ≫ f = y} =
      Nat.card {w : Sp Ω ⟶ pullback b g | ∃ z : Sp Ω ⟶ S', z ≫ f = y ∧ z ≫ pullback.lift k f hk = w} :=
  Nat.card_congr (Equiv.ofBijective (fun z => ⟨z.1 ≫ pullback.lift k f hk, z.1, z.2, rfl⟩)
    ⟨fun z z' h => Subtype.ext ((cancel_mono (pullback.lift k f hk)).mp (congrArg Subtype.val h)),
      fun w => by obtain ⟨z, hz, hw⟩ := w.2; exact ⟨⟨z, hz⟩, Subtype.ext hw⟩⟩)

end FibreSetCardinality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace RingHomOfAffinePoint
open EtaleHenselLifting

def ringOfPt {L : Type} [CommRing L] {U : SmallScheme₂} (τ : Sp L ⟶ U) : Γ(U, ⊤) →+* L :=
  (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp τ.appTop.hom

def baseOfSc {A : Type} [CommRing A] {U : SmallScheme₂} (u : U ⟶ Sp A) : A →+* Γ(U, ⊤) :=
  u.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem ringOfPt_comp {L : Type} [CommRing L] {U V : SmallScheme₂} (τ : Sp L ⟶ U) (f : U ⟶ V) :
    ringOfPt (τ ≫ f) = (ringOfPt τ).comp f.appTop.hom := by
  simp only [ringOfPt, Scheme.Hom.comp_appTop]
  rfl

theorem baseOfSc_comp {A : Type} [CommRing A] {U V : SmallScheme₂} (f : U ⟶ V) (v : V ⟶ Sp A) :
    baseOfSc (f ≫ v) = f.appTop.hom.comp (baseOfSc v) := by
  simp only [baseOfSc, Scheme.Hom.comp_appTop]
  rfl

theorem ringOfPt_comp_baseOfSc {A L : Type} [CommRing A] [CommRing L] {U : SmallScheme₂} (τ : Sp L ⟶ U) (u : U ⟶ Sp A)
    (b : A →+* L) (h : τ ≫ u = specMapOfRingHom₂ b) : (ringOfPt τ).comp (baseOfSc u) = b := by
  ext c
  rw [← appTop_spm_apply b c, ← h, Scheme.Hom.comp_appTop]
  rfl

theorem comp_eq_specMap_of_ringOfPt {A L : Type} [CommRing A] [CommRing L] {U : SmallScheme₂} (τ : Sp L ⟶ U) (u : U ⟶ Sp A)
    (b : A →+* L) (h : (ringOfPt τ).comp (baseOfSc u) = b) : τ ≫ u = specMapOfRingHom₂ b := by
  obtain ⟨c, hc⟩ := exists_specMap_eq₂ (τ ≫ u)
  rw [← hc, ← ringOfPt_comp_baseOfSc τ u c hc.symm, h]

theorem ringOfPt_spm_comp {R L : Type} [CommRing R] [CommRing L] {U : SmallScheme₂} (θ : R →+* L) (τ : Sp R ⟶ U) :
    ringOfPt (specMapOfRingHom₂ θ ≫ τ) = θ.comp (ringOfPt τ) := by
  ext c
  have e := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom θ))
  simp only [ringOfPt, Scheme.Hom.comp_appTop]
  exact RingHom.congr_fun e (τ.appTop.hom c)

theorem ringOfPt_injective {L : Type} [CommRing L] {U : SmallScheme₂} [IsAffine U] {τ₁ τ₂ : Sp L ⟶ U} (h : ringOfPt τ₁ = ringOfPt τ₂) :
    τ₁ = τ₂ := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of L)).hom]
  exact CommRingCat.hom_ext h

theorem isoSpec_inv_appTop_comp_gammaSpecIso (U : SmallScheme₂) [IsAffine U] :
    U.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(U, ⊤)).hom = 𝟙 _ := by
  have h1 : (Scheme.ΓSpecIso Γ(U, ⊤)).hom ≫ U.isoSpec.inv.appTop = 𝟙 _ := by
    have h2 := congrArg Scheme.Hom.appTop U.isoSpec.inv_hom_id
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h2
    rw [← Scheme.toSpecΓ_appTop]
    exact h2
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(U, ⊤)).hom, ← Category.assoc, h1]
  simp

theorem exists_ringOfPt_eq {L : Type} [CommRing L] {U : SmallScheme₂} [IsAffine U] (φ : Γ(U, ⊤) →+* L) :
    ∃ τ : Sp L ⟶ U, ringOfPt τ = φ := by
  refine ⟨specMapOfRingHom₂ φ ≫ U.isoSpec.inv, ?_⟩
  rw [ringOfPt_spm_comp]
  ext c
  have e : ringOfPt U.isoSpec.inv c = c := congrArg (fun f => f.hom c) (isoSpec_inv_appTop_comp_gammaSpecIso U)
  simp [e]

end RingHomOfAffinePoint
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ProEtaleLifting
open EtaleHenselLifting RingHomOfAffinePoint

theorem proEt_hom_eq {A R L : Type} [CommRing A] [CommRing R] [CommRing L] [IsLocalRing L]
    (s : A →+* R) (hs : IsProEt (specMapOfRingHom₂ s)) (θ₁ θ₂ : R →+* L) (h : θ₁.comp s = θ₂.comp s)
    (hr : (IsLocalRing.residue L).comp θ₁ = (IsLocalRing.residue L).comp θ₂) : θ₁ = θ₂ := by
  obtain ⟨ι, Ri, g, k, -, hg, hk, hsurj, -⟩ := sh_proEt s hs
  ext y
  obtain ⟨i, z, rfl⟩ := hsurj y
  have e₁ : (θ₁.comp (k i)).comp (g i) = (θ₂.comp (k i)).comp (g i) := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hk, h]
  have e₂ : (IsLocalRing.residue L).comp (θ₁.comp (k i)) = (IsLocalRing.residue L).comp (θ₂.comp (k i)) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hr]
  exact RingHom.congr_fun (etale_hom_eq (g i) (hg i) _ _ e₁ e₂) z

theorem proEt_lift {κ A R L : Type} [Field κ] [CommRing A] [CommRing R] [CommRing L]
    [HenselianLocalRing L] [IsSepClosed (IsLocalRing.ResidueField L)]
    (s : A →+* R) (hs : IsProEt (specMapOfRingHom₂ s)) (a : A →+* L) (r : IsLocalRing.ResidueField L →+* κ)
    (y : R →+* κ) (hy : y.comp s = (r.comp (IsLocalRing.residue L)).comp a) :
    ∃ θ : R →+* L, θ.comp s = a ∧ (r.comp (IsLocalRing.residue L)).comp θ = y := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hs
  have hA : ∀ i, IsAffine (F.obj i).left := fun i => @isAffine_of_isAffineHom _ _ (F.obj i).hom (hF i).2 _
  let g : ∀ i, A →+* Γ((F.obj i).left, ⊤) := fun i => baseOfSc (F.obj i).hom
  let h : ∀ i, Γ((F.obj i).left, ⊤) →+* R := fun i => ringOfPt (π.app i).left
  have hge : ∀ i, (g i).Etale := fun i => by
    have := hA i
    refine RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ?_)
      (HasRingHomProperty.appTop (P := @Etale) _ (hF i).1)
    exact (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.bijective
  have hhg : ∀ i, (h i).comp (g i) = s := fun i => ringOfPt_comp_baseOfSc _ _ _ (Over.w (π.app i))
  have hex := fun i => etale_lift (g i) (hge i) a r (y.comp (h i))
    (by rw [RingHom.comp_assoc, hhg, hy])
  choose φ hφ₁ hφ₂ using hex
  have hτ' := fun i => @exists_ringOfPt_eq L _ (F.obj i).left (hA i) (φ i)
  choose τ hτ using hτ'
  have hov : ∀ i, τ i ≫ (F.obj i).hom = specMapOfRingHom₂ a := fun i => comp_eq_specMap_of_ringOfPt _ _ _ (by rw [hτ, hφ₁])
  have hnat : ∀ ⦃i j : I⦄ (f : i ⟶ j), τ i ≫ (F.map f).left = τ j := fun i j f => by
    have := hA j
    apply ringOfPt_injective
    rw [ringOfPt_comp, hτ, hτ]
    have hgf : (F.map f).left.appTop.hom.comp (g j) = g i := by
      have e := baseOfSc_comp (F.map f).left (F.obj j).hom
      rw [Over.w (F.map f)] at e
      exact e.symm
    have hhf : (h i).comp (F.map f).left.appTop.hom = h j := by
      have e := ringOfPt_comp (π.app i).left (F.map f).left
      have e' : (π.app i).left ≫ (F.map f).left = (π.app j).left := by
        have e1 := congrArg CommaMorphism.left (π.naturality f)
        simpa using e1.symm
      rw [e'] at e
      exact e.symm
    apply etale_hom_eq (g j) (hge j)
    · rw [RingHom.comp_assoc, hgf, hφ₁, hφ₁]
    · ext c
      apply r.injective
      have e₁ := RingHom.congr_fun (hφ₂ i) ((F.map f).left.appTop.hom c)
      have e₂ := RingHom.congr_fun (hφ₂ j) c
      have e₃ := RingHom.congr_fun hhf c
      simp only [RingHom.comp_apply] at e₁ e₂ e₃ ⊢
      rw [e₁, e₂, e₃]
  let c : Cone F :=
    { pt := Over.mk (specMapOfRingHom₂ a)
      π := { app := fun i => Over.homMk (τ i) (hov i)
             naturality := fun i j f => by
              ext1
              simpa using (hnat f).symm } }
  let T := hl.lift c
  have hT : T.left ≫ specMapOfRingHom₂ s = specMapOfRingHom₂ a := Over.w T
  obtain ⟨θ, hθ⟩ := exists_specMap_eq₂ T.left
  have hfac : ∀ i, T.left ≫ (π.app i).left = τ i := fun i =>
    congrArg CommaMorphism.left (hl.fac c i)
  have hθφ : ∀ i, θ.comp (h i) = φ i := fun i => by
    rw [← hτ, ← hfac, ← hθ, ringOfPt_spm_comp]
  have hall : ∀ i (t : Γ((F.obj i).left, ⊤)), r (IsLocalRing.residue L (θ (h i t))) = y (h i t) :=
    fun i t => by
      rw [← RingHom.comp_apply θ, hθφ]
      exact RingHom.congr_fun (hφ₂ i) t
  refine ⟨θ, specMap_injective₉ (by rw [← spm_comp_spm₂, hθ, hT]), ?_⟩
  ext z
  let D := F ⋙ Over.forget (Sp A)
  let c' := (Over.forget (Sp A)).mapCone (Cone.mk _ π)
  have hc : IsLimit c' := isLimitOfPreserves (Over.forget (Sp A)) hl
  have hAD : ∀ i, IsAffine (D.obj i) := hA
  obtain ⟨i, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c' hc
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv z)
  have hz : h i t = z := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((c'.π.app i).appTop t) = z
    rw [ht]
    simp
  rw [← hz]
  exact hall i t

theorem proEt_comp {T S S' : SmallScheme₂} {s : T ⟶ S} (hs : IsProEt s) (q : S ⟶ S') [Etale q] [IsAffineHom q] :
    IsProEt (s ≫ q) := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hs
  refine ⟨I, inferInstance, inferInstance, F ⋙ Over.map q, ((Over.map q).mapCone (Cone.mk _ π)).π, ?_, fun i => ?_⟩
  · have : IsConnected I := IsCofiltered.isConnected I
    have h1 := isLimitOfPreserves (Over.forget S) hl
    exact ⟨isLimitOfReflects (Over.forget S') h1⟩
  · have := (hF i).1
    have := (hF i).2
    exact ⟨inferInstanceAs (Etale ((F.obj i).hom ≫ q)), inferInstanceAs (IsAffineHom ((F.obj i).hom ≫ q))⟩

end ProEtaleLifting
open EtaleHenselLifting RingHomOfAffinePoint ProEtaleLifting

theorem strictLocalizationEtale_holds : StrictLocalizationEtale := by
  intro κ _ _ A B _ _ p hp x R _ _ s r ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, ?_⟩
  · have : Etale (specMapOfRingHom₂ p) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact hp
    rw [← spm_comp_spm₂]
    exact proEt_comp h2 (specMapOfRingHom₂ p)
  · rw [← RingHom.comp_assoc, h3]

theorem strictLocalizationExistsUnique_holds : StrictLocalizationExistsUnique := by
  intro κ _ _ A _ x
  refine ⟨?_, ?_⟩
  · obtain ⟨R, _, _, s, r, h1, h2, -⟩ := exists_strLoc (X := Sp A) ⟨κ, specMapOfRingHom₂ x⟩
    obtain ⟨s', rfl⟩ := exists_specMap_eq₂ s
    refine ⟨R, inferInstance, inferInstance, s', r, inferInstance, h1, specMap_injective₉ ?_⟩
    rw [← spm_comp_spm₂]
    exact h2
  · intro R R' _ _ _ _ s s' r r' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have := a1.sep
    have := b1.sep
    obtain ⟨θ, hθ₁, hθ₂⟩ := proEt_lift s a2 s' r' (r.comp (IsLocalRing.residue R)) (by rw [a3, b3])
    obtain ⟨θ', hθ₁', hθ₂'⟩ := proEt_lift s' b2 s r (r'.comp (IsLocalRing.residue R')) (by rw [a3, b3])
    have e₁ : θ'.comp θ = RingHom.id R := by
      refine proEt_hom_eq s a2 _ _ (by rw [RingHom.comp_assoc, hθ₁, hθ₁']; rfl) ?_
      ext c
      apply r.injective
      have f₁ := RingHom.congr_fun hθ₂' (θ c)
      have f₂ := RingHom.congr_fun hθ₂ c
      simp only [RingHom.comp_apply, RingHom.id_apply] at f₁ f₂ ⊢
      rw [f₁, f₂]
    have e₂ : θ.comp θ' = RingHom.id R' := by
      refine proEt_hom_eq s' b2 _ _ (by rw [RingHom.comp_assoc, hθ₁', hθ₁]; rfl) ?_
      ext c
      apply r'.injective
      have f₁ := RingHom.congr_fun hθ₂ (θ' c)
      have f₂ := RingHom.congr_fun hθ₂' c
      simp only [RingHom.comp_apply, RingHom.id_apply] at f₁ f₂ ⊢
      rw [f₁, f₂]
    exact ⟨RingEquiv.ofRingHom θ θ' e₂ e₁, hθ₁, hθ₂.symm ▸ rfl⟩

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TensorProduct
noncomputable section
namespace EtaleDuality
namespace TensorIdempotentLocal
open EtaleHenselLifting ProEtaleLifting

def tensMu {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [Algebra A B] [Algebra A R]
    (φ : R →+* R') (β : B →+* R') (h : φ.comp (algebraMap A R) = β.comp (algebraMap A B)) :
    R ⊗[A] B →+* R' :=
  letI := (φ.comp (algebraMap A R)).toAlgebra
  (Algebra.TensorProduct.lift (A := R) (B := B) (S := A)
    ({ φ with commutes' := fun _ => rfl } : R →ₐ[A] R')
    ({ β with commutes' := fun a => (RingHom.congr_fun h a).symm } : B →ₐ[A] R')
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensMu_tmul {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [Algebra A B] [Algebra A R]
    (φ : R →+* R') (β : B →+* R') (h : φ.comp (algebraMap A R) = β.comp (algebraMap A B)) (x : R) (y : B) :
    tensMu φ β h (x ⊗ₜ y) = φ x * β y := by
  simp [tensMu]

theorem idem_local {L : Type} [CommRing L] [IsLocalRing L] {e : L} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · right
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have := hu.mul_right_eq_zero.mp h1
    exact (sub_eq_zero.mp this).symm
  · left
    have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    exact hu.mul_right_eq_zero.mp h1


theorem coreFactor {κ A B Bb R R' : Type} [Field κ] [CommRing A] [CommRing B] [CommRing Bb] [CommRing R] [CommRing R']
    [SH R] [SH R'] [Algebra A B] [Algebra A R] [Module.Finite A B] [Algebra B Bb] (bb : B)
    [IsLocalization.Away bb Bb] (p₁ : A →+* Bb) (hp₁ : p₁.Etale) (s' : A →+* R')
    (hs : IsProEt (specMapOfRingHom₂ (algebraMap A R))) (hs' : IsProEt (specMapOfRingHom₂ s'))
    (r : IsLocalRing.ResidueField R →+* κ) (r' : IsLocalRing.ResidueField R' →+* κ) (z : Bb →+* κ)
    (ψ : Bb →+* R') (φ : R →+* R') (hψ : ψ.comp p₁ = s')
    (hψz : (r'.comp (IsLocalRing.residue R')).comp ψ = z)
    (hφ : φ.comp (algebraMap A R) = (ψ.comp (algebraMap B Bb)).comp (algebraMap A B))
    (hφr : (r'.comp (IsLocalRing.residue R')).comp φ = r.comp (IsLocalRing.residue R)) :
    Function.Surjective (tensMu φ (ψ.comp (algebraMap B Bb)) hφ) ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker (tensMu φ (ψ.comp (algebraMap B Bb)) hφ) = Ideal.span {e} := by
  set β := ψ.comp (algebraMap B Bb) with hβ
  set μ := tensMu φ β hφ with hμ
  have := (inferInstance : SH R').sep
  let res' := IsLocalRing.residue R'
  let u : R ⊗[A] B →+* κ := (r'.comp res').comp μ
  have hu_R : u.comp (algebraMap R (R ⊗[A] B)) = r.comp (IsLocalRing.residue R) := by
    ext x
    change r' (res' (μ (x ⊗ₜ 1))) = _
    rw [hμ, tensMu_tmul, map_one, mul_one]
    exact RingHom.congr_fun hφr x
  have hP : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
  have hcomap : (RingHom.ker u).comap (algebraMap R (R ⊗[A] B)) = IsLocalRing.maximalIdeal R := by
    rw [RingHom.comap_ker, hu_R, RingHom.ker_comp_of_injective _ r.injective, IsLocalRing.ker_residue]
  have hmax : (RingHom.ker u).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (by rw [hcomap]; infer_instance)
  obtain ⟨_, e, he, hne, -, hloc⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
      (R := R) (S := R ⊗[A] B)
  let m₀ : MaximalSpectrum (R ⊗[A] B) := ⟨RingHom.ker u, hmax⟩
  set e₀ := e m₀ with he₀
  have hidem : IsIdempotentElem e₀ := he.idem m₀
  have hue : u e₀ ≠ 0 := hne m₀
  have hμe : μ e₀ = 1 := by
    rcases TensorIdempotentLocal.idem_local (hidem.map μ) with h0 | h1
    · exact absurd (by change r' (res' (μ e₀)) = 0; rw [h0, map_zero, map_zero]) hue
    · exact h1
  let J : Ideal (R ⊗[A] B) := Ideal.span {1 - e₀}
  let F := (R ⊗[A] B) ⧸ J
  have : IsLocalRing F := hloc m₀
  let πF : R ⊗[A] B →+* F := Ideal.Quotient.mk J
  have hJμ : ∀ t ∈ J, μ t = 0 := fun t ht => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    rw [map_mul, map_sub, map_one, hμe, sub_self, mul_zero]
  let μb : F →+* R' := Ideal.Quotient.lift J μ hJμ
  have hμb : μb.comp πF = μ := RingHom.ext fun t => rfl
  let uF : F →+* κ := (r'.comp res').comp μb
  have huF : uF.comp πF = u := RingHom.ext fun t => rfl
  have hint : Algebra.IsIntegral R F := inferInstance
  have hSH : SH F := sh_of_integral4i (A := R) (B := F)
  have := hSH.sep
  have hFR : uF.comp (algebraMap R F) = r.comp (IsLocalRing.residue R) := by
    rw [← hu_R, ← huF]; rfl
  have hkF : RingHom.ker uF = IsLocalRing.maximalIdeal F := by
    have hP' : (RingHom.ker uF).IsPrime := RingHom.ker_isPrime uF
    have hc : (RingHom.ker uF).comap (algebraMap R F) = IsLocalRing.maximalIdeal R := by
      rw [RingHom.comap_ker, hFR, RingHom.ker_comp_of_injective _ r.injective, IsLocalRing.ker_residue]
    have hm : (RingHom.ker uF).IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (by rw [hc]; infer_instance)
    exact IsLocalRing.eq_maximalIdeal hm
  have hlocF : IsLocalHom uF := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have : a ∈ RingHom.ker uF := by rw [hkF]; exact hna
    exact ha.ne_zero (RingHom.mem_ker.mp this)
  let rF : IsLocalRing.ResidueField F →+* κ := IsLocalRing.ResidueField.lift uF
  have hrF : rF.comp (IsLocalRing.residue F) = uF := RingHom.ext fun a => rfl
  let iB : B →+* R ⊗[A] B := Algebra.TensorProduct.includeRight.toRingHom
  let βF : B →+* F := πF.comp iB
  have hμiB : μ.comp iB = β := by
    ext y; change tensMu φ β hφ (1 ⊗ₜ y) = β y; rw [tensMu_tmul, map_one, one_mul]
  have hμiR : μ.comp (algebraMap R (R ⊗[A] B)) = φ := by
    ext x; change tensMu φ β hφ (x ⊗ₜ 1) = φ x; rw [tensMu_tmul, map_one, mul_one]
  have huβ : uF.comp βF = z.comp (algebraMap B Bb) := by
    refine RingHom.ext fun y => ?_
    have h1 := RingHom.congr_fun hμiB y
    have h2 := RingHom.congr_fun hψz (algebraMap B Bb y)
    change r' (res' ((μ.comp iB) y)) = _
    rw [h1]; exact h2
  have hbu : IsUnit (βF bb) := by
    by_contra hn
    have h1 : βF bb ∈ RingHom.ker uF := by rw [hkF]; exact hn
    have h2 : z (algebraMap B Bb bb) = 0 := by
      rw [← RingHom.comp_apply, ← huβ]; exact RingHom.mem_ker.mp h1
    exact (IsLocalization.Away.algebraMap_isUnit bb).map z |>.ne_zero h2
  let BbF : Bb →+* F := IsLocalization.Away.lift bb hbu
  have hBbF : BbF.comp (algebraMap B Bb) = βF := IsLocalization.Away.lift_comp bb hbu
  have huBb : uF.comp BbF = z := by
    apply IsLocalization.ringHom_ext (Submonoid.powers bb)
    rw [RingHom.comp_assoc, hBbF, huβ]
  have hμBb : μb.comp BbF = ψ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers bb)
    rw [RingHom.comp_assoc, hBbF, ← hβ, ← hμiB]; rfl
  obtain ⟨ρ, hρ₁, hρ₂⟩ := proEt_lift s' hs' (BbF.comp p₁) rF ((r'.comp res'))
    (by
      refine RingHom.ext fun a => ?_
      have h1 := RingHom.congr_fun huBb (p₁ a)
      have h2 := RingHom.congr_fun hψz (p₁ a)
      have h3 := RingHom.congr_fun hψ a
      change r' (res' (s' a)) = uF (BbF (p₁ a))
      rw [← h3]; exact h2.trans h1.symm)
  rw [hrF] at hρ₂
  have h1 : μb.comp ρ = RingHom.id R' := by
    refine proEt_hom_eq s' hs' _ _ ?_ ?_
    · rw [RingHom.comp_assoc, hρ₁, ← RingHom.comp_assoc, hμBb, hψ]; rfl
    · refine RingHom.ext fun a => r'.injective ?_
      exact RingHom.congr_fun hρ₂ a
  have h2 : ρ.comp ψ = BbF := by
    refine etale_hom_eq p₁ hp₁ _ _ (by rw [RingHom.comp_assoc, hψ, hρ₁]) ?_
    refine RingHom.ext fun a => rF.injective ?_
    exact (RingHom.congr_fun hρ₂ (ψ a)).trans ((RingHom.congr_fun hψz a).trans (RingHom.congr_fun huBb a).symm)
  have hAT : ∀ a : A, algebraMap R (R ⊗[A] B) (algebraMap A R a) = iB (algebraMap A B a) := fun a => by
    simp [iB, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hρβ : ∀ y : B, ρ (β y) = πF (iB y) := fun y => by
    have e2 := RingHom.congr_fun h2 (algebraMap B Bb y)
    have e3 := RingHom.congr_fun hBbF y
    exact e2.trans e3
  have h3 : ρ.comp φ = πF.comp (algebraMap R (R ⊗[A] B)) := by
    refine proEt_hom_eq (algebraMap A R) hs _ _ ?_ ?_
    · refine RingHom.ext fun a => ?_
      have e1 := RingHom.congr_fun hφ a
      change ρ (φ (algebraMap A R a)) = πF (algebraMap R (R ⊗[A] B) (algebraMap A R a))
      rw [hAT]
      change ρ ((φ.comp (algebraMap A R)) a) = _
      rw [e1]
      exact hρβ _
    · refine RingHom.ext fun a => rF.injective ?_
      exact (RingHom.congr_fun hρ₂ (φ a)).trans ((RingHom.congr_fun hφr a).trans (RingHom.congr_fun hu_R a).symm)
  have h4 : ρ.comp μb = RingHom.id F := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_)
    change ρ (μ t) = πF t
    induction t using CompatibilityTheory.TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [hμ, tensMu_tmul, map_mul]
      have e1 := RingHom.congr_fun h3 x
      change ρ (φ x) = πF (x ⊗ₜ 1) at e1
      rw [e1, hρβ y, ← map_mul]
      change πF (x ⊗ₜ 1 * 1 ⊗ₜ y) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hinj : Function.Injective μb := Function.LeftInverse.injective (g := ρ) (fun a => RingHom.congr_fun h4 a)
  refine ⟨fun y => ?_, 1 - e₀, hidem.one_sub, ?_⟩
  · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := J) (ρ y)
    refine ⟨t, ?_⟩
    change μb (πF t) = y
    rw [show πF t = ρ y from ht]
    exact RingHom.congr_fun h1 y
  · ext t
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    change μb (πF t) = 0 ↔ πF t = 0
    exact ⟨fun h => hinj (h.trans (map_zero μb).symm), fun h => by rw [h, map_zero]⟩

end TensorIdempotentLocal
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TensorProduct
noncomputable section
namespace EtaleDuality
namespace ClopenImmersionLift
open EtaleHenselLifting TensorIdempotentLocal

theorem pullback_lift_open_closed_immersion {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [Algebra A B]
    [Algebra A R] (φ : R →+* R') (β : B →+* R') (h : φ.comp (algebraMap A R) = β.comp (algebraMap A B))
    (hk : specMapOfRingHom₂ β ≫ specMapOfRingHom₂ (algebraMap A B) = specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap A R))
    (hsurj : Function.Surjective (tensMu φ β h)) (e : R ⊗[A] B) (he : IsIdempotentElem e)
    (hker : RingHom.ker (tensMu φ β h) = Ideal.span {e}) :
    IsOpenImmersion (pullback.lift (specMapOfRingHom₂ β) (specMapOfRingHom₂ φ) hk) ∧ IsClosedImmersion (pullback.lift (specMapOfRingHom₂ β) (specMapOfRingHom₂ φ) hk) := by
  let c : B ⊗[A] R ≃ₐ[A] R ⊗[A] B := Algebra.TensorProduct.comm A B R
  let ν : B ⊗[A] R →+* R' := (tensMu φ β h).comp c.toRingHom
  have hνs : Function.Surjective ν := hsurj.comp c.surjective
  have hνk : RingHom.ker ν = Ideal.span {c.symm e} := by
    ext t
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    change tensMu φ β h (c t) = 0 ↔ _
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨c.symm a, by rw [← map_mul, ha, AlgEquiv.symm_apply_apply]⟩
    · rintro ⟨a, ha⟩
      exact ⟨c a, by rw [← ha, map_mul, AlgEquiv.apply_symm_apply]⟩
  have hop : IsOpenImmersion (Spec.map (CommRingCat.ofHom ν)) :=
    (isOpenImmersion_SpecMap_iff_of_surjective _ hνs).mpr ⟨c.symm e, he.map c.symm, hνk⟩
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom ν)) := IsClosedImmersion.spec_of_surjective _ hνs
  have heq : pullback.lift (specMapOfRingHom₂ β) (specMapOfRingHom₂ φ) hk = Spec.map (CommRingCat.ofHom ν) ≫ (pullbackSpecIso A B R).inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      ext y
      change β y = tensMu φ β h (c (y ⊗ₜ 1))
      simp [c, tensMu_tmul]
    · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      ext x
      change φ x = tensMu φ β h (c (1 ⊗ₜ x))
      simp [c, tensMu_tmul]
  rw [heq]
  exact ⟨inferInstance, inferInstance⟩

end ClopenImmersionLift
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace StrictLocalAlgebra
open EtaleHenselLifting ProEtaleLifting

theorem algPart {κ A Bb R : Type} [Field κ] [CommRing A] [CommRing Bb] [CommRing R] [SH R]
    (I : Ideal A) (h : A) (p₁ q₂ : A →+* Bb) (hp₁ : p₁.Etale)
    (s : A →+* R) (hs : IsProEt (specMapOfRingHom₂ s)) (r : IsLocalRing.ResidueField R →+* κ) (z : Bb →+* κ)
    (hz : z.comp p₁ = (r.comp (IsLocalRing.residue R)).comp s) (hzq : z.comp q₂ = z.comp p₁)
    (hI : ∀ a ∈ I, IsIntegralOverIdealPow (I.map p₁) 2 (q₂ a)) (hrad : I.map p₁ ≤ (I.map q₂).radical)
    (hass : Associated (q₂ h) (p₁ h)) :
    ∃ (ψ : Bb →+* R) (φ : R →+* R), ψ.comp p₁ = s ∧ (r.comp (IsLocalRing.residue R)).comp ψ = z ∧
      φ.comp s = ψ.comp q₂ ∧ (r.comp (IsLocalRing.residue R)).comp φ = r.comp (IsLocalRing.residue R) ∧
      (∀ a ∈ I, IsIntegralOverIdealPow (I.map s) 2 (φ (s a))) ∧ I.map s ≤ ((I.map s).map φ).radical ∧
      Associated (φ (s h)) (s h) := by
  have := (inferInstance : SH R).sep
  obtain ⟨ψ, hψ₁, hψ₂⟩ := etale_lift p₁ hp₁ s r z hz
  obtain ⟨φ, hφ₁, hφ₂⟩ := proEt_lift s hs (ψ.comp q₂) r (r.comp (IsLocalRing.residue R)) (by
    rw [← RingHom.comp_assoc, hψ₂, hzq, hz])
  have hmap : (I.map p₁).map ψ = I.map s := by rw [Ideal.map_map, hψ₁]
  have hmap2 : (I.map q₂).map ψ = (I.map s).map φ := by rw [Ideal.map_map, Ideal.map_map, hφ₁]
  refine ⟨ψ, φ, hψ₁, hψ₂, hφ₁, hφ₂, ?_, ?_, ?_⟩
  · intro a ha
    have e : φ (s a) = ψ (q₂ a) := by rw [← RingHom.comp_apply φ s, hφ₁]; rfl
    rw [e]
    exact stInt.map ψ (I.map p₁) (I.map s) 2 (q₂ a) hmap.le (hI a ha)
  · have e := (Ideal.map_mono (f := ψ) hrad).trans (Ideal.map_radical_le ψ)
    rwa [hmap, hmap2] at e
  · have e₁ : φ (s h) = ψ (q₂ h) := by rw [← RingHom.comp_apply φ s, hφ₁]; rfl
    have e₂ : s h = ψ (p₁ h) := by rw [← hψ₁]; rfl
    rw [e₁, e₂]
    exact hass.map ψ

end StrictLocalAlgebra
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TensorProduct
noncomputable section
namespace EtaleDuality
namespace ZeroLocusPreimage
open EtaleHenselLifting StrictLocalAlgebra TensorIdempotentLocal ClopenImmersionLift

theorem specMap_preimage_compl_zeroLocus {A R : Type} [CommRing A] [CommRing R] (s : A →+* R) (I : Ideal A) :
    (specMapOfRingHom₂ s) ⁻¹' (PrimeSpectrum.zeroLocus (I : Set A))ᶜ = (PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R))ᶜ := by
  have key : ∀ p : PrimeSpectrum R, PrimeSpectrum.comap s p ∈ PrimeSpectrum.zeroLocus (I : Set A) ↔
      p ∈ PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R) := fun p => by
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.comap_asIdeal,
      SetLike.coe_subset_coe, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
  ext p
  exact (key p).not

theorem zeroLocus_map_eq_of_radical {R : Type} [CommRing R] (J : Ideal R) (φ : R →+* R) (h₁ : J ≤ (J.map φ).radical)
    (h₂ : J.map φ ≤ J.radical) :
    PrimeSpectrum.zeroLocus ((J.map φ : Ideal R) : Set R) = PrimeSpectrum.zeroLocus (J : Set R) := by
  have e : J.radical = (J.map φ).radical :=
    le_antisymm (Ideal.radical_le_radical_iff.mpr h₁) (Ideal.radical_le_radical_iff.mpr h₂)
  rw [← PrimeSpectrum.zeroLocus_radical, ← e, PrimeSpectrum.zeroLocus_radical]

end ZeroLocusPreimage
open EtaleHenselLifting StrictLocalAlgebra TensorIdempotentLocal ClopenImmersionLift ZeroLocusPreimage

theorem stK0 (l : ℕ) (hu : StrictLocalizationExistsUnique) (hd : StDepth) (hgal : StGal) : CorrespondenceToStrictLocalisation l := by
  intro κ _ _ X f _ Z Y x _ _ hC
  obtain ⟨A, _, g, hget, I, h, a₁, a₂, B, _, p₂, b, p₁, z, Γ, _, _, C, q, σ, hZ, hY, ha₁, ha₂, hr₁, hr₂,
    hfin, het, hz, hx, hInt, hrad, hass, hl, hq, hσ, hσ1, hmul, htr, hW⟩ := hC
  obtain ⟨⟨R, _, _, s, r, hSH, hs, hsr⟩, -⟩ := hu κ (z.comp p₁)
  have := hSH
  obtain ⟨ψ, φ, hψ₁, hψ₂, hφ₁, hφ₂, hI', hrad', hass'⟩ := StrictLocalAlgebra.algPart I h p₁
    ((algebraMap B (Localization.Away b)).comp p₂) het s hs r z hsr.symm
    (by rw [← RingHom.comp_assoc, ← hz]) hInt hrad hass
  letI : Algebra A B := p₂.toAlgebra
  letI : Algebra A R := s.toAlgebra
  have : Module.Finite A B := hfin
  have hφ' : φ.comp (algebraMap A R) = (ψ.comp (algebraMap B (Localization.Away b))).comp (algebraMap A B) := hφ₁
  obtain ⟨hsurj, e, he, hker⟩ := coreFactor (κ := κ) (Bb := Localization.Away b) (R' := R) b p₁ het s hs hs r r z ψ φ
    hψ₁ hψ₂ hφ' hφ₂
  have hk : specMapOfRingHom₂ (ψ.comp (algebraMap B (Localization.Away b))) ≫ specMapOfRingHom₂ (algebraMap A B) =
      specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap A R) := by
    rw [spm_comp_spm₂, spm_comp_spm₂, hφ']
  obtain ⟨hop, hcl⟩ := pullback_lift_open_closed_immersion φ _ hφ' hk hsurj e he hker
  let U₀ : (Sp A).Opens := ⟨(PrimeSpectrum.zeroLocus (I : Set A))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let U : (Sp R).Opens :=
    ⟨(PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have hU : (U : Set (Sp R)) = specMapOfRingHom₂ (algebraMap A R) ⁻¹' U₀ := (specMap_preimage_compl_zeroLocus s I).symm
  obtain ⟨hW1, hW2, hW3⟩ := hW U₀ rfl
  have hrange : specMapOfRingHom₂ (algebraMap A B) ⁻¹' (U₀ : Set (Sp A)) ⊆ Set.range q := by
    rw [hq]; exact (specMap_preimage_compl_zeroLocus p₂ I).le
  have : Module.Flat A R := hd.2.1 s hs
  obtain ⟨hreg₁, hreg₂⟩ := hd.2.2 (A := A) (R := R) a₁ a₂ hr₁ hr₂
  have hsa : ∀ a ∈ I, algebraMap A R a ∈ I.map s := fun a ha => Ideal.mem_map_of_mem s ha
  have hid := hd.1 (I.map s) (algebraMap A R a₁) (algebraMap A R a₂) (hsa _ ha₁) (hsa _ ha₂) hreg₁ hreg₂
  have hrad2 : (I.map s).map φ ≤ (I.map s).radical := by
    rw [Ideal.map_map]
    refine Ideal.map_le_of_le_comap fun a ha => ?_
    exact stInt.rad (I.map s) 2 (φ (s a)) (by norm_num) (hI' a ha)
  have hpre : ((specMapOfRingHom₂ φ ⁻¹ᵁ U : (Sp R).Opens) : Set (Sp R)) = (U : Set (Sp R)) := by
    change specMapOfRingHom₂ φ ⁻¹' (U : Set (Sp R)) = _
    change specMapOfRingHom₂ φ ⁻¹' (PrimeSpectrum.zeroLocus ((I.map s : Ideal R) : Set R))ᶜ = _
    rw [specMap_preimage_compl_zeroLocus φ (I.map s), zeroLocus_map_eq_of_radical (I.map s) φ hrad' hrad2]
    rfl
  obtain ⟨hfinφ, hetφ, hcount⟩ := @hgal (Sp A) (Sp R) C (Sp B) (Sp R) (specMapOfRingHom₂ (algebraMap A R))
    (specMapOfRingHom₂ (algebraMap A B)) (by rw [IsFinite.SpecMap_iff]; exact hfin) q (specMapOfRingHom₂ φ) _ hk hop hcl U₀ U hU hW1 hW2 hW3
    hrange Γ _ _ σ hσ hσ1 hmul htr (hid U rfl) (hid _ hpre) (fun hne => by rw [hpre]; exact hne)
  refine ⟨A, inferInstance, g, hget, I, h, R, inferInstance, hSH, s, φ, r, hZ, hY, hs, ?_, hI', hrad', hass',
    hfinφ, fun W hWU => ?_⟩
  · rw [hsr]; exact hx
  · have e : W = U := TopologicalSpace.Opens.ext hWU
    subst e
    exact ⟨hetφ, fun y hy hdiv => hl (hdiv.trans (hcount y hy))⟩

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DegreeDivisibility
open RelativePullbackSurjective

theorem div_main {S₀ S C B S' : SmallScheme₂} (g : S ⟶ S₀) (b : B ⟶ S₀) (q : C ⟶ B) (f : S' ⟶ S) (k : S' ⟶ B)
    (hk : k ≫ b = f ≫ g) [IsOpenImmersion (pullback.lift k f hk)] [IsClosedImmersion (pullback.lift k f hk)]
    (U₀ : S₀.Opens) [IsFinite (pullback.snd (q ≫ b) g ∣_ (g ⁻¹ᵁ U₀))]
    [Etale (pullback.snd (q ≫ b) g ∣_ (g ⁻¹ᵁ U₀))] [IsFinite f] [Etale (f ∣_ (g ⁻¹ᵁ U₀))]
    [PreconnectedSpace (g ⁻¹ᵁ U₀).toScheme] [PreconnectedSpace (f ⁻¹ᵁ (g ⁻¹ᵁ U₀)).toScheme]
    (hrange : b ⁻¹' U₀ ⊆ Set.range q) (Γ : Type) [Group Γ] [Finite Γ] (σ : Γ → (C ⟶ C))
    (hσb : ∀ γ, σ γ ≫ q ≫ b = q ≫ b) (hσ1 : σ 1 = 𝟙 C) (hσm : ∀ γ γ', σ (γ * γ') = σ γ' ≫ σ γ)
    (hst : ∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ b = y.x ≫ q ≫ b → ∃! γ, y.x ≫ σ γ = y')
    (x₀ : S') (hx₀ : f x₀ ∈ g ⁻¹ᵁ U₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ S)
    (hy : y (IsLocalRing.closedPoint Ω) ∈ g ⁻¹ᵁ U₀) :
    Nat.card {z : Sp Ω ⟶ S' // z ≫ f = y} ∣ Nat.card Γ := by
  classical
  set V := g ⁻¹ᵁ U₀ with hV
  set ι := pullback.lift k f hk with hι
  set pX := pullback.snd (q ≫ b) g with hpX
  set pY := pullback.snd b g with hpY
  set r := baseChangeMap₂ g b q with hrr
  have hr : r ≫ pY = pX := rrMap_comp_snd g b q
  have hf : ι ≫ pY = f := pullback.lift_snd _ _ _
  set t₀ : Sp Ω := IsLocalRing.closedPoint Ω with ht₀
  let T := {c : Sp Ω ⟶ pullback (q ≫ b) g // c ≫ pX = y}
  let act : Γ → T → T := fun γ c => ⟨c.1 ≫ baseChangeEndo₂ g b q (σ γ) (hσb γ), by rw [Category.assoc, baseChangeEndo_snd, c.2]⟩
  have h_mul : ∀ a a' c, act (a * a') c = act a (act a' c) := by
    intro a a' c; apply Subtype.ext; show c.1 ≫ _ = (c.1 ≫ _) ≫ _
    rw [Category.assoc, baseChangeEndo_congr g b q _ _ _ (by rw [Category.assoc, hσb, hσb]) (hσm a a'), baseChangeEndo_comp]
  have h_one : ∀ c, act 1 c = c := by
    intro c; apply Subtype.ext; show c.1 ≫ _ = c.1
    rw [baseChangeEndo_congr g b q _ _ _ (by rw [Category.id_comp]) hσ1, baseChangeEndo_id, Category.comp_id]
  have h_st : ∀ c c' : T, ∃! γ, act γ c = c' := by
    intro c c'
    obtain ⟨γ, hγ, hu⟩ := FibreSetCardinality.st_T g b q σ hσb hst y c.1 c'.1 c.2 c'.2
    exact ⟨γ, Subtype.ext hγ, fun γ' h => hu γ' (congrArg Subtype.val h)⟩
  have hpt : ∀ c : T, pX (c.1 t₀) ∈ V := fun c => by rw [← Scheme.Hom.comp_apply, c.2]; exact hy
  have hsXpt : ∀ γ x, pX (baseChangeEndo₂ g b q (σ γ) (hσb γ) x) = pX x := fun γ x => by
    rw [← Scheme.Hom.comp_apply, baseChangeEndo_snd]
  let 𝓔 : Set (Set T) := {E | ∃ O : (pullback (q ≫ b) g).Opens, O ≤ pX ⁻¹ᵁ V ∧
      IsOpen ((pX ⁻¹ᵁ V : Set ↥(pullback (q ≫ b) g)) \ (O : Set ↥(pullback (q ≫ b) g))) ∧
      E = {c | c.1 t₀ ∈ O}}
  have h_inter : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ∩ E' ∈ 𝓔 := by
    rintro _ ⟨O, hO, hcl, rfl⟩ _ ⟨O', hO', hcl', rfl⟩
    refine ⟨O ⊓ O', inf_le_left.trans hO, ?_, rfl⟩
    rw [TopologicalSpace.Opens.coe_inf, Set.sdiff_inter]; exact hcl.union hcl'
  have h_tr : ∀ E ∈ 𝓔, ∀ γ, act γ ⁻¹' E ∈ 𝓔 := by
    rintro _ ⟨O, hO, hcl, rfl⟩ γ
    refine ⟨baseChangeEndo₂ g b q (σ γ) (hσb γ) ⁻¹ᵁ O, fun x hx => ?_, ?_, ?_⟩
    · show pX x ∈ V; rw [← hsXpt γ x]; exact hO hx
    · convert hcl.preimage (baseChangeEndo₂ g b q (σ γ) (hσb γ)).continuous using 1
      ext x; simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe, Scheme.Hom.mem_preimage, hsXpt]
    · ext c; show (c.1 ≫ _) t₀ ∈ O ↔ _; rw [Scheme.Hom.comp_apply]; rfl
  let π : T → (Sp Ω ⟶ pullback b g) := fun c => c.1 ≫ r
  let Fs : Set (Sp Ω ⟶ pullback b g) := {w | ∃ z : Sp Ω ⟶ S', z ≫ f = y ∧ z ≫ ι = w}
  have hclosed : IsClosed (Set.range ι) := ι.isClosedEmbedding.isClosed_range
  let OD : (pullback (q ≫ b) g).Opens := pX ⁻¹ᵁ V ⊓ r ⁻¹ᵁ ι.opensRange
  have hOD : OD ≤ pX ⁻¹ᵁ V := inf_le_left
  have hclD : IsOpen ((pX ⁻¹ᵁ V : Set ↥(pullback (q ≫ b) g)) \ (OD : Set ↥(pullback (q ≫ b) g))) := by
    have : (pX ⁻¹ᵁ V : Set ↥(pullback (q ≫ b) g)) \ (OD : Set ↥(pullback (q ≫ b) g)) =
        (pX ⁻¹ᵁ V : Set ↥(pullback (q ≫ b) g)) ∩ r ⁻¹' (Set.range ι)ᶜ := by
      ext x; simp only [OD, TopologicalSpace.Opens.coe_inf, Set.mem_sdiff, Set.mem_inter_iff,
        SetLike.mem_coe, Scheme.Hom.mem_preimage, Set.mem_preimage, Set.mem_compl_iff,
        ← Scheme.Hom.coe_opensRange]
      tauto
    rw [this]; exact (pX ⁻¹ᵁ V).isOpen.inter (hclosed.isOpen_compl.preimage r.continuous)
  have hιOD : ∀ x ∈ OD, r x ∈ Set.range ι := fun x hx => by
    rw [← Scheme.Hom.coe_opensRange]; exact hx.2
  have hmemD : ∀ c : T, π c ∈ Fs ↔ c.1 t₀ ∈ OD := fun c => by
    change (∃ z : Sp Ω ⟶ S', z ≫ f = y ∧ z ≫ ι = c.1 ≫ r) ↔ _
    rw [FibreSetCardinality.mem_Fs g b q f k hk y c.1 c.2]
    refine ⟨fun h => ⟨hpt c, ?_⟩, fun h => ?_⟩
    · show r (c.1 t₀) ∈ (ι.opensRange : Set _); rw [Scheme.Hom.coe_opensRange]; exact h
    · exact hιOD _ h
  have hD : π ⁻¹' Fs ∈ 𝓔 := ⟨OD, hOD, hclD, by ext c; exact hmemD c⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, r x₁ = ι x₀ := by
    apply rr_surj g b q
    apply hrange
    have e1 : pY (ι x₀) = f x₀ := by
      have := congrArg (fun h => h x₀) hf; simpa only [Scheme.Hom.comp_apply] using this
    have e2 : b (pullback.fst b g (ι x₀)) = g (pY (ι x₀)) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    show b (pullback.fst b g (ι x₀)) ∈ U₀
    rw [e2, e1]; exact hx₀
  have hx₁D : x₁ ∈ OD := by
    refine ⟨?_, ?_⟩
    · show pX x₁ ∈ V; rw [← hr, Scheme.Hom.comp_apply, hx₁, ← Scheme.Hom.comp_apply, hf]; exact hx₀
    · show r x₁ ∈ (ι.opensRange : Set _); rw [hx₁, Scheme.Hom.coe_opensRange]; exact ⟨x₀, rfl⟩
  obtain ⟨c, hc, hcD⟩ := OpenPullbackLift.exists_pt pX V OD hOD hclD x₁ hx₁D y hy
  let c₀ : T := ⟨c, hc⟩
  have hc₀ : π c₀ ∈ Fs := (hmemD c₀).mpr hcD
  have hdeg : ∀ E ∈ 𝓔, E ⊆ π ⁻¹' Fs → ∀ w ∈ Fs, ∀ w' ∈ Fs,
      Nat.card {c // c ∈ E ∧ π c = w} = Nat.card {c // c ∈ E ∧ π c = w'} := by
    rintro _ ⟨O, hO, hcl, rfl⟩ hsub _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    have hO'' : O ⊓ OD ≤ pX ⁻¹ᵁ V := inf_le_left.trans hO
    have hcl'' : IsOpen ((pX ⁻¹ᵁ V : Set ↥(pullback (q ≫ b) g)) \ ((O ⊓ OD : (pullback (q ≫ b) g).Opens) :
        Set ↥(pullback (q ≫ b) g))) := by
      rw [TopologicalSpace.Opens.coe_inf, Set.sdiff_inter]; exact hcl.union hclD
    have hι'' : ∀ x ∈ O ⊓ OD, r x ∈ Set.range ι := fun x hx => hιOD x hx.2
    have e : ∀ z₁ : Sp Ω ⟶ S', Nat.card {c // c ∈ {c : T | c.1 t₀ ∈ O} ∧ π c = z₁ ≫ ι} =
        Nat.card {c : T // c.1 t₀ ∈ O ⊓ OD ∧ c.1 ≫ r = z₁ ≫ ι} := fun z₁ =>
      Nat.card_congr (Equiv.subtypeEquivRight (fun c =>
        ⟨fun h => ⟨⟨h.1, (hmemD c).mp (hsub h.1)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩))
    rw [e, e]
    exact FibreDegreeEquality.deg_eq pX pY r hr ι f hf V (O ⊓ OD) hO'' hι'' hcl'' y hy z z' hz hz'
  have := FiniteSetCountingDivisibility.core act h_mul h_one h_st 𝓔 h_inter h_tr π Fs hD c₀ hc₀ hdeg
  rwa [FibreSetCardinality.card_Fs g b f k hk y]

end DegreeDivisibility
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality

theorem stGal : StGal := by
  intro S₀ S C B S' g b _ q f k hk _ _ U₀ U hU hbU hqbU hqbF hrange Γ _ _ σ hσb hσ1 hσm hst hidU hidS' hne
  obtain rfl : U = g ⁻¹ᵁ U₀ := TopologicalSpace.Opens.ext (by rw [hU]; rfl)
  have hfι : pullback.lift k f hk ≫ pullback.snd b g = f := pullback.lift_snd _ _ _
  have hfin : IsFinite f := by rw [← hfι]; infer_instance
  have het : Etale (f ∣_ (g ⁻¹ᵁ U₀)) := by
    have h3 : Etale (pullback.snd b g ∣_ (g ⁻¹ᵁ U₀)) :=
      RestrictionPullbackSquares.morphismRestrict_baseChange (IsPullback.of_hasPullback b g) U₀ @Etale hbU
    have h2 : Etale (pullback.lift k f hk ∣_ (pullback.snd b g ⁻¹ᵁ (g ⁻¹ᵁ U₀))) := inferInstance
    have key : Etale ((pullback.lift k f hk ≫ pullback.snd b g) ∣_ (g ⁻¹ᵁ U₀)) := by
      rw [morphismRestrict_comp]
      refine @Etale.etale_comp _ _ _ _ _ ?_ h3
      exact h2
    rwa [hfι] at key
  have : IsFinite (pullback.snd (q ≫ b) g ∣_ (g ⁻¹ᵁ U₀)) :=
    RestrictionPullbackSquares.morphismRestrict_baseChange (IsPullback.of_hasPullback (q ≫ b) g) U₀ @IsFinite hqbF
  have : Etale (pullback.snd (q ≫ b) g ∣_ (g ⁻¹ᵁ U₀)) :=
    RestrictionPullbackSquares.morphismRestrict_baseChange (IsPullback.of_hasPullback (q ≫ b) g) U₀ @Etale hqbU
  have : PreconnectedSpace (g ⁻¹ᵁ U₀).toScheme := PreconnectedOfIdempotents.preconnectedSpace_of_idempotent_trivial _ hidU
  have : PreconnectedSpace (f ⁻¹ᵁ (g ⁻¹ᵁ U₀)).toScheme := PreconnectedOfIdempotents.preconnectedSpace_of_idempotent_trivial _ hidS'
  refine ⟨hfin, het, fun y hy => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne ⟨y.pt, hy⟩
  exact DegreeDivisibility.div_main g b q f k hk U₀ hrange Γ σ hσb hσ1 hσm hst x₀ hx₀ y.x hy

end EtaleDuality
end
end
