import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1

theorem fs_inj {α β : Type} (Φ : α → β) (hΦ : Function.Injective Φ) (F : β → ℤ)
    (hF : (Function.support F).Finite) (hr : ∀ b, F b ≠ 0 → ∃ a, Φ a = b) :
    ∑ᶠ b, F b = ∑ᶠ a, F (Φ a) := by
  set t := hF.toFinset
  set s := t.preimage Φ hΦ.injOn
  rw [fs_eq F t fun b hb => hF.mem_toFinset.2 hb, fs_eq _ s fun a ha => by
    rw [Finset.mem_preimage]; exact hF.mem_toFinset.2 ha, ← Finset.sum_image hΦ.injOn]
  refine (Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; exact Finset.mem_preimage.1 ha
  · by_contra h0
    obtain ⟨a, rfl⟩ := hr b h0
    exact hb' (Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hb))

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  (J : Inc (C := C) ψ)
include J

theorem Inc.rest_ι_mul (x : GLw w N) {y : UnitarySimilitudeGroupType B C} (hy : cwG ψ y = 1) : J.rest (J.ι x * y) = y := by
  rw [Inc.rest, map_mul, J.splitComponentGL_inclusion, hy, mul_one, inv_mul_cancel_left]
theorem Inc.rest_mul (a b : UnitarySimilitudeGroupType B C) : J.rest (a * b) = J.rest a * J.rest b := by
  conv_lhs => rw [J.dec a, J.dec b]
  rw [mul_assoc, ← mul_assoc (J.rest a), ← J.comm', mul_assoc, ← mul_assoc, ← map_mul]
  exact J.rest_ι_mul _ (by rw [map_mul, J.rest_w, J.rest_w, one_mul])
theorem Inc.rest_ι (x : GLw w N) : J.rest (J.ι x) = 1 := by
  have := J.rest_ι_mul x (y := 1) (map_one _); rwa [mul_one] at this

variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ)
include hK

theorem Inc.exists_local_inv_mul_mem_iff_rest_mem (δ : UnitarySimilitudeGroupType B C) : (∃ a, AtW w a ∧ a⁻¹ * δ ∈ K) ↔ J.rest δ ∈ K := by
  constructor
  · rintro ⟨a, ha, h⟩
    rw [J.isLocalAtPlace_iff] at ha
    have := J.rest_K hK h
    rwa [ha, ← map_inv, J.rest_mul, J.rest_ι, one_mul] at this
  · intro h; exact ⟨_, J.atW (cwG ψ δ), h⟩

theorem Inc.globalHeckeLift_eq_ite (D : GLw w N → ℤ) (δ : UnitarySimilitudeGroupType B C) :
    upW K ψ D δ = if J.rest δ ∈ K then D (cwG ψ δ) else 0 := by
  unfold upW; rw [if_congr (J.exists_local_inv_mul_mem_iff_rest_mem hK δ) rfl rfl]

theorem Inc.globalHeckeLift_localEmbedding (D : GLw w N → ℤ) (g : GLw w N) : upW K ψ D (J.ι g) = D g := by
  rw [J.globalHeckeLift_eq_ite hK, J.rest_ι, if_pos (one_mem _), J.splitComponentGL_inclusion]

theorem Inc.localEmbedding_mem_level_of_integral {g : GLw w N} (hg : g ∈ KOs w N) : J.ι g ∈ K := J.ι_K hK ((mem_integralGL₂ w N).1 hg)

def Inc.Φ (y : GLw w N ⧸ KOs w N) : UnitarySimilitudeGroupType B C ⧸ K := ((J.ι y.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K)

theorem Inc.Φ_inj : Function.Injective (J.Φ (K := K)) := by
  intro y y' e
  rw [Inc.Φ, Inc.Φ, QuotientGroup.eq, ← map_inv, ← map_mul, J.ι_K_iff hK] at e
  rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y', QuotientGroup.eq]
  exact (mem_integralGL₂ w N).2 e

theorem Inc.Φ_mk (g : GLw w N) : J.Φ (K := K) (g : GLw w N ⧸ KOs w N) = ((J.ι g : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) := by
  obtain ⟨a, ha, e⟩ := mk_out_mul (KOs w N) g
  rw [Inc.Φ, e, map_mul, QuotientGroup.mk_mul_of_mem _ (J.localEmbedding_mem_level_of_integral hK ha)]

theorem Inc.transfer (G : UnitarySimilitudeGroupType B C → ℤ) (hG : IsRightInvariantUnder₂ K G) (hs : ∀ δ, J.rest δ ∉ K → G δ = 0)
    (hf : {x : UnitarySimilitudeGroupType B C ⧸ K | G x.out ≠ 0}.Finite) :
    ∑ᶠ x : UnitarySimilitudeGroupType B C ⧸ K, G x.out = ∑ᶠ y : GLw w N ⧸ KOs w N, G (J.ι y.out) := by
  rw [fs_inj (J.Φ (K := K)) (J.Φ_inj hK) (fun x => G x.out) hf]
  · exact finsum_congr fun y => isRightInvariantUnder_out K hG _
  · intro x hx
    have hr : J.rest x.out ∈ K := by by_contra h; exact hx (hs _ h)
    refine ⟨(cwG ψ x.out : GLw w N ⧸ KOs w N), ?_⟩
    rw [J.Φ_mk hK]
    conv_rhs => rw [← QuotientGroup.out_eq' x, J.dec x.out]
    rw [QuotientGroup.mk_mul_of_mem _ hr]

theorem Inc.heckeFunction_globalHeckeLift {D : GLw w N → ℤ} (hD : HFn (KOs w N) D) : HFn K (upW K ψ D) := by
  have hw : ∀ a ∈ K, cwG ψ a ∈ KOs w N := fun a ha => (mem_integralGL₂ w N).2 (J.w_K hK ha)
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · rw [J.globalHeckeLift_eq_ite hK, J.globalHeckeLift_eq_ite hK, J.rest_mul, map_mul, hl _ hD _ (hw a ha)]
    exact if_congr ⟨fun h => by simpa using mul_mem (inv_mem (J.rest_K hK ha)) h,
      fun h => mul_mem (J.rest_K hK ha) h⟩ rfl rfl
  · rw [J.globalHeckeLift_eq_ite hK, J.globalHeckeLift_eq_ite hK, J.rest_mul, map_mul, hr _ hD _ _ (hw a ha)]
    exact if_congr ⟨fun h => by simpa using mul_mem h (inv_mem (J.rest_K hK ha)),
      fun h => mul_mem h (J.rest_K hK ha)⟩ rfl rfl
  · refine ((hD.2.image (J.Φ (K := K)))).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [J.globalHeckeLift_eq_ite hK] at hx
    by_cases hrK : J.rest x.out ∈ K
    · rw [if_pos hrK] at hx
      refine ⟨(cwG ψ x.out : GLw w N ⧸ KOs w N), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]; rwa [isRightInvariantUnder_out _ (hr _ hD)]
      · rw [J.Φ_mk hK]
        conv_rhs => rw [← QuotientGroup.out_eq' x, J.dec x.out]
        rw [QuotientGroup.mk_mul_of_mem _ hrK]
    · rw [if_neg hrK] at hx; exact absurd rfl hx
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem not_opp_self : ¬ Opp E₀ w w := fun h => by
  obtain ⟨x, hx, -, hx'⟩ := h.2; exact hx' hx

theorem localComponent_eq_one_of_isOppositeCentral {a : ℚ} {c : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w a c) : cw ψ c = 1 := by
  obtain ⟨z, e, hz⟩ := h
  rw [cw, e, localComponent_tmul, hz, if_neg not_opp_self, ← Algebra.TensorProduct.one_def, map_one]

theorem finrank_act (M : Model T E₀ K ψ) (v : Over k w) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) :
    Module.finrank (Ew k w) (M.W v (T.act p δ)) = Module.finrank (Ew k w) (M.W v p) := by
  rw [M.W_act]
  let e : (Fin N → Ew k w) ≃ₗ[Ew k w] (Fin N → Ew k w) :=
    LinearEquiv.ofLinear (cw ψ δ⁻¹).mulVecLin (cw ψ δ).mulVecLin
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, splitComponent_inv_mul])
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, splitComponent_mul_inv])
  have h : (M.W v p).comap (cw ψ δ).mulVecLin = (M.W v p).map e.toLinearMap := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · intro hx; exact ⟨_, hx, by simp [e, Matrix.mulVec_mulVec, splitComponent_inv_mul]⟩
    · rintro ⟨y, hy, rfl⟩; simpa [e, Matrix.mulVec_mulVec, splitComponent_mul_inv] using hy
  rw [h, LinearEquiv.finrank_map_eq]

theorem kills_conv (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K) {φ φ' : UnitarySimilitudeGroupType B C → ℤ}
    (h : HFn K φ) (h' : HFn K φ') (hk : M.Kills v φ') : M.Kills v (conv K φ φ') :=
  kl_conv K T.act (M.red v) {p | 2 ≤ Module.finrank (Ew k w) (M.W v p)} T.act_mul
    (fun p hp g => by simp only [Set.mem_ofPred_eq] at hp ⊢; rwa [finrank_act M v]) (fun p a ha => red_K M v hsm p ha)
    h h' hk

variable (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)
include J hK

theorem kills_globalHeckeLift (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K) (c : ℕ → UnitarySimilitudeGroupType B C)
    (hc : ∀ a : ℕ, IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) (c a)) {D : GLw w N → ℤ} (hD : HFn (KOs w N) D)
    (hk : VanishesOnLatticeClassesMod w N D) : M.Kills v (upW K ψ D) := by
  intro p hp z
  have hU := J.heckeFunction_globalHeckeLift hK hD
  rw [J.transfer hK (fun δ => if M.red v (T.act p δ) = z then upW K ψ D δ else 0)
    (fun g a ha => by dsimp only; rw [T.act_mul, red_K M v hsm _ ha, hr K hU g a ha])
    (fun δ hδ => by simp only [J.globalHeckeLift_eq_ite hK, if_neg hδ, ite_self])
    (hU.2.subset fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))]
  simp only [J.globalHeckeLift_localEmbedding hK]
  set W := M.W v p
  have key : ∀ g₁ g₂ : GLw w N, W.mkQ '' lat w N g₁ = W.mkQ '' lat w N g₂ →
      Valued.v g₁.val.det = Valued.v g₂.val.det →
      M.red v (T.act p (J.ι g₁)) = M.red v (T.act p (J.ι g₂)) := by
    refine lat_key W (fun g => M.red v (T.act p (J.ι g)))
      (fun a g => M.red v (T.act p (J.ι g * c a))) (fun a y z => v.Fr a y z) ?_
      (fun a y₁ y₂ z h₁ h₂ => fr_inj v h₁ h₂)
    intro g δ a hI hdet hlat
    have := M.frob v (T.act p (J.ι g)) (J.ι δ) (c a) a (J.atW δ) (by rw [← map_inv, J.splitComponent_inclusion]; exact hI)
      (fun y hy => by
        obtain ⟨y', hy', hm⟩ := hlat y hy
        refine ⟨y', hy', ?_⟩
        rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, J.splitComponent_inclusion, J.splitComponent_inclusion]; exact hm)
      (by rw [J.splitComponent_inclusion]; exact hdet) (hc a)
    rwa [← T.act_mul, ← mul_assoc, ← map_mul] at this
  let ρ : GLw w N → Set ((Fin N → Ew k w) ⧸ W) × WithZero (Multiplicative ℤ) :=
    fun g => (W.mkQ '' lat w N g, Valued.v g.val.det)
  let P : Set ((Fin N → Ew k w) ⧸ W) × WithZero (Multiplicative ℤ) → Prop :=
    fun b => ∃ g₀, ρ g₀ = b ∧ M.red v (T.act p (J.ι g₀)) = z
  have exists_place_above₆ : ∀ b, ∑ᶠ y : GLw w N ⧸ KOs w N, (if ρ y.out = b then D y.out else 0) = 0 := by
    intro b
    by_cases hb : ∃ g₀, ρ g₀ = b
    · obtain ⟨g₀, rfl⟩ := hb
      refine Eq.trans ?_ (hk W hp g₀)
      exact finsum_congr fun y => by simp only [ρ, Prod.mk.injEq]
    · exact finsum_eq_zero_of_forall_eq_zero fun y => if_neg fun h => hb ⟨_, h⟩
  refine Eq.trans ?_ (fs_fibre (fun y : GLw w N ⧸ KOs w N => D y.out) hD.2 (fun y => ρ y.out) P (fun b => by convert exists_place_above₆ b))
  refine finsum_congr fun y => ?_
  have hiff : M.red v (T.act p (J.ι y.out)) = z ↔ P (ρ y.out) :=
    ⟨fun h => ⟨y.out, rfl, h⟩, fun ⟨g₀, e, h⟩ => (key _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)).symm.trans h⟩
  by_cases h1 : M.red v (T.act p (J.ι y.out)) = z
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
section
variable {E : Type} [Field E] {N : ℕ} [NeZero N]
def R0 (X : Matrix (Fin N) (Fin N) E) : Prop := ∀ i j, (i ≠ 0 ∨ j = 0) → X i j = 0
def Uni (g : Matrix (Fin N) (Fin N) E) : Prop := ∀ i j, (i ≠ 0 ∨ j = 0) → g i j = if i = j then 1 else 0

theorem uni_iff {g : Matrix (Fin N) (Fin N) E} : Uni g ↔ R0 (g - 1) := by
  simp only [Uni, R0, Matrix.sub_apply, Matrix.one_apply, sub_eq_zero]

theorem r0_ne {X : Matrix (Fin N) (Fin N) E} (h : R0 X) {i j} (hne : X i j ≠ 0) : i = 0 ∧ j ≠ 0 := by
  by_contra hc; rw [not_and_or, not_not] at hc; exact hne (h i j (hc.imp id id))

theorem r0_mul {X Y : Matrix (Fin N) (Fin N) E} (hX : R0 X) (hY : R0 Y) : X * Y = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · rw [hk, hX i 0 (Or.inr rfl), zero_mul]
  · rw [hY k j (Or.inl hk), mul_zero]

theorem r0_conj {a b X : Matrix (Fin N) (Fin N) E} (ha : IsBlockUpperTriangular₅ a) (hb : IsBlockUpperTriangular₅ b) (hX : R0 X) : R0 (a * X * b) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk => by rw [hX k l (Or.inl hk), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rcases hij with hi | hj
  · rw [ha i hi, zero_mul, zero_mul]
  · subst hj
    by_cases hl : l = 0
    · rw [hl, hX 0 0 (Or.inr rfl), mul_zero, zero_mul]
    · rw [hb l hl, mul_zero]

theorem bd_uni_bd {a b ν : Matrix (Fin N) (Fin N) E} (ha : IsBlockUpperTriangular₅ a) (hb : IsBlockUpperTriangular₅ b) (hν : Uni ν) :
    ∀ i j, (i ≠ 0 ∨ j = 0) → (a * ν * b) i j = (a * b) i j := by
  intro i j hij
  have h := r0_conj ha hb (uni_iff.1 hν) i j hij
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero] at h
  exact h

theorem uni_mul {a b : Matrix (Fin N) (Fin N) E} (ha : Uni a) (hb : Uni b) : Uni (a * b) := by
  rw [uni_iff] at *
  have e : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by noncomm_ring
  rw [e, r0_mul ha hb, add_zero]
  intro i j h; rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]

theorem uni_inv {a : GL (Fin N) E} (ha : Uni a.val) : Uni (a⁻¹).val := by
  have hX := uni_iff.1 ha
  have e : (a⁻¹).val = 1 - (a.val - 1) := by
    have h1 : a.val * (1 - (a.val - 1)) = 1 := by
      have := r0_mul hX hX
      calc a.val * (1 - (a.val - 1)) = 1 - (a.val - 1) * (a.val - 1) := by noncomm_ring
        _ = 1 := by rw [this, sub_zero]
    calc (a⁻¹).val = (a⁻¹).val * (a.val * (1 - (a.val - 1))) := by rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [uni_iff, e]
  intro i j h
  have := hX i j h
  simp only [Matrix.sub_apply] at this ⊢
  linear_combination (-1 : E) * this

theorem uni_conj (m n : GL (Fin N) E) (hm : IsBlockUpperTriangular₅ m.val) (hm' : IsBlockUpperTriangular₅ (m⁻¹).val) (hn : Uni n.val) :
    Uni (m * n * m⁻¹).val := by
  have h := r0_conj hm hm' (uni_iff.1 hn)
  rw [uni_iff]
  have e : (m * n * m⁻¹).val - 1 = m.val * (n.val - 1) * (m⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Units.val_mul]
    rw [← Units.val_mul m m⁻¹, mul_inv_cancel, Units.val_one]
  rw [e]; exact h

theorem isBlockUpperTriangular_of_unipotent {g : Matrix (Fin N) (Fin N) E} (h : Uni g) : IsBlockUpperTriangular₅ g := fun i hi => by
  rw [h i 0 (Or.inl hi), if_neg hi]

theorem uni_one : Uni (1 : Matrix (Fin N) (Fin N) E) := fun _ _ _ => Matrix.one_apply

theorem dg0_comm {t : E} {m : Matrix (Fin N) (Fin N) E} (hm : IsBlockDiagonal₂ m) :
    Matrix.diagonal (fun i => if i = 0 then t else 1) * m = m * Matrix.diagonal (fun i => if i = 0 then t else 1) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij; ring
  by_cases hi : i = 0
  · subst hi; rw [hm.2 j (Ne.symm hij)]; ring
  by_cases hj : j = 0
  · subst hj; rw [hm.1 i hi]; ring
  · rw [if_neg hi, if_neg hj, one_mul, mul_one]
end
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
section
variable {E : Type} [Field E] {N : ℕ} [NeZero N]
def FirstRowMatrix₃ (r : Fin N → E) : Matrix (Fin N) (Fin N) E := Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then r j else 0
theorem firstRowMatrix_property (r : Fin N → E) : R0 (FirstRowMatrix₃ r) := fun i j h => by
  simp only [FirstRowMatrix₃, Matrix.of_apply]; rw [if_neg]; tauto
def unipotentOfVector (r : Fin N → E) : GL (Fin N) E :=
  ⟨1 + FirstRowMatrix₃ r, 1 - FirstRowMatrix₃ r, by rw [add_mul, mul_sub, mul_sub, r0_mul (firstRowMatrix_property r) (firstRowMatrix_property r)]; simp,
    by rw [sub_mul, mul_add, mul_add, r0_mul (firstRowMatrix_property r) (firstRowMatrix_property r)]; simp⟩
theorem unipotentOfVector_inv_val (r : Fin N → E) : ((unipotentOfVector r)⁻¹).val = 1 - FirstRowMatrix₃ r := rfl

theorem bd_diag (d : Fin N → E) : IsBlockDiagonal₂ (Matrix.diagonal d) :=
  ⟨fun i hi => Matrix.diagonal_apply_ne _ hi, fun j hj => Matrix.diagonal_apply_ne _ (Ne.symm hj)⟩

theorem bd_inv' {x : GL (Fin N) E} (hx : IsBlockDiagonal₂ x.val) : IsBlockDiagonal₂ (x⁻¹).val :=
  bd_inv hx (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
end

variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ} [NeZero N]

theorem iwasawa_exists_levi_unipotent_integral_decomposition (g : GLw w N) : ∃ m n κ : GLw w N, IsBlockDiagonal₂ m.val ∧ Uni n.val ∧ κ ∈ IntegralGLSet w N ∧ g = m * n * κ := by
  obtain ⟨u, μ, κ, hκ, hu, e⟩ := SymplecticTransfer.iwasawa_GL (F := ↥k) (v := w) g
  rw [SymplecticTransfer.mem_integralGLSubgroup, isIntegralLocalMatrix_iff, isIntegralLocalMatrix_iff] at hκ
  set n₁ : GLw w N := unipotentOfVector fun j => u.val 0 j
  set t : GLw w N := SymplecticTransfer.tμ N w μ
  have hu0 : ∀ i : Fin N, i ≠ 0 → u.val i 0 = 0 := fun i hi => by
    rw [hu i 0 (Fin.zero_le i), Matrix.one_apply_ne hi]
  have hu00 : u.val 0 0 = 1 := by rw [hu 0 0 le_rfl, Matrix.one_apply_eq]
  have hm₁ : IsBlockDiagonal₂ (u * n₁⁻¹).val := by
    have hX : ∀ i j, (u.val * FirstRowMatrix₃ fun j => u.val 0 j) i j = u.val i 0 * (if j ≠ 0 then u.val 0 j else 0) := by
      intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by simp [FirstRowMatrix₃, hl])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [FirstRowMatrix₃]
    rw [Units.val_mul, unipotentOfVector_inv_val, Matrix.mul_sub, Matrix.mul_one]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [Matrix.sub_apply, hX, hu0 i hi]; simp
    · rw [Matrix.sub_apply, hX, hu00, if_pos hj]; simp
  have htd : t.val = Matrix.diagonal fun i => (SymplecticTransfer.unif w ^ μ i).val := rfl
  have htd' : (t⁻¹).val = Matrix.diagonal fun i => ((SymplecticTransfer.unif w ^ μ i)⁻¹).val := rfl
  refine ⟨u * n₁⁻¹ * t, t⁻¹ * n₁ * t, κ, ?_, ?_, hκ, ?_⟩
  · rw [Units.val_mul]; exact bd_mul hm₁ (htd ▸ bd_diag _)
  · have := uni_conj t⁻¹ n₁ (htd' ▸ (bd_diag _).1) (by rw [inv_inv, htd]; exact (bd_diag _).1)
      (uni_iff.2 (by simp only [n₁, unipotentOfVector]; simpa using firstRowMatrix_property _))
    rwa [inv_inv] at this
  · rw [e]; group

theorem exists_k (W : Submodule (Ew k w) (Fin N → Ew k w)) (hW : W ≠ ⊥) :
    ∃ κ ∈ IntegralGLSet w N, κ.val *ᵥ Pi.single 0 1 ∈ W := by
  obtain ⟨h, d, hd⟩ := adapt W
  have hd1 : 1 ≤ d := by
    by_contra hc
    refine hW ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h0 : (h⁻¹).val *ᵥ x = 0 := funext fun r => (hd x).1 hx r (by omega)
    rw [← mv_inv h x, h0, Matrix.mulVec_zero]
  have he : h.val *ᵥ Pi.single 0 1 ∈ W := (hd _).2 fun r hr => by
    rw [← mv_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, Pi.single_apply,
      if_neg (fun e => by rw [e] at hr; simp at hr; omega)]
  obtain ⟨b, κ, hκ, hb, e⟩ := iwasawa_decomposition₃ (h⁻¹)
  have hb' : UTr (b⁻¹).val := upperTriangular_inv hb
  have hc : (b⁻¹).val 0 0 ≠ 0 :=
    (isBlockUpperTriangular_of_mul_eq_one (fun i hi => hb' i 0 (Fin.pos_iff_ne_zero.2 hi)) (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).2
  have hbe : (b⁻¹).val *ᵥ Pi.single 0 1 = (b⁻¹).val 0 0 • Pi.single 0 1 := by
    funext i
    have : ((b⁻¹).val *ᵥ Pi.single 0 1) i = (b⁻¹).val i 0 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this, Pi.smul_apply, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg hi, smul_zero, hb' i 0 (Fin.pos_iff_ne_zero.2 hi)]
  have hh : h = κ⁻¹ * b⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
  refine ⟨κ⁻¹, ⟨hκ.2, by rw [inv_inv]; exact hκ.1⟩, ?_⟩
  rw [hh, mv_mul, hbe, Matrix.mulVec_smul] at he
  have := W.smul_mem ((b⁻¹).val 0 0)⁻¹ he
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem inv_mul_mem_integralGLSet_of_isBlockDiagonal {x x' ν : GLw w N} (hx : IsBlockDiagonal₂ x.val) (hx' : IsBlockDiagonal₂ x'.val) (hν : Uni ν.val)
    (h : x⁻¹ * ν * x' ∈ IntegralGLSet w N) : x⁻¹ * x' ∈ IntegralGLSet w N := by
  have key : ∀ a b n : GLw w N, IsBlockDiagonal₂ a.val → IsBlockDiagonal₂ b.val → Uni n.val → IsIntegralLocalMatrix₂ (a * n * b).val → IsIntegralLocalMatrix₂ (a * b).val := by
    intro a b n ha hb hn hi i j
    by_cases hij : i ≠ 0 ∨ j = 0
    · have := bd_uni_bd ha.1 hb.1 hn i j hij
      rw [Units.val_mul, Units.val_mul] at hi
      rw [Units.val_mul, ← this]; exact hi i j
    · push Not at hij
      rw [hij.1, Units.val_mul, (bd_mul ha hb).2 j hij.2, map_zero]; exact zero_le'
  refine ⟨key _ _ _ (bd_inv' hx) hx' hν h.1, ?_⟩
  have h2 := h.2
  rw [show (x⁻¹ * ν * x')⁻¹ = x'⁻¹ * ν⁻¹ * x⁻¹⁻¹ by group] at h2
  rw [show (x⁻¹ * x')⁻¹ = x'⁻¹ * x⁻¹⁻¹ by group]
  exact key _ _ _ (bd_inv' hx') (by rw [inv_inv]; exact hx) (uni_inv hν) h2
end B1
end UnitarySimilitudeShimura
end
end
