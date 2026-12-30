import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
noncomputable section
namespace ArtinSoluble.L.Crys.ArtinFormalism₂
open Blk

section
variable (C : Type) {A M ι Γ : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A] [AddCommGroup M] [Module A M]

variable (A) in
theorem exists_socle {m : M} (h : m ≠ 0) : ∃ a : A, a • m ≠ 0 ∧ ∀ x : A, x • a • m = algebraMap C A (IsJet.r x) • a • m := by
  have : IsNoetherianRing A := .of_finite C A
  obtain ⟨N, e⟩ := IsNoetherianRing.isNilpotent_nilradical A
  by_contra! c
  have (n : ℕ) : ∃ a ∈ nilradical A ^ n, a • m ≠ 0 := by
    induction n with
    | zero => exact ⟨1, by simpa⟩
    | succ n ih =>
      obtain ⟨a, ha, ne⟩ := ih
      obtain ⟨x, hx⟩ := c a ne
      rw [← sub_ne_zero, ← sub_smul, smul_smul] at hx
      exact ⟨_, pow_succ' (nilradical A) n ▸ Ideal.mul_mem_mul (mem_nilradical.2 (IsJet.nil (C := C) _ (by simp))) ha, hx⟩
  simpa [e] using this N

theorem indep_red [Fintype ι] {w : ι → Γ → A} : LinearIndependent C (fun i => red C (w i)) ↔ LinearIndependent A w := by
  simp only [Fintype.linearIndependent_iff, funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, red_apply, smul_eq_mul]
  refine ⟨fun h c e => funext_iff.1 (by_contra fun ne => ?_), fun h c e i => ?_⟩
  · obtain ⟨a, ne, s⟩ := exists_socle C A (m := c) ne
    refine ne (funext fun i => (Module.forall_dual_apply_eq_zero_iff C _).1 fun μ => h (fun i => μ (a * c i)) (fun g => ?_) i)
    rw [← μ.map_zero, ← mul_zero a, ← e g, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def]
    exact congrArg μ ((congrFun (s (w i g)) i).symm.trans (mul_rotate' ..))
  · have := CrystallineBlocks.isLocalRing C A
    obtain ⟨a, ne, s⟩ := exists_socle C A (one_ne_zero (α := A))
    simp only [smul_eq_mul, mul_one, ← Algebra.smul_def] at ne s
    refine (smul_eq_zero.1 (h (c · • a) (fun g => ?_) i)).resolve_right ne
    simp only [smul_mul_assoc, mul_comm a, s, smul_smul, ← Finset.sum_smul, e, zero_smul]

theorem indep_single [DecidableEq ι] (a : ι → ℕ) (Γ : ι → Type) (x : ∀ k : Σ b, Fin (a b), Γ k.1 → A) :
    LinearIndependent C (fun k : Σ b, Fin (a b) => Pi.single (M := fun b => Γ b → C) k.1 (red C (x k))) ↔
      ∀ b, LinearIndependent A (M := Γ b → A) fun l => x ⟨b, l⟩ := by
  refine ⟨fun h b => ?_, fun h => ?_⟩
  · have := h.comp (Sigma.mk b) sigma_mk_injective
    exact (indep_red C).1 (.of_comp (LinearMap.single C (fun b => Γ b → C) b) this)
  · have := Pi.linearIndependent_single (R := C) (Ms := fun b => Γ b → C) (fun b l => red C (x ⟨b, l⟩)) fun b => (indep_red C).2 (h b)
    exact this

theorem cocycle_pow_eq_zero [Group Γ] [TopologicalSpace Γ] {o : Γ} {ψ z : Γ → A} (h : z ∈ coc o ψ) {n : ℕ} [NeZero n] : z (o ^ n) = 0 :=
  Nat.le_induction (m := 1) (by rw [pow_one, h.2.1]) (fun n _ ih => by simp [pow_succ, h.2.2, h.2.1, ih]) n NeZero.one_le
end

variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {u : S.ι} (b : S.β) (μ : S.H b.1 →ₜ* Cˣ) {χ : S.X}

theorem indep_vec {x : S.Pos A} : LinearIndependent C (S.vec₀ x) ↔ ∀ b : S.β, LinearIndependent A (M := S.H b.1 → A) fun l => x ⟨b, l⟩ :=
  indep_single C (fun b : S.β => S.a b.1) (fun b => S.H b.1) x

theorem twist_recip₂ (η : (S.K u)ˣ →ₜ* Aˣ) (μ : S.H u →ₜ* Cˣ) (w) :
    (twist η (.id _) (onUnits μ) (recip w) : A) = η (recip w) * algebraMap C A (μ (weilToGalois w)) := by rw [← onUnits_recip]; rfl

abbrev hi := twist (S.δ b) (.id _) (onUnits μ)
abbrev lo := twist (onUnits (S.ψ b)) (.id _) (onUnits μ)

theorem shift : Shift (S.gap b) (hi b μ) (lo b μ) := fun x => by rw [twist_apply, twist_apply, CrystallineBlocks.δ_apply, mul_right_comm]

theorem isGal : CrystallineBlocks.IsGal (lo b μ) fun g => (μ g : C) • (S.ψ b g : A) :=
  ⟨S.ψ b * .comp ⟨Units.map (algebraMap C A).toMonoidHom, Continuous.units_map _ (continuous_algebraMap C A)⟩ μ,
    fun _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm, rfl⟩

def PowAgreesWithGeneralTwist (u : S.ι) (μ : S.H u →ₜ* Cˣ) : Prop := ∃ χ ∈ S.gen, ∀ g, μ g ^ p = χ (S.π u g) ^ p

variable {b μ}

theorem wt_lo (h : ∀ g, μ g ^ p = χ (S.π b.1 g) ^ p) (σ : Emb p (S.K b.1)) : wt (lo b μ) σ = wt (S.gal b χ) σ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) A
  refine ((NeZero.ne (p : ℚ_[p])).isUnit.map (algebraMap _ A)).mul_left_cancel ?_
  rw [map_natCast, ← wt_pow, ← wt_pow]
  congr 1; ext x
  simp only [Chars.pow_apply, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, Site.gal, twist_apply, mul_pow, ← map_pow (algebraMap C A)]
  congr 2; exact congrArg Units.val (h _)

theorem PowAgreesWithGeneralTwist.off (h : PowAgreesWithGeneralTwist b.1 μ) : Off (hi b μ) := CrystallineBlocks.off_of fun m t t1 sg => by
  obtain ⟨χ, gen, pw⟩ := h
  by_contra h
  have := CrystallineBlocks.isLocalRing C A
  have := S.charZero
  have l a : IsJet.r (C := C) (algebraMap (PadicAlgCl p) A a) = _ := CrystallineBlocks.lin_r p C A a
  simp only [avoids_iff, CrystallineBlocks.isUnit_iff C, not_exists, not_not, map_sub, sub_eq_zero, l] at h
  have s : Spec (IsJet.r (C := C) (A := A) : A →+* C) (hi b μ) (BlockBundleRank.X C m * BlockBundleRank.Abs _ C ^ t) :=
    ⟨CrystallineBlocks.hom_r S, fun x => (h x).trans (by simp [BlockBundleRank.X_val, BlockBundleRank.Abs_val])⟩
  have w σ : S.w b.1 σ χ = (m σ - S.gap b σ - S.wt b (side σ) : ℤ) := by
    have := s.wt_eq l σ
    rw [wt_mul, wt_pow, BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, (shift b μ).wt_eq, wt_lo pw, CrystallineBlocks.wt_gal] at this
    simp at this; push_cast; linear_combination -this
  have e : IsJet.r (C := C) (lo b μ (BlockBundleRank.P _) : A) = p ^ ∑ σ, (m σ - t - S.gap b σ) := by
    have p0 := NeZero.ne (p : C)
    have := s.eq (BlockBundleRank.P _)
    rw [shift b μ, BlockBundleRank.mul_val, BlockBundleRank.X_P, Chars.pow_apply, Units.val_pow_eq_pow_val, BlockBundleRank.Abs_val, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_P] at this
    simp only [BlockBundleRank.P_val, map_natCast, Finset.prod_pow_eq_pow_sum, map_pow, map_mul, map_zpow₀, RingHom.coe_coe] at this
    rw [Finset.sum_sub_distrib, zpow_sub₀ p0, ← Nat.cast_sum, zpow_natCast, eq_div_iff (pow_ne_zero _ p0), this, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p0]
    simp [sub_eq_add_neg, Finset.sum_add_distrib]
  obtain ⟨ξ, hξ⟩ := S.toral b
  have n g : ‖(μ g : C)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne p)).1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, pw, ← map_pow, Chars.norm_eq_one])
  replace e := congrArg norm e.symm
  rw [twist_apply, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, onUnits_apply, onUnits_apply, hξ, norm_mul, n, Chars.norm_eq_one, mul_one,
    norm_zpow, Pow.norm_p p C, zpow_eq_one_iff_right₀ (Pow.inv_p_pos p).le (Pow.inv_p_lt p).ne] at e
  have ne : (Finset.univ : Finset (Emb p (S.K b.1))).Nonempty := ⟨(S.K b.1).val, by simp⟩
  have k σ : (t = 0 → m σ - t - S.gap b σ < 0) ∧ (t ≠ 0 → 0 < m σ - t - S.gap b σ) := by
    have := mt (gen.2 _ σ _) (not_not.2 (w σ)); rw [abs_le] at this
    have := CrystallineBlocks.gap_eq b σ; have := abs_le.1 (S.wt_le b (side σ)); have := sg σ; omega
  by_cases z : t = 0
  exacts [(Finset.sum_neg (fun σ _ => (k σ).1 z) ne).ne e, (Finset.sum_pos (fun σ _ => (k σ).2 z) ne).ne' e]

theorem hi_inj {i j} {μ μ' : S.H u →ₜ* Cˣ} (h : ∀ g, μ' g ^ p = μ g ^ p) (e : hi (u, i) μ = hi (u, j) μ') : i = j ∧ μ = μ' := by
  have := S.charZero
  have e x : IsJet.r (C := C) (S.δ (u, i) x : A) * μ (art _ x) = IsJet.r (C := C) (S.δ (u, j) x : A) * μ' (art _ x) := by
    simpa [onUnits_apply] using congrArg (fun δ : (S.K u)ˣ →ₜ* Aˣ => IsJet.r (C := C) (δ x : A)) e
  obtain rfl : i = j := by_contra fun ne => by
    have e := congrArg (· ^ p) (e (BlockBundleRank.P _))
    simp only [mul_pow, ← Units.val_pow_eq_pow_val, h, Units.mul_left_inj] at e
    rw [CrystallineBlocks.δ_apply (u, i), CrystallineBlocks.δ_apply (u, j)] at e
    simp only [BlockBundleRank.P_val, map_natCast, Finset.prod_pow_eq_pow_sum, map_pow, map_mul, mul_pow, ← pow_mul] at e
    refine S.generic u i j ne (BlockBundleRank.P _) rfl p (((∑ σ, S.gap (u, j) σ) * p : ℕ) - ((∑ σ, S.gap (u, i) σ) * p : ℕ)) (NeZero.ne p) ?_
    rw [zpow_sub₀ (NeZero.ne _), zpow_natCast, zpow_natCast, eq_div_iff (NeZero.ne _)]
    refine mul_left_cancel₀ (pow_ne_zero p ((CrystallineBlocks.isUnit_iff C).1 (onUnits (S.ψ (u, j)) (BlockBundleRank.P _)).isUnit)) ?_
    rw [← mul_assoc, ← mul_pow, ← map_mul, ← Units.val_mul, mul_div_cancel]; exact e
  exact ⟨rfl, onUnits_injective (DFunLike.ext _ _ fun x => Units.ext (mul_left_cancel₀ ((CrystallineBlocks.isUnit_iff C).1 (Units.isUnit _)) (e x)))⟩

variable (b μ) in
theorem exists_down : ∃ r : H (hi b μ) →ₗ[A] coc (S.base b.1) fun g => (μ g : C) • (S.ψ b g : A),
    PowAgreesWithGeneralTwist b.1 μ → Function.Bijective r ∧ ∀ x, (isGal b μ).cls _ (r x) = (F.F b.1).shift (shift b μ) x := by
  obtain h | ⟨χ, gen, h⟩ := em' (PowAgreesWithGeneralTwist b.1 μ)
  · exact ⟨0, h.elim⟩
  have un : IsUnit ((μ (S.base b.1) : C) • (S.ψ b (S.base b.1) : A) - 1) := (CrystallineBlocks.isUnit_iff C).2 fun e => S.base_ne χ gen.1 b <|
    isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, by
      simp only [map_sub, map_smul, map_one, sub_eq_zero, smul_eq_mul] at e
      rw [mul_pow, ← Units.val_pow_eq_pow_val, ← h, Units.val_pow_eq_pow_val, ← mul_pow, e, one_pow]⟩
  let e := LinearEquiv.ofBijective ((isGal b μ).cls (S.base b.1))
    ⟨(isGal b μ).injective un, un.smul_bijective.2.forall.2 ((isGal b μ).exists_cls _)⟩
  exact ⟨e.symm.toLinearMap ∘ₗ (F.F b.1).shift (shift b μ), fun _ => ⟨e.symm.bijective.comp ((F.F b.1).shift_bijective S.odd _ (by
    simpa only [wtPoly, wt_lo h] using CrystallineBlocks.isUnit_wtPoly (gen.2 b.1).flat)), fun _ => e.apply_symm_apply _⟩⟩

variable (b μ) in
def down : H (hi b μ) →ₗ[A] S.H b.1 → A := Submodule.subtype _ ∘ₗ (exists_down F b μ).choose

theorem down_mem (x) : down F b μ x ∈ coc (S.base b.1) fun g => (μ g : C) • (S.ψ b g : A) := ((exists_down F b μ).choose x).2

theorem PowAgreesWithGeneralTwist.shift_eq (h : PowAgreesWithGeneralTwist b.1 μ) (x) : (F.F b.1).shift (shift b μ) x = ofGal _ fun g _ => down F b μ x g :=
  (((exists_down F b μ).choose_spec h).2 x).symm

theorem PowAgreesWithGeneralTwist.indep (h : PowAgreesWithGeneralTwist b.1 μ) {ι : Type} {x : ι → H (hi b μ)} (i : LinearIndependent A x) : LinearIndependent A fun l => down F b μ (x l) :=
  i.map' (down F b μ) (LinearMap.ker_eq_bot_of_injective (Subtype.val_injective.comp ((exists_down F b μ).choose_spec h).1.1))

variable (S) in
abbrev All : Type := ∀ u (δ : (S.K u)ˣ →ₜ* Aˣ), Fin (S.a u) → H δ

def All.Good (Y : All S) : Prop := ∀ u δ, Off δ → LinearIndependent A (Y u δ)

def All.pos (Y : All S) (μ : ∀ u, S.H u →ₜ* Cˣ) : S.Pos A := fun l => down F l.1 (μ l.1.1) (Y _ _ l.2)

theorem exists_all (gen : χ ∈ S.gen) : ∃ Y : S.Pos A → All S,
    (∀ w : S.Pos A, (∀ k, w k ∈ S.Z k.1 χ) → LinearIndependent C (S.vec₀ w) → (Y w).Good ∧ (Y w).pos F (fun u => χ.comp (S.π u)) = w) ∧
    ∀ w y u δ, (∀ i, hi (u, i) (χ.comp (S.π u)) = δ → ∀ l, w ⟨(u, i), l⟩ = y ⟨(u, i), l⟩) → Y w u δ = Y y u δ := by
  classical
  have (u) (δ : (S.K u)ˣ →ₜ* Aˣ) (h : Off δ) : ∃ x : Fin (S.a u) → H δ, LinearIndependent A x := by
    have := CrystallineBlocks.isLocalRing C A
    obtain ⟨e⟩ : Nonempty (Fin (S.a u) ↪ Emb p (S.K u)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← CrystallineBlocks.card_cmType u true]; exact Finset.card_le_univ _)
    exact ⟨_, (h.nonempty_basis S.odd).some.linearIndependent.comp e e.injective⟩
  choose! Y hY using this
  have (b w) (h : w ∈ S.Z b χ) : ∃ x, down F b (χ.comp (S.π _)) x = w :=
    (((exists_down F b (χ.comp (S.π _))).choose_spec ⟨χ, gen, fun _ => rfl⟩).1.2 ⟨w, h⟩).imp fun _ => congrArg Subtype.val
  choose! up hup using this
  let Z (w : S.Pos A) : All S := fun u δ =>
    if h : ∃ i, hi (u, i) (χ.comp (S.π u)) = δ then fun l => H.cast h.choose_spec (up (u, h.choose) (w ⟨(u, h.choose), l⟩)) else Y u δ
  have eZ (w u i l) : Z w u (hi (u, i) (χ.comp (S.π u))) l = up (u, i) (w ⟨(u, i), l⟩) := by
    have (j) (e : hi (u, j) (χ.comp (S.π u)) = hi (u, i) (χ.comp (S.π u))) : H.cast e (up (u, j) (w ⟨(u, j), l⟩)) = up (u, i) (w ⟨(u, i), l⟩) := by
      obtain rfl := (hi_inj (fun _ => rfl) e).1; rfl
    dsimp only [Z]; rw [dif_pos ⟨i, rfl⟩]; exact this _ _
  refine ⟨Z, fun w mem ind => ?_, fun w y u δ h => dite_congr rfl (fun e => funext fun l => by rw [h _ e.choose_spec]) fun _ => rfl⟩
  have e : (Z w).pos F (fun u => χ.comp (S.π u)) = w := funext fun ⟨(u, i), l⟩ => (congrArg _ (eZ w u i l)).trans (hup _ _ (mem ⟨(u, i), l⟩))
  refine ⟨fun u δ off => ?_, e⟩
  obtain ⟨i, rfl⟩ | h := em (∃ i, hi (u, i) (χ.comp (S.π u)) = δ)
  · rw [← e] at ind; exact .of_comp (down F (u, i) _) (indep_vec.1 ind (u, i))
  · dsimp only [Z]; rw [dif_neg h]; exact hY u δ off

end ArtinSoluble.L.Crys.ArtinFormalism₂
