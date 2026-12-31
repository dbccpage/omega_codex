import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.NonOrdinaryVanishing
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn Inf Over Pts SplitE)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (IsRightInvariantUnder₂ fs_lmul hl hr isBlockUpperTriangular_of_unipotent isBlockUpperTriangular_mul₂)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
  (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ) (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K)

theorem one_mem_parabolic (ψ : Spl B N w) : InP ψ (1 : TwistedUnitarySimilitudeGroup B C) := fun i hi => by rw [localComponent_one₂, Matrix.one_apply_ne hi]

include J in
theorem mem_parabolic_of_mem_levi {m : TwistedUnitarySimilitudeGroup B C} (hm : m ∈ MM (C := C) ψ) : InP ψ m := (J.mem_levi_iff₂.1 hm).1

include J hK hsm

theorem igusa_self_right {p p' : T.Pt} (h : M.Ig v p p') : M.Ig v p' p' := M.ig_trans v _ _ _ (M.ig_symm v _ _ h) h

theorem red_eq_of_igusa {p p' : T.Pt} (h : M.Ig v p p') : M.red v p = M.red v p' :=
  (M.ig_red v p p' (M.ig_trans v _ _ _ h (M.ig_symm v _ _ h)) (igusa_self_right J hK M v hsm h)).2
    ⟨1, one_mem _, one_mem_parabolic ψ, by rw [T.act_one]; exact h⟩

theorem red_act_unipotent_mul_levi (hs : SplitE E₀ w) {p : T.Pt} (hp : M.Ig v p p) {n m : TwistedUnitarySimilitudeGroup B C} (hn : IsUni ψ n)
    (hm : m ∈ MM (C := C) ψ) : M.red v (T.act p (n * m)) = M.red v (T.act p m) := by
  have h1 := M.ig_N v p n (M.igusa_standard_line v p p hp).1 (J.actsTriviallyOnIgusa_of_unipotent hs hn)
  have h2 := M.ig_act v _ _ m h1 (mem_parabolic_of_mem_levi J hm)
  rw [T.act_mul]; exact (red_eq_of_igusa J hK M v hsm h2).symm

theorem red_act_eq_of_igusa {p p' : T.Pt} (h : M.Ig v p p') (δ : TwistedUnitarySimilitudeGroup B C) :
    M.red v (T.act p δ) = M.red v (T.act p' δ) := by
  obtain ⟨n, m, κ, hn, hm, hκ, rfl⟩ := J.iwasawa_unitarySimilitude hK δ
  rw [T.act_mul p (n * m) κ, T.act_mul p' (n * m) κ, red_K M v hsm _ hκ, red_K M v hsm _ hκ]
  refine red_eq_of_igusa J hK M v hsm (M.ig_act v _ _ _ h ?_)
  intro i hi
  rw [localComponent_mul₃]; exact isBlockUpperTriangular_mul₂ (isBlockUpperTriangular_of_unipotent hn.2) (mem_parabolic_of_mem_levi J hm) i hi

theorem e0_mem {p : T.Pt} (hp : M.Ig v p p) {m : TwistedUnitarySimilitudeGroup B C} (hm : m ∈ MM (C := C) ψ) :
    (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v (T.act p m) := by
  rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, (M.igusa_standard_line v p p hp).1]
  have : cw ψ m *ᵥ Pi.single 0 1 = cw ψ m 0 0 • (Pi.single 0 1 : Fin N → Ew k w) := by
    funext i
    have h1 : (cw ψ m *ᵥ Pi.single 0 1) i = cw ψ m i 0 := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, Pi.smul_apply, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [(J.mem_levi_iff₂.1 hm).1 i hi, if_neg hi, smul_zero]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem frob_u {p : T.Pt} (hp : M.Ig v p p) {m : TwistedUnitarySimilitudeGroup B C} (hm : m ∈ MM (C := C) ψ) {r : ℕ}
    {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedUOperatorElement ψ E₀ r u c) :
    v.Fr r (M.red v (T.act p m)) (M.red v (T.act p (m * u.1))) := by
  set t := cw ψ u.1 0 0
  have ht : Valued.v t = WithZero.exp (r : ℤ) := h.2.2.1
  have ht0 : t ≠ 0 := fun e => by rw [e, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  set d : Fin N → Ew k w := fun i => if i = 0 then t else 1
  have hd : ∀ i, d i ≠ 0 := fun i => by simp only [d]; split_ifs <;> simp [ht0]
  have hcu : cw ψ (u.1 * c⁻¹) = Matrix.diagonal d := by rw [J.levi_element_localMatrix_aux h, J.u_diag h]
  have hinv : cw ψ (u.1 * c⁻¹)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
    have e1 := localComponent_inv_mul₂ ψ (u.1 * c⁻¹)
    rw [hcu] at e1
    calc cw ψ (u.1 * c⁻¹)⁻¹ = cw ψ (u.1 * c⁻¹)⁻¹ * (Matrix.diagonal d * Matrix.diagonal fun i => (d i)⁻¹) := by
          rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (hd _)]
      _ = _ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have := M.frob v (T.act p m) (u.1 * c⁻¹) c r h.2.1 ?_ ?_ ?_ h.1
  · rwa [inv_mul_cancel_right, ← T.act_mul] at this
  · rw [hinv]; intro i j
    rw [Matrix.diagonal_apply]
    split_ifs with hij
    · simp only [d]; split_ifs with hi
      · rw [map_inv₀, ht, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      · simp
    · simp
  · intro y hy
    refine ⟨Function.update y 0 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hy i
    · have : Matrix.diagonal d *ᵥ y - Function.update y 0 0 = (t * y 0) • (Pi.single 0 1 : Fin N → Ew k w) := by
        funext i
        rw [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
        by_cases hi : i = 0
        · subst hi; simp [d]
        · simp [d, hi]
      rw [hcu, this]; exact Submodule.smul_mem _ _ (e0_mem J hK M v hsm hp hm)
  · rw [hcu, Matrix.det_diagonal, Finset.prod_eq_single 0 (fun i _ hi => by simp [d, hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [d, ht]

def TwistedFixedPointInnerSum (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (r : ℕ) (z : Pts M.f v.toRes) (p : T.Pt) : ℤ :=
  ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, if v.Fr r (M.red v (T.act p δ.out)) z then φ δ.out else 0

omit hsm in
theorem twistedFixedPointInnerSum_eq_of_igusa (hsm : T.sm K) {p p' : T.Pt} (h : M.Ig v p p') (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (r : ℕ) (z) :
    TwistedFixedPointInnerSum M v φ r z p = TwistedFixedPointInnerSum M v φ r z p' := by
  unfold TwistedFixedPointInnerSum; exact finsum_congr fun δ => by rw [red_act_eq_of_igusa J hK M v hsm h]

theorem twistedFixedPointInnerSum_act_of_mem {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) (r : ℕ) (z) (p : T.Pt) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) :
    TwistedFixedPointInnerSum M v φ r z (T.act p a) = TwistedFixedPointInnerSum M v φ r z p := by
  unfold TwistedFixedPointInnerSum
  have hF : IsRightInvariantUnder₂ K fun x => if v.Fr r (M.red v (T.act p x)) z then φ x else 0 := fun x b hb => by
    dsimp only; rw [T.act_mul, red_K M v hsm _ hb, hr K hφ x b hb]
  rw [← fs_lmul K hF a]
  exact finsum_congr fun δ => by rw [T.act_mul, hl K hφ a ha]
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn Inf Over SplitE hk)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (exists_k finrank_e0 fr_fun fs_comm fs_fibre hfin mk_out_mul uni_one)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
  (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ) (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K)
  (hs : SplitE E₀ w)


include J hs in
theorem twistedActsTriviallyOnIgusa_one : TwistedActsTriviallyOnIgusa ψ E₀ (1 : TwistedUnitarySimilitudeGroup B C) := by
  have h1 : IsUni ψ (J.ι 1) := J.isUni_ι.2 (by rw [Units.val_one]; exact uni_one)
  rw [map_one] at h1
  exact J.actsTriviallyOnIgusa_of_unipotent hs h1

include J hK hs in
theorem exists_std (p : T.Pt) (h1 : Module.finrank (Ew k w) (M.W v p) = 1) :
    ∃ a ∈ K, M.Ig v (T.act p a) (T.act p a) := by
  obtain ⟨κ₀, hκ, he⟩ := exists_k (M.W v p) (M.W_ne v p)
  refine ⟨J.ι κ₀, J.ι_K hK hκ, ?_⟩
  have hmem : (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v (T.act p (J.ι κ₀)) := by
    rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, J.localComponent_inclusion]; exact he
  have hsp : Submodule.span (Ew k w) {(Pi.single 0 1 : Fin N → Ew k w)} = M.W v (T.act p (J.ι κ₀)) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      (by rw [finrank_e0, finrank_act M v, h1])
  have := M.ig_N v (T.act p (J.ι κ₀)) 1 hsp.symm (twistedActsTriviallyOnIgusa_one J hs)
  rwa [T.act_one] at this

include J hK hsm hs in
theorem two_le_finrank_of_not_igusa {p : T.Pt} {z} (hz : M.red v p = z) (hn : ¬ ∃ p, M.Ig v p p ∧ M.red v p = z) :
    2 ≤ Module.finrank (Ew k w) (M.W v p) := by
  by_contra hc
  have h0 : Module.finrank (Ew k w) (M.W v p) ≠ 0 := fun e => M.W_ne v p (Submodule.finrank_eq_zero.1 e)
  obtain ⟨a, ha, hI⟩ := exists_std J hK M v hs p (by omega)
  exact hn ⟨_, hI, by rw [red_K M v hsm _ ha, hz]⟩

theorem twistedFixedPointInnerSum_eq_zero {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) (hk : M.Kills v φ) {p : T.Pt}
    (hp : 2 ≤ Module.finrank (Ew k w) (M.W v p)) (r : ℕ) (z) : TwistedFixedPointInnerSum M v φ r z p = 0 :=
  fs_fibre (fun δ : TwistedUnitarySimilitudeGroup B C ⧸ K => φ δ.out) hφ.2 (fun δ => M.red v (T.act p δ.out))
    (fun b => v.Fr r b z) (hk p hp)

include J hK hsm hs in
theorem twistedFixedPointInnerSum_eq_of_red_eq {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) {p₀ p₁ : T.Pt} (h0 : M.Ig v p₀ p₀)
    (h01 : M.red v p₀ = M.red v p₁) (r : ℕ) (z) : TwistedFixedPointInnerSum M v φ r z p₁ = TwistedFixedPointInnerSum M v φ r z p₀ := by
  have h1 : Module.finrank (Ew k w) (M.W v p₁) = 1 := by
    rw [← M.W_red v p₀ p₁ h01, (M.igusa_standard_line v _ _ h0).1, finrank_e0]
  obtain ⟨a, ha, hI⟩ := exists_std J hK M v hs p₁ h1
  obtain ⟨b, hb, -, hIg⟩ := (M.ig_red v p₀ _ h0 hI).1 (by rw [red_K M v hsm _ ha]; exact h01)
  rw [← twistedFixedPointInnerSum_act_of_mem J hK M v hsm hφ r z p₁ ha, ← twistedFixedPointInnerSum_eq_of_igusa J hK M v hsm hIg, twistedFixedPointInnerSum_act_of_mem J hK M v hsm hφ r z p₀ hb]

include J hK hsm hs in
theorem fixedPointSum_eq_aux {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) {p : T.Pt} (hp : M.Ig v p p) {r : ℕ}
    {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (hu : IsTwistedUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) (z) :
    TwistedFixedPointInnerSum M v φ r z p = ∑ᶠ a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ),
      if M.red v (T.act p a.out.1) = z then ct K ψ φ (a.out * u⁻¹) else 0 := by
  choose nn mm κκ hnn hmm hκκ e using J.iwasawa_unitarySimilitude hK
  let mU : TwistedUnitarySimilitudeGroup B C ⧸ K → MM (C := C) ψ := fun δ => ⟨mm δ.out, hmm _⟩ * u
  let Acl : TwistedUnitarySimilitudeGroup B C ⧸ K → MM (C := C) ψ ⧸ K.subgroupOf (MM ψ) := fun δ => (mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ))
  let G : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ) → TwistedUnitarySimilitudeGroup B C ⧸ K → ℤ := fun a δ =>
    if M.red v (T.act p a.out.1) = z then
      (if ∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ then φ δ.out else 0) else 0
  have hout : ∀ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, ((nn δ.out * mm δ.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ := fun δ => by
    conv_rhs => rw [← QuotientGroup.out_eq' δ, e δ.out]
    rw [QuotientGroup.mk_mul_of_mem _ (hκκ _)]
  have huniq : ∀ (a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)) (δ : TwistedUnitarySimilitudeGroup B C ⧸ K),
      (∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ) ↔ a = Acl δ := by
    intro a δ
    constructor
    · rintro ⟨n, hn, hδ⟩
      have h1 := J.levi_uniq hK (a.out * u⁻¹).2 (hmm δ.out) hn (hnn _) (hδ.trans (hout δ).symm)
      have hc := J.u_comm hu descentField1 (mul_mem (inv_mem a.out.2) (hmm δ.out))
      rw [← QuotientGroup.out_eq' a]
      refine QuotientGroup.eq.2 ?_
      rw [Subgroup.mem_subgroupOf]
      have e1 : ((a.out⁻¹ * mU δ : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C) = (a.out * u⁻¹).1⁻¹ * mm δ.out := by
        simp only [mU, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
        have : u.1 * (a.out.1⁻¹ * mm δ.out) = (a.out.1⁻¹ * mm δ.out) * u.1 := hc
        rw [mul_assoc, this, mul_assoc]
      rw [e1]; exact h1
    · rintro rfl
      obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) (mU δ)
      refine ⟨nn δ.out, hnn _, ?_⟩
      change ((nn δ.out * ((Acl δ).out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ
      have hκ' : κ.1 ∈ K := Subgroup.mem_subgroupOf.1 hκ
      have hc := J.u_comm hu descentField1 κ.2
      have e2 : ((Acl δ).out * u⁻¹).1 = mm δ.out * κ.1 := by
        change ((mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)).out * u⁻¹).1 = _
        rw [eκ]
        simp only [mU, Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_assoc (mm δ.out), hc, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      rw [e2, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hκ']
      exact hout δ
  have hT : ∀ a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ),
      (if M.red v (T.act p a.out.1) = z then ct K ψ φ (a.out * u⁻¹) else 0) = ∑ᶠ δ, G a δ := by
    intro a
    by_cases h : M.red v (T.act p a.out.1) = z
    · simp only [G, if_pos h]; rfl
    · simp only [G, if_neg h, finsum_zero]
  simp_rw [hT]
  obtain ⟨s, hs'⟩ := hfin K hφ
  rw [fs_comm G (s.image Acl) s fun a δ hne => ?_]
  · unfold TwistedFixedPointInnerSum
    refine finsum_congr fun δ => ?_
    rw [finsum_eq_single (fun a => G a δ) (Acl δ) fun a ha => ?_]
    · have hred : M.red v (T.act p δ.out) = M.red v (T.act p (mm δ.out)) := by
        conv_lhs => rw [e δ.out]
        rw [T.act_mul p (nn δ.out * mm δ.out) (κκ δ.out), red_K M v hsm _ (hκκ _),
          red_act_unipotent_mul_levi J hK M v hsm hs hp (hnn _) (hmm _)]
      have hout' : M.red v (T.act p (Acl δ).out.1) = M.red v (T.act p (mm δ.out * u.1)) := by
        obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) (mU δ)
        change M.red v (T.act p (mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)).out.1) = _
        rw [eκ, Subgroup.coe_mul, T.act_mul]
        exact red_K M v hsm _ (Subgroup.mem_subgroupOf.1 hκ)
      have hfr := frob_u J hK M v hsm hp (hmm δ.out) hu
      have hiff : v.Fr r (M.red v (T.act p δ.out)) z ↔ M.red v (T.act p (Acl δ).out.1) = z := by
        rw [hred, hout']
        exact ⟨fun h => fr_fun v hfr h, fun h => h ▸ hfr⟩
      simp only [G]
      by_cases h : M.red v (T.act p (Acl δ).out.1) = z
      · rw [if_pos (hiff.2 h), if_pos h, if_pos ((huniq _ δ).2 rfl)]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    · simp only [G]
      rw [if_neg (fun h => ha ((huniq a δ).1 h)), ite_self]
  · simp only [G] at hne
    by_cases h1 : M.red v (T.act p a.out.1) = z
    · rw [if_pos h1] at hne
      by_cases h2 : ∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ
      · rw [if_pos h2] at hne
        have hδ := hs' δ hne
        exact ⟨by rw [(huniq a δ).1 h2]; exact Finset.mem_image_of_mem _ hδ, hδ⟩
      · rw [if_neg h2] at hne; exact absurd rfl hne
    · rw [if_neg h1] at hne; exact absurd rfl hne

include J hK hsm hs in
theorem fixedPointCount_eq_igusaCount {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) (hk : M.Kills v φ) {r : ℕ} {u : MM (C := C) ψ}
    {c : TwistedUnitarySimilitudeGroup B C} (hu : IsTwistedUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) :
    M.fix v φ r = M.twistedOrdinaryFixedPointCount v fun m => ct K ψ φ (m * u⁻¹) := by
  unfold Model.fix Model.twistedOrdinaryFixedPointCount
  refine finsum_congr fun z => ?_
  by_cases h : ∃ p, M.Ig v p p ∧ M.red v p = z
  · rw [dif_pos h]
    have h1 := h.choose_spec
    refine Eq.trans ?_ (fixedPointSum_eq_aux J hK M v hsm hs hφ h1.1 hu descentField1 z)
    exact twistedFixedPointInnerSum_eq_of_red_eq J hK M v hsm hs hφ h1.1 (h1.2.trans ((M.red_surj v z).choose_spec).symm) r z
  · rw [dif_neg h]
    exact twistedFixedPointInnerSum_eq_zero M v hφ hk (two_le_finrank_of_not_igusa J hK M v hsm hs ((M.red_surj v z).choose_spec) h) r z
end PointReduction₂
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn IntegralGLSet)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (IsBlockDiagonal₂ IsRightInvariantUnder₂ IsSmallFirstColumn bd_inv' fs_lmul hl hr parahoric_doubleCoset_inter_levi_local isRightInvariantUnder_out sc_inv sc_mul uni_conj)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)

theorem parabolicLevel_le₂ : TwistedLineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ h => h.1

include J in
theorem Inc.ext' {a b : TwistedUnitarySimilitudeGroup B C} (h1 : cwG ψ a = cwG ψ b) (h2 : J.rest a = J.rest b) : a = b := by
  rw [J.dec a, J.dec b, h1, h2]

include J in
theorem Inc.rest_rest (a : TwistedUnitarySimilitudeGroup B C) : J.rest (J.rest a) = J.rest a := by
  have := J.rest_ι_mul 1 (J.rest_w a); rwa [map_one, one_mul] at this

include J hK in
theorem isSmallFirstColumn_of_mem_lineStabiliser {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ TwistedLineStabiliser K ψ) : IsSmallFirstColumn (cw ψ a) := by
  have key : a ∈ K ∧ IsSmallFirstColumn (cw ψ a) := by
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨one_mem _, fun i hi => by rw [localComponent_one₂, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      rw [localComponent_mul₃]; exact sc_mul (hK.1 x hx.1) (hK.1 y hy.1) hx.2 hy.2
    | inv x _ hx =>
      refine ⟨inv_mem hx.1, ?_⟩
      have := sc_inv (J.w_K hK hx.1) (by rw [localComponentGL_val]; exact hx.2)
      rwa [← map_inv, localComponentGL_val] at this
  exact key.2

include J in
theorem mem_parabolicLevel_of_mem_levi {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) (hm : a ∈ MM (C := C) ψ) : a ∈ TwistedLineStabiliser K ψ :=
  Subgroup.subset_closure ⟨ha, fun i hi => by
    rw [(J.mem_levi_iff₂.1 hm).1 i hi, map_zero]; exact zero_lt_one⟩

include J hK in
theorem levi_of_mem_twistedLineStabiliser {a b m m' : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ TwistedLineStabiliser K ψ) (hb : b ∈ TwistedLineStabiliser K ψ) (hm : m ∈ MM (C := C) ψ)
    (hm' : m' ∈ MM (C := C) ψ) (e : m' = a * m * b) :
    ∃ x ∈ K, ∃ y ∈ K, x ∈ MM (C := C) ψ ∧ y ∈ MM (C := C) ψ ∧ m' = x * m * y := by
  have haK := parabolicLevel_le₂ ha
  have hbK := parabolicLevel_le₂ hb
  have hb' : b⁻¹ ∈ TwistedLineStabiliser K ψ := inv_mem hb
  have e1 : cwG ψ a * cwG ψ m = cwG ψ m' * cwG ψ b⁻¹ := by
    rw [e, map_mul, map_mul, map_inv, mul_inv_cancel_right]
  obtain ⟨x₀, hx, y₀, hy, bx, by', exy⟩ := parahoric_doubleCoset_inter_levi_local (J.w_K hK haK) (by rw [localComponentGL_val]; exact isSmallFirstColumn_of_mem_lineStabiliser J hK ha)
    (J.w_K hK (parabolicLevel_le₂ hb')) (by rw [localComponentGL_val]; exact isSmallFirstColumn_of_mem_lineStabiliser J hK hb')
    (by rw [localComponentGL_val]; exact J.mem_levi_iff₂.1 hm) (by rw [localComponentGL_val]; exact J.mem_levi_iff₂.1 hm') e1
  have hy' : y₀⁻¹ ∈ IntegralGLSet w N := ⟨hy.2, by rw [inv_inv]; exact hy.1⟩
  refine ⟨J.ι x₀ * J.rest a, mul_mem (J.ι_K hK hx) (J.rest_K hK haK), J.ι y₀⁻¹ * J.rest b,
    mul_mem (J.ι_K hK hy') (J.rest_K hK hbK), mul_mem (J.inclusion_mem_levi_iff.2 bx) (J.rest_mem_levi a),
    mul_mem (J.inclusion_mem_levi_iff.2 (bd_inv' by')) (J.rest_mem_levi b), J.ext' ?_ ?_⟩
  · simp only [map_mul, J.localComponentGL_inclusion, J.rest_w, mul_one]
    rw [exy, mul_inv_cancel_right]
  · simp only [J.rest_mul, J.rest_ι, one_mul, J.rest_rest]
    rw [e]; simp only [J.rest_mul]

def ctG (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (ψ : Spl B N w) (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (X : TwistedUnitarySimilitudeGroup B C) : ℤ :=
  ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, if ∃ n, IsUni ψ n ∧ ((n * X : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ then φ δ.out else 0

theorem constantTerm_eq (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (m : MM (C := C) ψ) : ct K ψ φ m = ctG K ψ φ m.1 := rfl

theorem globalConstantTerm_mul_right (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (X : TwistedUnitarySimilitudeGroup B C) {κ : TwistedUnitarySimilitudeGroup B C} (hκ : κ ∈ K) :
    ctG K ψ φ (X * κ) = ctG K ψ φ X := by
  unfold ctG
  refine finsum_congr fun δ => if_congr ?_ rfl rfl
  have : ∀ n : TwistedUnitarySimilitudeGroup B C, ((n * (X * κ) : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = ((n * X : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) := fun n => by
    rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ hκ]
  simp only [this]

include J in
theorem isUni_conj {κ n : TwistedUnitarySimilitudeGroup B C} (hκ : κ ∈ MM (C := C) ψ) (hn : IsUni ψ n) : IsUni ψ (κ * n * κ⁻¹) := by
  rw [J.isUni_eq hn, J.conj, J.isUni_ι]
  have hb : IsBlockDiagonal₂ (cwG ψ κ).val := by rw [localComponentGL_val]; exact J.mem_levi_iff₂.1 hκ
  exact uni_conj _ _ hb.1 (bd_inv' hb).1 (J.uni_w hn)

include J in
theorem globalConstantTerm_mul_left {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) (X : TwistedUnitarySimilitudeGroup B C) {κ : TwistedUnitarySimilitudeGroup B C} (hκ : κ ∈ K)
    (hκm : κ ∈ MM (C := C) ψ) : ctG K ψ φ (κ * X) = ctG K ψ φ X := by
  let F : TwistedUnitarySimilitudeGroup B C → ℤ := fun x =>
    if ∃ n, IsUni ψ n ∧ ((n * (κ * X) : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = (x : TwistedUnitarySimilitudeGroup B C ⧸ K) then φ x else 0
  have hF : IsRightInvariantUnder₂ K F := fun x a ha => by
    simp only [F, QuotientGroup.mk_mul_of_mem _ ha, hr K hφ x a ha]
  have h1 : ctG K ψ φ (κ * X) = ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, F δ.out := by
    unfold ctG; exact finsum_congr fun δ => by simp only [F, QuotientGroup.out_eq']
  rw [h1, ← fs_lmul K hF κ]
  unfold ctG
  refine finsum_congr fun δ => ?_
  simp only [F, hl K hφ κ hκ]
  refine if_congr ?_ rfl rfl
  have key : ∀ a b : TwistedUnitarySimilitudeGroup B C, ((κ * a : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = ((κ * b : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) ↔
      (a : TwistedUnitarySimilitudeGroup B C ⧸ K) = (b : TwistedUnitarySimilitudeGroup B C ⧸ K) := fun a b => by
    rw [QuotientGroup.eq, QuotientGroup.eq]; simp [mul_assoc]
  constructor
  · rintro ⟨n, hn, e⟩
    refine ⟨κ⁻¹ * n * κ, by simpa using isUni_conj J (inv_mem hκm) hn, ?_⟩
    rw [← QuotientGroup.out_eq' δ, ← key]
    rw [show κ * (κ⁻¹ * n * κ * X) = n * (κ * X) by group, e]
  · rintro ⟨n, hn, e⟩
    refine ⟨κ * n * κ⁻¹, isUni_conj J hκm hn, ?_⟩
    rw [show κ * n * κ⁻¹ * (κ * X) = κ * (n * X) by group, key, e, QuotientGroup.out_eq']

theorem exists_unipotent_of_globalConstantTerm_ne_zero {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) {X : TwistedUnitarySimilitudeGroup B C} (h : ctG K ψ φ X ≠ 0) :
    ∃ n, IsUni ψ n ∧ φ (n * X) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h (finsum_eq_zero_of_forall_eq_zero fun δ => ?_)
  split_ifs with h1
  · obtain ⟨n, hn, rfl⟩ := h1
    rw [isRightInvariantUnder_out K (hr K hφ)]; exact hc n hn
  · rfl
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn IsIntegralLocalMatrix₂)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (IsBlockDiagonal₂ bd_inv' bd_one bd_uni_bd exists_bound hfin hr mk_out_mul isRightInvariantUnder_out uni_inv mul_zero_zero_of_isBlockUpperTriangular)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)
include J hK

theorem heckeFunction_constantTerm {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C}
    (hu : IsTwistedUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) :
    HFn (K.subgroupOf (MM ψ)) fun m => ct K ψ φ (m * u⁻¹) := by
  have hcomm : ∀ a : MM (C := C) ψ, a.1 * u.1⁻¹ = u.1⁻¹ * a.1 := fun a => by
    have := J.u_comm hu descentField1 a.2
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, this, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have haK : a.1 ∈ K := Subgroup.mem_subgroupOf.1 ha
    dsimp only
    rw [constantTerm_eq, constantTerm_eq, show (a * g * u⁻¹).1 = a.1 * (g * u⁻¹).1 by simp [mul_assoc]]
    exact globalConstantTerm_mul_left J hφ _ haK a.2
  · have haK : a.1 ∈ K := Subgroup.mem_subgroupOf.1 ha
    dsimp only
    rw [constantTerm_eq, constantTerm_eq, show (g * a * u⁻¹).1 = (g * u⁻¹).1 * a.1 by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, hcomm a]]
    exact globalConstantTerm_mul_right φ _ haK
  · have hex : ∀ A : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ), ∃ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, ct K ψ φ (A.out * u⁻¹) ≠ 0 →
        φ δ.out ≠ 0 ∧ ∃ n, IsUni ψ n ∧ ((n * (A.out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ := by
      intro A
      by_cases h : ct K ψ φ (A.out * u⁻¹) ≠ 0
      · obtain ⟨n, hn, h1⟩ := exists_unipotent_of_globalConstantTerm_ne_zero hφ h
        exact ⟨((n * (A.out * u⁻¹).1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K), fun _ =>
          ⟨by rwa [isRightInvariantUnder_out K (hr K hφ)], n, hn, rfl⟩⟩
      · exact ⟨((1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K), fun h' => absurd h' h⟩
    choose Ψ hΨ using hex
    refine Set.Finite.of_finite_image (f := Ψ) (hφ.2.subset ?_) ?_
    · rintro _ ⟨A, hA, rfl⟩; exact (hΨ A hA).1
    · intro A hA A' hA' e
      obtain ⟨n, hn, h1⟩ := (hΨ A hA).2
      obtain ⟨n', hn', h2⟩ := (hΨ A' hA').2
      have h3 := J.levi_uniq hK (A.out * u⁻¹).2 (A'.out * u⁻¹).2 hn hn' (h1.trans (e.trans h2.symm))
      have hc := J.u_comm hu descentField1 (A.out⁻¹ * A'.out).2
      rw [← QuotientGroup.out_eq' A, ← QuotientGroup.out_eq' A']
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      have e4 : ((A.out * u⁻¹).1)⁻¹ * (A'.out * u⁻¹).1 = (A.out⁻¹ * A'.out).1 := by
        have : u.1 * (A.out⁻¹ * A'.out).1 * u.1⁻¹ = (A.out⁻¹ * A'.out).1 := by
          rw [hc, mul_inv_cancel_right]
        rw [← this]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
      rwa [e4] at h3

omit hK in
theorem bound_mulR {A Bm : Matrix (Fin N) (Fin N) (Ew k w)} {E : WithZero (Multiplicative ℤ)}
    (hA : ∀ i j, Valued.v (A i j) ≤ E) (hB : IsIntegralLocalMatrix₂ Bm) (i j : Fin N) : Valued.v ((A * Bm) i j) ≤ E := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact (mul_le_of_le_one_right' (hB l j)).trans (hA i l)

omit hK in
theorem bound_mulL {A Bm : Matrix (Fin N) (Fin N) (Ew k w)} {E : WithZero (Multiplicative ℤ)}
    (hA : IsIntegralLocalMatrix₂ A) (hB : ∀ i j, Valued.v (Bm i j) ≤ E) (i j : Fin N) : Valued.v ((A * Bm) i j) ≤ E := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' (hA i l)).trans (hB l j)

theorem slope_bound {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (hφ : HFn K φ) : ∃ R : ℕ, ∀ r, R ≤ r → ∀ (u : MM (C := C) ψ) (c : TwistedUnitarySimilitudeGroup B C),
    IsTwistedUOperatorElement ψ E₀ r u c → c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) → ∀ m : MM (C := C) ψ, ct K ψ φ (m * u⁻¹) ≠ 0 →
    Slope ψ m.1 := by
  obtain ⟨s, hs⟩ := hfin K hφ
  choose M₁ hM₁ using fun δ : TwistedUnitarySimilitudeGroup B C ⧸ K => exists_bound fun r l => (cwG ψ δ.out).val r l
  choose M₂ hM₂ using fun δ : TwistedUnitarySimilitudeGroup B C ⧸ K => exists_bound fun r l => ((cwG ψ δ.out)⁻¹).val r l
  set c₀ : ℕ := ∑ δ ∈ s, (M₁ δ + M₂ δ)
  have hc₀ : ∀ δ ∈ s, M₁ δ ≤ c₀ ∧ M₂ δ ≤ c₀ := fun δ hδ => by
    have h : M₁ δ + M₂ δ ≤ c₀ := Finset.single_le_sum (f := fun δ => M₁ δ + M₂ δ) (fun _ _ => Nat.zero_le _) hδ
    constructor <;> omega
  refine ⟨2 * c₀ + 1, fun r hrr u c hu descentField1 m hne => ?_⟩
  obtain ⟨n, hn, hφn⟩ := exists_unipotent_of_globalConstantTerm_ne_zero hφ hne
  set X : TwistedUnitarySimilitudeGroup B C := (m * u⁻¹).1 with hX
  have hXM : X ∈ MM (C := C) ψ := (m * u⁻¹).2
  set δ : TwistedUnitarySimilitudeGroup B C ⧸ K := ((n * X : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) with hδd
  have hδ : δ ∈ s := hs δ (by rw [hδd, isRightInvariantUnder_out K (hr K hφ)]; exact hφn)
  obtain ⟨a, ha, e⟩ := mk_out_mul K (n * X)
  have hκ := J.w_K hK ha
  have hgκ : cwG ψ n * cwG ψ X = cwG ψ δ.out * (cwG ψ a)⁻¹ := by
    rw [hδd, e, map_mul, mul_inv_cancel_right, map_mul]
  have hE : ∀ {M : ℕ}, M ≤ c₀ → WithZero.exp (M : ℤ) ≤ WithZero.exp (c₀ : ℤ) := fun h =>
    WithZero.exp_le_exp.2 (by exact_mod_cast h)
  have hY : ∀ i j, Valued.v ((cwG ψ n * cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j => by
    rw [hgκ, Units.val_mul]
    exact bound_mulR J (fun i j => (hM₁ δ i j).trans (hE (hc₀ δ hδ).1)) hκ.2 i j
  have hY' : ∀ i j, Valued.v (((cwG ψ n * cwG ψ X)⁻¹).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j => by
    rw [hgκ, mul_inv_rev, inv_inv, Units.val_mul]
    exact bound_mulL J hκ.1 (fun i j => (hM₂ δ i j).trans (hE (hc₀ δ hδ).2)) i j
  have bx : IsBlockDiagonal₂ (cwG ψ X).val := by rw [localComponentGL_val]; exact J.mem_levi_iff₂.1 hXM
  have hν := J.uni_w hn
  have hxij : ∀ i j, i ≠ 0 → Valued.v ((cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j hi => by
    have h1 := bd_uni_bd (a := 1) (b := (cwG ψ X).val) (ν := (cwG ψ n).val) bd_one.1 bx.1 hν i j (Or.inl hi)
    simp only [Matrix.one_mul] at h1
    rw [← h1, ← Units.val_mul]; exact hY i j
  have hx00 : Valued.v (((cwG ψ X)⁻¹).val 0 0) ≤ WithZero.exp (c₀ : ℤ) := by
    have h1 := bd_uni_bd (a := ((cwG ψ X)⁻¹).val) (b := 1) (ν := ((cwG ψ n)⁻¹).val) (bd_inv' bx).1 bd_one.1
      (uni_inv hν) 0 0 (Or.inr rfl)
    simp only [Matrix.mul_one] at h1
    have h2 := hY' 0 0
    rwa [mul_inv_rev, Units.val_mul, h1] at h2
  have hprod : (cwG ψ X).val 0 0 * ((cwG ψ X)⁻¹).val 0 0 = 1 := by
    rw [← mul_zero_zero_of_isBlockUpperTriangular (bd_inv' bx).1, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  have hm : m.1 = X * u.1 := by simp [hX]
  have hcwm : cw ψ m.1 = (cwG ψ X).val * cw ψ u.1 := by rw [hm, localComponent_mul₃, localComponentGL_val]
  have hub := J.mem_levi_iff₂.1 u.2
  have e00 : cw ψ m.1 0 0 = (cwG ψ X).val 0 0 * cw ψ u.1 0 0 := by rw [hcwm, mul_zero_zero_of_isBlockUpperTriangular hub.1]
  have eij : ∀ i j, j ≠ 0 → cw ψ m.1 i j = (cwG ψ X).val i j := fun i j hj => by
    rw [hcwm, J.u_diag hu, Matrix.mul_diagonal, if_neg hj, mul_one]
  refine ⟨mem_parabolic_of_mem_levi J m.2, fun i j hi hj => ?_⟩
  have ht : Valued.v (cw ψ u.1 0 0) = WithZero.exp (r : ℤ) := hu.2.2.1
  rw [e00, eij i j hj, map_mul, ht]
  have h1 : 1 ≤ Valued.v ((cwG ψ X).val 0 0) * WithZero.exp (c₀ : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((cwG ψ X).val 0 0) * Valued.v (((cwG ψ X)⁻¹).val 0 0) := by
          rw [← map_mul, hprod, map_one]
      _ ≤ _ := by gcongr
  calc Valued.v ((cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := hxij i j hi
    _ < WithZero.exp ((r : ℤ) - c₀) := WithZero.exp_lt_exp.2 (by omega)
    _ = 1 * WithZero.exp ((r : ℤ) - c₀) := (one_mul _).symm
    _ ≤ Valued.v ((cwG ψ X).val 0 0) * WithZero.exp (c₀ : ℤ) * WithZero.exp ((r : ℤ) - c₀) := by gcongr
    _ = _ := by rw [mul_assoc, ← WithZero.exp_add]; congr 2; ring
end PointReduction₂
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (hk)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (norm_lt_one_iff)



variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}

theorem isOpen_parabolicLevel₂ [IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C)] (hc : Continuous (cwG (C := C) ψ)) (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) :
    IsOpen (TwistedLineStabiliser K ψ : Set (TwistedUnitarySimilitudeGroup B C)) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have h1 : ∀ i : Fin N, IsOpen {a : TwistedUnitarySimilitudeGroup B C | i ≠ 0 → Valued.v (cw ψ a i 0) < 1} := fun i => by
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      have : Continuous fun a : TwistedUnitarySimilitudeGroup B C => cw ψ a i 0 :=
        (continuous_apply_apply i 0).comp (Units.continuous_val.comp hc)
      have h2 : IsOpen {x : Ew k w | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
      have h3 := h2.preimage this
      simpa only [Set.preimage_setOf_eq, norm_lt_one_iff] using h3
  have h2 : IsOpen ((K : Set (TwistedUnitarySimilitudeGroup B C)) ∩ ⋂ i : Fin N, {a : TwistedUnitarySimilitudeGroup B C | i ≠ 0 → Valued.v (cw ψ a i 0) < 1}) :=
    ho.inter (isOpen_iInter_of_finite h1)
  refine Filter.mem_of_superset (h2.mem_nhds ⟨one_mem _, Set.mem_iInter.2 fun i hi => ?_⟩) ?_
  · rw [localComponent_one₂, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one
  · rintro a ⟨ha, ha'⟩
    exact Subgroup.subset_closure ⟨ha, fun i hi => Set.mem_iInter.1 ha' i hi⟩

theorem isCompact_parabolicLevel₂ [IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C)] (hc : Continuous (cwG (C := C) ψ)) (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)))
    (hk : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))) : IsCompact (TwistedLineStabiliser K ψ : Set (TwistedUnitarySimilitudeGroup B C)) :=
  hk.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_parabolicLevel₂ hc ho)) parabolicLevel_le₂
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn hk)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (finite_doubleCoset_of_isOpen_isCompact hfin hr mk_out_mul isRightInvariantUnder_out)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)

def PP (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (ψ : Spl B N w) (g : TwistedUnitarySimilitudeGroup B C) : Prop :=
  ∃ m : MM (C := C) ψ, Slope ψ m.1 ∧ ∃ a ∈ TwistedLineStabiliser K ψ, ∃ b ∈ TwistedLineStabiliser K ψ, g = a * m.1 * b

def TwistedLeviExtension (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (ψ : Spl B N w) (f : MM (C := C) ψ → ℤ) (g : TwistedUnitarySimilitudeGroup B C) : ℤ :=
  if h : PP K ψ g then f h.choose else 0

include J hK

theorem twisted_leviFunction_aux_eq {f : MM (C := C) ψ → ℤ} (hf : HFn (K.subgroupOf (MM ψ)) f) {g : TwistedUnitarySimilitudeGroup B C} {m : MM (C := C) ψ}
    (hm : Slope ψ m.1) {a b : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ TwistedLineStabiliser K ψ) (hb : b ∈ TwistedLineStabiliser K ψ) (e : g = a * m.1 * b) :
    TwistedLeviExtension K ψ f g = f m := by
  have hP : PP K ψ g := ⟨m, hm, a, ha, b, hb, e⟩
  rw [TwistedLeviExtension, dif_pos hP]
  obtain ⟨-, a₀, ha₀, b₀, hb₀, e₀⟩ := hP.choose_spec
  set m₀ := hP.choose
  have e1 : m₀.1 = (a₀⁻¹ * a) * m.1 * (b * b₀⁻¹) := by
    have : a₀ * m₀.1 * b₀ = a * m.1 * b := e₀.symm.trans e
    calc m₀.1 = a₀⁻¹ * (a₀ * m₀.1 * b₀) * b₀⁻¹ := by group
      _ = _ := by rw [this]; group
  obtain ⟨x, hx, y, hy, xm, ym, e2⟩ := levi_of_mem_twistedLineStabiliser J hK (mul_mem (inv_mem ha₀) ha) (mul_mem hb (inv_mem hb₀))
    m.2 m₀.2 e1
  have e3 : m₀ = (⟨x, xm⟩ : MM (C := C) ψ) * m * ⟨y, ym⟩ := Subtype.ext e2
  have hxK : (⟨x, xm⟩ : MM (C := C) ψ) ∈ K.subgroupOf (MM ψ) := Subgroup.mem_subgroupOf.2 hx
  have hyK : (⟨y, ym⟩ : MM (C := C) ψ) ∈ K.subgroupOf (MM ψ) := Subgroup.mem_subgroupOf.2 hy
  rw [e3, (hf.1 _ hyK _).2, (hf.1 _ hxK _).1]

theorem twisted_leviFunction_aux_ne {f : MM (C := C) ψ → ℤ} {g : TwistedUnitarySimilitudeGroup B C} (h : TwistedLeviExtension K ψ f g ≠ 0) : PP K ψ g := by
  by_contra hc; exact h (by rw [TwistedLeviExtension, dif_neg hc])

theorem ext_exists [IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C)] (hc : Continuous (cwG (C := C) ψ))
    (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) (hk : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))) {f : MM (C := C) ψ → ℤ}
    (hf : HFn (K.subgroupOf (MM ψ)) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1) : ∃ F, Ext K ψ f F := by
  have hinv : ∀ {a g : TwistedUnitarySimilitudeGroup B C}, a ∈ TwistedLineStabiliser K ψ → PP K ψ (a * g) → PP K ψ g := by
    rintro a g ha ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩
    exact ⟨m, hm, a⁻¹ * a₀, mul_mem (inv_mem ha) ha₀, b₀, hb₀, by
      have h : g = a⁻¹ * (a * g) := by group
      rw [h, e]; group⟩
  have hinv' : ∀ {a g : TwistedUnitarySimilitudeGroup B C}, a ∈ TwistedLineStabiliser K ψ → PP K ψ (g * a) → PP K ψ g := by
    rintro a g ha ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩
    exact ⟨m, hm, a₀, ha₀, b₀ * a⁻¹, mul_mem hb₀ (inv_mem ha), by
      rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
  refine ⟨TwistedLeviExtension K ψ f, hf, hsl, ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩, fun m hm => ?_, fun g hg => ?_⟩
  · by_cases hP : PP K ψ g
    · obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := hP
      rw [twisted_leviFunction_aux_eq J hK hf hm ha₀ hb₀ e, twisted_leviFunction_aux_eq J hK hf hm (mul_mem ha ha₀) hb₀ (by rw [e]; group)]
    · rw [TwistedLeviExtension, TwistedLeviExtension, dif_neg hP, dif_neg fun h => hP (hinv ha h)]
  · by_cases hP : PP K ψ g
    · obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := hP
      rw [twisted_leviFunction_aux_eq J hK hf hm ha₀ hb₀ e, twisted_leviFunction_aux_eq J hK hf hm ha₀ (mul_mem hb₀ ha) (by rw [e]; group)]
    · rw [TwistedLeviExtension, TwistedLeviExtension, dif_neg hP, dif_neg fun h => hP (hinv' ha h)]
  · have hfin := hf.2.biUnion fun A _ => finite_doubleCoset_of_isOpen_isCompact (TwistedLineStabiliser K ψ) (isOpen_parabolicLevel₂ hc ho) (isCompact_parabolicLevel₂ hc ho hk) A.out.1
    refine hfin.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := twisted_leviFunction_aux_ne J hK hx
    rw [twisted_leviFunction_aux_eq J hK hf hm ha₀ hb₀ e] at hx
    refine Set.mem_biUnion (x := ((m : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)))) ?_ ?_
    · simp only [Set.mem_ofPred_eq]
      rwa [isRightInvariantUnder_out _ (hr _ hf)]
    · obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) m
      have hκP : κ.1 ∈ TwistedLineStabiliser K ψ := mem_parabolicLevel_of_mem_levi J (Subgroup.mem_subgroupOf.1 hκ) κ.2
      refine ⟨a₀, ha₀, ?_⟩
      rw [← QuotientGroup.out_eq' x, e, QuotientGroup.mk_mul_of_mem _ hb₀, eκ, Subgroup.coe_mul, ← mul_assoc,
        QuotientGroup.mk_mul_of_mem _ hκP]
  · exact twisted_leviFunction_aux_eq J hK hf hm (one_mem _) (one_mem _) (by simp)
  · obtain ⟨m, hm, a, ha, b, hb, e⟩ := twisted_leviFunction_aux_ne J hK hg
    exact ⟨a, ha, b, hb, m, hm, e⟩
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (hk qw)
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂ in
open _root_.UnitarySimilitudeShimura.B1 hiding LeviFunctionExtension leviFunction_aux_eq leviFunction_aux_ne Inc mem_parahoricLevel_of_mem_of_mem_levi isCompact_parahoricLevel_of_continuous parahoricLevel_le isOpen_parahoricLevel_of_continuous isSmallFirstColumn_of_mem_parahoricLevel PP FixedPointInnerSum fixedPointInnerSum_act_of_mem fixedPointSum_eq_aux fixedPointInnerSum_eq_of_igusa fixedPointInnerSum_eq_of_red_eq fixedPointInnerSum_eq_zero_of_two_le_finrank bound_mulL bound_mulR ctG globalConstantTerm_mul_left₂ globalConstantTerm_mul_right₂ exists_unipotent_of_globalConstantTerm_ne_zero₂ constantTerm_levi_eq localComponent_inv_eq_one_of_isOppositeCentral splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL localComponent_eq_one_of_isOppositeCentral e0_mem exists_std ext_exists finrank_act fixedPoints_ordinaryFixedPointCount frob_u heckeFunction_constantTerm₂ red_act_eq_of_igusa₂ igusa_self_of_igusa actsTriviallyOnIgusa_one₂ inParabolic_of_mem_levi inParabolic_one isUni_conj kills_conv kills_globalHeckeLift parahoricLevel_doubleCoset_inter_levi two_le_finrank_of_not_igusa pt_red red_K red_act_unipotent_mul_levi₂ red_eq_of_igusa₂ slope_bound in
theorem fixedPointsViaConstantTerm_of : StSoft → FixedPointsViaConstantTerm := by
  intro hS k E₀ _ _ B _ _ _ _ _ N _ C S I T K w ψ M v hH hsm hsp hg
  obtain ⟨htg, -, hinc, hcz, -⟩ := hS k E₀ B N C S hH
  haveI := htg
  have hq : (qw w : ℚ) ≠ 0 := by
    intro h
    have h1 := SymplecticTransfer.one_lt_residueCard₇ w
    rw [SymplecticTransfer.residueCard_eq_card_quotient₂] at h1
    have h2 : qw w = 0 := by exact_mod_cast h
    unfold qw at h2
    rw [h2] at h1
    norm_num at h1
  have hcz' : ∀ a : ℕ, ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c ∧ c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) ∧
      ∀ c', IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c' → c' = c :=
    fun a => (hcz w _ hsp (inv_ne_zero (pow_ne_zero _ hq))).2
  choose c hc hcc hcu using hcz'
  have hw := (hcz w 1 hsp one_ne_zero).1
  obtain ⟨ι, hι, -, hcont, hcomm⟩ := hinc w ψ hw
  let J : Inc (C := C) ψ := ⟨ι, hι, hcomm, hw⟩
  have hoc := T.small_isOpen_isCompact K hsm
  have descentField1 : ∀ {r : ℕ} {u : MM (C := C) ψ} {c' : TwistedUnitarySimilitudeGroup B C}, IsTwistedUOperatorElement ψ E₀ r u c' →
      c' ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) := fun {r u c'} h => by
    rw [hcu r c' h.1]; exact hcc r
  refine ⟨fun D hD => ⟨J.heckeFunction_localExtension hg hD, fun hk => kills_heckeLift J hg M v hsm c hc hD hk⟩,
    fun φ φ' h h' => ⟨heckeFunction_convolution K h h', fun hk => kills_conv M v hsm h h' hk⟩,
    fun r => ?_, fun φ hφ => ⟨fun hk r u c' hu => fixedPointCount_eq_igusaCount J hg M v hsm hsp hφ hk hu (descentField1 hu), ?_⟩⟩
  · obtain ⟨u, hu⟩ := J.exists_IsU r (hc r)
    exact ⟨u, c r, hu⟩
  · obtain ⟨R, hR⟩ := slope_bound J hg hφ
    filter_upwards [eventually_ge_atTop R] with r hr u c' hu
    exact ext_exists J hg hcont hoc.1 hoc.2 (heckeFunction_constantTerm J hg hφ hu (descentField1 hu)) (hR r hr u c' hu (descentField1 hu))
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
