import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Unfolding
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.ResidueCharacter
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {R : Finset (P ka K)} {A w : Sat ka K Om} {η : Om}

variable (F x k) in
def LocalFunctionalEquationCoeffwise (ε : Om) : Prop := ∀ A η B B', CaseA F x k A η → (A.mul (chS F.pi F.ch)).IsPartialLFunction₄ (pl (insert x F.T)) B 0 → (A.mul (chS F.pi F.ch)).inv.IsPartialLFunction₄ (pl (insert x F.T)) B' 0 →
    ∀ c ∈ chS F.pi F.ch x, ∀ φ : ResidueVectorForm Om x k, IsLowerResidueVectorForm F x A η φ → ∀ e : ℤ, ∑ᶠ n : ℕ, (EulerPolynomialCoeff B (e - n * x.deg) * (c / F.sq ^ (k * x.deg)) ^ n) • Cv.ResidueVectorHeckeSum F x n (Cv.FT F x 1 φ) =
      ∑ᶠ n : ℕ, (let i : ℤ := (k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg + x.deg - n * x.deg - e
        ε * η * EulerPolynomialCoeff B' i / F.sq ^ (2 * i) * c * F.sq ^ ((k + 2) * x.deg) * (c * F.sq ^ ((k + 2) * x.deg))⁻¹ ^ n) • ResidueVectorTransform F x (ResidueFormHeckeOperator F x n fun g ξ => φ g (-ξ))

def LL (E : EnF F) (g₀ : Fam ka K (k + 1)) {Y : Type} [AddCommGroup Y] [Module Om Y] (T : Y →ₗ[Om] ResidueVectorForm Om x k) (hT : ∀ v ξ, IsCuspidalEigenformOrZero F.sq R A fun g => T v g ξ)
    (h : GL (Fin (k + 1)) K) (ξ : Fin (k + 1) → Lo.κ x.1) : Y →ₗ[Om] Om where
  toFun v := Lam F g₀ (T v) h ξ
  map_add' a b := by rw [map_add]; exact congrFun ((E.WhittakerLinearMap₂ k R A).map_add ⟨_, hT a ξ⟩ ⟨_, hT b ξ⟩) _
  map_smul' c a := by rw [map_smul]; exact congrFun ((E.WhittakerLinearMap₂ k R A).map_smul c ⟨_, hT a ξ⟩) _

theorem chain_iter {Y : Type} (τ : Y → Y) (L : Fin (k + 1) → Y → Om) (r : Om) (h : ∀ (i : Fin k) v, L i.succ (τ v) = (r ^ 2) ^ (k - i) * L i.castSucc v)
    (v : Y) (i : Fin (k + 1)) : L i (τ^[i] v) * r ^ (i * i : ℕ) = r ^ (i * (2 * k + 1) : ℕ) * L 0 v := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, Function.iterate_succ_apply', h]
    rw [Fin.val_castSucc] at ih
    obtain ⟨m, hm⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    have e : (2 * k + 1) = 2 * i + 2 * m + 1 := by omega
    rw [e] at ih ⊢
    rw [show k - i = m by omega]
    linear_combination (r ^ (2 * m + 2 * i + 1)) * ih

theorem pow_split {Y : Type} [AddCommGroup Y] [Module Om Y] (τ ω : Module.End Om Y) (hc : τ * ω = ω * τ) (h2 : ω * ω = 1) (c : Om) (k : ℕ) :
    (c • (τ * ω)) ^ (k + 2) = c ^ (k + 2) • (τ * (τ ^ k * (ω ^ k * τ))) := by
  have hc' : Commute τ ω := hc
  rw [_root_.smul_pow, hc'.mul_pow, pow_add ω, sq ω, h2, mul_one, ← (hc'.pow_right k).eq, pow_succ τ, pow_succ' τ]; simp only [mul_assoc]

theorem caseA (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (hC : Nonempty (Om ≃+* ℂ)) (h14 : FiniteSpacesSmallRoots) (hco : Nat.Coprime F.v.deg (k + 1)) (hx : x ∉ F.T) (hD : F.D x = 0)
    {Wh : Fam ka K (k + 2) → Om} {g₀ κ κ' d₀ c₁} (w9 : W9 F x w Wh ((-1) ^ k) g₀ κ κ' d₀ c₁) (g1 : IsAdelicFamily g₀) (g2 : g₀ x = 1) {ε ε' c : Om} (h12 : LocalFunctionalEquationCoeffwise k F x ε')
    (hε : ε ≠ 0) (hε' : ε' ≠ 0) (hη : η ≠ 0) (hw : 0 ∉ w x) (hv : (w x).card = k + 2) (hA : CaseA F x k A η) {φ : ResidueVectorForm Om x k} (h : IsLowerResidueVectorForm F x A η φ)
    {n m : Polynomial Om} (hn : n ≠ 0) (f1 : LFunctionFunctionalEquation F k x (insert x F.T) A (chS F.pi F.ch) η ε n m) (f2 : LFunctionFunctionalEquation F k x (insert x F.T) A w η c n m) (d : ℤ) :
    DegreePairing F x 1 Wh κ φ d = c * (ε' / ε) ^ (k + 2) / F.sq ^ ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) * DegreePairing F x (cy (k + 2) K) Wh κ' φ d := by
  have := E.fr.2.2.1
  have := E.fr.2.2.2.1
  have fr := WhittakerUnfolding.frame0 hF E.p.g1 (ne_and_notMem_of_notMem_places hx).2 hD
  have := fr.1
  have := Fintype.ofFinite (Lo.κ x.1)
  have sq0 := WhittakerUnfolding.sq_ne hF
  have hd : x.deg ≠ 0 := by have := E.deg x; omega
  have hq := (WhittakerUnfolding.frame hF E.p.g1 x).1
  obtain ⟨fin, w1, w2, Bp, Bm, n₀, w3, w4⟩ := h14 ka K Om F k hF hC hco x hx hD A η hA
  obtain ⟨B, B', l1, l2, -, l3⟩ := f1
  obtain ⟨Bw, Bw', m1, m2, ⟨e, Q, m3⟩, m4⟩ := f2
  let Y := ResidueVectorFormsWithValuesIn x (FormsWithGivenData hF E hx k A η)
  have mem : ∀ {φ : ResidueVectorForm Om x k}, φ ∈ Y ↔ IsLowerResidueVectorForm F x A η φ := and_congr (forall_ym_lc_iff_lYm _).symm Iff.rfl
  have : Module.Finite Om Y := by
    rwa [show {φ : ResidueVectorForm Om x k | IsLowerResidueVectorForm F x A η φ} = (Y : Set _) from Set.ext fun _ => mem.symm, Submodule.span_eq] at fin
  set q : Om := (Nat.card (Lo.κ x.1) : Om) ^ (k + 1) with hq'
  have q0 : q ≠ 0 := by rw [hq', ← hq]; exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ sq0))
  let Gi : ResidueVectorForm Om x k →ₗ[Om] ResidueVectorForm Om x k := q⁻¹ • FourierTransformLinearMap k F x (-1)
  have fg : ∀ f, Cv.FT F x 1 (Gi f) = f := fun f => ((FourierTransformLinearMap k F x 1).map_smul _ _).trans (by
    change q⁻¹ • Cv.FT F x 1 (Cv.FT F x (-1) f) = f
    rw [fourierTransform_fourierTransform_neg_eq_card_pow_smul hF fr, smul_smul, inv_mul_cancel₀ q0, one_smul])
  have y1 := fun v : Y => w1 v.1 (mem.1 v.2)
  let G : Y →ₗ[Om] ResidueVectorForm Om x k := FourierTransformLinearMap k F x 1 ∘ₗ Y.subtype
  let Po : ℕ → Module.End Om Y := fun i => (Gi ∘ₗ RpL k x E i ∘ₗ G).codRestrict Y fun v =>
    Y.smul_mem _ (mem.2 ((w2 _ ((w2 _ ((y1 v).2.2.1 1)).2 i).1).1 _))
  let M : ℕ → Module.End Om Y := fun i => (RmL k x E i ∘ₗ Y.subtype).codRestrict Y fun v => mem.2 ((y1 v).2.2.2 i)
  let ω : Module.End Om Y := (argNegLinearMap Om k x ∘ₗ Y.subtype).codRestrict Y fun v =>
    ⟨LYm_iff_apply_zero_and_eqM.2 ⟨fun g => by simpa [argNegLinearMap] using v.2.1.1 g, eqM_argNegLinearMap (LYm_iff_apply_zero_and_eqM.1 v.2.1).2⟩, fun ξ => v.2.2 (-ξ)⟩
  let τ : Module.End Om Y := (FourierTransformLinearMap k F x (-1) ∘ₗ EquivariantLinearMapJ E fr _).codRestrict Y fun v => mem.2 ((w2 _ (y1 v).1).1 _)
  have gp : ∀ i v, G (Po i v) = Cv.ResidueVectorHeckeSum F x i (G v) := fun i v => fg _
  have o1 : ω * ω = 1 := by ext v g ξ; exact congrArg (v.1 g) (neg_neg ξ)
  have o2 : τ * ω = ω * τ := LinearMap.ext fun v => Subtype.ext ((congrArg (Cv.FT F x (-1)) (JJ_argNegLinearMap E fr v.2.1)).trans (FT_argNegLinearMap _ _))
  have o3 : ∀ i, M i * ω = ω * M i := fun i => LinearMap.ext fun v => Subtype.ext (Rm_argNegLinearMap i v.1)
  have gt : ∀ v, G (τ v) = q • ResidueVectorTransform F x v.1 := fun v => fourierTransform_fourierTransform_neg_eq_card_pow_smul hF fr 1 _
  have ub : IsUnit (q⁻¹ • (τ * ω)) := by
    refine IsUnit.smul (Units.mk0 _ (inv_ne_zero q0)) (IsUnit.mul ?_ ⟨⟨ω, ω, o1, o1⟩, rfl⟩)
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have := gt v
    rw [hv, map_zero] at this
    exact Subtype.ext ((y1 v).2.1 ((smul_eq_zero.1 this.symm).resolve_left q0))
  let ap : Y → Module.End Om Y →ₗ[Om] ResidueVectorForm Om x k := fun v => Y.subtype ∘ₗ LinearMap.applyₗ v
  obtain ⟨b1, b2⟩ := algY Po M (q⁻¹ • (τ * ω)) Bp Bm B B' Bw Bw' (w x) n₀ x.deg e hd ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
    ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) (F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1))) (ε * η) (ε' * η) (c * η ^ (k + 2)) (F.sq ^ 2)
    (F.sq ^ (k * x.deg)) (F.sq ^ ((k + 2) * x.deg)) n m Q (Units.ne_zero _) (mul_ne_zero hε hη) (mul_ne_zero hε' hη) (pow_ne_zero _ sq0) (pow_ne_zero _ sq0)
    (by ring) hw hn ub (LinearMap.ext fun v => Subtype.ext (rm0 (LYm_iff_apply_zero_and_eqM.1 v.2.1).2))
    (fun i j => LinearMap.ext fun v => Subtype.ext (by
      change Gi (Cv.ResidueVectorHeckeSum F x i (G (Po j v))) = Gi (Cv.ResidueVectorHeckeSum F x j (G (Po i v)))
      rw [gp, gp]; exact congrArg Gi (((w2 _ ((y1 v).2.2.1 1)).2 i).2 j)))
    (fun i hi => LinearMap.ext fun v => Subtype.ext (by
      have := congrArg Gi ((w4 i hi).1 _ ((y1 v).2.2.1 1))
      rw [map_sum, map_zero] at this
      refine (map_sum (ap v) _ _).trans ?_
      simp only [map_smul] at this ⊢; exact this))
    (fun i hi => LinearMap.ext fun v => Subtype.ext ((map_sum (ap v) _ _).trans ((w4 i hi).2 _ (mem.1 v.2))))
    (fun b hb b' hb' e => by
      obtain ⟨io⟩ := hC
      have := mul_lt_mul'' (w3 io b (by simp [hb])) (w3 io b' (by simp [hb'])) (norm_nonneg _) (norm_nonneg _)
      rw [← norm_mul, ← map_mul, e, ← pow_add, ← pow_add, map_pow, norm_pow, show k * x.deg + (k + 2) * x.deg = (k + 1) * x.deg + (k + 1) * x.deg by ring] at this
      exact lt_irrefl _ this)
    (fun e => LinearMap.ext fun v => Subtype.ext (by
      have := congrArg Gi (h12 A η B B' hA l1 l2 _ (Multiset.mem_singleton_self _) v.1 (mem.1 v.2) e)
      simp only [sub_right_comm _ _ e, _root_.zpow_mul, zpow_ofNat] at this
      rw [map_conv _ _ ((Lc_fin B e _ hd).subset fun n hn h => hn (by simp [h])),
        map_conv _ _ ((Lc_fin B' _ _ hd).subset fun n hn h => hn (by rw [h]; simp))] at this
      refine (map_conv (ap v) _ ((Lc_fin B e _ hd).subset fun n hn h => hn (by simp [h])) _).trans (this.trans (Eq.trans (finsum_congr fun n => ?_)
        (map_conv (ap v) _ ((Lc_fin B' _ _ hd).subset fun n hn h => hn (by rw [h]; simp)) _).symm))
      rw [smul_mul_assoc, mul_assoc τ, ← o3]; rfl))
    (fun T hT => by simpa [chS, mul_assoc] using l3 T hT) m3
    (fun T hT => by
      rw [m4 T hT, hv, mul_pow, ← zpow_natCast (T ^ _), ← _root_.zpow_mul, mul_comm _ ((k + 2 : ℕ) : ℤ), mul_assoc c (η ^ _)]; push_cast; rfl)
  have o4 : ∀ i v, τ (M i v) = M i (τ v) := fun i v => by
    have := congrArg (fun X => q • (X * ω)) (b1 i)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ q0, one_smul, mul_assoc, o3, o1, mul_one] at this
    rw [← mul_assoc ω, o1, one_mul] at this
    exact LinearMap.congr_fun this v
  have xR : x ∈ ({F.v, x} : Finset (P ka K)) := by simp
  have ec0 : ∀ (v : Y) ξ, IsCuspidalEigenformOrZero F.sq {F.v, x} A fun g => Y.subtype v g ξ := fun v ξ => eigenCondition_of_formData (v.2.2 ξ)
  have ec1 : ∀ (v : Y) ξ, IsCuspidalEigenformOrZero F.sq {F.v, x} A fun g => G v g ξ := fun v ξ => eigenCondition_of_formData (((y1 v).2.2.1 1).2 ξ)
  have ecj : ∀ (v : Y) ξ, IsCuspidalEigenformOrZero F.sq {F.v, x} A fun g => EquivariantLinearMapJ E fr _ v g ξ := fun v ξ => eigenCondition_of_formData ((y1 v).1.2 ξ)
  let Λ₁ := LL E g₀ G ec1 1 (Pi.single (Fin.last k) 1)
  let Λ₂ := LL E g₀ Y.subtype ec0 (Lo.pw (F.pi x) 1) (Pi.single 0 ((((-1) ^ k : ℤˣ) : ℤ) : Lo.κ x.1))
  have c1 : ∀ v, Λ₁ (τ ((τ ^ k) ((ω ^ k) v))) = q * (F.sq ^ x.deg) ^ (k * (k + 1)) * Λ₂ v := fun v => by
    have i1 := chain_iter τ (fun i v => Lam F g₀ v.1 (Lo.pw (F.pi x) fun b => if i ≤ b then 1 else 0) (Pi.single i 1)) (F.sq ^ x.deg)
      (fun i v => by rw [hq]; exact chain1 hF E fr xR v.2.1 (ec0 v) (ecj v) g1 g2 i) ((ω ^ k) v) (Fin.last k)
    have i2 : ∀ u : Y, Λ₁ (τ u) = q * Lam F g₀ u.1 (Lo.pw (F.pi x) fun b => if Fin.last k ≤ b then 1 else 0) (Pi.single (Fin.last k) 1) := fun u => by
      have := lam_tr E xR (ec0 u _) (fun g => (operator_apply_single_last E fr u.2.1 g).symm) g₀ 1
      rw [one_mul] at this
      rw [show (fun b => if Fin.last k ≤ b then 1 else 0) = (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℤ) from funext fun b => by simp [Pi.single_apply]]
      refine Eq.trans ?_ (((LL E g₀ _ ecj 1 (Pi.single (Fin.last k) 1)).map_smul q u).trans (congrArg (q * ·) this.symm))
      change Lam F g₀ (G (τ u)) _ _ = Lam F g₀ (EquivariantLinearMapJ E fr _ (q • u)) _ _
      rw [gt, map_smul]; rfl
    have i3 : ∀ j, ((ω ^ j) v).1 = (argNegLinearMap Om k x ^ j) v.1 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
    have i4 : Lam F g₀ ((ω ^ k) v).1 (Lo.pw (F.pi x) fun b => if 0 ≤ b then 1 else 0) (Pi.single 0 1) = Λ₂ v := by
      change _ = Lam F g₀ v.1 _ _
      simp only [Lam, i3, argNegLinearMap_pow_apply, Fin.zero_le, if_true, ← Pi.single_smul', smul_eq_mul, mul_one]
      push_cast; rfl
    simp only [Fin.val_last, i4] at i1
    rw [i2, Module.End.pow_apply]
    apply mul_right_cancel₀ (pow_ne_zero (k * k) (pow_ne_zero x.deg sq0))
    linear_combination q * i1
  obtain ⟨p1, -, p2⟩ := w9 A η _ _ φ d h.2 (mem.2 h).1.2 m1 m2
  replace p2 := p2 (mem.2 h).1.1
  have t1 : ∀ (l : List Om) n, wh F (fun g => OperatorProductCoeff (Cv.ResidueVectorHeckeSum F x) l n (Cv.FT F x 1 φ) g (Pi.single (Fin.last k) 1)) g₀ = Λ₁ (OperatorProductCoeff (fun i => Po i) l n ⟨φ, mem.2 h⟩) :=
    fun l n => by
      rw [show Cv.FT F x 1 φ = G ⟨φ, mem.2 h⟩ from rfl, ← map_Pw_of_intertwining G (fun i => Po i) _ gp, whittaker_eq_whittakerFunction_inv_char E (ec1 _ _)]
      change _ = WhittakerFunctionOfForm _ _ _ _
      rw [Pi.mulSingle_one, mul_one]
  have t2 : ∀ (l : List Om) n, wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) l n (Cv.FT F x (-1) (ResidueVectorTransform F x φ)) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1))
      (Pi.single 0 ((((-1) ^ k : ℤˣ) : ℤ) : Lo.κ x.1))) g₀ = Λ₂ (τ (OperatorProductCoeff (fun i => M i) l n ⟨φ, mem.2 h⟩)) := fun l n => by
    rw [show Cv.FT F x (-1) (ResidueVectorTransform F x φ) = Y.subtype (τ ⟨φ, mem.2 h⟩) from rfl, ← map_Pw_of_intertwining Y.subtype (fun i => M i) _ fun _ _ => rfl,
      whittaker_eq_whittakerFunction_inv_char E (E.ec_right_translate (ec0 _ _) (onS_mulSingle_of_mem xR _)), E.wf_tr (ec0 _ _) (onS_mulSingle_of_mem xR _), map_Pw_of_intertwining τ _ (fun i => M i) o4]
    rfl
  have b3 := congrArg Λ₁ (b2 (d - d₀) ⟨φ, mem.2 h⟩)
  rw [hv, pow_split τ ω o2 o1] at b3
  simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, c1] at b3
  simp only [map_conv _ _ (Lc_fin _ _ _ hd), smul_eq_mul] at b3
  simp only [t1, t2] at p1 p2
  push_cast at b3
  generalize ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) = a at *
  obtain ⟨i, rfl⟩ : ∃ i, a = i + (d - d₀) - (k + 2) * x.deg := ⟨a - (d - d₀) + (k + 2) * x.deg, by ring⟩
  rw [show d₀ + (i + (d - d₀) - (k + 2) * x.deg) + (k + 2) * x.deg - d = i by ring] at p2
  rw [show i + (d - d₀) - (k + 2) * x.deg + (k + 2) * x.deg - (d - d₀) = i by ring, sq, _root_.inv_zpow, mul_zpow, hq', ← hq,
    mul_comm (k + 2) x.deg, pow_mul F.sq x.deg] at b3
  rw [zpow_sub₀ sq0, zpow_add₀ sq0, show ((k : ℤ) + 2) * x.deg = (x.deg * (k + 2) : ℕ) by push_cast; ring, zpow_natCast, pow_mul]
  have n1 := zpow_ne_zero i sq0
  have n2 := zpow_ne_zero (d - d₀) sq0
  have n3 := pow_ne_zero x.deg sq0
  rw [(eq_inv_mul_iff_mul_eq₀ n2).2 p1, (eq_inv_mul_iff_mul_eq₀ n1).2 p2, (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (mul_ne_zero hε hη))).2 b3]
  generalize F.sq ^ x.deg = r at *
  generalize finsum (M := Om) (α := ℕ) _ = S
  simp only [mul_pow, div_pow, inv_pow]
  field_simp
  ring
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
