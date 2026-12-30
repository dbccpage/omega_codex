import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TorusSum
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CentralTranslate
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CellDecomposition
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
theorem sph_congr {w} {Wh : Fam ka K (k + 1) → Om} (h : Sph F w Wh) {g g'} (e : ∀ V ∉ F.T, g V = g' V) : Wh g = Wh g' := by
  rw [h.1 g, h.1 g']; congr 1; funext V; simp only [off]; split_ifs with hV; exacts [rfl, e V hV]
theorem spherical_mulSingle_unipotent_mul {w} {Wh : Fam ka K (k + 1) → Om} (h : Sph F w Wh) {V} (hV : V ∉ F.T) (n g) (hn : Lo.Up n) (hg : IsAdelicFamily g) : Wh (Pi.mulSingle V n * g) = F.ps V (Lo.sd n) * Wh g := by
  have : off F (Pi.mulSingle V n : Fam ka K (k + 1)) = Pi.mulSingle V n := funext fun W => by
    simp only [off]; split_ifs with hW; exacts [by rw [Pi.mulSingle_eq_of_ne (fun e : W = V => hV (e ▸ hW))], rfl]
  rw [h.2.1 _ _ (up_single V hn) hg, this, unipotentCharacter_mulSingle]; rfl
theorem single_K {V : P ka K} {u} (hu : u ∈ Kx k V) (W) : (Pi.mulSingle V u : Fam ka K k) W ∈ Kx k W := by
  by_cases e : W = V
  · subst e; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
theorem sph_rk {w} {Wh : Fam ka K (k + 1) → Om} (h : Sph F w Wh) (V g) (hg : IsAdelicFamily g) (u) (hu : u ∈ Kx _ V) : Wh (g * Pi.mulSingle V u) = Wh g :=
  h.2.2.1 _ _ hg (KN_zero_iff_forall_mem_Kx.2 (single_K hu))
theorem map_single {j : ℕ} {f : GL (Fin k) K → GL (Fin j) K} (f1 : f 1 = 1) (f2 : ∀ a b, f (a * b) = f a * f b) (g : Fam ka K k) (V h) :
    (fun W => f ((g * Pi.mulSingle V h : Fam ka K k) W)) = (fun W => f (g W)) * Pi.mulSingle V (f h) := funext fun W => by
  by_cases e : W = V
  · subst e; simp [f2]
  · simp [Pi.mulSingle_eq_of_ne e]
theorem ad_map {j : ℕ} {f : GL (Fin k) K → GL (Fin j) K} (hf : ∀ V : P ka K, ∀ u ∈ Kx k V, f u ∈ Kx j V) {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily fun W => f (g W) :=
  hg.subset fun V hV e => hV (hf V _ e)
theorem weightsAdmissible {r w} (h : HasRankAndHeckeDeterminant F r w) {V} (hV : V ∉ F.T) : (w V).card = r ∧ 0 ∉ w V := by
  obtain ⟨N, dt, -, h⟩ := h
  obtain ⟨a, b⟩ := h V (ne_and_notMem_of_notMem_places hV).2
  exact ⟨a, fun e => Units.ne_zero _ ((Multiset.singleton_inj.1 b).symm.trans (Multiset.prod_eq_zero e))⟩
theorem ps_inv (V : P ka K) (y : K) : F.ψ⁻¹ (F.om (Pi.single V y)) = F.ps V (-y) := by simp [AddChar.inv_apply, AdditiveCharacterFrame.ps, Pi.single_neg]
variable (F) in
def zD (k : ℕ) : Fam ka K (k + 1) := tp F.pi fun _ => (k + 2 : ℤ) • F.D
theorem centralDivisorElement_mul_comm (g : Fam ka K (k + 1)) : zD F k * g = g * zD F k := funext fun _ => pw_const_mul_eq_mul_pw_const _ _
def oU (Wh : Fam ka K (k + 2) → Om) (g : Fam ka K (k + 1)) : Om := Wh fun V => up (g V)
variable (F) in
def oV (Wh : Fam ka K (k + 2) → Om) (g : Fam ka K (k + 1)) : Om := Wh fun V => dn ((zD F k * g) V)
variable (F x) in
def Q (A : Sat ka K Om) (W : Fam ka K (k + 1) → Om) : Prop := (∀ n g, Up n → IsAdelicFamily g → W (n * g) = psN F.om F.ψ⁻¹ n * W g) ∧
  ∀ V ∉ insert x F.T, ∀ s, SymmetricFunctionAlgebra.IsSch (A V) s → ∀ g μ, IsAdelicFamily g → g V = tp F.pi (a0 F k) V → W (g * Pi.mulSingle V (Lo.pw (F.pi V) μ)) = (F.sq ^ V.deg) ^ (-dl μ) * s μ * W g
theorem a0_x (hx : x ∉ F.T) (hD : F.D x = 0) : tp F.pi (a0 F k) x = 1 := by
  simp only [tp, a0_off hx, hD, mul_zero, add_zero]; exact uniformizerDiagonal_zero₂
theorem dn_zD_mul_eq_pw (mx : Mx) {g : Fam ka K (k + 1)} {V} (hV : V ∉ F.T) (h : g V = tp F.pi (a0 F k) V) : dn ((zD F k * g) V) = Lo.pw (F.pi V) fun i => (i : ℕ) * F.D V + 0 := by
  rw [Pi.mul_apply, h, zD, tp, tp, ← uniformizerDiagonal_add, lowerBlockEmbedding_diagonalPow mx]; congr 1; funext i
  induction i using Fin.cases <;> simp [a0_off hV]; ring
theorem up_eq_pw_of_eq_tp_a0 (mx : Mx) {g : Fam ka K (k + 1)} {V} (hV : V ∉ F.T) (h : g V = tp F.pi (a0 F k) V) : up (g V) = Lo.pw (F.pi V) fun i => (i : ℕ) * F.D V + -(k + 1) * F.D V := by
  rw [h, tp, upperBlockEmbedding_diagonalPow mx]; congr 1; funext i
  induction i using Fin.lastCases <;> simp [a0_off hV]; ring
theorem oV_tp_a0_eq_one (mx : Mx) {w} {Wh : Fam ka K (k + 2) → Om} (h : Sph F w Wh) : oV F Wh (tp F.pi (a0 F k)) = 1 :=
  (sph_congr h fun V hV => by rw [dn_zD_mul_eq_pw mx hV rfl]; simp only [add_zero]).trans h.2.2.2.2
theorem tp_eq_mul_mulSingle (a : Fin (k + 1) → B.HDiv ka K) (x) : tp F.pi a = tp F.pi (a - sg x fun i => a i x) * Pi.mulSingle x (Lo.pw (F.pi x) fun i => a i x) ∧
    tp F.pi (a - sg x fun i => a i x) x = 1 :=
  ⟨by rw [← tp_sg_eq_mulSingle, ← torus_family_add, sub_add_cancel], by simp only [tp, sg, Pi.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self]; exact uniformizerDiagonal_zero₂⟩
def negRevEquiv : (Fin k → B.HDiv ka K) ≃+ (Fin k → B.HDiv ka K) where
  toFun a i := -a i.rev
  invFun a i := -a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' a b := by funext i; simp [add_comm]
theorem hd_negRevEquiv (a : Fin k → B.HDiv ka K) : hd (negRevEquiv a) k = -hd a k := by
  rw [hd_eq_sum_deg, hd_eq_sum_deg, ← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => map_neg (B.degHom ka K) _
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (mx : Mx) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh)
include kf
theorem kG1 : B2.G1 := kf.2.2.2.2.2.1
theorem kZT : LocalZetaHeckeIdentity := kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem kEu : EulerProductLogDerivative₂ ∧ EulerProductRankinSelbergExpansion := ⟨kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
include hF h
theorem sph_cen {V} (hV : V ∉ F.T) {g} (hg : IsAdelicFamily g) : Wh (g * Pi.mulSingle V (Lo.pw (F.pi V) 1)) = (w V).prod * Wh g := by
  obtain ⟨a, ψ, b, -⟩ := frame hF (kG1 kf) V
  exact central (kZT kf) (h.2.2.2.1 V hV) (hF.2.1 V) b a (sph_rk h V) hg
include kl mx hw
omit mx in
theorem sph_sh {V} (hV : V ∉ F.T) {s} (hs : SymmetricFunctionAlgebra.IsSch (w V) s) {g} (hg : IsAdelicFamily g) {c : ℤ} (e : g V = Lo.pw (F.pi V) fun i => (i : ℕ) * F.D V + c) (a) :
    Wh (g * Pi.mulSingle V (Lo.pw (F.pi V) a)) = (F.sq ^ V.deg) ^ (-dl a) * s a * Wh g := by
  obtain ⟨a', ψ, b, c⟩ := frame hF (kG1 kf) V
  rw [K0_eq F (ne_and_notMem_of_notMem_places hV).2] at c
  exact whittaker_shintani_formula (kZT kf) kl.2.2.1 kl.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.1 V hV) (weightsAdmissible hw hV).2 (hF.2.1 V) b a' c (spherical_mulSingle_unipotent_mul h hV) (sph_rk h V) hs hg e a
theorem oU_mul_torus_eq {V} (hV : V ∉ F.T) {s} (hs : SymmetricFunctionAlgebra.IsSch (w V) s) (g μ) (hg : IsAdelicFamily g) (e : g V = tp F.pi (a0 F k) V) :
    oU Wh (g * Pi.mulSingle V (Lo.pw (F.pi V) μ)) = (F.sq ^ V.deg) ^ (-(dl μ + ∑ i, μ i)) * s (Fin.snoc μ 0) * oU Wh g := by
  rw [oU, map_single (up_1 mx) (up_hom mx), upperBlockEmbedding_diagonalPow mx, sph_sh kf kl hF hw h hV hs (ad_map (fun _ _ => up_K mx) hg) (up_eq_pw_of_eq_tp_a0 mx hV e), dl_snoc_zero, oU]
theorem oV_mul_torus_eq {V} (hV : V ∉ F.T) {s} (hs : SymmetricFunctionAlgebra.IsSch (w V) s) (g μ) (hg : IsAdelicFamily g) (e : g V = tp F.pi (a0 F k) V) :
    oV F Wh (g * Pi.mulSingle V (Lo.pw (F.pi V) (ng μ))) = (F.sq ^ V.deg) ^ (-(dl μ + ∑ i, μ i)) * s (ng (Fin.snoc μ 0)) * oV F Wh g := by
  have : (Fin.cons 0 (ng μ) : Fin (k + 2) → ℤ) = ng (Fin.snoc μ 0) := by
    funext i; induction i using Fin.cases <;> simp [ng, Fin.rev_succ]
  rw [oV, ← mul_assoc, map_single (dn_1 mx) (dn_hom mx), lowerBlockEmbedding_diagonalPow mx, sph_sh kf kl hF hw h hV hs (ad_map (fun _ _ => dn_K mx) (ad_mul (g := zD F k) (isAdelicFamily_tp_of_units _ _) hg)) (dn_zD_mul_eq_pw mx hV e),
    this, dl_ng_eq_dl, dl_snoc_zero, oV]
theorem last_row_integral_of_oU_ne_zero (hx : x ∉ F.T) (hD : F.D x = 0) {a} (h0 : oU Wh (tp F.pi a) ≠ 0) (j) : (tp F.pi a x).val (Fin.last k) j ∈ x.1 := by
  obtain ⟨s, hs⟩ := (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hx).1 (weightsAdmissible hw hx).2).exists
  rw [(tp_eq_mul_mulSingle a x).1, oU_mul_torus_eq kf kl mx hF hw h hx hs _ _ (isAdelicFamily_tp_of_units _ _) ((tp_eq_mul_mulSingle a x).2.trans (a0_x hx hD).symm)] at h0
  rw [tp, uniformizerDiagonal_val₃, diagonal_apply]; split_ifs
  exacts [((unV hF x).zpow _).2 (snoc_pos hs (right_ne_zero_of_mul (left_ne_zero_of_mul h0)) _), zero_mem _]
theorem inv_first_column_integral_of_oV_ne_zero (hx : x ∉ F.T) (hD : F.D x = 0) {a} (h0 : oV F Wh (tp F.pi a) ≠ 0) (j) : (tp F.pi a x)⁻¹.val j 0 ∈ x.1 := by
  obtain ⟨s, hs⟩ := (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hx).1 (weightsAdmissible hw hx).2).exists
  rw [(tp_eq_mul_mulSingle a x).1, ← dual_weight_involutive fun i => a i x, oV_mul_torus_eq kf kl mx hF hw h hx hs _ _ (isAdelicFamily_tp_of_units _ _) (by rw [dual_weight_involutive]; exact (tp_eq_mul_mulSingle a x).2.trans (a0_x hx hD).symm)] at h0
  have := snoc_pos (isSch_map_inv_comp_ng (weightsAdmissible hw hx).1 (weightsAdmissible hw hx).2 hs) (right_ne_zero_of_mul (left_ne_zero_of_mul h0)) j.rev
  rw [tp, pw_inv_eq_pw_neg, uniformizerDiagonal_val₃, diagonal_apply]; split_ifs
  exacts [((unV hF x).zpow _).2 (by simpa [ng] using this), zero_mem _]
omit kl in
theorem oU_tp_a0_ne_zero : oU Wh (tp F.pi (a0 F k)) ≠ 0 := by
  let H : AddSubgroup (B.HDiv ka K) :=
    { carrier := {E | ∀ g, IsAdelicFamily g → (Wh (g * tp F.pi fun _ => E) = 0 ↔ Wh g = 0)}
      zero_mem' := fun g _ => by rw [show (tp F.pi fun _ => 0 : Fam ka K (k + 2)) = 1 from funext fun _ => uniformizerDiagonal_zero₂, mul_one]
      add_mem' := fun {a b} ha hb g hg => by
        rw [show (tp F.pi fun _ => a + b : Fam ka K (k + 2)) = _ from torus_family_add _ (fun _ => a) fun _ => b, ← mul_assoc, hb _ (ad_mul hg (isAdelicFamily_tp_of_units _ _)), ha _ hg]
      neg_mem' := fun {a} ha g hg => by
        rw [← ha _ (ad_mul hg (isAdelicFamily_tp_of_units _ _)), mul_assoc, ← torus_family_add, show (tp F.pi ((fun _ => -a) + fun _ => a) : Fam ka K (k + 2)) = 1 from funext fun _ => by
          simp only [tp, Pi.add_apply, neg_add_cancel]; exact uniformizerDiagonal_zero₂, mul_one] }
  have h1 : ∀ V, Finsupp.single V 1 ∈ H := fun V g hg => by
    rw [show (tp F.pi fun _ => Finsupp.single V 1 : Fam ka K (k + 2)) = _ from tp_sg_eq_mulSingle _ V 1]
    by_cases hV : V ∈ F.T
    · rw [sph_congr h (g' := g) fun W hW => by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : W = V => hW (e ▸ hV)), mul_one]]
    · simp [sph_cen kf hF h hV hg, (weightsAdmissible hw hV).2]
  have h2 : ∀ E, E ∈ H := fun E => by
    induction E using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single V m => simpa using zsmul_mem (h1 V) m
  rw [oU, Ne, ← h2 ((k + 1 : ℤ) • F.D) _ (ad_map (fun _ _ => up_K mx) (isAdelicFamily_tp_of_units _ _)), (sph_congr h fun V hV => ?_).trans h.2.2.2.2]
  · exact one_ne_zero
  · rw [Pi.mul_apply, up_eq_pw_of_eq_tp_a0 mx hV rfl, tp, ← uniformizerDiagonal_add]; congr 1; funext i; simp; ring
variable (cc : LocalMatrixFunctionProperty) (hx : x ∉ F.T) (hD : F.D x = 0) {κ} (hκ : Kap F (tp F.pi (a0 F k)) κ) {A : Sat ka K Om} (hA : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V)
  {f : ResidueVectorForm Om x k} (hQ : ∀ y, Q F x A fun g => f g y) (d : ℤ) (G : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om) (hf : {a | hd a (k + 1) = d ∧ G a ≠ 0}.Finite) {B : Multiset Om}
include cc hx hD hκ hA hQ hf
theorem sideU (hB : (A.mul w).IsPartialLFunction₄ (pl (insert x F.T)) B 0) (hP : IsVecMulEquivariant f) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * oU Wh (tp F.pi a) * LastRowEvaluation f (tp F.pi a)) :
    F.sq ^ (d - hd (a0 F k) (k + 1)) * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a =
      (Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * oU Wh (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (d - hd (a0 F k) (k + 1) - m * x.deg) *
        OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList m f (tp F.pi (a0 F k)) (Pi.single (Fin.last k) 1) := by
  choose! s hs using fun V (hV : V ∉ F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2).exists
  choose! s' hs' using fun V (hV : V ∉ insert x F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (hA V hV).1 (hA V hV).2).exists
  have g1 : tp F.pi (a0 F k) x = 1 := a0_x hx hD
  rw [side (kEu kf).1 (kEu kf).2 hF hx hκ (AddEquiv.refl _) id (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) d _ (fun a => by rw [partial_divisor_sum_add, AddEquiv.refl_apply]; omega)
    (fun V hV => ⟨(weightsAdmissible hw hV).1, (weightsAdmissible hw hV).2, hs V hV⟩) (fun V hV => ⟨(hA V hV).1, (hA V hV).2, hs' V hV⟩) (sat_comm A w ▸ hB)
    (fun V hV => oU_mul_torus_eq kf kl mx hF hw h hV (hs V hV)) (W := LastRowEvaluation f) (fun V hV g μ hg e => by
      simp only [LastRowEvaluation, Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : x = V => hV (e ▸ Finset.mem_insert_self _ _)), mul_one]
      split_ifs; exacts [(hQ _).2 V hV _ (hs' V hV) g μ hg e, (mul_zero _).symm]) G hG hf]
  congr 2; funext m; congr 1
  have := ccP cc (fr_inv (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD)) (pow_ne_zero _ (sq_ne hF)) (frame hF (kG1 kf) x).1 (weightsAdmissible hw hx).1 (weightsAdmissible hw hx).2 (hs x hx)
    (W := fun h => LastRowEvaluation f (tp F.pi (a0 F k) * Pi.mulSingle x h)) (fun n g hn => by
      simp only [LastRowEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same, g1, one_mul, up_row hn]
      split_ifs
      · rw [Pi.mulSingle_mul, ← mul_assoc, single_comm g1, mul_assoc]
        exact ((hQ _).1 _ _ (up_single x hn) (ad_mul (isAdelicFamily_tp_of_units _ _) (ad_single _ _))).trans (by rw [unipotentCharacter_mulSingle, ps_inv]; rfl)
      · simp)
    (fun g u hu => by simp only [Pi.mulSingle_mul, ← mul_assoc]; exact wp_rk hP _ hu) m (L := ((w x).map (· / F.sq ^ (k * x.deg))).toList)
    (by rw [Multiset.coe_toList, ← pow_mul, mul_comm])
  refine this.trans ((hecke_power_sum_lastRowEvaluation f g1 _ m 1 ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 _)).trans ?_)
  rw [Pi.mulSingle_one, mul_one]; refine congrArg _ (funext fun j => ?_)
  exact (congrFun (congrFun residueMatrix_one₂ _) j).trans (by simp [one_apply, Pi.single_apply, eq_comm])
theorem sideV (hB : (A.mul w).inv.IsPartialLFunction₄ (pl (insert x F.T)) B 0) (hP : IsMulVecEquivariant f) (c) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * oV F Wh (tp F.pi a) * InverseFirstColumnEvaluation c f (tp F.pi a)) :
    F.sq ^ (hd (a0 F k) (k + 1) - d) * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a =
      (Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (hd (a0 F k) (k + 1) - d - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m f (tp F.pi (a0 F k)) (Pi.single 0 c) := by
  choose! s hs using fun V (hV : V ∉ F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2).exists
  choose! s' hs' using fun V (hV : V ∉ insert x F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (hA V hV).1 (hA V hV).2).exists
  have g1 : tp F.pi (a0 F k) x = 1 := a0_x hx hD
  have hw' : ∀ V ∉ F.T, (w.inv V).card = k + 2 ∧ 0 ∉ w.inv V ∧ SymmetricFunctionAlgebra.IsSch (w.inv V) fun a => s V (ng a) := fun V hV =>
    ⟨by simp [Sat.inv, (weightsAdmissible hw hV).1], by simp [Sat.inv, (weightsAdmissible hw hV).2], isSch_map_inv_comp_ng (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2 (hs V hV)⟩
  rw [side (kEu kf).1 (kEu kf).2 hF hx hκ negRevEquiv ng (fun _ _ => funext fun _ => (Finsupp.single_neg _ _).symm)
    (fun a V => ⟨fun e i => by simpa [negRevEquiv] using e i.rev, fun e i => by simp [negRevEquiv, e]⟩) dl_ng_eq_dl d _ (fun a => by rw [partial_divisor_sum_add, hd_negRevEquiv]; omega)
    hw' (A := A.inv) (s' := fun V a => s' V (ng a)) (fun V hV => ⟨by simp [Sat.inv, (hA V hV).1], by simp [Sat.inv, (hA V hV).2], isSch_map_inv_comp_ng (hA V hV).1 (hA V hV).2 (hs' V hV)⟩) (sat_inv A w ▸ hB)
    (fun V hV => oV_mul_torus_eq kf kl mx hF hw h hV (hs V hV)) (W := InverseFirstColumnEvaluation c f) (fun V hV g μ hg e => by
      simp only [InverseFirstColumnEvaluation, Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : x = V => hV (e ▸ Finset.mem_insert_self _ _)), mul_one]
      split_ifs; exacts [dl_ng_eq_dl μ ▸ (hQ _).2 V hV _ (hs' V hV) g (ng μ) hg e, (mul_zero _).symm]) G hG hf, oV_tp_a0_eq_one mx h, mul_one]
  congr 2; funext m; congr 1
  have := ccM cc (fr_inv (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD)) (pow_ne_zero _ (sq_ne hF)) (frame hF (kG1 kf) x).1 (hw' x hx).1 (hw' x hx).2.1 (hw' x hx).2.2
    (W := fun h => InverseFirstColumnEvaluation c f (tp F.pi (a0 F k) * Pi.mulSingle x h)) (fun n g hn => by
      simp only [InverseFirstColumnEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same, g1, one_mul, up_col hn]
      split_ifs
      · rw [Pi.mulSingle_mul, ← mul_assoc, single_comm g1, mul_assoc]
        exact ((hQ _).1 _ _ (up_single x hn) (ad_mul (isAdelicFamily_tp_of_units _ _) (ad_single _ _))).trans (by rw [unipotentCharacter_mulSingle, ps_inv]; rfl)
      · simp)
    (fun g u hu => by simp only [Pi.mulSingle_mul, ← mul_assoc]; exact Wm_mul_mulSingle_of_mem_Kx hP _ _ hu) m (L := ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList)
    (by rw [Multiset.coe_toList, ← pow_mul, mul_comm x.deg, Sat.inv, Multiset.map_map]; simp only [mul_inv, div_eq_mul_inv]; rfl)
  refine this.trans ((Pw_Wm_eq_Pw_Rm c f g1 _ m 1 fun j => (mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).2 j _).trans ?_)
  rw [Pi.mulSingle_one, mul_one, inv_one]; refine congrArg _ (funext fun j => ?_)
  exact (congrArg (· * c) (congrFun (congrFun residueMatrix_one₂ j) 0)).trans (by simp [one_apply, Pi.single_apply])
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
