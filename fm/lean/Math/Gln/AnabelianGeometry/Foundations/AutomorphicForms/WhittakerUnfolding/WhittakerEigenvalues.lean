import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.IwahoriCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Shintani
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Lemmas
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
theorem un_of_isUnif {V : P ka K} {t : Kˣ} (h : B.IsUnif V (t : K)) : IsUniformizerOfValuationSubring V.1 t := fun x => by
  have h0 : 0 < V.1.valuation t := by simp [zero_lt_iff]
  rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ h0]
  exact ⟨fun e => e.trans_lt h.1, h.2 x⟩
theorem unif_eq {V : P ka K} {t t' : K} (h : B.IsUnif V t) (h' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
theorem ad_mul {g h : Fam ka K k} (a : IsAdelicFamily g) (b : IsAdelicFamily h) : IsAdelicFamily (g * h) := (a.union b).subset fun V hV => by
  by_contra e
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at e
  exact hV (mul_mem e.1 e.2)
theorem ad_inv {g : Fam ka K k} (a : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := a.subset fun _ hV e => hV (inv_mem e)
theorem ad_K {g : Fam ka K k} (a : ∀ V, g V ∈ Kx k V) : IsAdelicFamily g := by simp [IsAdelicFamily, a]
theorem ad_fin {g : Fam ka K k} (T : Finset (P ka K)) (a : ∀ V ∉ T, g V ∈ Kx k V) : IsAdelicFamily g := T.finite_toSet.subset fun V hV => by
  by_contra e; exact hV (a V e)
theorem ad_single (V : P ka K) (h : GL (Fin k) K) : IsAdelicFamily (Pi.mulSingle V h : Fam ka K k) := ad_fin {V} fun W hW => by
  rw [Pi.mulSingle_eq_of_ne (by simpa using hW)]; exact one_mem _
theorem ad_mul_iff {g h : Fam ka K k} (b : IsAdelicFamily h) : IsAdelicFamily (g * h) ↔ IsAdelicFamily g :=
  ⟨fun a => by simpa using ad_mul a (ad_inv b), fun a => ad_mul a b⟩
theorem ad_mul_iff' {g h : Fam ka K k} (b : IsAdelicFamily h) : IsAdelicFamily (h * g) ↔ IsAdelicFamily g :=
  ⟨fun a => by simpa using ad_mul (ad_inv b) a, fun a => ad_mul b a⟩
theorem isAdelicFamily_tp_of_units (pi : P ka K → Kˣ) (a : Fin k → B.HDiv ka K) : IsAdelicFamily (tp pi a) := ad_fin (Finset.univ.biUnion fun i => (a i).support) fun V hV => by
  simp at hV
  simp only [tp, hV]; exact uniformizerDiagonal_zero₂ (π := pi V) (k := k) ▸ one_mem _
theorem torus_family_add (pi : P ka K → Kˣ) (a b : Fin k → B.HDiv ka K) : tp pi (a + b) = tp pi a * tp pi b := funext fun _ => uniformizerDiagonal_add _ _
theorem tp_sg_eq_mulSingle (pi : P ka K → Kˣ) (V : P ka K) (μ : Fin k → ℤ) : tp pi (sg V μ) = Pi.mulSingle V (Lo.pw (pi V) μ) := funext fun W => by
  by_cases e : W = V
  · subst e; simp [tp, sg]
  · simp only [tp, sg, Finsupp.single_eq_of_ne e, Pi.mulSingle_eq_of_ne e]; exact uniformizerDiagonal_zero₂
theorem cong_zero {V : P ka K} {h : GL (Fin k) K} (hh : h ∈ Kx k V) : Cong V 0 h := ⟨hh, fun t _ i j => by
  rw [zpow_zero, V.1.valuation_le_one_iff, Matrix.sub_apply]
  exact sub_mem ((mem_Kg_iff_integral_and_inv_integral.1 hh).1 i j) ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 i j)⟩
theorem cong_one (V : P ka K) (N : ℤ) : Cong V N (1 : GL (Fin k) K) := ⟨one_mem _, fun t _ i j => by simp⟩
theorem KN_zero_iff_forall_mem_Kx {h : Fam ka K k} : IsInPrincipalCongruenceLevel 0 h ↔ ∀ V, h V ∈ Kx k V := ⟨fun e V => (e V).1, fun e V => cong_zero (e V)⟩
theorem dv_sub_one_of_cong {V : P ka K} {t : Kˣ} (ht : B.IsUnif V (t : K)) {N m : ℤ} (hm : m ≤ N) {h : GL (Fin k) K} (hh : Cong V N h) (a b) : Lo.IsDivisibleByUniformizerPow V.1 t ((h.val - 1) a b) m := by
  have h0 : 0 < V.1.valuation t := by simp [zero_lt_iff]
  rw [Lo.IsDivisibleByUniformizerPow, ← V.1.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀ (zpow_pos h0 _)]
  exact (hh.2 t ht a b).trans (zpow_le_zpow_right_of_le_one₀ h0 ht.1.le hm)
theorem deg_mul {g h : Fam ka K k} {d e : ℤ} (a : IsDeg g d) (b : IsDeg h e) : IsDeg (g * h) (d + e) := by
  obtain ⟨D, rfl, a⟩ := a
  obtain ⟨E, rfl, b⟩ := b
  exact ⟨D + E, deg_add _ _, fun V t ht => by
    rw [Pi.mul_apply, Units.val_mul, det_mul, map_mul, a V t ht, b V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]⟩
theorem deg_inv {g : Fam ka K k} {d : ℤ} (a : IsDeg g d) : IsDeg g⁻¹ (-d) := by
  obtain ⟨D, rfl, a⟩ := a
  exact ⟨-D, map_neg (B.degHom ka K) D, fun V t ht => by
    rw [Pi.inv_apply, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, a V t ht, Finsupp.neg_apply, _root_.zpow_neg]⟩
theorem deg_zero {g : Fam ka K k} (h : ∀ V : P ka K, V.1.valuation (g V).val.det = 1) : IsDeg g 0 := ⟨0, by simp [B.HDiv.deg], fun V t _ => by simp [h]⟩
theorem deg_K {g : Fam ka K k} (h : ∀ V, g V ∈ Kx k V) : IsDeg g 0 := deg_zero fun V => valuation_det_eq_one_of_mem_Kg (h V)
theorem deg_up {g : Fam ka K k} (h : Up g) : IsDeg g 0 := deg_zero fun V => by rw [up_det (h.2 V), map_one]
theorem isDeg_tp_hd {pi : P ka K → Kˣ} (hp : ∀ V, B.IsUnif V (pi V : K)) (a : Fin k → B.HDiv ka K) : IsDeg (tp pi a) (hd a k) :=
  ⟨∑ i, a i, (map_sum (B.degHom ka K) _ _).trans (hd_eq_sum_deg a).symm, fun V t ht => by
    rw [tp, det_pw_eq_zpow_sum, map_zpow₀, unif_eq (hp V) ht, Finsupp.finsetSum_apply]⟩
theorem cut_mul {h : Fam ka K k} {e : ℤ} (a : IsAdelicFamily h) (b : IsDeg h e) (d : ℤ) (f : Fam ka K k → Om) (g) :
    cut d f (g * h) = cut (d - e) (fun g => f (g * h)) g := by
  have : IsDeg (g * h) d ↔ IsDeg g (d - e) := ⟨fun c => by simpa [sub_eq_add_neg] using deg_mul c (deg_inv b), fun c => by simpa using deg_mul c b⟩
  simp only [cut, ad_mul_iff a, this]
theorem cut_up {n : Fam ka K k} (a : Up n) (d : ℤ) (f : Fam ka K k → Om) (g) (h : IsAdelicFamily g → f (n * g) = f g) : cut d f (n * g) = cut d f g := by
  have b := deg_up a
  have : IsDeg (n * g) d ↔ IsDeg g d := ⟨fun c => by simpa using deg_mul (deg_inv b) c, fun c => by simpa using deg_mul b c⟩
  simp only [cut, ad_mul_iff' a.1, this]
  split_ifs with e; exacts [h e.1, rfl]
theorem single_conj (g : Fam ka K k) (V : P ka K) (n : GL (Fin k) K) : g * Pi.mulSingle V n = Pi.mulSingle V (g V * n * (g V)⁻¹) * g := funext fun W => by
  by_cases e : W = V
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e]
theorem single_comm {V : P ka K} {g : Fam ka K k} (h : g V = 1) (n : GL (Fin k) K) : g * Pi.mulSingle V n = Pi.mulSingle V n * g := by
  rw [single_conj, h]; simp
theorem up_single (V : P ka K) {n : GL (Fin k) K} (hn : Lo.Up n) : Up (Pi.mulSingle V n : Fam ka K k) := ⟨ad_single V n, fun W => by
  by_cases e : W = V
  · subst e; rw [Pi.mulSingle_eq_same]; exact hn
  · rw [Pi.mulSingle_eq_of_ne e]; exact up_one⟩
theorem sd_conj (π : Kˣ) (e c : ℤ) (n : GL (Fin (k + 1)) K) :
    Lo.sd (Lo.pw π (fun i : Fin (k + 1) => (i : ℕ) * e + c) * n * (Lo.pw π fun i : Fin (k + 1) => (i : ℕ) * e + c)⁻¹) = Lo.sd n / (π : K) ^ e := by
  rw [pw_inv_eq_pw_neg, Lo.sd, Lo.sd, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pw_mul_mul_pw_apply, div_eq_inv_mul, ← _root_.zpow_neg]
  congr 2; simp; ring
theorem eig_loc {sq : Om} {W : Fam ka K (k + 1) → Om} {V : P ka K} {A} (h : EigAt sq W V A) {t : Kˣ} (ht : B.IsUnif V (t : K)) {g} (hg : IsAdelicFamily g) (n : ℕ) (h') :
    Lo.Zn V.1 t n (fun h => W (g * Pi.mulSingle V h)) h' = (sq ^ V.deg) ^ (k * n) * FunctionFieldLFunctionRoots.hC A n * W (g * Pi.mulSingle V h') := by
  have := h.2 n t ht _ (ad_mul hg (ad_single V h'))
  simp only [mul_assoc g, ← Pi.mulSingle_mul] at this
  refine Eq.trans this ?_
  rw [← pow_mul, Nat.add_sub_cancel]; congr 3; ring
theorem whittaker_shintani_formula (zt : LocalZetaHeckeIdentity) (pi : Lo.Pieri) (se : SymmetricFunctionAlgebra.SchurFunctionExistsUnique) {sq : Om} {W : Fam ka K (k + 1) → Om} {V : P ka K} {A} (h : EigAt sq W V A) (h0 : 0 ∉ A) {t : Kˣ} (ht : B.IsUnif V (t : K))
    {ψ : AddChar K Om} (fr : Lo.Fr V.1 t ψ) (hq : (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1)) {χ : K → Om} {e : ℤ} (hχ : ∀ y, ψ y = χ (y / (t : K) ^ e))
    (lw : ∀ n g, Lo.Up n → IsAdelicFamily g → W (Pi.mulSingle V n * g) = χ (Lo.sd n) * W g) (rk : ∀ g, IsAdelicFamily g → ∀ u ∈ Kx _ V, W (g * Pi.mulSingle V u) = W g)
    {s} (hs : SymmetricFunctionAlgebra.IsSch A s) {g} (hg : IsAdelicFamily g) {c : ℤ} (hV : g V = Lo.pw t fun i => (i : ℕ) * e + c) (a) :
    W (g * Pi.mulSingle V (Lo.pw t a)) = (sq ^ V.deg) ^ (-dl a) * s a * W g := by
  have := shintani zt pi se fr (W := fun h => W (g * Pi.mulSingle V h)) (fun n h' hn => by
      simp only [Pi.mulSingle_mul]
      rw [← mul_assoc, single_conj g V n, mul_assoc, hV, lw _ _ (pw_inv_eq_pw_neg (π := t) _ ▸ up_conj _ hn) (ad_mul hg (ad_single _ _)), sd_conj, hχ])
    (fun h' u hu => by simp only [Pi.mulSingle_mul]; rw [← mul_assoc]; exact rk _ (ad_mul hg (ad_single _ _)) _ hu) h.1 h0 hq (eig_loc h ht hg) hs a
  simpa only [Pi.mulSingle_one, mul_one] using this
theorem central (zt : LocalZetaHeckeIdentity) {sq : Om} {W : Fam ka K (k + 1) → Om} {V : P ka K} {A} (h : EigAt sq W V A) {t : Kˣ} (ht : B.IsUnif V (t : K))
    {ψ : AddChar K Om} (fr : Lo.Fr V.1 t ψ) (hq : (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1)) (rk : ∀ g, IsAdelicFamily g → ∀ u ∈ Kx _ V, W (g * Pi.mulSingle V u) = W g)
    {g} (hg : IsAdelicFamily g) : W (g * Pi.mulSingle V (Lo.pw t 1)) = A.prod * W g := by
  obtain ⟨a, b⟩ := zt K V.1 t Om ψ (k + 1) fr (fun h => W (g * Pi.mulSingle V h)) A _
    (fun h' u hu => by simp only [Pi.mulSingle_mul]; rw [← mul_assoc]; exact rk _ (ad_mul hg (ad_single _ _)) _ hu) h.1 hq
  have := a.1 (eig_loc h ht hg) (k + 1) 1
  rw [b, show A.esymm (k + 1) = A.prod from h.1 ▸ esymm_card A] at this
  simpa using this
section
variable {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
theorem isWhittakerFunction_zero_zero : IsWhittakerFunction₂ om ψ (0 : Fam ka K (k + 1) → Om) 0 := ⟨by simp, by simp, by simp⟩
theorem isWh_congr {φ φ' W : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (e : ∀ g, IsAdelicFamily g → φ' g = φ g) : IsWhittakerFunction₂ om ψ φ' W :=
  ⟨h.1, h.2.1, fun g hg => ⟨(h.2.2 g hg).1, (e g hg).trans (h.2.2 g hg).2⟩⟩
variable (wu : WhittakerFunctionUniqueness₂) {gen : ℤ} {K0 : B.HDiv ka K} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
include wu fr
theorem isWh_unique {φ W W' : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (h' : IsWhittakerFunction₂ om ψ φ W') : W' = W := by
  have a := (wu ka K Om gen K0 om ψ k fr φ W φ W' h).2.1 (-1) h'
  have := (wu ka K Om gen K0 om ψ k fr _ _ φ W a).1 (by simp)
  rwa [neg_one_smul, neg_add_eq_zero, eq_comm] at this
theorem isWhittakerFunction_translate {φ W : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) {u} (hu : IsAdelicFamily u) : IsWhittakerFunction₂ om ψ (fun g => φ (g * u)) fun g => W (g * u) :=
  (wu ka K Om gen K0 om ψ k fr φ W φ W h).2.2 u hu
theorem isWhittakerFunction_const_mul {φ W : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (c : Om) : IsWhittakerFunction₂ om ψ (fun g => c * φ g) fun g => c * W g := by
  have := (wu ka K Om gen K0 om ψ k fr φ W 0 0 h).2.1 c isWhittakerFunction_zero_zero
  rwa [add_zero, add_zero] at this
theorem isWhittakerFunction_finset_sum {I : Type} (s : Finset I) {φ W : I → Fam ka K (k + 1) → Om} (h : ∀ i, IsWhittakerFunction₂ om ψ (φ i) (W i)) :
    IsWhittakerFunction₂ om ψ (fun g => ∑ i ∈ s, φ i g) fun g => ∑ i ∈ s, W i g := by
  induction s using Finset.induction_on with
  | empty => exact isWhittakerFunction_zero_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have := (wu ka K Om gen K0 om ψ k fr _ _ _ _ (h i)).2.1 1 ih
    rwa [one_smul, one_smul] at this
theorem isWh_finsum {I : Type} {p : I → Prop} (hp : {i | p i}.Finite) {φ W : I → Fam ka K (k + 1) → Om} (h : ∀ i, IsWhittakerFunction₂ om ψ (φ i) (W i)) :
    IsWhittakerFunction₂ om ψ (fun g => ∑ᶠ (i) (_ : p i), φ i g) fun g => ∑ᶠ (i) (_ : p i), W i g := by
  have e : ∀ f : I → Om, ∑ᶠ (i) (_ : p i), f i = ∑ i ∈ hp.toFinset, f i := fun f => finsum_mem_eq_finite_toFinset_sum f hp
  simp only [e]; exact isWhittakerFunction_finset_sum wu fr _ h
theorem whittaker_translate_eq_mul {φ W φ' W' : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (h' : IsWhittakerFunction₂ om ψ φ' W') {u} (hu : IsAdelicFamily u) {c : Om}
    (e : ∀ g, IsAdelicFamily g → φ (g * u) = c * φ' g) (g) : W (g * u) = c * W' g :=
  congrFun (isWh_unique wu fr (isWh_congr (isWhittakerFunction_const_mul wu fr h' c) e) (isWhittakerFunction_translate wu fr h hu)) g
theorem eigAt_whittaker_of_eigAt {φ W : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) {sq V A} {t : Kˣ} (ht : B.IsUnif V (t : K))
    (hf : ∀ n, {c : GL (Fin (k + 1)) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 (k + 1) | Lo.Len V.1 t c.out n}.Finite) (e : EigAt sq φ V A) : EigAt sq W V A := by
  refine ⟨e.1, fun n t' ht' g _ => ?_⟩
  have := e.2 n t' ht'
  rw [unif_eq ht' ht] at this ⊢
  exact congrFun (isWh_unique wu fr (isWh_congr (isWhittakerFunction_const_mul wu fr h _) this) (isWh_finsum wu fr (hf n) fun c => isWhittakerFunction_translate wu fr h (ad_single V c.out))) g
end
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
