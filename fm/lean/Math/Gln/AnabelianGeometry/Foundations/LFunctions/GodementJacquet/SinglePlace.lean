import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.TwoSides
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.InjectiveOperator
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
variable (om ψ) in
def ps (V : P ka K) (x : K) : Om := ψ (om (Pi.single V x))
theorem ps_add (V : P ka K) (x y : K) : ps om ψ V (x + y) = ps om ψ V x * ps om ψ V y := by rw [ps, Pi.single_add, map_add, ψ.map_add_eq_mul]; rfl
theorem ps_ne (V : P ka K) (x : K) : ps om ψ V x ≠ 0 := (ψ.val_isUnit _).ne_zero
theorem ps_zero (V : P ka K) : ps om ψ V 0 = 1 := by simp [ps]
variable (om ψ pi) in
def LocalLatticeCosetCharacter (V : P ka K) (y₀ : Matrix (Fin k) (Fin k) K) (d : Fin k → Fin k → ℤ) (U y : Matrix (Fin k) (Fin k) K) : Om :=
  if ∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((y - y₀) a b) (-d a b) then ps om ψ V (y * U).trace else 0
theorem bi_prod {T : Finset (P ka K)} {U : AdelicMatrixFamily ka K k} (hU : ∀ V ∉ T, U V = 0) (y) : bi om ψ y U = ∏ V ∈ T, ps om ψ V (y V * U V).trace := by
  have : (fun V => (y V * U V).trace) = ∑ V ∈ T, Pi.single V (y V * U V).trace := funext fun W => by
    rw [Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with a
    · rfl
    · simp [hU W a]
  rw [bi, this, map_sum]
  exact map_prod ψ.toMonoidHom (fun V => Multiplicative.ofAdd (om (Pi.single V (y V * U V).trace))) T
theorem pt_prod {T : Finset (P ka K)} {U : AdelicMatrixFamily ka K k} (hU : ∀ V ∉ T, U V = 0) (y₀ D y) :
    LatticeCosetTestFunction om ψ pi T y₀ D U y = ∏ V ∈ T, LocalLatticeCosetCharacter om ψ pi V (y₀ V) (fun a b => D a b V) (U V) (y V) := by
  simp only [LocalLatticeCosetCharacter, Finset.prod_ite_zero, LatticeCosetTestFunction, bi_prod hU]
def oneOnPlaces (T : Finset (P ka K)) (y : Fam ka K k) : Fam ka K k := fun V => if V ∈ T then 1 else y V
theorem isAdelicFamily_oneOnPlaces (T : Finset (P ka K)) {y : Fam ka K k} (h : IsAdelicFamily y) : IsAdelicFamily (oneOnPlaces T y) := h.subset fun V hV a => hV (by unfold oneOnPlaces; split_ifs; exacts [one_mem _, a])
theorem prod_type (T : Finset (P ka K)) (J : P ka K → Subgroup (GL (Fin k) K)) (χ : P ka K → GL (Fin k) K → Om) (κ : P ka K → Om) (f : Fam ka K k → Om)
    (h : ∀ V ∈ T, ∀ c g, IsAdelicFamily g → χ V c * f (g * Pi.mulSingle V c) = if c ∈ J V then κ V * f g else 0) (g y : Fam ka K k) (ag : IsAdelicFamily g) (ay : IsAdelicFamily y) :
    (∏ V ∈ T, χ V (y V)) * f (g * y) = if ∀ V ∈ T, y V ∈ J V then (∏ V ∈ T, κ V) * f (g * oneOnPlaces T y) else 0 := by
  induction T using Finset.induction_on with
  | empty => simp; rfl
  | insert W T hW ih =>
    have e : oneOnPlaces T y = oneOnPlaces (insert W T) y * Pi.mulSingle W (y W) := funext fun V => by
      by_cases a : V = W
      · subst a; simp [oneOnPlaces, hW]
      · simp [oneOnPlaces, a]
    rw [Finset.prod_insert hW, Finset.prod_insert hW, mul_assoc, ih fun V a => h V (Finset.mem_insert_of_mem a), e, ← mul_assoc g]
    have := h W (Finset.mem_insert_self _ _) (y W) _ (adelic_mul ag (isAdelicFamily_oneOnPlaces (insert W T) ay))
    simp only [Finset.forall_mem_insert]
    by_cases a : ∀ V ∈ T, y V ∈ J V
    · rw [if_pos a, mul_left_comm, this]
      by_cases b : y W ∈ J W
      · rw [if_pos b, if_pos ⟨b, a⟩]; ring
      · simp [b]
    · rw [if_neg a, if_neg fun b => a b.2, mul_zero]
variable (om ψ pi) in
def HasLatticeTypeAtPlace (V : P ka K) (d : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) K) (J : Subgroup (GL (Fin k) K)) (f : Fam ka K k → Om) : Prop :=
  (∀ c : GL (Fin k) K, (∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((c.val - 1) a b) (-d a b)) ↔ c ∈ J) ∧ ∀ c ∈ J, ∀ g, IsAdelicFamily g → f (g * Pi.mulSingle V c) * ps om ψ V ((c.val - 1) * U).trace = f g
variable (pi) in
def LocalTestMatrixCondition (V : P ka K) (d d' : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) K) (b : GL (Fin k) K) : Prop :=
  b⁻¹.val = -U ∧ ∀ u : Matrix (Fin k) (Fin k) K, (∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((u * U) a b) (-d' a b)) ↔ ∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) (u a b) (-d a b)
theorem HasLatticeTypeAtPlace.l {V d U J} {f : Fam ka K k → Om} (h : HasLatticeTypeAtPlace om ψ pi V d U J f) (c : GL (Fin k) K) (g) (ag : IsAdelicFamily g) :
    LocalLatticeCosetCharacter om ψ pi V 1 d U c.val * f (g * Pi.mulSingle V c) = if c ∈ J then ps om ψ V U.trace * f g else 0 := by
  rw [LocalLatticeCosetCharacter, ite_mul, zero_mul]
  refine if_ctx_congr (h.1 c) (fun a => ?_) fun _ => rfl
  rw [← h.2 c a g ag, mul_left_comm, ← ps_add, mul_comm, sub_mul, trace_sub]; simp
theorem HasLatticeTypeAtPlace.r {V d d' U J b} {f : Fam ka K k → Om} (h : HasLatticeTypeAtPlace om ψ pi V d U J f) (h' : LocalTestMatrixCondition pi V d d' U b) (c : GL (Fin k) K) (g) (ag : IsAdelicFamily g) :
    LocalLatticeCosetCharacter om ψ pi V (-U) d' 1 (b * c)⁻¹.val * f (g * Pi.mulSingle V c) = if c ∈ J then ps om ψ V (-U.trace) * f g else 0 := by
  have e : (b * c)⁻¹.val = -(c⁻¹.val * U) := by rw [_root_.mul_inv_rev, Units.val_mul, h'.1, mul_neg]
  have e' : -(c⁻¹.val * U) - -U = -((c⁻¹.val - 1) * U) := by noncomm_ring
  rw [LocalLatticeCosetCharacter, ite_mul, zero_mul, e, e']
  simp only [Matrix.neg_apply, uniformizerPowDvd_neg]
  refine if_ctx_congr ((h'.2 _).trans ((h.1 _).trans inv_mem_iff)) (fun a => ?_) fun _ => rfl
  rw [← h.2 _ (inv_mem a) _ (adelic_mul ag (ad_single V c)), mul_assoc g, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, mul_one g, mul_left_comm, ← ps_add, mul_comm,
    sub_mul, trace_sub]
  congr 2; simp; ring
theorem det_tr {O : ValuationSubring K} {π : Kˣ} (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {u : Matrix (Fin k) (Fin k) K} {m : ℕ} (h : MatrixEntriesDivisibleByPow O π u m) : Lo.IsDivisibleByUniformizerPow O π ((1 + u).det - 1 - u.trace) (2 * m) := by
  let M : Matrix (Fin k) (Fin k) O := of fun a b => ⟨_, h a b⟩
  let r : O := ⟨_, (hu.zpow m).2 (by omega)⟩
  have z : (π : K) ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ π.ne_zero
  have e : O.subtype.mapMatrix (r • M) = u := by ext a b; exact mul_div_cancel₀ _ z
  have := congrArg O.subtype (det_one_add_smul r M)
  rw [O.subtype.map_det, map_add, map_one, e, mul_comm M.trace, ← smul_eq_mul r, ← trace_smul, map_add, map_add, map_one, AddMonoidHom.map_trace] at this
  change _ = _ + trace (O.subtype.mapMatrix (r • M)) + _ at this
  rw [e, map_mul, map_pow] at this
  rw [Lo.IsDivisibleByUniformizerPow, this, mul_comm 2, _root_.zpow_mul, sub_sub, add_sub_cancel_left]
  change _ * ((π : K) ^ (m : ℤ)) ^ 2 / _ ∈ O
  rw [zpow_ofNat _ 2, mul_div_cancel_right₀ _ (pow_ne_zero _ z)]
  exact Subtype.property _
def LocalCongruenceSubgroup₂ (V : P ka K) (k : ℕ) (n : ℤ) : Subgroup (GL (Fin k) K) := (AdelicCongruenceSubgroup k (Finsupp.single V n)).comap (MonoidHom.mulSingle (fun _ => GL (Fin k) K) V)
def bt (π : Kˣ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) K := ∑ i : Fin k, single i.succ i.castSucc (π : K)⁻¹ + single 0 (Fin.last k) ((π : K) ^ 2)⁻¹
def bv (π : Kˣ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) K := ∑ i : Fin k, single i.castSucc i.succ (π : K) + single (Fin.last k) 0 ((π : K) ^ 2)
theorem mul_bt_apply_castSucc (π : Kˣ) (u : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (a) (i : Fin k) : (u * bt π k) a i.castSucc = u a i.succ / π := by
  rw [bt, mul_add, Finset.mul_sum, Matrix.add_apply, Matrix.sum_apply, mul_single_apply_of_ne _ _ _ _ _ (Fin.castSucc_ne_last i), add_zero, Finset.sum_eq_single i, mul_single_apply_same, div_eq_mul_inv]
  · exact fun j _ h => mul_single_apply_of_ne _ _ _ _ _ (by simpa using h.symm) _
  · simp
theorem mul_bt_apply_last (π : Kˣ) (u : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (a) : (u * bt π k) a (Fin.last k) = u a 0 / π ^ 2 := by
  rw [bt, mul_add, Finset.mul_sum, Matrix.add_apply, Matrix.sum_apply, mul_single_apply_same, Finset.sum_eq_zero, zero_add, div_eq_mul_inv]
  exact fun j _ => mul_single_apply_of_ne _ _ _ _ _ (Fin.castSucc_ne_last j).symm _
theorem bv1 (π : Kˣ) (a) (i : Fin k) : bv π k a i.succ = if a = i.castSucc then (π : K) else 0 := by
  simp [bv, Matrix.sum_apply, single_apply, (Fin.succ_ne_zero i).symm, and_comm, ite_and, eq_comm]
theorem bv2 (π : Kˣ) (a) : bv π k a 0 = if a = Fin.last k then (π : K) ^ 2 else 0 := by
  simp [bv, Matrix.sum_apply, single_apply, eq_comm]
theorem bv_mul_bt_eq_one (π : Kˣ) : bv π k * bt π k = 1 := by
  ext a j
  induction j using Fin.lastCases with
  | last => rw [mul_bt_apply_last, bv2, one_apply]; split_ifs <;> simp
  | cast i => rw [mul_bt_apply_castSucc, bv1, one_apply]; split_ifs <;> simp
def bG (π : Kˣ) (k : ℕ) : GL (Fin (k + 1)) K := ⟨-bv π k, -bt π k, by simp [bv_mul_bt_eq_one], by simp [mul_eq_one_comm.1 (bv_mul_bt_eq_one π)]⟩
theorem valuation_det_bG (O : ValuationSubring K) (π : Kˣ) : O.valuation (bG π k).val.det = O.valuation π ^ (k + 2 : ℤ) := by
  have : (bv π k).submatrix (Fin.last k).succAbove Fin.succ = diagonal fun _ => (π : K) := by
    ext i j; simp [bv1, diagonal_apply]
  change O.valuation (-bv π k).det = _
  rw [det_neg, det_succ_column_zero, Finset.sum_eq_single (Fin.last k), this, bv2]
  · simp [← pow_add]; norm_cast; rw [add_comm]
  · intro a _ h; simp [bv2, h]
  · simp
def dI (a b : Fin k) : ℤ := if a < b then 0 else -1
theorem tr_v (V : P ka K) : LocalTestMatrixCondition pi V dI (fun a b => -dI b a) (bt (pi V) k) (bG (pi V) k) := by
  refine ⟨rfl, fun u => forall_congr' fun a => ?_⟩
  rw [Fin.forall_fin_succ', Fin.forall_fin_succ, and_comm]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [mul_bt_apply_last, Lo.IsDivisibleByUniformizerPow, Lo.IsDivisibleByUniformizerPow]
    simp only [dI, neg_neg, not_lt.2 (Fin.le_last a), not_lt.2 (Fin.zero_le a), if_false]
    congr! 1; simp; field_simp
  · rw [mul_bt_apply_castSucc, Lo.IsDivisibleByUniformizerPow, Lo.IsDivisibleByUniformizerPow]
    simp only [dI, neg_neg, Fin.castSucc_lt_iff_succ_le, ← not_lt]
    split_ifs <;> simp
theorem trace_sub_one_mul_bt (π : Kˣ) (h : GL (Fin (k + 1)) K) : ((h.val - 1) * bt π k).trace = Lo.sd h / π + (h.val - 1) (Fin.last k) 0 / π ^ 2 := by
  simp only [trace, diag, Fin.sum_univ_castSucc, mul_bt_apply_castSucc, mul_bt_apply_last, sd_eq, Finset.sum_div]
theorem forall_dv_sub_one_iff_mem_IwG {V : P ka K} (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring V.1 (pi V)) (c : GL (Fin k) K) : (∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((c.val - 1) a b) (-dI a b)) ↔ c ∈ IwahoriSubgroup₇ hu k :=
  forall₂_congr fun a b => by unfold dI; split_ifs <;> rfl
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem ps_one {V : P ka K} {x : K} (h : Lo.IsDivisibleByUniformizerPow V.1 (pi V) x (-K0 V)) : ps om ψ V x = 1 := by
  rw [ps, E.om_eq_zero_of_forall_dv, ψ.map_zero_eq_one]
  intro W
  by_cases e : W = V
  · subst e; simpa using h
  · simpa [e] using uniformizerPowDvd_zero _
theorem mem_cg {V : P ka K} {n : ℤ} (hn : 0 ≤ n) {c : GL (Fin k) K} : c ∈ LocalCongruenceSubgroup₂ V k n ↔ Cong V n c := by
  rw [LocalCongruenceSubgroup₂, Subgroup.mem_comap, E.jn (by simpa using hn)]
  refine ⟨fun h => by simpa using h V, fun h W => ?_⟩
  by_cases e : W = V
  · subst e; simpa using h
  · simpa [e] using cong_one₂ _ _
theorem cg_d {V : P ka K} {n : ℤ} (hn : 1 ≤ n) (c : GL (Fin k) K) : (∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((c.val - 1) a b) n) ↔ c ∈ LocalCongruenceSubgroup₂ V k n := by
  rw [E.mem_cg (by omega), E.cong_iff]
  exact ⟨fun h => ⟨mem_Kg_of_iwahori (E.un V) fun a b => uniformizerPowDvd_mono (E.un V) (h a b) (by split_ifs <;> omega), h⟩, fun h => h.2⟩
theorem JN_eq_pi_localCongruenceSubgroup {N : B.HDiv ka K} (hN : 0 ≤ N) : AdelicCongruenceSubgroup k N = Subgroup.pi Set.univ fun V => LocalCongruenceSubgroup₂ V k (N V) := by
  ext h; rw [E.jn hN]; exact forall_congr' fun V => by simp [E.mem_cg (hN V)]
theorem cg_le {V : P ka K} {n : ℤ} (hn : 0 ≤ n) : LocalCongruenceSubgroup₂ V k n ≤ Kx k V := fun _ h => ((E.mem_cg hn).1 h).1
theorem cg_zero (V : P ka K) : LocalCongruenceSubgroup₂ V k 0 = Kx k V := le_antisymm (E.cg_le le_rfl) fun _ h => (E.mem_cg le_rfl).2 (cong_zero_of_mem_Kx h)
end HeckeEigenvalueFrame
theorem SS_pi_eq_finsum_mulSingle {T : Finset (P ka K)} {J : P ka K → Subgroup (GL (Fin k) K)} (hJ : ∀ V ∉ T, J V = Kx k V) (hJ' : ∀ V, J V ≤ Kx k V) (Λ : ℤ → Om) {H : Fam ka K k → Om}
    (hH : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) H) {x : P ka K} (hx : x ∈ T) (h : ∀ y, H y ≠ 0 → ∀ V ∈ T, V ≠ x → y V ∈ J V) :
    RestrictedCosetSum T (Subgroup.pi Set.univ J) Λ H = ∑ᶠ c : GL (Fin k) K ⧸ J x, Λ (dg (Pi.mulSingle x c.out : Fam ka K k)) * H (Pi.mulSingle x c.out) := by
  have r : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) fun y => if ∀ V ∉ T, y V ∈ Kx k V then Λ (dg y) * H y else 0 := fun g h hh => by
    have : ∀ V, h V ∈ Kx k V := fun V => hJ' V (hh V trivial)
    simp only [degree_mul_of_mem_Kx g this, hH g h hh, Pi.mul_apply, mul_mem_cancel_right (this _)]
  let u : GL (Fin k) K ⧸ J x → XX J := Function.update (fun V => ((1 : GL (Fin k) K) : _ ⧸ J V)) x
  rw [RestrictedCosetSum, (Sm_pi_eq_finsum r).1, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range u), finsum_mem_range (Function.update_injective _ _)]
  · refine finsum_congr fun c => (r.eq (b := Pi.mulSingle x c.out) fun V => ?_).trans (if_pos fun V a => ?_)
    · by_cases e : V = x
      · subst e; simp [ou]
      · simpa [ou, e] using out_one.2 rfl
    · rw [Pi.mulSingle_eq_of_ne fun e => a (by rwa [e])]; exact one_mem _
  · intro y hy
    rw [Function.mem_support] at hy
    split_ifs at hy with a
    · refine iff_of_true trivial ⟨y x, funext fun V => ?_⟩
      by_cases e : V = x
      · subst e; simp [u]
      · simp only [u, Function.update_of_ne e]
        by_cases b : V ∈ T
        · exact (out_one.1 (h _ (right_ne_zero_of_mul hy) V b e)).symm
        · exact (out_one.1 ((hJ V b).ge (a V b))).symm
    · simp at hy
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
