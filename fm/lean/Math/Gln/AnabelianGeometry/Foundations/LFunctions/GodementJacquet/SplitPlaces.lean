import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.SinglePlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
variable (K0 om ψ pi) in
def IsSplitPlaceCharacterData (S : Finset (P ka K)) (m : ℕ) (ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) : Prop := S.Nonempty ∧ 1 ≤ m ∧ (∀ z ∈ S, K0 z = -(2 * m)) ∧ IsFiniteOrderHeckeCharacter S pi (2 * m) ch ∧
  ∀ z ∈ S, ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ V, V ≠ z → x.1 V = 1) → Lo.IsDivisibleByUniformizerPow z.1 (pi z) ((x.1 z : K) - 1) m → (ch x : Om) = ps om ψ z ((x.1 z : K) - 1)
variable {S : Finset (P ka K)} {m : ℕ} {ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ}
theorem w_eq {g : Fam ka K k} (a : IsAdelicFamily g) : CharacterOfDet ch g = ch ⟨_, detFamily_mem_ideles a⟩ := dif_pos _
theorem w_ne {g : Fam ka K k} (a : IsAdelicFamily g) : CharacterOfDet ch g ≠ 0 := by rw [w_eq a]; exact Units.ne_zero _
theorem w_mul {g h : Fam ka K k} (a : IsAdelicFamily g) (b : IsAdelicFamily h) : CharacterOfDet ch (g * h) = CharacterOfDet ch g * CharacterOfDet ch h := by
  rw [characterOfDet_eq_mul_of_detFamily_eq ch b ⟨_, detFamily_mem_ideles a⟩ (map_mul _ _ _), w_eq a]
theorem w_div {N : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi N ch) {h : Fam ka K k} (a : IsAdelicFamily h) (h1 : ∀ z ∈ S, h z = 1) (D : B.HDiv ka K) (h2 : ∀ z ∈ S, D z = 0)
    (h3 : ∀ V : P ka K, V.1.valuation (h V).val.det = V.1.valuation (pi V) ^ D V) : CharacterOfDet ch h = ch (FunctionFieldLFunctionRoots.piE pi D) := by
  have := hk.2.2 (⟨_, detFamily_mem_ideles a⟩ * (FunctionFieldLFunctionRoots.piE pi D)⁻¹) (fun V => by
    change V.1.valuation ((GeneralLinearGroup.det (h V) * (pi V ^ D V)⁻¹ : Kˣ) : K) = 1
    simp [h3 V, zpow_ne_zero]) fun V hV => by
    change Lo.IsDivisibleByUniformizerPow _ _ (((GeneralLinearGroup.det (h V) * (pi V ^ D V)⁻¹ : Kˣ) : K) - 1) _
    simpa [h1 V hV, h2 V hV] using uniformizerPowDvd_zero _
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  rw [w_eq a, this]
theorem piE_add (D D' : B.HDiv ka K) : FunctionFieldLFunctionRoots.piE pi (D + D') = FunctionFieldLFunctionRoots.piE pi D * FunctionFieldLFunctionRoots.piE pi D' := Subtype.ext (funext fun V => _root_.zpow_add (pi V) _ _)
theorem piE_zero : FunctionFieldLFunctionRoots.piE pi 0 = 1 := Subtype.ext (funext fun V => zpow_zero (pi V))
theorem piE_single (V : P ka K) (n : ℤ) : FunctionFieldLFunctionRoots.piE pi (Finsupp.single V n) = FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1) ^ n := Subtype.ext (funext fun W => by
  change pi W ^ (Finsupp.single V n W) = (pi W ^ (Finsupp.single V (1 : ℤ) W)) ^ n
  rw [← _root_.zpow_mul]; congr 1
  by_cases e : W = V
  · subst e; simp
  · simp [e])
theorem w_K {N : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi N ch) {h : Fam ka K k} (a : ∀ V, h V ∈ Kx k V) (h1 : ∀ z ∈ S, h z = 1) : CharacterOfDet ch h = 1 := by
  rw [w_div hk (ad_of_forall_mem_Kx a) h1 0 (fun _ _ => rfl) fun V => by simp [valuation_det_eq_one_of_mem_Kx (a V)], piE_zero]; simp
theorem w_single {N : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi N ch) {V : P ka K} (hV : V ∉ S) {c : GL (Fin k) K} {n : ℤ} (h : V.1.valuation c.val.det = V.1.valuation (pi V) ^ n) :
    CharacterOfDet ch (Pi.mulSingle V c : Fam ka K k) = (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) ^ n := by
  have ne : ∀ z ∈ S, z ≠ V := fun z a e => hV (e ▸ a)
  rw [w_div hk (ad_single V c) (fun z a => Pi.mulSingle_eq_of_ne (ne z a) _) (Finsupp.single V n) (fun z a => Finsupp.single_eq_of_ne (ne z a)), piE_single]
  · simp
  · intro W
    by_cases e : W = V
    · subst e; simpa using h
    · simp [e]
theorem mul_chS_apply_eq_map (A : Sat ka K Om) (V) : A.mul (chS pi ch) V = (A V).map ((ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) * ·) := by
  simp [Sat.mul, chS, Multiset.bind_singleton, mul_comm]
def IsEigenformOrZero (sq : Om) (R : Finset (P ka K)) (A : Sat ka K Om) (φ : Fam ka K k → Om) : Prop := φ = 0 ∨ Eig sq (pl R) φ A
def tw (ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) (φ : Fam ka K k → Om) (g : Fam ka K k) : Om := CharacterOfDet ch g * φ g
def lA (sq : Om) (k : ℕ) (A : Sat ka K Om) (V : P ka K) (n : ℕ) : Om := sq ^ (k * V.deg * n) * FunctionFieldLFunctionRoots.hC (A V) n
variable {sq : Om} {R : Finset (P ka K)} {A : Sat ka K Om}
theorem IsEigenformOrZero.kk {φ : Fam ka K k → Om} (h : IsEigenformOrZero sq R A φ) {g u : Fam ka K k} (a : IsAdelicFamily g) (h1 : ∀ V, u V ∈ Kx k V) (h2 : ∀ V ∈ R, u V = 1) : φ (g * u) = φ g := by
  obtain rfl | ⟨N, b, -, c⟩ := h
  · rfl
  refine b.2.2.1 g u a fun V => ?_
  by_cases e : V ∈ R
  · rw [h2 V e]; exact cong_one₂ _ _
  · rw [(c V (mt val_mem_sS_iff_mem.1 e)).1]; exact cong_zero_of_mem_Kx (h1 V)
theorem single_K {V : P ka K} {c : GL (Fin k) K} (h : c ∈ Kx k V) (W) : (Pi.mulSingle V c : Fam ka K k) W ∈ Kx k W := by
  by_cases e : W = V
  · subst e; simpa using h
  · simp [e]
theorem HasLatticeTypeAtPlace.tw {N : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi N ch) {V d U J} {φ : Fam ka K k → Om} (h : HasLatticeTypeAtPlace om ψ pi V d U J φ) (hV : V ∉ S) (hJ : J ≤ Kx k V) : HasLatticeTypeAtPlace om ψ pi V d U J (tw ch φ) :=
  ⟨h.1, fun c a g b => by
    rw [GodementJacquetCoefficient.tw, GodementJacquetCoefficient.tw, w_mul b (ad_single V c), w_K hk (single_K (hJ a)) fun z e => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem e hV) _, mul_one, mul_assoc, h.2 c a g b]⟩
theorem tr_S (z : P ka K) (n : ℤ) : LocalTestMatrixCondition pi z (fun _ _ => n) (fun _ _ => n) (-1) (1 : GL (Fin k) K) := ⟨by simp, fun u => by simp [uniformizerPowDvd_neg]⟩
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem ry {N : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi N ch) : IsRayClassHom ((N : ℤ) • FunctionFieldLFunctionRoots.fD S) ch :=
  ⟨hk.2.1, fun x a b => hk.2.2 x a fun V hV => by simpa [fD_apply, hV] using E.mem_RrA_iff_forall_dv.1 b V⟩
theorem w_S (W : IsSplitPlaceCharacterData K0 om ψ pi S m ch) {z} (hz : z ∈ S) {c : GL (Fin k) K} (h : MatrixEntriesDivisibleByPow z.1 (pi z) (c.val - 1) m) :
    CharacterOfDet ch (Pi.mulSingle z c : Fam ka K k) = ps om ψ z (c.val - 1).trace := by
  have d := det_tr (E.un z) h
  rw [add_sub_cancel] at d
  have e : ((DetFamily (Pi.mulSingle z c : Fam ka K k) z : Kˣ) : K) = c.val.det := by simp [DetFamily]
  rw [w_eq (ad_single z c), W.2.2.2.2 z hz _ (fun V a => by simp [DetFamily, a])]
  · dsimp only
    rw [e, ← sub_add_cancel (c.val.det - 1) (c.val - 1).trace, ps_add, E.ps_one (by rwa [W.2.2.1 z hz, neg_neg]), one_mul]
  · dsimp only
    rw [e, ← sub_add_cancel (c.val.det - 1) (c.val - 1).trace]
    exact uniformizerPowDvd_add (uniformizerPowDvd_mono (E.un z) d (by omega)) h.tr
theorem tl_twist_at_place_of_mem (W : IsSplitPlaceCharacterData K0 om ψ pi S m ch) {φ : Fam ka K k → Om} (h : IsEigenformOrZero sq R A φ) {z} (hz : z ∈ S) (hR : z ∉ R) :
    HasLatticeTypeAtPlace om ψ pi z (fun _ _ => -m) (-1) (LocalCongruenceSubgroup₂ z k m) (tw ch φ) := by
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast W.2.1
  refine ⟨fun c => by simpa using E.cg_d m1 c, fun c a g b => ?_⟩
  rw [tw, tw, w_mul b (ad_single z c), E.w_S W hz ((E.cg_d m1 c).2 a), h.kk b (single_K (E.cg_le (by omega) a)) fun V e => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem e hR) _,
    mul_right_comm, mul_assoc (CharacterOfDet ch g), ← ps_add]
  simp [ps_zero]
theorem hc (W : IsSplitPlaceCharacterData K0 om ψ pi S m ch) {φ : Fam ka K (k + 1) → Om} (h : IsEigenformOrZero sq R A φ) (hR : ∀ z ∈ S, z ∉ R) :
    2 ≤ k + 1 ∨ ∃ (z : Fam ka K (k + 1)) (c : Om), c ≠ 1 ∧ (∀ V, z V ∈ Kx _ V) ∧ (∀ g, g * z = z * g) ∧ ∀ g, IsAdelicFamily g → tw ch φ (g * z) = c * tw ch φ g := by
  rcases k with _ | k
  swap
  · exact .inl (by omega)
  obtain ⟨z, hz⟩ := W.1
  obtain ⟨-, ψ', ⟨-, -, -, -, -, o, ho, h1⟩, h2⟩ := E.loc z
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast W.2.1
  set a := o / pi z / (pi z : K) ^ K0 z with ha
  have d : Lo.IsDivisibleByUniformizerPow z.1 (pi z) a m := uniformizerPowDvd_mono (E.un z) (n := -(1 + K0 z)) (by
    rw [Lo.IsDivisibleByUniformizerPow, ha, div_div, div_div, mul_comm (pi z : K), ← zpow_add₀ (pi z).ne_zero, ← zpow_add_one₀ (pi z).ne_zero]; simpa using ho) (by rw [W.2.2.1 z hz]; omega)
  have n : 1 + a ≠ 0 := fun e => by
    have := (E.un z a).1 (by simpa [Lo.IsDivisibleByUniformizerPow] using uniformizerPowDvd_mono (E.un z) d m1)
    rw [eq_neg_of_add_eq_zero_right e] at this; simp at this
  let c : GL (Fin (0 + 1)) K := GeneralLinearGroup.mkOfDetNeZero (diagonal fun _ => 1 + a) (by simpa using n)
  have e : c.val - 1 = diagonal fun _ => a := by ext i j; simp [c, Subsingleton.elim (α := Fin 1) i j]
  have md : MatrixEntriesDivisibleByPow z.1 (pi z) (c.val - 1) m := fun i j => by rw [e]; simpa [Subsingleton.elim (α := Fin 1) i j] using d
  have cK := single_K (E.cg_le (by omega) ((E.cg_d m1 c).1 md))
  refine .inr ⟨Pi.mulSingle z c, _, h1, cK, fun g => funext fun V => Units.ext ?_, fun g b => ?_⟩
  · ext i j; simp [mul_apply, Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0, mul_comm]
  · rw [tw, tw, w_mul b (ad_single z c), E.w_S W hz md, h.kk b cK fun V e => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem e (hR z hz)) _, e, h2]
    simp [ps, ← ha]; ring
theorem isHeckeEigenfunctionOutside_twist (hs : sq ^ 2 = Nat.card ka) {n : ℕ} (hk : IsFiniteOrderHeckeCharacter S pi n ch) {φ : Fam ka K (k + 1) → Om} (h : IsEigenformOrZero sq R A φ) {T : Finset (P ka K)} (hS : S ⊆ T) (hR : R ⊆ T) :
    (∃ M : ℕ, ∀ N : B.HDiv ka K, 0 ≤ N → (∀ V ∈ T, (M : ℤ) ≤ N V) → IsCuspFormWithoutCentralCharacter N (tw ch φ)) ∧ IsHeckeEigenfunctionOutside pi T 1 (lA sq k (A.mul (chS pi ch))) (tw ch φ) ∧
      IsHeckeEigenfunctionOutside pi T (-1) (lA sq k (A.mul (chS pi ch)).inv) (tw ch φ) := by
  obtain rfl | ⟨N, b, -, c⟩ := h
  · exact ⟨⟨0, fun N a _ => ⟨a, by simp [tw], by simp [tw], fun _ _ _ _ _ => ⟨0, by simp [tw]⟩⟩⟩, fun _ _ => by simp [tw], fun _ _ => by simp [tw]⟩
  have p : 0 ≤ (n : ℤ) • FunctionFieldLFunctionRoots.fD S := fun V => by simp only [Finsupp.smul_apply, fD_apply]; split_ifs <;> simp
  have cf := isCuspForm_twist_character b p (fun γ => ((E.g0 _).2.1 γ).1) (E.ry hk) hk.1
  have z1 : ∀ V ∉ T, ((n : ℤ) • FunctionFieldLFunctionRoots.fD S) V = 0 := fun V a => by simp [fD_apply, mt (@hS V) a]
  have z : ∀ V ∉ T, (N + (n : ℤ) • FunctionFieldLFunctionRoots.fD S) V = 0 := fun V a => by rw [Finsupp.add_apply, z1 V a, (c V (mt val_mem_sS_iff_mem.1 (mt (@hR V) a))).1, add_zero]
  have e := fun V (a : V ∉ T) => E.eig hs (au_top_of_isFiniteOrderCuspForm cf) (z V a) (eigAt_characterOfDet_mul (E.ry hk) (E.hp V) (z1 V a) (c V (mt val_mem_sS_iff_mem.1 (mt (@hR V) a))).2)
  obtain ⟨M, hM⟩ := Finite.exists_le fun V : T => ((N + (n : ℤ) • FunctionFieldLFunctionRoots.fD S) V).natAbs
  refine ⟨⟨M, fun N' a a' => HeckeRootBoundMain.c0_mono E.hp (fun V => ?_) (HeckeRootBoundMain.isC0_of_isFiniteOrderCuspForm₂ cf)⟩, fun V a n g hg => (e V a 1 n g hg).trans ?_, fun V a n g hg => (e V a (-1) n g hg).trans ?_⟩
  · by_cases i : V ∈ T
    · have := hM ⟨V, i⟩; have := a' V i; dsimp only at *; omega
    · rw [z V i]; exact a V
  · simp [lA, mul_chS_apply_eq_map, tw]
  · simp [lA, mul_chS_apply_eq_map, tw, Sat.inv]
end HeckeEigenvalueFrame
variable {I : Type} [Fintype I]
theorem zetaIntegrandSum_split {T₀ T₁ : Finset (P ka K)} (dj : Disjoint T₀ T₁) {y₀ U : I → AdelicMatrixFamily ka K k} {D : Fin k → Fin k → B.HDiv ka K} (hU : ∀ i, ∀ V ∉ T₀ ∪ T₁, U i V = 0) (c : I → Om)
    {f : I → Fam ka K k → Om} (s : ℤˣ) {b g : Fam ka K k} (ab : IsAdelicFamily b) (ag : IsAdelicFamily g) (J : P ka K → Subgroup (GL (Fin k) K)) (κ : P ka K → Om)
    (h : ∀ i, ∀ V ∈ T₀, ∀ (y : GL (Fin k) K) g, IsAdelicFamily g → LocalLatticeCosetCharacter om ψ pi V (y₀ i V) (fun a b => D a b V) (U i V) ((b V * y) ^ (s : ℤ)).val * f i (g * Pi.mulSingle V y) =
      if y ∈ J V then κ V * f i g else 0) (y) : ZetaIntegrandSum om ψ pi (T₀ ∪ T₁) y₀ D U c f s b g y = if IsAdelicFamily y ∧ ∀ V ∈ T₀, y V ∈ J V then (∏ V ∈ T₀, κ V) *
        ∑ i, c i * (∏ V ∈ T₁, LocalLatticeCosetCharacter om ψ pi V (y₀ i V) (fun a b => D a b V) (U i V) ((b V * y V) ^ (s : ℤ)).val) * f i (g * b * oneOnPlaces T₀ y) else 0 := by
  rw [ZetaIntegrandSum, ite_and]
  refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
  have := fun i => prod_type T₀ J _ κ (f i) (h i) _ y (adelic_mul ag ab) a
  simp only [pt_prod (hU _), Finset.prod_union dj, vl, Pi.mul_apply, ← mul_assoc g]
  split_ifs at this ⊢
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm _ _ (f i _), ← this i]; ring
  · exact Finset.sum_eq_zero fun i _ => by rw [mul_comm (∏ V ∈ T₀, _), ← mul_assoc, mul_assoc _ _ (f i _), this i, mul_zero]
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
