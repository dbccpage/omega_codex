import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.DirectSum
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution PushforwardCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
structure ExtensionSplitOnSubset (H : Set (FractionFieldGaloisGroup A)) (Z S Q : LadicGaloisSystem l A) where
  I : Matrix (Fin S.d) (Fin Z.d) (PadicAlgCl l)
  I' : Matrix (Fin Z.d) (Fin S.d) (PadicAlgCl l)
  P : Matrix (Fin Z.d) (Fin Q.d) (PadicAlgCl l)
  P' : Matrix (Fin Q.d) (Fin Z.d) (PadicAlgCl l)
  ii : I * I' = 1
  pp : P' * P = 1
  ip : I' * I + P * P' = 1
  hI : ∀ g, M S g * I = I * M Z g
  hP : ∀ g, M Z g * P = P * M Q g
  hI' : ∀ g ∈ H, M Z g * I' = I' * M S g
  hP' : ∀ g ∈ H, M Q g * P' = P' * M Z g
variable {H : Set (FractionFieldGaloisGroup A)} {Z S Q : LadicGaloisSystem l A}
theorem ExtensionSplitOnSubset.s (x : ExtensionSplitOnSubset H Z S Q) (g) : x.I * M Z g * x.I' = M S g := by rw [← x.hI, Matrix.mul_assoc, x.ii, Matrix.mul_one]
theorem ExtensionSplitOnSubset.q (x : ExtensionSplitOnSubset H Z S Q) (g) : x.P' * M Z g * x.P = M Q g := by rw [Matrix.mul_assoc, x.hP, ← Matrix.mul_assoc, x.pp, Matrix.one_mul]
theorem ExtensionSplitOnSubset.z (x : ExtensionSplitOnSubset H Z S Q) (g) : M Z g = x.I' * (x.I * M Z g) + x.P * (x.P' * M Z g) := by simp only [← Matrix.mul_assoc, ← Matrix.add_mul, x.ip, Matrix.one_mul]
theorem ExtensionSplitOnSubset.ks (x : ExtensionSplitOnSubset H Z S Q) : Ker Z S := fun g e => by rw [← x.s, e, Matrix.mul_one, x.ii]
theorem ExtensionSplitOnSubset.kq (x : ExtensionSplitOnSubset H Z S Q) : Ker Z Q := fun g e => by rw [← x.q, e, Matrix.mul_one, x.pp]
theorem ExtensionSplitOnSubset.tr (x : ExtensionSplitOnSubset H Z S Q) (g) : (M Z g).trace = (M S g).trace + (M Q g).trace := by
  rw [x.z, trace_add, trace_mul_comm x.I', trace_mul_comm x.P, x.s, x.q]
theorem ExtensionSplitOnSubset.rt (x : ExtensionSplitOnSubset H Z S Q) (g) : rt Z g = rt S g + rt Q g :=
  ps_inj (zero_notMem_system_eigenvalues _ _) (by simp [zero_notMem_system_eigenvalues]) 0 fun n _ => by rw [ps_add, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, powerSum_eigenvalues_eq_trace_pow, x.tr]
theorem ExtensionSplitOnSubset.d (x : ExtensionSplitOnSubset H Z S Q) : Z.d = S.d + Q.d := by simpa [card_system_eigenvalues] using congrArg Multiset.card (x.rt 1)
def ExtensionSplitOnSubset.tl (x : ExtensionSplitOnSubset H Z S Q) (X : LadicGaloisSystem l A) : ExtensionSplitOnSubset H (tensorSystem X Z) (tensorSystem X S) (tensorSystem X Q) :=
  ⟨kr 1 x.I, kr 1 x.I', kr 1 x.P, kr 1 x.P', by erw [finKronecker_mul₄, x.ii, mul_one, finKronecker_one₄]; rfl, by erw [finKronecker_mul₄, x.pp, mul_one, finKronecker_one₄]; rfl,
    by erw [finKronecker_mul₄, finKronecker_mul₄, finKronecker_add, x.ip, mul_one, finKronecker_one₄]; rfl, fun g => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hI, mul_one, one_mul],
    fun g => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hP, mul_one, one_mul], fun g h => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hI' g h, mul_one, one_mul],
    fun g h => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hP' g h, mul_one, one_mul]⟩
def ExtensionSplitOnSubset.tr' (x : ExtensionSplitOnSubset H Z S Q) (X : LadicGaloisSystem l A) : ExtensionSplitOnSubset H (tensorSystem Z X) (tensorSystem S X) (tensorSystem Q X) :=
  ⟨kr x.I 1, kr x.I' 1, kr x.P 1, kr x.P' 1, by erw [finKronecker_mul₄, x.ii, mul_one, finKronecker_one₄]; rfl, by erw [finKronecker_mul₄, x.pp, mul_one, finKronecker_one₄]; rfl,
    by erw [finKronecker_mul₄, finKronecker_mul₄, add_finKronecker, x.ip, mul_one, finKronecker_one₄]; rfl, fun g => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hI, mul_one, one_mul],
    fun g => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hP, mul_one, one_mul], fun g h => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hI' g h, mul_one, one_mul],
    fun g h => by erw [M_ten_eq_kr, M_ten_eq_kr, finKronecker_mul₄, finKronecker_mul₄, x.hP' g h, mul_one, one_mul]⟩
def IsStableRowSubspace (H : Set (FractionFieldGaloisGroup A)) (Z : LadicGaloisSystem l A) (W : Submodule (PadicAlgCl l) (Fin Z.d → PadicAlgCl l)) : Prop := ∀ g ∈ H, ∀ v ∈ W, v ᵥ* M Z g ∈ W
theorem exEx {W W'} (h : IsCompl W W') (hW : IsStableRowSubspace Set.univ Z W) (hW' : IsStableRowSubspace H Z W') : ∃ (S Q : LadicGaloisSystem l A) (x : ExtensionSplitOnSubset H Z S Q), IsRowBasis x.I W ∧ ∀ v, v ∈ W ↔ v ᵥ* x.P = 0 := by
  obtain ⟨a, b, I, I', P, P', h1, h2, h3, h4, h5, h6, h7⟩ := split W W' h
  have e1 : ∀ g, I * M Z g * P = 0 := fun g => matrix_ext_vecMul fun v => by simpa [Matrix.mul_assoc] using h6 _ (hW g trivial _ (h4 v))
  have e2 : ∀ g ∈ H, P' * M Z g * I' = 0 := fun g hg => matrix_ext_vecMul fun v => by simpa [Matrix.mul_assoc] using h7 _ (hW' g hg _ (h5 v))
  have r : ∀ {k : ℕ} (Y : Matrix (Fin k) (Fin Z.d) (PadicAlgCl l)), Y = Y * I' * I + Y * P * P' := fun Y => by simp only [Matrix.mul_assoc, ← Matrix.mul_add, h3, Matrix.mul_one]
  have r' : ∀ {k : ℕ} (g) (Y : Matrix (Fin Z.d) (Fin k) (PadicAlgCl l)), M Z g * Y = I' * (I * M Z g * Y) + P * (P' * M Z g * Y) := fun g Y => by
    simp only [← Matrix.mul_assoc, ← Matrix.add_mul, h3, Matrix.one_mul]
  have f1 : ∀ g, I * M Z g * I' * I = I * M Z g := fun g => by have := r (I * M Z g); rw [e1] at this; simpa using this.symm
  have f2 : ∀ g, M Z g * P = P * (P' * M Z g * P) := fun g => by rw [r' g P, e1]; simp
  have hv : ∀ v, v = v ᵥ* I' ᵥ* I + v ᵥ* P ᵥ* P' := fun v => by simp [← vecMul_add, h3]
  refine ⟨mk ⟨⟨fun g => I * M Z g * I', by simp [h1]⟩, fun x y => ?_⟩ (((HasGoodMatrixEntries.const I).mul (gm Z)).mul (HasGoodMatrixEntries.const I')),
    mk ⟨⟨fun g => P' * M Z g * P, by simp [h2]⟩, fun x y => ?_⟩ (((HasGoodMatrixEntries.const P').mul (gm Z)).mul (HasGoodMatrixEntries.const P)),
    ⟨I, I', P, P', h1, h2, h3, f1, f2, fun g hg => ?_, fun g hg => ?_⟩, ⟨⟨I', h1⟩, fun v => ⟨fun h => ⟨v ᵥ* I', ?_⟩, ?_⟩⟩, fun v => ⟨h6 v, fun (h : v ᵥ* P = 0) => ?_⟩⟩
  · simp only [← Matrix.mul_assoc, f1, map_mul]
  · simp only [map_mul]; rw [Matrix.mul_assoc (P' * M Z x), ← f2]; simp only [Matrix.mul_assoc]
  · change M Z g * I' = I' * (I * M Z g * I'); rw [r' g I', e2 g hg]; simp
  · change P' * M Z g * P * P' = P' * M Z g; have := r (P' * M Z g); rw [e2 g hg] at this; simpa using this.symm
  · have := hv v; rw [h6 v h, zero_vecMul, add_zero] at this; exact this.symm
  · rintro ⟨y, rfl⟩; exact h4 y
  · rw [hv v, h]; simpa using h4 (v ᵥ* I')
theorem exists_extension_of_invariant_submodule {W} (hW : IsStableRowSubspace Set.univ Z W) : ∃ (S Q : LadicGaloisSystem l A) (x : ExtensionSplitOnSubset ∅ Z S Q), IsRowBasis x.I W ∧ ∀ v, v ∈ W ↔ v ᵥ* x.P = 0 :=
  exEx W.exists_isCompl.choose_spec hW fun _ h => h.elim
def HasStableComplements₅ (H : Set (FractionFieldGaloisGroup A)) (Z : LadicGaloisSystem l A) : Prop := ∀ W, IsStableRowSubspace H Z W → ∃ W', IsCompl W W' ∧ IsStableRowSubspace H Z W'
theorem ss0 (Z : LadicGaloisSystem l A) : HasStableComplements₅ ∅ Z := fun W _ => ⟨_, W.exists_isCompl.choose_spec, fun _ h => h.elim⟩
theorem ExtensionSplitOnSubset.ss (x : ExtensionSplitOnSubset H Z S Q) (h : HasStableComplements₅ H Z) : HasStableComplements₅ H S := fun W hW => by
  have hi : Function.Injective x.I.vecMulLinear := fun a b (e : a ᵥ* x.I = b ᵥ* x.I) => by simpa [x.ii] using congrArg (· ᵥ* x.I') e
  obtain ⟨W', h1, h2⟩ := h (W.map x.I.vecMulLinear) (by rintro g hg _ ⟨v, hv, rfl⟩; exact ⟨_, hW g hg v hv, by simp [x.hI]⟩)
  refine ⟨W'.comap x.I.vecMulLinear, ⟨Submodule.disjoint_def.2 fun v a b => hi ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩, fun g hg v hv => ?_⟩
  · simpa using Submodule.disjoint_def.1 h1.1 _ ⟨v, a, rfl⟩ b
  · obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 (codisjoint_iff_le_sup.1 h1.2 (Submodule.mem_top (x := x.I.vecMulLinear v)))
    exact Submodule.mem_sup.2 ⟨a, ha, v - a, by rw [Submodule.mem_comap, map_sub, ← e]; simpa using hb, by simp⟩
  · simpa [x.hI] using h2 g hg _ hv
theorem ind (p : LadicGaloisSystem l A → Prop) (h0 : ∀ Z, Z.d = 0 → p Z) (h1 : ∀ Z S Q, ExtensionSplitOnSubset H Z S Q → Q.Simple → p S → p Z) (Z : LadicGaloisSystem l A) (h : HasStableComplements₅ H Z) : p Z := by
  induction hn : Z.d using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos Z.d with e | e
  · exact h0 Z e
  have : Nonempty (Fin Z.d) := ⟨⟨0, e⟩⟩
  obtain ⟨W, ⟨hW, ht⟩, hm⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W | IsStableRowSubspace Set.univ Z W ∧ W ≠ ⊤} ⟨⊥, fun g _ v hv => by simp_all, bot_ne_top⟩
  obtain ⟨W', a, b⟩ := h W fun g _ => hW g trivial
  obtain ⟨S, Q, x, c, d⟩ := exEx a hW b
  have hlt : S.d < Z.d := by simpa [c.rank] using Submodule.finrank_lt ht
  have hd := x.d
  refine h1 Z S Q x ⟨by omega, burnside_span_range_eq_top_of_irreducible (M Q) (by omega) fun N hN => ?_⟩ (ih _ (hn ▸ hlt) S (x.ss h) rfl)
  by_contra! hc
  refine hm (N.comap x.P.vecMulLinear) ⟨fun g _ v hv => by simpa [x.hP] using hN g _ hv, fun e => hc.2 (eq_top_iff.2 fun y _ => ?_)⟩
    (lt_of_le_of_ne (fun v hv => by simp [(d v).1 hv]) fun e => hc.1 (eq_bot_iff.2 fun y hy => ?_))
  · simpa [x.pp] using e.ge (Submodule.mem_top (x := y ᵥ* x.P'))
  · simpa [x.pp] using (d (y ᵥ* x.P')).1 (e.ge (by simpa [x.pp] using hy))
theorem mem_cofix_iff {v} : v ∈ Z.cofix H ↔ ∀ g ∈ H, v ᵥ* M Z g = v := by simp [LadicGaloisSystem.cofix, M_eq]
def IsConjugationStable (H : Set (FractionFieldGaloisGroup A)) : Prop := ∀ g, ∀ h ∈ H, g * h * g⁻¹ ∈ H
theorem st_cofix_of_nl (hH : IsConjugationStable H) : IsStableRowSubspace Set.univ Z (Z.cofix H) := fun g _ v hv => mem_cofix_iff.2 fun h hh => by
  simpa [← map_mul] using congrArg (· ᵥ* M Z g) (mem_cofix_iff.1 hv _ (hH g h hh))
theorem vecMul_mem_cofix_of_intertwining {X Y : LadicGaloisSystem l A} (U : Matrix (Fin X.d) (Fin Y.d) (PadicAlgCl l)) (h : ∀ g ∈ H, M X g * U = U * M Y g) (v) (hv : v ∈ X.cofix H) : v ᵥ* U ∈ Y.cofix H :=
  mem_cofix_iff.2 fun g hg => by simpa [h g hg] using congrArg (· ᵥ* U) (mem_cofix_iff.1 hv g hg)
def ct (H : Set (FractionFieldGaloisGroup A)) (Z : LadicGaloisSystem l A) (g : FractionFieldGaloisGroup A) : PadicAlgCl l := trC (Z.cofix H) (M Z g)
theorem ExtensionSplitOnSubset.ct (x : ExtensionSplitOnSubset H Z S Q) (hH : IsConjugationStable H) (g) : ct H Z g = ct H S g + ct H Q g := by
  have a1 := vecMul_mem_cofix_of_intertwining _ x.hI'
  have a2 : ∀ v ∈ S.cofix H, v ᵥ* (x.I * M Z g) ∈ Z.cofix H := fun v hv => by simpa using st_cofix_of_nl hH g trivial _ (vecMul_mem_cofix_of_intertwining _ (fun g _ => x.hI g) v hv)
  have a3 := vecMul_mem_cofix_of_intertwining (H := H) _ fun g _ => x.hP g
  have a4 : ∀ v ∈ Q.cofix H, v ᵥ* (x.P' * M Z g) ∈ Z.cofix H := fun v hv => by simpa using st_cofix_of_nl hH g trivial _ (vecMul_mem_cofix_of_intertwining _ x.hP' v hv)
  rw [GenericPurity.ct, x.z, traceOnSubmodule_add _ _ _ (fun v hv => by simpa using a2 _ (a1 v hv)) (fun v hv => by simpa using a4 _ (a3 v hv)),
    traceOnSubmodule_mul_comm _ _ _ _ a1 a2, traceOnSubmodule_mul_comm _ _ _ _ a3 a4, x.s, x.q]; rfl
theorem cofixTrace_congr_of_mul_inv_mem {g g'} (h : g * g'⁻¹ ∈ H) : ct H Z g = ct H Z g' := traceOnSubmodule_congr _ fun v hv => by
  simpa [← map_mul] using congrArg (· ᵥ* M Z g') (mem_cofix_iff.1 hv _ h)
theorem sub_root {E : Type} [Field E] {k m : ℕ} {U : Matrix (Fin k) (Fin m) E} {C} (h : IsRowBasis U C) {X : Matrix (Fin m) (Fin m) E} {Y : Matrix (Fin k) (Fin k) E} (e : Y * U = U * X)
    {x : E} (hx : x ∈ Y.charpoly.roots) : x ∈ X.charpoly.roots := by
  obtain ⟨v, h0, hv⟩ := eig.1 hx
  exact eig.2 ⟨v ᵥ* U, fun z => h0 (h.inj (by simpa using z)), by simpa [e, smul_vecMul] using congrArg (· ᵥ* U) hv⟩
theorem cons (Z : LadicGaloisSystem l A) : ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.Simple ∧ Ker Z T) ∧ ∀ g, rt Z g = (L.map (rt · g)).sum := by
  refine ind (H := ∅) (fun Z => ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.Simple ∧ Ker Z T) ∧ ∀ g, rt Z g = (L.map (rt · g)).sum) (fun Z h => ⟨[], by simp, fun g => ?_⟩) ?_ Z (ss0 Z)
  · simpa using Multiset.card_eq_zero.1 ((card_system_eigenvalues Z g).trans h)
  · rintro Z S Q x hQ ⟨L, a, b⟩
    exact ⟨Q :: L, List.forall_mem_cons.2 ⟨⟨hQ, x.kq⟩, fun T hT => ⟨(a T hT).1, fun g e => (a T hT).2 g (x.ks g e)⟩⟩, fun g => by simp [x.rt, b, add_comm]⟩
end PadicSections.G.FunctionFieldLanglands.GenericPurity
