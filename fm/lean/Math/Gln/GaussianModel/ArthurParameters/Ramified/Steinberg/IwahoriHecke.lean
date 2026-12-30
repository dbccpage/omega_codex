import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spherical

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Matrix Chevalley Cartan KatoIdentity
variable {ι n O K H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [CommRing O] [Field K] [Algebra O K]
  [TopologicalSpace K] [IsTopologicalRing K] (L : Setting G O K)

local notation "𝔲" => (Setting.q L : ℂ)⁻¹

def Hecke : Type := L.alg ℂ le_top
deriving Ring, Algebra ℂ

def val : Hecke L →ₐ[ℂ] Module.End ℂ (L.ext'.Γ ⧸ L.I.map L.ext'.inc → ℂ) := (L.alg ℂ le_top).val

def elementT (x : G.points K) : Hecke L := ⟨_, L.T_mem ℂ x⟩

def cell₃ (w : C.AffWeyl) := elementT L ⟨_, G.scheme_eq_points.le (G.affLift_mem L.D w)⟩

def theta : Poly ι →ₐ[ℂ] Hecke L := (L.θ₀ ℂ).codRestrict _ L.θ₀_mem

def linear : C.Weyl →* C.AffWeyl := .mk' (⟨0, ·⟩) fun _ _ => by ext1 <;> simp

def ess (i : ι) := cell₃ L (linear (C.s i))

variable (C) in
def poincare (u : ℂ) : ℂ := ∑ w : C.Weyl, u ^ (linear w).length

def st : Hecke L := (poincare C 𝔲)⁻¹ • ∑ w : C.Weyl, (sign w : ℂ) • cell₃ L (linear w)

theorem val_injective : Function.Injective (val L) := Subtype.val_injective
@[simp] theorem val_heckeT (x) : val L (elementT L x) = L.T ℂ (L.ext'.inc x) := rfl
@[simp] theorem val_heckeBasis_eq_cell (w) : val L (cell₃ L w) = L.cell ℂ w := rfl
@[simp] theorem val_theta (p) : val L (theta L p) = L.θ₀ ℂ p := rfl
theorem linear_s (i) : linear (C.s i) = Node.refl (.inl i) := by ext1 <;> simp [linear, Node.aff]
@[simp] theorem val_ess (i) : val L (ess L i) = L.T ℂ (L.refl i) := by rw [L.T_refl, ess, linear_s, val_heckeBasis_eq_cell]
theorem ess_eq (i) : ess L i = elementT L ⟨G.N i, G.N_mem i⟩ := val_injective L (val_ess L i)
theorem heckeT_eq₂ (x) : elementT L x = cell₃ L (G.pos L.D x) := val_injective L (L.T_inc x)
@[simp] theorem heckeBasis_one : cell₃ L 1 = 1 := val_injective L L.cell_one
@[simp] theorem heckeT_one : elementT L 1 = 1 := val_injective L (by simp)
theorem theta_X {μ} (d : C.IsDominant μ) : theta L (X μ) = (L.q : ℂ) ^ (∑ i, μ i) • elementT L (L.transl μ) := val_injective L (L.θ₀_X d)

theorem pos_transl (μ) : G.pos L.D (L.transl μ) = ⟨μ, 1⟩ := have := L.isField; (congrArg _ (cochar_eq ..).symm).trans (G.pos_cochar μ L.D)

variable {L} in
@[elab_as_elim] theorem hecke_induction {P : Hecke L → Prop} (A) (elementT : ∀ x, P (elementT L x)) (add : ∀ A B, P A → P B → P (A + B)) (smul : ∀ (c : ℂ) A, P A → P (c • A)) : P A :=
  Submodule.span_induction (p := fun A m => P ⟨A, m⟩) (by rintro _ ⟨x, _, rfl⟩; exact elementT x) (by simpa using! smul 0 _ (elementT 1)) (fun _ _ p q => add ⟨_, p⟩ ⟨_, q⟩)
    (fun c _ p => smul c ⟨_, p⟩) A.2

theorem heckeBasis_mul_refl_of_pos {w : C.AffWeyl} {s : C.Node} (p : (w • s.aff).Pos) : cell₃ L w * cell₃ L s.refl = cell₃ L (w * s.refl) := val_injective L (L.cell_mul p)

theorem heckeBasis_mul_of_length_add {x y : C.AffWeyl} (h : (x * y).length = x.length + y.length) : cell₃ L x * cell₃ L y = cell₃ L (x * y) := by
  induction y using AffWeyl.induction with
  | one => simp
  | step y s p ih =>
    have := x.length_mul_le y
    rw [AffWeyl.length_up p, ← mul_assoc] at h
    have q : ((x * y) • s.aff).Pos := by_contra fun no => by have := AffWeyl.length_down no; omega
    rw [← heckeBasis_mul_refl_of_pos L p, ← mul_assoc, ih (by rw [AffWeyl.length_up q] at h; omega), heckeBasis_mul_refl_of_pos L q, mul_assoc]

theorem mul_ess (x i) : cell₃ L x * ess L i = cell₃ L (x * linear (C.s i)) ∨ cell₃ L (x * linear (C.s i)) * ess L i = cell₃ L x := by
  rw [ess, linear_s]
  exact (em _).imp (heckeBasis_mul_refl_of_pos L) fun no => (heckeBasis_mul_refl_of_pos L (by simpa [mul_smul])).trans (congrArg _ ((mul_assoc ..).trans (by simp)))

theorem ess_mul (x i) : ess L i * cell₃ L x = cell₃ L (linear (C.s i) * x) ∨ ess L i * cell₃ L (linear (C.s i) * x) = cell₃ L x := by
  have key {x : C.AffWeyl} (p : (x⁻¹ • Node.aff (.inl i)).Pos) := heckeBasis_mul_of_length_add L (x := Node.refl (.inl i)) (y := x) (by
    rw [← AffWeyl.length_inv, _root_.mul_inv_rev, AffRoot.refl_inv, AffWeyl.length_up p]; simp [add_comm])
  rw [ess, linear_s]
  exact (em _).imp key fun no => (key (by simpa [mul_smul])).trans (congrArg _ ((mul_assoc ..).symm.trans (by simp)))

theorem ess_sq (i) : ess L i * ess L i = ess L i + 𝔲 • (1 - ess L i) := by rw [ess, linear_s]; exact val_injective L (L.cell_sq _)

theorem length_linear {w : C.Weyl} {i} (p : (w • C.simple i).Pos) : (linear (w * C.s i)).length = (linear w).length + 1 := by
  rw [map_mul, linear_s]; exact AffWeyl.length_up (.inr ⟨by simp [linear, Node.aff], p⟩)

theorem heckeBasis_linear_mul_simple {w : C.Weyl} {i} (p : (w • C.simple i).Pos) : cell₃ L (linear (w * C.s i)) = cell₃ L (linear w) * ess L i := by
  rw [ess, heckeBasis_mul_of_length_add, map_mul]; rw [← map_mul, length_linear p, linear_s, AffWeyl.length_node]

theorem sign_eq (w : C.Weyl) : sign w = (-1) ^ (linear w).length := by
  induction w using Weyl.pos_induction with
  | one => simp
  | step w i p ih => rw [length_linear p, sign_mul, ih, sign_s, pow_succ]

variable (C) in
theorem poincare_ne {q : ℕ} (ne : q ≠ 0) : poincare C (q : ℂ)⁻¹ ≠ 0 := by
  have : 0 < ∑ w : C.Weyl, (q : ℝ)⁻¹ ^ (linear w).length := by positivity
  simpa [poincare] using Complex.ofReal_ne_zero.2 this.ne'

theorem sum_sign {M : Type} [AddCommGroup M] [Module ℂ M] (f : C.Weyl → M) (e : Equiv.Perm C.Weyl) (s : ∀ w, sign (e w) = -sign w) (h : ∀ w, f (e w) = f w) :
    ∑ w, (sign w : ℂ) • f w = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ M
  simpa [s, h, neg_eq_self] using Equiv.sum_comp e fun w => (sign w : ℂ) • f w

@[simp] theorem ess_st (i) : ess L i * st L = -𝔲 • st L := by
  have sq : (ess L i + 𝔲 • 1) * ess L i = ess L i + 𝔲 • 1 := by simp [add_mul, ess_sq, smul_sub, add_assoc]
  have := sum_sign (fun w => (ess L i + 𝔲 • 1) * cell₃ L (linear w)) (.mulLeft (C.s i)) (by simp [sign_mul]) fun w => by
    rw [Equiv.coe_mulLeft, map_mul]; obtain e | e := ess_mul L (linear w) i <;> rw [← e, ← mul_assoc, sq]
  have : (ess L i + 𝔲 • 1) * st L = 0 := by simp only [st, mul_smul_comm, Finset.mul_sum, this, smul_zero]
  simpa [add_mul, add_eq_zero_iff_eq_neg] using this

@[simp] theorem st_ess (i) : st L * ess L i = -𝔲 • st L := by
  have sq : ess L i * (ess L i + 𝔲 • 1) = ess L i + 𝔲 • 1 := by simp [mul_add, ess_sq, smul_sub, add_assoc]
  have := sum_sign (fun w => cell₃ L (linear w) * (ess L i + 𝔲 • 1)) (.mulRight (C.s i)) (by simp [sign_mul]) fun w => by
    rw [Equiv.coe_mulRight, map_mul]; obtain e | e := mul_ess L (linear w) i <;> rw [← e, mul_assoc, sq]
  have : st L * (ess L i + 𝔲 • 1) = 0 := by simp only [st, smul_mul_assoc, Finset.sum_mul, this, smul_zero]
  simpa [mul_add, add_eq_zero_iff_eq_neg] using this

theorem map_st {M : Type} [AddCommGroup M] [Module ℂ M] (f : Hecke L →ₗ[ℂ] M) (h : ∀ A i, f (A * ess L i) = -𝔲 • f A) : f (st L) = f 1 := by
  have this (w : C.Weyl) : f (cell₃ L (linear w)) = (-𝔲) ^ (linear w).length • f 1 := by
    induction w using Weyl.pos_induction with
    | one => simp
    | step w i p ih => rw [length_linear p, heckeBasis_linear_mul_simple L p, h, ih, pow_succ', mul_smul]
  simp only [st, map_smul, map_sum, this, smul_smul, sign_eq, Int.cast_pow, ← mul_pow, ← Finset.sum_smul]
  simp [← poincare.eq_def, -inv_pow, poincare_ne C L.ne]

@[simp] theorem st_st : st L * st L = st L := (map_st L (.mulRight ℂ (st L)) (by simp [mul_assoc])).trans (one_mul _)

theorem st_mem : st L ∈ Algebra.adjoin ℂ (Set.range fun i => (-L.q : ℂ) • ess L i) := Subalgebra.smul_mem _ (sum_mem fun w _ => Subalgebra.smul_mem _ (by
  induction w using Weyl.pos_induction with
  | one => simp
  | step w i p ih =>
    rw [heckeBasis_linear_mul_simple L p, ← inv_smul_smul₀ (neg_ne_zero.2 L.q_ne) (ess L i)]
    exact mul_mem (ih (by simp)) (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)) _) _

theorem bernstein_extended : IsBernstein (L.θ ℂ) (fun i => (-L.q : ℂ) • L.T ℂ (L.refl i)) (val L (st L)) L.q (fun i => act (C.dual.s i)) (fun i => X (-C.dual.A i)) ∧
    Fintype.card C.Weyl ≤ Fintype.card C.dual.Weyl := by
  have B := L.isBernstein ℂ
  have (w : C.Weyl) : ∃ v : C.dual.Weyl, ∀ μ, v.wt (C.A *ᵥ μ) = C.A *ᵥ w.co μ :=
    Weyl.induction ⟨1, by simp⟩ (fun i w ⟨v, e⟩ => ⟨C.dual.s i * v, by simp [e, dual_mulVec]⟩) w
  choose f e using this
  have card := Fintype.card_le_of_injective f fun v w h => inv_mul_eq_one.1 (C.isRegular_reg.eq_one (by
    rw [Weyl.mul_co, show w.co C.reg = v.co C.reg from mulVec_injective C (by simp only [← e, h]), Weyl.inv_co_co]))
  refine ⟨⟨fun i p => (B.rel i p).imp fun r h => ⟨h.1, ?_⟩, fun i => ?_, fun i => ?_, congrArg (val L) (st_st L), ?_, fun p z => ?_, B.ne, B.inv, B.invol⟩, card⟩
  · rw [smul_mul_assoc, h.2, mul_smul_comm]; match_scalars <;> field [L.q_ne]
  · rw [smul_mul_assoc, ← val_ess, ← map_mul]; simp [L.q_ne, -map_mul]
  · rw [mul_smul_comm, ← val_ess, ← map_mul]; simp [L.q_ne, -map_mul]
  · exact Algebra.adjoin_le (S := .comap (val L) (Algebra.adjoin ℂ _)) (Set.range_subset_iff.2 fun i => Algebra.subset_adjoin (by exact ⟨i, by simp [-neg_smul]⟩)) (st_mem L)
  obtain ⟨-, -, faithful⟩ := B.exists_coeffs (L.span_cell ℂ).1 act (fun v w h => Weyl.ext fun μ => by simpa using congr(($h (X μ)).coeff (w.wt μ))) card fun w => by
    induction w using Weyl.induction with
    | one => exact Set.mem_of_eq_of_mem (AlgHom.ext act_one) (Submonoid.one_mem _)
    | step i w m => exact Set.mem_of_eq_of_mem (AlgHom.ext (act_mul _ _)) (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, rfl⟩) m)
  have := faithful (fun w => (poincare C 𝔲)⁻¹ • (sign w : ℂ) • p) fun _ => mul_eq_zero_of_left (.trans (by simp [st, Finset.mul_sum, Finset.smul_sum, linear]) z) _
  simpa [poincare_ne C L.ne] using congrFun this 1

theorem theta_rel (i p) : ∃ r, p - coact (C.s i) p = (1 - X (-Pi.single i 1)) * r ∧ ess L i * theta L p = theta L (coact (C.s i) p) * ess L i + (1 - 𝔲) • theta L r :=
  ((L.isBernstein₀ ℂ).rel i p).imp fun _ h => ⟨h.1, val_injective L (by simpa using h.2)⟩

theorem bernstein : IsBernstein (theta L) (fun i => (-L.q : ℂ) • ess L i) (st L) L.q (fun i => coact (C.s i)) fun i => X (-Pi.single i 1) :=
  have B := L.isBernstein₀ ℂ
  ⟨fun i p => (theta_rel L i p).imp fun r h => ⟨h.1, by rw [smul_mul_assoc, h.2, mul_smul_comm]; match_scalars <;> field [L.q_ne]⟩, by simp [L.q_ne], by simp [L.q_ne], st_st L,
    st_mem L, fun p z => B.inj p (mul_eq_zero_of_left ((congrArg (L.θ ℂ) ((bernstein_extended L).1.inj _ (congrArg (val L) z))).trans (map_zero _)) _), B.ne, B.inv, B.invol⟩

theorem kato_identity_steinberg : ∃ (c : ℂ) (s : Finset (Poly ι × Poly ι)), L.θ ℂ (numer C.dual L.q) = ∑ x ∈ s, L.θ ℂ (c • x.1) * (val L (st L) * L.θ ℂ x.2) :=
  (bernstein_extended L).1.kato_identity ((L.span_cell ℂ).1.trans (by
    rw [eq_comm, ← Algebra.adjoin_span, Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ (neg_ne_zero.2 L.q_ne).isUnit, Algebra.adjoin_span])) (bernstein_extended L).2

theorem exists_double (x : C.AffWeyl) : ∃ a μ b, C.IsDominant μ ∧ linear a * ⟨μ, 1⟩ * linear b = x :=
  let ⟨w, d⟩ := C.exists_dominant x.shift; ⟨w⁻¹, _, w * x.lin, d, by ext1 <;> simp [linear]⟩

variable {L} in
@[elab_as_elim] theorem bernstein_induction {P : Hecke L → Prop} (A) (theta : ∀ p, P (theta L p)) (ess : ∀ i, P (ess L i)) (add : ∀ A B, P A → P B → P (A + B))
    (mul : ∀ A B, P A → P B → P (A * B)) : P A := by
  let S : Subalgebra ℂ (Hecke L) := { carrier := {A | P A}, mul_mem' := mul _ _, add_mem' := add _ _, algebraMap_mem' c := by simpa only [AlgHom.commutes] using! theta (algebraMap ℂ _ c) }
  have inv (i) : ∃ B, P B ∧ B * Sign.ess L i = 1 ∧ Sign.ess L i * B = 1 :=
    ⟨_, S.add_mem (S.smul_mem (S.sub_mem (ess i) S.one_mem) L.q) S.one_mem, by simp [add_mul, mul_add, sub_mul, mul_sub, ess_sq, L.q_ne]⟩
  choose B m l r using inv
  refine hecke_induction A (fun x => ?_) add fun c _ m => S.smul_mem m c
  obtain ⟨a, μ, b, d, e⟩ := exists_double (G.pos L.D x)
  rw [heckeT_eq₂, ← e]
  refine Weyl.pos_induction ?_ (fun b i _ ih => ?_) b
  · rw [map_one, mul_one]
    refine Weyl.induction ?_ (fun i a ih => ?_) a
    · simpa [theta_X L d, heckeT_eq₂, pos_transl, zpow_ne_zero _ L.q_ne] using! S.smul_mem (theta (X μ)) ((L.q : ℂ) ^ ∑ i, μ i)⁻¹
    rw [map_mul, mul_assoc]
    exact (ess_mul L _ i).elim (· ▸ mul _ _ (ess i) ih) fun e => by simpa only [← e, ← mul_assoc (B i), l, one_mul] using mul _ _ (m i) ih
  rw [map_mul, ← mul_assoc]
  exact (mul_ess L _ i).elim (· ▸ mul _ _ ih (ess i)) fun e => by simpa only [← e, mul_assoc _ _ (B i), r, mul_one] using mul _ _ ih (m i)

theorem exists_right (A) : ∃ r, A * st L = theta L r * st L := by
  suffices ∀ p, ∃ r, A * (theta L p * st L) = theta L r * st L by simpa using this 1
  induction A using bernstein_induction with intro p
  | theta r => exact ⟨r * p, by simp [mul_assoc]⟩
  | ess i => obtain ⟨r, -, e⟩ := theta_rel L i p; exact ⟨-𝔲 • coact (C.s i) p + (1 - 𝔲) • r, by rw [← mul_assoc, e]; simp [add_mul, mul_assoc]⟩
  | add A B a b => obtain ⟨⟨r, e⟩, s, f⟩ := And.intro (a p) (b p); exact ⟨r + s, by simp [add_mul, e, f]⟩
  | mul A B a b => obtain ⟨r, e⟩ := b p; rw [mul_assoc, e]; exact a r

theorem exists_left (A) : ∃ r, st L * A = st L * theta L r := by
  suffices ∀ p, ∃ r, st L * theta L p * A = st L * theta L r by simpa using this 1
  induction A using bernstein_induction with intro p
  | theta r => exact ⟨p * r, by simp [mul_assoc]⟩
  | ess i =>
    obtain ⟨r, -, e⟩ := theta_rel L i (coact (C.s i) p)
    rw [(bernstein L).invol] at e
    exact ⟨-𝔲 • coact (C.s i) p - (1 - 𝔲) • r, by rw [mul_assoc, ← sub_eq_of_eq_add e]; simp [mul_sub, ← mul_assoc]⟩
  | add A B a b => obtain ⟨⟨r, e⟩, s, f⟩ := And.intro (a p) (b p); exact ⟨r + s, by simp [mul_add, e, f]⟩
  | mul A B a b => obtain ⟨r, e⟩ := a p; rw [← mul_assoc, e]; exact b r

theorem symm_iff {t} : Symm C t ↔ ∀ i, coact (C.s i) t = t := ⟨fun h _ => h _, fun h w => by induction w using Weyl.induction <;> simp [coact_mul, *]⟩

theorem exists_symm (A) : ∃ t, Symm C t ∧ st L * (A * st L) = theta L t * st L :=
  let ⟨r, e⟩ := exists_right L A; by simpa only [e, symm_iff] using (bernstein L).exists_symm r

theorem commute_st {t} (s : Symm C t) : Commute (theta L t) (st L) := (bernstein L).commute fun _ => s _

end ArthurParameters.Change.KatoIdentity.Sign
