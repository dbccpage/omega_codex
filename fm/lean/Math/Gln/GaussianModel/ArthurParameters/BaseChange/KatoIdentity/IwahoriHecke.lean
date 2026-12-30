import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.AdjointGroup

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Matrix Chevalley Cartan
open scoped MatrixGroups
variable (V : Type) [AddCommGroup V] [Module ℂ V]

section
variable {Γ : Type} [Group Γ] (I L : Subgroup Γ) {M : Subgroup Γ} [Finitary (Γ ⧸ I) L] [Finitary (Γ ⧸ I) M]

def hop (x : Γ) : Module.End ℂ (Γ ⧸ I → V) := .pi fun p => mean L (x : Γ ⧸ I) ∘ₗ .funLeft ℂ V (p.out • ·)

variable {V I L} {k x y : Γ}

theorem heckeOperator_apply₂ (le : I ≤ L) (f) (g : Γ) : hop V I L x f g = mean L (x : Γ ⧸ I) fun p => f (g • p) := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul I g
  rw [← mean_smul (le k.2)]
  simp only [← mul_smul, ← e]
  rfl

theorem heckeOperator_mul_out : hop V I L (x * (y : Γ ⧸ I).out) = hop V I L (x * y) := by
  simp only [hop, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]; rfl

theorem heckeOperator_mul_right₃ (m : k ∈ I) : hop V I L (x * k) = hop V I L x := by simp only [hop, QuotientGroup.mk_mul_of_mem x m]

theorem heckeOperator_mul_left_of_mem (m : k ∈ L) : hop V I L (k * x) = hop V I L x := by
  have : orb L (↑(k * x) : Γ ⧸ I) = orb L ↑x := Set.Finite.toFinset_inj.2 (MulAction.orbit_smul (⟨k, m⟩ : L) (x : Γ ⧸ I))
  simp only [hop, mean, this]

theorem heckeOperator_mul₂ (p : I ≤ L) (q : I ≤ M) : hop V I L x * hop V I M y = mean M (y : Γ ⧸ I) fun p => hop V I L (x * p.out) := by
  refine LinearMap.ext fun f => funext (QuotientGroup.forall_mk.2 fun g => ?_)
  have (F : Γ ⧸ I → Module.End ℂ (Γ ⧸ I → V)) : mean M ↑y F f g = mean M (y : Γ ⧸ I) (F · f g) := by simp [mean_apply]
  simp only [Module.End.mul_apply, this, heckeOperator_apply₂ p]
  refine mean_comm _ _ fun k _ => (heckeOperator_apply₂ q f (g * (k * x))).trans (congrArg _ (funext fun p => ?_))
  rw [← smul_eq_mul x, MulAction.Quotient.mk_smul_out, mul_smul, mul_smul]

theorem heckeOperator_mul_eq (p : I ≤ L) (q : I ≤ M) {h} (e : ∀ k ∈ M, hop V I L (x * (k * y)) = h) : hop V I L x * hop V I M y = h :=
  (heckeOperator_mul₂ p q).trans (mean_const fun k m => heckeOperator_mul_out.trans (e k m))

theorem heckeOperator_mul_mem (p : I ≤ L) (q : I ≤ M) (S : Submodule ℂ _) (e : ∀ k ∈ M, hop V I L (x * (k * y)) ∈ S) : hop V I L x * hop V I M y ∈ S :=
  Set.mem_of_eq_of_mem (heckeOperator_mul₂ p q) (mean_mem S fun k m => Set.mem_of_eq_of_mem heckeOperator_mul_out (e k m))

theorem heckeOperator_smul_equivariant (le : I ≤ L) {f : Γ ⧸ I → V} (B : V →ₗ[ℂ] V) (h : ∀ p, f (y • p) = B (f p)) : ∀ p, hop V I L x f (y • p) = B (hop V I L x f p) :=
  QuotientGroup.forall_mk.2 fun g => by simp [heckeOperator_apply₂ le, map_mean, mul_smul, h]

end

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [TopologicalSpace K] [IsTopologicalRing K]

structure Setting where
  D : Disc O K
  [isField : D.IsField]
  (I J : Subgroup (G.points K))
  mem_I {x} : x ∈ I ↔ x.1 ∈ G.I D
  mem_J {x} : x ∈ J ↔ x.1 ∈ G.hyper D
  q : ℕ
  card : Nat.card (O ⧸ Ideal.span {D.t}) = q
  ne : q ≠ 0
  compact : IsCompact (J : Set (G.points K))
  isOpen : IsOpen (I : Set (G.points K))
  wave : (ι → ℂˣ) → G.points K → ℂ
  waveRootInvariant (g) {α : C.Root} (c x) : α.Pos → wave g (root G α c * x) = wave g x
  waveRightInvariant (g x) : ∀ k ∈ J, wave g (x * k) = wave g x
  waveToralEq (g) (μ : ι → ℤ) : (q : ℂ) ^ (∑ i, μ i) * wave g (toral G (D.τ ^ μ ·)) = char μ g

namespace Setting
attribute [instance] isField
variable {G O K} (L : Setting G O K) {a b ν : ι → ℤ} {α : C.Root} (s : C.Node) (i : ι)

@[irreducible] def ext' : Extension G L.D.τ := Classical.ofNonempty

local notation "Γ" => Extension.Γ (ext' L)
local notation "inc" => Extension.inc (ext' L)
local notation "τ" => Extension.t (ext' L)
local notation "I'" => Subgroup.map inc (I L)
local notation "J'" => Subgroup.map inc (J L)

theorem le : L.I ≤ L.J := fun _ m => L.mem_J.2 (G.I_le_hyper _ (L.mem_I.1 m))
theorem le' : I' ≤ J' := Subgroup.map_mono L.le
theorem inc_mem {x} : inc x ∈ I' ↔ x.1 ∈ G.I L.D := (Subgroup.mem_map_iff_mem L.ext'.injective).trans L.mem_I
@[simp] theorem t_zero : τ 0 = 1 := by simpa using L.ext'.add 0 0
theorem t_inv (a) : (τ a)⁻¹ = τ (-a) := inv_eq_of_mul_eq_one_left (by simp [← L.ext'.add])

instance : Finitary (G.points K ⧸ L.I) L.I := finitary_of_compact _ _ L.compact L.le L.isOpen
instance : Finitary (G.points K ⧸ L.I) L.J := finitary_of_compact _ _ L.compact le_rfl L.isOpen
instance : Finitary (G.points K ⧸ L.J) L.J := finitary_of_compact _ _ L.compact le_rfl (Subgroup.isOpen_mono L.le L.isOpen)

instance : Finitary (Γ ⧸ I') J' := ⟨QuotientGroup.forall_mk.2 fun g => by
  obtain ⟨x, a, rfl⟩ := L.ext'.cover g
  have := QuotientGroup.discreteTopology L.isOpen
  refine ((L.compact.image ((QuotientGroup.continuous_mk (N := L.I)).comp ((continuous_outer G L.D.τ (-a)).comp (continuous_mul_const x)))).finite_of_discrete.image
    fun p => (↑(τ a * inc p.out) : Γ ⧸ I')).subset (Set.range_subset_iff.2 ?_)
  rintro ⟨_, k, m, rfl⟩
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul L.I (outer G L.D.τ (-a) (k * x))
  refine ⟨_, ⟨k, m, rfl⟩, ?_⟩
  simp only [Function.comp_apply, e]
  rw [map_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ j.2), L.ext'.conj, ← outer_add]
  simp [mul_assoc]; rfl⟩

instance : Finitary (Γ ⧸ I') I' := ⟨fun p => (Finitary.out (L := J') p).subset (Set.range_subset_iff.2 fun k => ⟨⟨k, L.le' k.2⟩, rfl⟩)⟩

abbrev T (x : Γ) := hop V I' I' x
abbrev e := hop V I' J' 1

def cell (w : C.AffWeyl) := L.T V (inc ⟨_, G.scheme_eq_points.le (G.affLift_mem L.D w)⟩)
def iwahoriAffineRootSL2 : SL(2, O) →* G.points K := (G.affineRootSL2 L.D s.aff).codRestrict _ fun _ => G.sl_mem_points _ _
def tor (_ : Setting G O K) (z : ι → Oˣ) : G.points K := toral G fun i => Units.map (algebraMap O K).toMonoidHom (z i)
abbrev transl (μ : ι → ℤ) : G.points K := toral G (L.D.τ ^ μ ·)

theorem tor_mem (z) : inc (L.tor z) ∈ I' := L.inc_mem.2 (Set.mem_of_eq_of_mem (G.affTorus_eq L.D z).symm (G.affTorus_mem L.D z))

variable {V}

@[simp] theorem T_one : L.T V 1 = 1 := LinearMap.ext fun f => funext <| QuotientGroup.forall_mk.2 fun g =>
  (heckeOperator_apply₂ le_rfl f g).trans (mean_const fun k m => by simp [QuotientGroup.mk_mul_of_mem g m])

theorem T_inc (x) : L.T V (inc x) = L.cell V (G.pos L.D x) := by
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos L.D (G.points_le_scheme x.2)
  refine .trans ?_ ((heckeOperator_mul_right₃ (L.inc_mem (x := ⟨j, G.scheme_eq_points.le q.1⟩) |>.2 q)).trans (heckeOperator_mul_left_of_mem (L.inc_mem (x := ⟨i, G.scheme_eq_points.le p.1⟩) |>.2 p)))
  rw [← map_mul, ← map_mul]
  exact congrArg _ (congrArg _ (Subtype.ext e))

theorem pos_one : G.pos L.D 1 = 1 := (G.pos_eq_one L.D (one_mem _)).2 (one_mem _)
@[simp] theorem cell_one : L.cell V 1 = 1 := by simpa [pos_one] using (L.T_inc (V := V) 1).symm
theorem not_dvd : ¬L.D.t ∣ (SL2.weyl : SL(2, O)) 1 0 := L.D.isUnit_iff.1 (by simp)

theorem T_inc_panel_eq_cell_refl {m : SL(2, O)} (h : ¬L.D.t ∣ m 1 0) : L.T V (inc (L.iwahoriAffineRootSL2 s m)) = L.cell V s.refl :=
  (L.T_inc _).trans (congrArg _ (by simpa [pos_one] using! G.pos_up L.D s (one_mem _) (by simp [pos_one]) h))

variable {s} in
theorem cell_mul {w : C.AffWeyl} (p : (w • s.aff).Pos) : L.cell V w * L.cell V s.refl = L.cell V (w * s.refl) := by
  rw [← L.T_inc_panel_eq_cell_refl s L.not_dvd]
  refine heckeOperator_mul_eq le_rfl le_rfl ?_
  rintro _ ⟨k, m, rfl⟩
  have e := (G.pos_mul_I L.D (G.affLift_mem L.D w) (L.mem_I.1 m)).trans (G.pos_affLift ..)
  rw [← mul_assoc, ← map_mul, ← map_mul]
  exact (L.T_inc _).trans (congrArg _ ((G.pos_up L.D s (mul_mem (G.affLift_mem L.D w) (L.mem_I.1 m).1) (by rwa [e]) L.not_dvd).trans (by rw [e])))

theorem cell_sq : L.cell V s.refl * L.cell V s.refl = L.cell V s.refl + (L.q : ℂ)⁻¹ • (1 - L.cell V s.refl) := by
  let P := (inc).comp (L.iwahoriAffineRootSL2 s)
  have mem (m) : P m ∈ I' ↔ L.D.t ∣ m 1 0 := L.inc_mem.trans (G.affineRootSL2_mem_iwahori_iff L.D s)
  let f (c : O) : Γ ⧸ I' := P (SL2.upper c * SL2.weyl)
  have eq (c) (m : SL(2, O)) : f c = P m ↔ L.D.t ∣ m 0 0 - c * m 1 0 := by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, mem]
    generalize h : SL2.upper c * SL2.weyl = k
    rw [SL2.mul_apply, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp [← h, sub_eq_add_neg]
  have range : Set.range f = orb I' (P SL2.weyl : Γ ⧸ I') := by
    refine subset_antisymm (Set.range_subset_iff.2 fun c => mem_orb.2 ⟨P (SL2.upper c), (mem _).2 (by simp), by simp [f]⟩) fun y l => ?_
    obtain ⟨_, ⟨k, h, rfl⟩, rfl⟩ := mem_orb.1 l
    obtain ⟨m, j, q, e⟩ := G.exists_affineRootSL2_mul_iwahori L.D s (L.mem_I.1 h) SL2.weyl
    have hj := L.inc_mem (x := ⟨j, G.scheme_eq_points.le q.1⟩) |>.2 q
    replace e : inc k * P SL2.weyl = P m * inc ⟨j, G.scheme_eq_points.le q.1⟩ := (map_mul ..).symm.trans ((congrArg _ (Subtype.ext e)).trans (map_mul ..))
    obtain ⟨c, d⟩ : m 1 0 ∣ m 0 0 := (L.D.isUnit_iff.2 fun d => L.not_dvd ((mem _).1
      ((Subgroup.mul_mem_cancel_left _ (Subgroup.mem_map_of_mem _ h)).1 (e ▸ mul_mem ((mem m).2 d) hj)))).dvd
    exact ⟨c, ((eq c m).2 (by simp [d, mul_comm])).trans ((congrArg _ e).trans (QuotientGroup.mk_mul_of_mem _ hj)).symm⟩
  have card : (orb I' (P SL2.weyl : Γ ⧸ I')).card = L.q := by
    rw [← Set.ncard_coe_finset, ← range, ← L.card]
    refine Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans (Quotient.congrRight fun c d => (eq c _).trans (.trans ?_ (Submodule.quotientRel_def _).symm)))
    simp [Ideal.mem_span_singleton, neg_add_eq_sub]
  have e : L.T V (P SL2.weyl) = _ := L.T_inc_panel_eq_cell_refl s L.not_dvd
  rw [← sub_eq_iff_eq_add']
  conv_lhs => rw [← e, heckeOperator_mul₂ le_rfl le_rfl, ← mean_const (L := I') (p := (P SL2.weyl : Γ ⧸ I')) (F := fun _ => L.cell V s.refl) fun _ _ => e.symm]
  rw [← map_sub, mean_apply, card, Finset.sum_eq_single_of_mem _ (range.le ⟨0, rfl⟩)]
  · simp only [Pi.sub_apply, f, heckeOperator_mul_out, ← map_mul]
    have := heckeOperator_mul_right₃ (V := V) (L := I') (x := 1) ((mem (SL2.weyl * (SL2.upper 0 * SL2.weyl))).2 (by simp))
    rw [one_mul] at this
    rw [this, ← T, T_one]
  intro y m ne
  obtain ⟨c, rfl⟩ := range.ge m
  simp only [Pi.sub_apply, f, heckeOperator_mul_out, ← map_mul, sub_eq_zero]
  exact L.T_inc_panel_eq_cell_refl s (by simpa using mt (eq c _).2 ne)

theorem split (r : C.IsRegular ν) (A B : Subgroup Γ) (t : ∀ z, inc (L.tor z) ∈ A ∨ inc (L.tor z) ∈ B)
    (p : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → ∀ c ∈ L.D.pow (if α.Pos then 0 else 1), inc (root G α c) ∈ A)
    (q : ∀ α : C.Root, ¬0 < α.wt ⬝ᵥ ν → ∀ c ∈ L.D.pow (if α.Pos then 0 else 1), inc (root G α c) ∈ B) {k} (m : k ∈ I') : ∃ a ∈ A, ∃ b ∈ B, k = a * b := by
  have key {ν} (A : Subgroup Γ) {u : G.points K} (m : u.1 ∈ G.U K ν ⊓ G.ProUnipotentIwahori L.D)
      (h : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → ∀ c ∈ L.D.pow (if α.Pos then 0 else 1), inc (root G α c) ∈ A) : u ∈ A.comap inc :=
    (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (G.U_inf_le ν (H := (A.comap inc).map (Subgroup.subtype _)) (fun α p c m => ⟨_, h α p c m, rfl⟩) m)
  obtain ⟨k, h, rfl⟩ := m
  obtain ⟨u, a, z, u', b, rfl⟩ := factor_points G L.D r (L.mem_I.1 h)
  replace a := key A a p
  replace b := key B b fun α h => q α (by rw [dotProduct_neg] at h; omega)
  obtain t | t := t z
  exacts [⟨_, A.mul_mem a t, _, b, by simp [tor]⟩, ⟨_, a, _, B.mul_mem t b, by simp [tor, mul_assoc]⟩]

def Into (x : Γ) (α : C.Root) (k : ℤ) : Prop := ∀ c ∈ L.D.pow k, x * inc (root G α c) * x⁻¹ ∈ I'

theorem into_t {k} (h : (if α.Pos then 0 else 1) ≤ value a α + k) : L.Into (τ a) α k := fun c m => by
  rw [L.ext'.conj, mul_inv_cancel_right, outer_root, inc_mem]
  exact G.proUnipotentIwahori_le _ ((G.x_mem_group α).2 (L.D.mul_mem (L.D.zpow_mem _) m h))

def refl : Γ := inc ⟨G.N i, G.N_mem i⟩

variable {L i} in
theorem Into.refl {x k} (h : L.Into x (C.s i • α) k) : L.Into (x * L.refl i) α k := fun c m => by
  obtain ⟨ε, e⟩ := G.word_mul_x (R := K) α [i]
  have : L.refl i * inc (root G α c) = inc (root G (C.s i • α) (ε.1 • c)) * L.refl i := by
    simp only [Setting.refl, ← map_mul]
    exact congrArg _ (Subtype.ext (by simpa [root] using (e c α (.inl rfl)).eq))
  rw [mul_assoc x, this]
  simpa [mul_assoc] using h _ (zsmul_mem m ε.1)

theorem T_mul (r : C.IsRegular ν) {x y} (t : ∀ z, x * inc (L.tor z) * x⁻¹ ∈ I') (p : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → L.Into x α (if α.Pos then 0 else 1))
    (q : ∀ α : C.Root, ¬0 < α.wt ⬝ᵥ ν → L.Into y⁻¹ α (if α.Pos then 0 else 1)) : L.T V x * L.T V y = L.T V (x * y) := heckeOperator_mul_eq le_rfl le_rfl fun k m => by
  obtain ⟨a, p, b, q, rfl⟩ := L.split r ((I').comap (MulAut.conj x).toMonoidHom) ((I').comap (MulAut.conj y⁻¹).toMonoidHom) (fun z => .inl (t z)) p q m
  exact .trans (congrArg _ (by simp [mul_assoc])) ((heckeOperator_mul_right₃ (Subgroup.mem_comap.1 q)).trans (heckeOperator_mul_left_of_mem (Subgroup.mem_comap.1 p)))

theorem t_tor (a z) : τ a * inc (L.tor z) * (τ a)⁻¹ ∈ I' := by rw [L.ext'.conj, mul_inv_cancel_right, tor, outer_toral]; exact L.tor_mem z

theorem t_mul (h : 0 ≤ a) {y} (q : ∀ α : C.Root, ¬α.Pos → L.Into y⁻¹ α 1) : L.T V (τ a) * L.T V y = L.T V (τ a * y) :=
  L.T_mul C.isRegular_reg (L.t_tor a) (fun _ p => L.into_t (by simpa using value_nonneg h p)) fun α (p : ¬α.Pos) => by simpa [p] using q α p

theorem into_inv (h : 0 ≤ a) (p : ¬α.Pos) : L.Into (τ a)⁻¹ α 1 := L.t_inv a ▸ L.into_t (by simpa [p] using value_nonpos h p)

theorem T_add (p : 0 ≤ a) (q : 0 ≤ b) : L.T V (τ (a + b)) = L.T V (τ a) * L.T V (τ b) := by rw [L.t_mul p fun _ => L.into_inv q, L.ext'.add]

theorem refl_mul {y} (p : L.Into y⁻¹ (C.simple i) 0) (q : ∀ α : C.Root, ¬α.Pos → ¬(C.s i • α).Pos → L.Into y⁻¹ α 1) :
    L.T V (L.refl i) * L.T V y = L.T V (L.refl i * y) := by
  have e (α : C.Root) : 0 < α.wt ⬝ᵥ (C.s i).co C.reg ↔ (C.s i • α).Pos := by simp [Root.Pos, Weyl.dot_co]
  refine L.T_mul (C.isRegular_reg.co (C.s i)) (fun z => ?_) (fun α h => ?_) fun α h => ?_
  · convert L.tor_mem (weylAct z (C.s i)) using 1
    simp only [mul_inv_eq_iff_eq_mul, refl, ← map_mul]
    exact congrArg _ (Subtype.ext (by simpa [map_N, map_torus] using! congrArg (GeneralLinearGroup.map (algebraMap O K)) ((G.moves_N i).mul_torus z)))
  · simpa using (L.into_t (a := 0) (α := C.s i • α) (k := if α.Pos then 0 else 1) (by simp [(e α).1 h, value]; positivity)).refl
  split_ifs with pos
  · obtain rfl : α = C.simple i := by_contra fun ne => h ((e α).2 (pos.smul ne))
    exact p
  · exact q α pos (mt (e α).2 h)

theorem refl_eq : L.refl i = inc (L.iwahoriAffineRootSL2 (.inl i) SL2.weyl) := congrArg _ (Subtype.ext (by simp [iwahoriAffineRootSL2, affineRootSL2, Node.aff, sl_weyl]))
theorem T_refl : L.T V (L.refl i) = L.cell V (Node.refl (.inl i)) := by rw [refl_eq, L.T_inc_panel_eq_cell_refl _ L.not_dvd]

theorem refl_sq : L.refl i * L.refl i ∈ I' := by
  rw [refl_eq, ← map_mul, ← map_mul, inc_mem]; exact (G.affineRootSL2_mem_iwahori_iff L.D _).2 (by simp)

theorem refl_t (a) : L.refl i * τ a = τ ((C.dual.s i).wt a) * L.refl i := by
  have e (a) : outer G L.D.τ a ⟨G.N i, G.N_mem i⟩ = L.transl (a i • Pi.single i 1) * ⟨G.N i, G.N_mem i⟩ := by
    have : (⟨G.N i, G.N_mem i⟩ : G.points K) = root G (C.simple i) 1 * root G (-C.simple i) (-1) * root G (C.simple i) 1 :=
      Subtype.ext (by simp [← sl_weyl, SL2.weyl_eq, root, sl_upper, sl_lower])
    conv_lhs => rw [this]
    have h := congrArg (G.sl (C.simple i)) (SL2.diag_mul_weyl (L.D.τ ^ a i))
    simp only [map_mul, sl_diag, sl_weyl, sl_upper, sl_lower, cochar_eq, ← _root_.zpow_mul] at h
    simp only [map_mul, outer_root, value_neg, value_simple, mul_neg, mul_one, _root_.zpow_neg]
    exact Subtype.ext h.symm
  rw [Root.refl_wt, sub_eq_neg_add, L.ext'.add, mul_assoc, refl, L.ext'.conj, e, map_mul, ← L.ext'.inner, ← mul_assoc, ← mul_assoc, ← L.ext'.add, mulVec_smul,
    mulVec_single_one, show (C.dual.simple i).wt = C.A.col i from rfl]
  simp

theorem T_comm (h : 0 ≤ b) (z : b i = 0) : L.T V (L.refl i) * L.T V (τ b) = L.T V (L.refl i * τ b) :=
  L.refl_mul i (L.t_inv b ▸ L.into_t (by simp [z])) fun _ p _ => L.into_inv h p

variable {i} in
theorem t_mul_refl (p : 0 ≤ b) (q : 0 ≤ a) (le : a i ≤ 1) : L.T V (τ b) * L.T V ((L.refl i)⁻¹ * τ a) = L.T V (L.refl i * τ ((C.dual.s i).wt b + a)) := by
  rw [L.t_mul p fun α h => ?_]
  · refine (heckeOperator_mul_left_of_mem (L.refl_sq i)).symm.trans (congrArg _ ?_)
    rw [mul_assoc, ← mul_assoc _ (τ b), refl_t L i b, L.ext'.add]; group
  rw [_root_.mul_inv_rev, inv_inv]
  refine Into.refl ?_
  by_cases e : -α = C.simple i
  · exact L.t_inv a ▸ L.into_t (by simpa [neg_eq_iff_eq_neg.1 e])
  · exact L.into_inv q (by simpa using (Root.neg_pos.2 h).smul e)

theorem T_refl_inv : L.T V (L.refl i)⁻¹ = L.T V (L.refl i) := (heckeOperator_mul_left_of_mem (L.refl_sq i)).symm.trans (by simp)

variable {i} in
theorem commute_refl (h : 0 ≤ b) (z : b i = 0) : Commute (L.T V (L.refl i)) (L.T V (τ b)) :=
  (L.T_comm i h z).trans (by simpa [Root.refl_wt, z, T_refl_inv] using (L.t_mul_refl (V := V) (i := i) h le_rfl zero_le_one).symm)

theorem wall_nonneg : 0 ≤ (C.dual.s i).wt (Pi.single i 1) + Pi.single i 1 := fun j => by
  by_cases e : j = i
  · simp [e, Root.refl_wt]
  · simpa [e, Root.refl_wt] using! C.finite.offDiag_nonpos j i e

theorem relation : L.T V (τ (Pi.single i 1)) * (L.T V (L.refl i) * L.T V (τ (Pi.single i 1))) =
    (L.q : ℂ)⁻¹ • (L.T V (τ ((C.dual.s i).wt (Pi.single i 1) + Pi.single i 1)) * L.T V (L.refl i)) +
      (1 - (L.q : ℂ)⁻¹) • (L.T V (τ (Pi.single i 1)) * L.T V (τ (Pi.single i 1))) := by
  have p : (0 : ι → ℤ) ≤ Pi.single i 1 := Pi.single_nonneg.2 zero_le_one
  have z : ((C.dual.s i).wt (Pi.single i 1) + Pi.single i 1 : ι → ℤ) i = 0 := by simp [Root.refl_wt]
  have e := L.refl_mul (V := V) i (y := (L.refl i)⁻¹ * τ (Pi.single i 1))
  simp only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] at e
  replace e := e (.refl (L.t_inv _ ▸ L.into_t (by simp))) fun _ _ h => (L.into_inv p h).refl
  have sq := L.cell_sq (V := V) (.inl i)
  rw [← T_refl] at sq
  nth_rw 2 [← e]
  rw [← mul_assoc (L.T V (L.refl i)), sq, ← (L.commute_refl (wall_nonneg i) z).eq, L.T_comm i (wall_nonneg i) z, ← L.t_mul_refl p p (by simp)]
  simp only [add_mul, smul_mul_assoc, sub_mul, e, one_mul, mul_add, mul_smul_comm, mul_sub]
  module

end Setting
end ArthurParameters.Change.KatoIdentity
