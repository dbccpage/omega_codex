import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.ForMathlib.Compatibility.Statements
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

variable (O) in
def Lo : Set (Fin 4 → F) := {b | ∀ j, b j ∈ (algebraMap O F).range}

variable (O) in
def Lat (g : GL (Fin 4) F) : Set (Fin 4 → F) := {b | (g⁻¹).val *ᵥ b ∈ Lo O}

variable (O) in
def IsIntegralMatrixFour (m : Matrix (Fin 4) (Fin 4) F) : Prop := ∀ i j, m i j ∈ (algebraMap O F).range

theorem mulVec_Lo {m : Matrix (Fin 4) (Fin 4) F} (hm : IsIntegralMatrixFour O m) {b : Fin 4 → F} (hb : b ∈ Lo O) :
    m *ᵥ b ∈ Lo O := fun i => by
  simp only [mulVec, dotProduct]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hm i j) (hb j)

theorem single_Lo (j : Fin 4) (c : O) : (Pi.single j (algebraMap O F c) : Fin 4 → F) ∈ Lo O := by
  intro m
  rw [Pi.single_apply]
  split_ifs
  exacts [⟨c, rfl⟩, ⟨0, map_zero _⟩]

theorem single_one_Lo (j : Fin 4) : (Pi.single j 1 : Fin 4 → F) ∈ Lo O := by
  have := single_Lo (O := O) (F := F) j 1
  rwa [map_one] at this

theorem Lo_add {a b : Fin 4 → F} (ha : a ∈ Lo O) (hb : b ∈ Lo O) : a + b ∈ Lo O :=
  fun j => Subring.add_mem _ (ha j) (hb j)

theorem Lo_sub {a b : Fin 4 → F} (ha : a ∈ Lo O) (hb : b ∈ Lo O) : a - b ∈ Lo O :=
  fun j => Subring.sub_mem _ (ha j) (hb j)

theorem Lo_smul {c : F} (hc : c ∈ (algebraMap O F).range) {a : Fin 4 → F} (ha : a ∈ Lo O) : c • a ∈ Lo O :=
  fun j => Subring.mul_mem _ hc (ha j)

theorem isIntegralMatrixFour_one : IsIntegralMatrixFour O (1 : Matrix (Fin 4) (Fin 4) F) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  exacts [⟨1, map_one _⟩, ⟨0, map_zero _⟩]

theorem isIntegralMatrixFour_add {a b : Matrix (Fin 4) (Fin 4) F} (ha : IsIntegralMatrixFour O a) (hb : IsIntegralMatrixFour O b) : IsIntegralMatrixFour O (a + b) :=
  fun i j => Subring.add_mem _ (ha i j) (hb i j)

theorem isIntegralMatrixFour_sub {a b : Matrix (Fin 4) (Fin 4) F} (ha : IsIntegralMatrixFour O a) (hb : IsIntegralMatrixFour O b) : IsIntegralMatrixFour O (a - b) :=
  fun i j => Subring.sub_mem _ (ha i j) (hb i j)

theorem isIntegralMatrixFour_vecMulVec {u w : Fin 4 → F} (hu : u ∈ Lo O) (hw : w ∈ Lo O) : IsIntegralMatrixFour O (vecMulVec u w) :=
  fun i j => by rw [vecMulVec_apply]; exact Subring.mul_mem _ (hu i) (hw j)

theorem mem_integralGLFour_of_isIntegralMatrixFour {g : GL (Fin 4) F} (h1 : IsIntegralMatrixFour O g.val) (h2 : IsIntegralMatrixFour O (g⁻¹).val) : g ∈ integralGLFour O F := by
  choose A hA using h1
  choose B hB using h2
  have inj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have e1 : (Matrix.of A).map (algebraMap O F) = g.val := by ext i j; exact hA i j
  have e2 : (Matrix.of B).map (algebraMap O F) = (g⁻¹).val := by ext i j; exact hB i j
  have m1 : Matrix.of A * Matrix.of B = 1 := by
    apply Matrix.map_injective inj
    dsimp only
    rw [Matrix.map_mul, e1, e2, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have m2 : Matrix.of B * Matrix.of A = 1 := by
    apply Matrix.map_injective inj
    dsimp only
    rw [Matrix.map_mul, e1, e2, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨Matrix.of A, Matrix.of B, m1, m2⟩, Units.ext e1⟩

theorem isIntegralMatrixFour_of_mem {g : GL (Fin 4) F} (h : g ∈ integralGLFour O F) : IsIntegralMatrixFour O g.val ∧ IsIntegralMatrixFour O (g⁻¹).val := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨fun i j => ⟨A.val i j, rfl⟩, fun i j => ⟨(A⁻¹).val i j, ?_⟩⟩
  rw [← map_inv]
  rfl

theorem mem_Lat_mul (g h : GL (Fin 4) F) (b : Fin 4 → F) :
    b ∈ Lat O (g * h) ↔ (g⁻¹).val *ᵥ b ∈ Lat O h := by
  simp only [Lat, Set.mem_setOf_eq, _root_.mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]

theorem Lat_K {k : GL (Fin 4) F} (hk : k ∈ integralGLFour O F) (b : Fin 4 → F) : b ∈ Lat O k ↔ b ∈ Lo O := by
  obtain ⟨h1, h2⟩ := isIntegralMatrixFour_of_mem hk
  refine ⟨fun hb => ?_, fun hb => mulVec_Lo h2 hb⟩
  have := mulVec_Lo h1 hb
  rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this

theorem Lat_mul_K (g : GL (Fin 4) F) {k : GL (Fin 4) F} (hk : k ∈ integralGLFour O F) : Lat O (g * k) = Lat O g := by
  ext b
  rw [mem_Lat_mul, Lat_K hk]
  rfl

theorem Lat_one : Lat O (1 : GL (Fin 4) F) = Lo O := by
  ext b
  simp [Lat]

variable (O) in
def CosetLattice (x : GL (Fin 4) F ⧸ integralGLFour O F) : Set (Fin 4 → F) := Lat O x.out

theorem cosetLattice_mk (g : GL (Fin 4) F) : CosetLattice O (QuotientGroup.mk g : GL (Fin 4) F ⧸ integralGLFour O F) = Lat O g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGLFour O F) g
  rw [CosetLattice, hk, Lat_mul_K g k.2]

theorem col_Lo {m : Matrix (Fin 4) (Fin 4) F} (h : ∀ j, m *ᵥ Pi.single j 1 ∈ Lo O) : IsIntegralMatrixFour O m :=
  fun i j => by
    have := h j i
    rwa [Matrix.mulVec_single_one] at this

theorem inv_mul_mem_integralGLFour_of_lattice_eq {g h : GL (Fin 4) F} (e : Lat O g = Lat O h) : g⁻¹ * h ∈ integralGLFour O F := by
  have key : ∀ g h : GL (Fin 4) F, Lat O g = Lat O h → IsIntegralMatrixFour O (g⁻¹ * h).val := fun g h e =>
    col_Lo fun j => by
      have : h.val *ᵥ Pi.single j 1 ∈ Lat O h := by
        show _ ∈ Lo O
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        exact single_one_Lo j
      rw [← e] at this
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact this
  refine mem_integralGLFour_of_isIntegralMatrixFour (key g h e) ?_
  rw [_root_.mul_inv_rev, inv_inv]
  exact key h g e.symm

theorem cosetLattice_inj {x y : GL (Fin 4) F ⧸ integralGLFour O F} (e : CosetLattice O x = CosetLattice O y) : x = y := by
  have := QuotientGroup.eq.2 (inv_mul_mem_integralGLFour_of_lattice_eq e)
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

theorem mem_cosetLattice_smul (g : GL (Fin 4) F) (x : GL (Fin 4) F ⧸ integralGLFour O F) (b : Fin 4 → F) :
    b ∈ CosetLattice O (g • x) ↔ (g⁻¹).val *ᵥ b ∈ CosetLattice O x := by
  induction x using QuotientGroup.induction_on with
  | H h => rw [MulAction.Quotient.smul_mk, cosetLattice_mk, cosetLattice_mk, smul_eq_mul, mem_Lat_mul]

theorem smul_single' (a c : F) (j : Fin 4) : a • (Pi.single j c : Fin 4 → F) = Pi.single j (a * c) := by
  ext i
  rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

theorem mem_klingen_of_mulVec_single {p : GL (Fin 4) F} {c : F} (hp : p.val *ᵥ Pi.single 0 1 = Pi.single 0 c) : p ∈ klingenParabolic F := by
  have h1 : (p⁻¹).val *ᵥ Pi.single 0 c = Pi.single 0 1 := by
    rw [← hp, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [Pi.single_zero, Matrix.mulVec_zero] at h1
    have := congrFun h1 0
    simp at this
  have hq : (p⁻¹).val *ᵥ Pi.single 0 1 = Pi.single 0 c⁻¹ := by
    have e : (Pi.single 0 1 : Fin 4 → F) = c⁻¹ • Pi.single 0 c := by
      rw [smul_single', inv_mul_cancel₀ hc]
    rw [e, Matrix.mulVec_smul, h1, smul_single', mul_one]
  intro i hi
  have a1 := congrFun hp i
  have a2 := congrFun hq i
  rw [Matrix.mulVec_single_one, Pi.single_eq_of_ne hi] at a1 a2
  exact ⟨a1, a2⟩

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

theorem exists_int_dir (w : Fin 4 → F) (hw : w ≠ 0) : ∃ j, w j ≠ 0 ∧ (w j)⁻¹ • w ∈ Lo O := by
  classical
  let val := ValuationRing.valuation O F
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun m => val (w m)) Finset.univ_nonempty
  have wj : w j ≠ 0 := by
    intro h0
    apply hw
    funext m
    have := hj m (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this zero_le')
  refine ⟨j, wj, fun m => ?_⟩
  have hv : val ((w j)⁻¹ * w m) ≤ 1 := by
    rw [map_mul, map_inv₀]
    have hpos : val (w j) ≠ 0 := (Valuation.ne_zero_iff _).2 wj
    calc (val (w j))⁻¹ * val (w m) ≤ (val (w j))⁻¹ * val (w j) := by
          gcongr; exact hj m (Finset.mem_univ _)
      _ = 1 := inv_mul_cancel₀ hpos
  obtain ⟨o, ho⟩ := (ValuationRing.mem_integer_iff O F _).1 hv
  exact ⟨o, ho⟩

theorem iwasawa (g : GL (Fin 4) F) : ∃ p ∈ klingenParabolic F, g⁻¹ * p ∈ integralGLFour O F := by
  classical
  have gw : g.val *ᵥ ((g⁻¹).val *ᵥ Pi.single 0 1) = Pi.single 0 1 := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have wne : (g⁻¹).val *ᵥ Pi.single 0 1 ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at gw
    have := congrFun gw 0
    simp at this
  obtain ⟨j, wj, aLo⟩ := exists_int_dir (O := O) _ wne
  generalize (g⁻¹).val *ᵥ Pi.single 0 1 = w at gw wj aLo
  generalize ha : (w j)⁻¹ • w = a at aLo
  have aj : a j = 1 := by rw [← ha, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ wj]
  have l0 : (Pi.single 0 1 + (1 - a 0) • Pi.single j 1) ⬝ᵥ (Pi.single 0 1 : Fin 4 → F) = 1 := by
    rw [add_dotProduct, smul_dotProduct, dotProduct_single, dotProduct_single]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [aj]; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hj)]; simp
  have la : (Pi.single 0 1 + (1 - a 0) • Pi.single j 1) ⬝ᵥ a = 1 := by
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, aj, smul_eq_mul]
    ring
  generalize hl : (Pi.single 0 1 + (1 - a 0) • Pi.single j 1 : Fin 4 → F) = l at l0 la
  have lLo : l ∈ Lo O := by
    rw [← hl]
    exact Lo_add (single_one_Lo 0) (Lo_smul (Subring.sub_mem _ (Subring.one_mem _) (aLo 0)) (single_one_Lo j))
  have lu : l ⬝ᵥ (a - Pi.single 0 1) = 0 := by rw [dotProduct_sub, la, l0, sub_self]
  have NN : vecMulVec (a - Pi.single 0 1) l * vecMulVec (a - Pi.single 0 1) l = 0 := by
    rw [vecMulVec_mul_vecMulVec, lu, zero_smul]
    ext
    simp [vecMulVec]
  let k : GL (Fin 4) F := ⟨1 + vecMulVec (a - Pi.single 0 1) l, 1 - vecMulVec (a - Pi.single 0 1) l,
    by rw [add_mul, one_mul, mul_sub, mul_one, NN]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, NN]; abel⟩
  have uLo : a - Pi.single 0 1 ∈ Lo O := Lo_sub aLo (single_one_Lo 0)
  have kK : k ∈ integralGLFour O F := mem_integralGLFour_of_isIntegralMatrixFour (isIntegralMatrixFour_add isIntegralMatrixFour_one (isIntegralMatrixFour_vecMulVec uLo lLo))
    (isIntegralMatrixFour_sub isIntegralMatrixFour_one (isIntegralMatrixFour_vecMulVec uLo lLo))
  have ke : k.val *ᵥ Pi.single 0 1 = a := by
    show (1 + vecMulVec (a - Pi.single 0 1) l) *ᵥ Pi.single 0 1 = a
    rw [Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, l0]
    simp
  refine ⟨g * k, mem_klingen_of_mulVec_single (c := (w j)⁻¹) ?_, by rw [inv_mul_cancel_left]; exact kK⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, ke, ← ha, Matrix.mulVec_smul, gw, smul_single', mul_one]

theorem iwasawaX (x : GL (Fin 4) F ⧸ integralGLFour O F) : ∃ p ∈ klingenParabolic F, x = QuotientGroup.mk p := by
  obtain ⟨p, hp, hk⟩ := iwasawa (O := O) x.out
  refine ⟨p, hp, ?_⟩
  rw [← QuotientGroup.out_eq' x]
  exact QuotientGroup.eq.2 hk

theorem klingenParabolic_mulVec_single {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F) (c : F) :
    p.val *ᵥ Pi.single 0 c = Pi.single 0 (p.val 0 0 * c) := by
  ext i
  have : (p.val *ᵥ Pi.single 0 c) i = p.val i 0 * c := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [this]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [(hp i hi).1, Pi.single_eq_of_ne hi, zero_mul]

theorem klingenParabolic_inv_entry_mul_entry {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F) : (p⁻¹).val 0 0 * p.val 0 0 = 1 := by
  have := congrFun (congrArg (fun b => (p⁻¹).val *ᵥ b) (klingenParabolic_mulVec_single hp 1)) 0
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rw [klingenParabolic_mulVec_single (inv_mem hp)] at this
  simpa using this.symm

variable (ϖ : Fˣ)

def vl (S : Set (Fin 4 → F)) : Set (Fin 4 → F) :=
  {a | ∃ b ∈ S, ∃ c : F, Pi.single 0 c ∈ S ∧ a = b + Pi.single 0 ((ϖ : F)⁻¹ * c)}

theorem mem_vl_preimage_klingenParabolic {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F) (S : Set (Fin 4 → F)) (a : Fin 4 → F) :
    a ∈ vl ϖ {x | (p⁻¹).val *ᵥ x ∈ S} ↔ (p⁻¹).val *ᵥ a ∈ vl ϖ S := by
  have hq := inv_mem hp
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    refine ⟨_, hb, (p⁻¹).val 0 0 * c, ?_, ?_⟩
    · rw [← klingenParabolic_mulVec_single hq]; exact hc
    · rw [Matrix.mulVec_add, klingenParabolic_mulVec_single hq]; congr 2; ring
  · rintro ⟨b, hb, c, hc, he⟩
    refine ⟨p.val *ᵥ b, ?_, p.val 0 0 * c, ?_, ?_⟩
    · show _ ∈ S
      rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    · show _ ∈ S
      rw [klingenParabolic_mulVec_single hq, ← mul_assoc, klingenParabolic_inv_entry_mul_entry hp, one_mul]; exact hc
    · have := congrArg (fun y => p.val *ᵥ y) he
      simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_add] at this
      rw [this, klingenParabolic_mulVec_single hp]; congr 2; ring

theorem diagPrefix_mulVec (x : Fˣ) (i : ℕ) (b : Fin 4 → F) (j : Fin 4) :
    ((diagPrefix x i).val *ᵥ b) j = (if (j : ℕ) < i then (x : F) else 1) * b j := by
  show (diagonal _ *ᵥ b) j = _
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem diagPrefix_inv_mulVec (x : Fˣ) (i : ℕ) (b : Fin 4 → F) (j : Fin 4) :
    ((diagPrefix x i)⁻¹.val *ᵥ b) j = (if (j : ℕ) < i then (x : F)⁻¹ else 1) * b j := by
  show (diagonal _ *ᵥ b) j = _
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem Lat_t (hϖ : (ϖ : F) ∈ (algebraMap O F).range) : Lat O (diagPrefix ϖ 1)⁻¹ = vl ϖ (Lo O) := by
  have hϖ0 : (ϖ : F) ≠ 0 := ϖ.ne_zero
  ext a
  simp only [Lat, inv_inv, Set.mem_setOf_eq]
  constructor
  · intro ha
    have h0 := ha 0
    rw [diagPrefix_mulVec] at h0
    simp only [Fin.val_zero, Nat.lt_one_iff, if_true] at h0
    obtain ⟨o, ho⟩ := h0
    refine ⟨a - Pi.single 0 (a 0), fun j => ?_, (ϖ : F) * a 0, ?_, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj
      · simp only [Pi.sub_apply, Pi.single_eq_same, sub_self]; exact ⟨0, map_zero _⟩
      · have := ha j
        rw [diagPrefix_mulVec, if_neg (by intro h; apply hj; ext; simp at h ⊢; omega), one_mul] at this
        rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact this
    · rw [← ho]; exact single_Lo 0 o
    · ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [hϖ0]
      · simp [Pi.single_eq_of_ne hj]
  · rintro ⟨b, hb, c, hc, rfl⟩ j
    rw [diagPrefix_mulVec]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [Fin.val_zero, Nat.lt_one_iff, if_true, Pi.add_apply, Pi.single_eq_same]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]
      have := hc 0
      rw [Pi.single_eq_same] at this
      exact Subring.add_mem _ (Subring.mul_mem _ hϖ (hb 0)) this
    · rw [if_neg (by intro h; apply hj; ext; simp at h ⊢; omega), one_mul, Pi.add_apply,
        Pi.single_eq_of_ne hj, add_zero]
      exact hb j

theorem exists_v (hϖ : (ϖ : F) ∈ (algebraMap O F).range) (x : GL (Fin 4) F ⧸ integralGLFour O F) :
    ∃ y, CosetLattice O y = vl ϖ (CosetLattice O x) := by
  obtain ⟨p, hp, rfl⟩ := iwasawaX (O := O) x
  refine ⟨QuotientGroup.mk (p * (diagPrefix ϖ 1)⁻¹), ?_⟩
  ext a
  rw [cosetLattice_mk, cosetLattice_mk, mem_Lat_mul, Lat_t ϖ hϖ]
  have : Lat O p = {x | (p⁻¹).val *ᵥ x ∈ Lo O} := by
    ext b; rw [← mul_one p, mem_Lat_mul, Lat_one, mul_one]; exact Iff.rfl
  rw [this, mem_vl_preimage_klingenParabolic ϖ hp]

variable (O) in
def vmap (hϖ : (ϖ : F) ∈ (algebraMap O F).range) (x : GL (Fin 4) F ⧸ integralGLFour O F) : GL (Fin 4) F ⧸ integralGLFour O F :=
  (exists_v ϖ hϖ x).choose

theorem cosetLattice_vmap (hϖ : (ϖ : F) ∈ (algebraMap O F).range) (x : GL (Fin 4) F ⧸ integralGLFour O F) :
    CosetLattice O (vmap O ϖ hϖ x) = vl ϖ (CosetLattice O x) := (exists_v ϖ hϖ x).choose_spec

theorem vmap_klingenParabolic_smul (hϖ : (ϖ : F) ∈ (algebraMap O F).range) {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F)
    (x : GL (Fin 4) F ⧸ integralGLFour O F) : vmap O ϖ hϖ (p • x) = p • vmap O ϖ hϖ x := by
  apply cosetLattice_inj
  ext a
  rw [cosetLattice_vmap, mem_cosetLattice_smul, cosetLattice_vmap, ← mem_vl_preimage_klingenParabolic ϖ hp]
  congr! 2
  ext b
  rw [mem_cosetLattice_smul]
  exact Iff.rfl

theorem vertexMap_one (hϖ : (ϖ : F) ∈ (algebraMap O F).range) :
    vmap O ϖ hϖ (QuotientGroup.mk 1) = QuotientGroup.mk (diagPrefix ϖ 1)⁻¹ := by
  apply cosetLattice_inj
  rw [cosetLattice_vmap, cosetLattice_mk, cosetLattice_mk, Lat_one, Lat_t ϖ hϖ]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

def emb (a : Fin 4 → O) : Fin 4 → F := fun j => algebraMap O F (a j)

def red (a : Fin 4 → O) : Fin 4 → ResidueField O := fun j => residue O (a j)

def StandardFlagSubspace₄ (k : Type) [Field k] (i : ℕ) : Submodule k (Fin 4 → k) where
  carrier := {c | ∀ j : Fin 4, (j : ℕ) < i → c j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' r c hc j hj := by simp [hc j hj]

theorem finrank_Wstd_eq_four_sub (k : Type) [Field k] (i : ℕ) (hi : i ≤ 4) : Module.finrank k (StandardFlagSubspace₄ k i) = 4 - i := by
  let f : (Fin 4 → k) →ₗ[k] (Fin i → k) := LinearMap.pi fun j => LinearMap.proj (Fin.castLE hi j)
  have hker : LinearMap.ker f = StandardFlagSubspace₄ k i := by
    ext c
    rw [LinearMap.mem_ker]
    constructor
    · intro h j hj
      have := congrFun h ⟨j, hj⟩
      simpa [f, Fin.castLE] using this
    · intro h
      funext j
      simpa [f] using h (Fin.castLE hi j) (by simp)
  have hsurj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨fun j => if h : (j : ℕ) < i then y ⟨j, h⟩ else 0, by funext j; simp [f, Fin.castLE]⟩
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  omega

variable (O) in
def FlagSubspacePreimage (B : Matrix (Fin 4) (Fin 4) O) (i : ℕ) : Submodule (ResidueField O) (Fin 4 → ResidueField O) :=
  (StandardFlagSubspace₄ (ResidueField O) i).comap (Matrix.toLin' (B.map (residue O)))

variable (O) in
def pre (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) : Set (Fin 4 → F) :=
  {b | ∃ a, b = emb a ∧ red a ∈ W}

theorem mem_pre_emb {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} {a : Fin 4 → O} :
    (emb a : Fin 4 → F) ∈ pre O W ↔ red a ∈ W := by
  constructor
  · rintro ⟨a', e, h⟩
    have : a = a' := funext fun j => IsFractionRing.injective O F (congrFun e j)
    rw [this]
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

theorem red_surj (c : Fin 4 → ResidueField O) : ∃ a : Fin 4 → O, red a = c :=
  ⟨fun j => (residue_surjective (c j)).choose, funext fun j => (residue_surjective (c j)).choose_spec⟩

theorem pre_inj {W W' : Submodule (ResidueField O) (Fin 4 → ResidueField O)}
    (h : (pre O W : Set (Fin 4 → F)) = pre O W') : W = W' := by
  ext c
  obtain ⟨a, rfl⟩ := red_surj c
  rw [← mem_pre_emb (F := F), ← mem_pre_emb (F := F), h]

theorem emb_mulVec (M : Matrix (Fin 4) (Fin 4) O) (a : Fin 4 → O) :
    M.map (algebraMap O F) *ᵥ emb a = emb (M *ᵥ a) := funext fun j => (RingHom.map_mulVec _ M a j).symm

theorem red_mulVec (M : Matrix (Fin 4) (Fin 4) O) (a : Fin 4 → O) :
    M.map (residue O) *ᵥ red a = red (M *ᵥ a) := funext fun j => (RingHom.map_mulVec _ M a j).symm

theorem res_zero_iff {u : O} (hu : Irreducible u) (x : O) : residue O x = 0 ↔ ∃ o, x = u * o := by
  rw [residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer u).1 hu,
    Ideal.mem_span_singleton']
  exact ⟨fun ⟨o, h⟩ => ⟨o, by rw [← h, mul_comm]⟩, fun ⟨o, h⟩ => ⟨o, by rw [h, mul_comm]⟩⟩

theorem lattice_map_mul_diagPrefix (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) (A : GL (Fin 4) O) (i : ℕ) :
    Lat O (Matrix.GeneralLinearGroup.map (algebraMap O F) A * diagPrefix ϖ i) = pre O (FlagSubspacePreimage O (A⁻¹).val i) := by
  have hinv : ((Matrix.GeneralLinearGroup.map (algebraMap O F) A)⁻¹).val =
      (A⁻¹).val.map (algebraMap O F) := by
    rw [← map_inv]; rfl
  have hϖ0 : (ϖ : F) ≠ 0 := ϖ.ne_zero
  ext b
  rw [mem_Lat_mul, hinv]
  simp only [Lat, Set.mem_setOf_eq]
  constructor
  · intro hb
    have hc : ∀ j, ∃ c' : O, ((A⁻¹).val.map (algebraMap O F) *ᵥ b) j = algebraMap O F c' ∧
        ((j : ℕ) < i → residue O c' = 0) := by
      intro j
      obtain ⟨o, ho⟩ := hb j
      rw [diagPrefix_inv_mulVec] at ho
      split_ifs at ho with hj
      · refine ⟨u * o, ?_, fun _ => (res_zero_iff hu _).2 ⟨o, rfl⟩⟩
        rw [map_mul, hϖ, ho, ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]
      · exact ⟨o, by rw [ho, one_mul], fun h => absurd h hj⟩
    choose c' hc1 hc2 using hc
    have e1 : (A⁻¹).val.map (algebraMap O F) *ᵥ b = emb c' := funext hc1
    refine ⟨A.val *ᵥ c', ?_, ?_⟩
    · rw [← emb_mulVec, ← e1, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    · intro j hj
      show (Matrix.toLin' ((A⁻¹).val.map (residue O)) (red (A.val *ᵥ c'))) j = 0
      rw [Matrix.toLin'_apply, red_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact hc2 j hj
  · rintro ⟨a, rfl, ha⟩ j
    rw [diagPrefix_inv_mulVec, emb_mulVec]
    split_ifs with hj
    · have h0 : (Matrix.toLin' ((A⁻¹).val.map (residue O)) (red a)) j = 0 := ha j hj
      rw [Matrix.toLin'_apply, red_mulVec] at h0
      obtain ⟨o, ho⟩ := (res_zero_iff hu _).1 h0
      refine ⟨o, ?_⟩
      show algebraMap O F o = (ϖ : F)⁻¹ * algebraMap O F (((A⁻¹).val *ᵥ a) j)
      rw [ho, map_mul, hϖ, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
    · exact ⟨((A⁻¹).val *ᵥ a) j, by rw [one_mul]; rfl⟩

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

theorem exists_equiv_std (k : Type) [Field k] (W : Submodule k (Fin 4 → k)) :
    ∃ e : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k),
      W.map (e : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = StandardFlagSubspace₄ k (4 - Module.finrank k W) := by
  have hW : Module.finrank k W ≤ 4 := by
    have := Submodule.finrank_le W
    simpa using this
  have hS : Module.finrank k (StandardFlagSubspace₄ k (4 - Module.finrank k W)) = Module.finrank k W := by
    rw [finrank_Wstd_eq_four_sub k _ (by omega)]
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (StandardFlagSubspace₄ k (4 - Module.finrank k W))
  have hCC : Module.finrank k C = Module.finrank k C' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e1 : W ≃ₗ[k] StandardFlagSubspace₄ k (4 - Module.finrank k W) := LinearEquiv.ofFinrankEq _ _ hS.symm
  let e2 : C ≃ₗ[k] C' := LinearEquiv.ofFinrankEq _ _ hCC
  let e := (Submodule.prodEquivOfIsCompl W C hC).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
    Submodule.prodEquivOfIsCompl _ C' hC'
  refine ⟨e, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := Submodule.prodEquivOfIsCompl_symm_apply_left (h := hC) (x := ⟨w, hw⟩)
    simp only [Submodule.coe_mk] at h1
    simp [e, h1, Submodule.coe_prodEquivOfIsCompl']
  · rw [LinearEquiv.finrank_map_eq, hS]

theorem exists_A (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) :
    ∃ A : GL (Fin 4) O, FlagSubspacePreimage O (A⁻¹).val (4 - Module.finrank (ResidueField O) W) = W := by
  obtain ⟨e, he⟩ := exists_equiv_std (ResidueField O) W
  set Bb := LinearMap.toMatrix' (e : (Fin 4 → ResidueField O) →ₗ[ResidueField O] (Fin 4 → ResidueField O))
  let B : Matrix (Fin 4) (Fin 4) O := Matrix.of fun i j => (residue_surjective (Bb i j)).choose
  have hB : B.map (residue O) = Bb := by
    ext i j
    exact (residue_surjective (Bb i j)).choose_spec
  have hdet : IsUnit B.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    show (B.map (residue O)).det ≠ 0
    rw [hB, LinearMap.det_toMatrix']
    exact e.isUnit_det'.ne_zero
  let Bu : GL (Fin 4) O := ((Matrix.isUnit_iff_isUnit_det B).2 hdet).unit
  refine ⟨Bu⁻¹, ?_⟩
  rw [inv_inv]
  ext c
  show Matrix.toLin' (B.map (residue O)) c ∈ StandardFlagSubspace₄ (ResidueField O) (4 - Module.finrank (ResidueField O) W) ↔ c ∈ W
  rw [hB, Matrix.toLin'_toMatrix']
  constructor
  · intro h
    rw [← he] at h
    obtain ⟨w, hw, hwc⟩ := h
    rwa [← e.injective hwc]
  · intro h
    rw [← he]
    exact ⟨c, h, rfl⟩

theorem finrank_flagSubspacePreimage (A : GL (Fin 4) O) (i : ℕ) (hi : i ≤ 4) :
    Module.finrank (ResidueField O) (FlagSubspacePreimage O (A⁻¹).val i) = 4 - i := by
  have h1 : (A⁻¹).val.map (residue O) * A.val.map (residue O) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : A.val.map (residue O) * (A⁻¹).val.map (residue O) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  let e : (Fin 4 → ResidueField O) ≃ₗ[ResidueField O] (Fin 4 → ResidueField O) :=
    LinearEquiv.ofLinear (Matrix.toLin' ((A⁻¹).val.map (residue O))) (Matrix.toLin' (A.val.map (residue O)))
      (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
  have : FlagSubspacePreimage O (A⁻¹).val i = (StandardFlagSubspace₄ (ResidueField O) i).comap
      (e : (Fin 4 → ResidueField O) →ₗ[ResidueField O] (Fin 4 → ResidueField O)) := rfl
  rw [this, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_Wstd_eq_four_sub _ i hi]

variable (O) in
def sig (ϖ : Fˣ) (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) : GL (Fin 4) F ⧸ integralGLFour O F :=
  QuotientGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap O F) (exists_A W).choose *
    diagPrefix ϖ (4 - Module.finrank (ResidueField O) W))

theorem cosetLattice_sig (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) : CosetLattice O (sig O ϖ W) = pre O W := by
  rw [sig, cosetLattice_mk, lattice_map_mul_diagPrefix ϖ hu hϖ, (exists_A W).choose_spec]

theorem sig_inj (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) :
    Function.Injective (sig O ϖ) := fun W W' h => by
  have := congrArg (CosetLattice O) h
  rw [cosetLattice_sig ϖ hu hϖ, cosetLattice_sig ϖ hu hϖ] at this
  exact pre_inj this

theorem sig_mem (ϖ : Fˣ) (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) :
    sig O ϖ W ∈ MulAction.orbit (integralGLFour O F)
      (QuotientGroup.mk (diagPrefix ϖ (4 - Module.finrank (ResidueField O) W)) : GL (Fin 4) F ⧸ integralGLFour O F) :=
  ⟨⟨_, by rw [integralGLFour]; exact ⟨(exists_A W).choose, rfl⟩⟩, rfl⟩

theorem orbit_sig (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) {i : ℕ} (hi : i ≤ 4)
    {z : GL (Fin 4) F ⧸ integralGLFour O F} (hz : z ∈ MulAction.orbit (integralGLFour O F) (QuotientGroup.mk (diagPrefix ϖ i))) :
    ∃ W : Submodule (ResidueField O) (Fin 4 → ResidueField O),
      Module.finrank (ResidueField O) W = 4 - i ∧ z = sig O ϖ W := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := hz
  obtain ⟨A, rfl⟩ := hg
  refine ⟨FlagSubspacePreimage O (A⁻¹).val i, finrank_flagSubspacePreimage A i hi, cosetLattice_inj ?_⟩
  rw [cosetLattice_sig ϖ hu hϖ]
  show CosetLattice O ((Matrix.GeneralLinearGroup.map (algebraMap O F) A : GL (Fin 4) F) •
    (QuotientGroup.mk (diagPrefix ϖ i) : GL (Fin 4) F ⧸ integralGLFour O F)) = _
  rw [MulAction.Quotient.smul_mk, cosetLattice_mk, smul_eq_mul, lattice_map_mul_diagPrefix ϖ hu hϖ]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

theorem red_add (a b : Fin 4 → O) : red (a + b) = red a + red b := funext fun j => map_add _ _ _
theorem red_sub (a b : Fin 4 → O) : red (a - b) = red a - red b := funext fun j => map_sub _ _ _
theorem emb_add (a b : Fin 4 → O) : (emb (a + b) : Fin 4 → F) = emb a + emb b := funext fun j => map_add _ _ _
theorem emb_sub (a b : Fin 4 → O) : (emb (a - b) : Fin 4 → F) = emb a - emb b := funext fun j => map_sub _ _ _

theorem red_single (o : O) : red (Pi.single 0 o : Fin 4 → O) = residue O o • Pi.single 0 1 := by
  funext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [red]
  · simp [red, Pi.single_eq_of_ne hj]

theorem emb_single (o : O) : (emb (Pi.single 0 o : Fin 4 → O) : Fin 4 → F) = Pi.single 0 (algebraMap O F o) := by
  funext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [emb]
  · simp [emb, Pi.single_eq_of_ne hj]

theorem single_of_pre {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} {c : F}
    (h : (Pi.single 0 c : Fin 4 → F) ∈ pre O W) :
    ∃ o : O, c = algebraMap O F o ∧ residue O o • (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W := by
  obtain ⟨a, ha, hw⟩ := h
  refine ⟨a 0, by simpa [emb] using congrFun ha 0, ?_⟩
  have : a = Pi.single 0 (a 0) := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have := congrFun ha j
      simp only [emb, Pi.single_eq_of_ne hj] at this
      rw [Pi.single_eq_of_ne hj]
      exact (IsFractionRing.injective O F) (by rw [← this, map_zero])
  rw [this, red_single] at hw
  simpa using hw

theorem mem_vl_pre_iff_of_single_mem (ϖ : Fˣ) {u : O} (hϖ : algebraMap O F u = ϖ)
    {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} (he : (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W)
    (a : Fin 4 → F) : a ∈ vl ϖ (pre O W) ↔ (diagPrefix ϖ 1).val *ᵥ a ∈ pre O W := by
  have hϖ0 : (ϖ : F) ≠ 0 := ϖ.ne_zero
  constructor
  · rintro ⟨_, ⟨b, rfl, hb⟩, c, hc, rfl⟩
    obtain ⟨o, rfl, -⟩ := single_of_pre hc
    refine ⟨b + Pi.single 0 (u * b 0 + o - b 0), ?_, ?_⟩
    · funext j
      rw [diagPrefix_mulVec]
      rcases eq_or_ne j 0 with rfl | hj
      · simp only [Fin.val_zero, Nat.lt_one_iff, if_true, Pi.add_apply, Pi.single_eq_same, emb, map_add,
          map_sub, map_mul, hϖ]
        field_simp
        ring
      · have : ¬ ((j : ℕ) < 1) := by intro h; apply hj; ext; simp at h ⊢; omega
        simp [this, emb, Pi.single_eq_of_ne hj]
    · rw [red_add, red_single]
      exact W.add_mem hb (W.smul_mem _ he)
  · rintro ⟨b, hb, hw⟩
    have h0 : (ϖ : F) * a 0 = algebraMap O F (b 0) := by
      have := congrFun hb 0
      rw [diagPrefix_mulVec] at this
      simpa [emb] using this
    have hj : ∀ j : Fin 4, j ≠ 0 → a j = algebraMap O F (b j) := fun j hj => by
      have := congrFun hb j
      rw [diagPrefix_mulVec, if_neg (by intro h; apply hj; ext; simp at h ⊢; omega), one_mul] at this
      exact this
    refine ⟨emb (b - Pi.single 0 (b 0)), ⟨_, rfl, ?_⟩, algebraMap O F (b 0), ?_, ?_⟩
    · rw [red_sub, red_single]
      exact W.sub_mem hw (W.smul_mem _ he)
    · rw [← emb_single]
      refine ⟨_, rfl, ?_⟩
      rw [red_single]
      exact W.smul_mem _ he
    · funext j
      rcases eq_or_ne j 0 with rfl | hj'
      · simp only [Pi.add_apply, Pi.single_eq_same, emb, Pi.sub_apply, sub_self, map_zero, zero_add]
        rw [← h0, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
      · simp [emb, Pi.single_eq_of_ne hj', hj j hj']

theorem vl_pre_eq_pre_sup_span_of_notMem (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} (he : (Pi.single 0 1 : Fin 4 → ResidueField O) ∉ W) :
    vl ϖ (pre O W) = (pre O (W ⊔ Submodule.span (ResidueField O) {Pi.single 0 1}) : Set (Fin 4 → F)) := by
  have hϖ0 : (ϖ : F) ≠ 0 := ϖ.ne_zero
  have hu0 : residue O u = 0 := (res_zero_iff hu u).2 ⟨1, (mul_one u).symm⟩
  ext a
  constructor
  · rintro ⟨_, ⟨b, rfl, hb⟩, c, hc, rfl⟩
    obtain ⟨o, rfl, ho⟩ := single_of_pre hc
    have hr : residue O o = 0 := by
      by_contra hne
      apply he
      have := W.smul_mem (residue O o)⁻¹ ho
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    obtain ⟨o', rfl⟩ := (res_zero_iff hu o).1 hr
    refine ⟨b + Pi.single 0 o', ?_, ?_⟩
    · rw [emb_add, emb_single, map_mul, hϖ, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
    · rw [red_add, red_single]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hb)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · rintro ⟨b, rfl, hb⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hb
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨o, rfl⟩ := residue_surjective l
    refine ⟨emb (b - Pi.single 0 o), ⟨_, rfl, ?_⟩, algebraMap O F (u * o), ?_, ?_⟩
    · rw [red_sub, red_single, ← hyz, add_sub_cancel_right]
      exact hy
    · rw [← emb_single]
      refine ⟨_, rfl, ?_⟩
      rw [red_single, map_mul, hu0, zero_mul, zero_smul]
      exact W.zero_mem
    · rw [map_mul, hϖ, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul, ← emb_single, ← emb_add, sub_add_cancel]

theorem vmap_sig_of_single_mem (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (hr : (ϖ : F) ∈ (algebraMap O F).range)
    {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} (he : (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W) :
    vmap O ϖ hr (sig O ϖ W) = (diagPrefix ϖ 1)⁻¹ • sig O ϖ W := by
  apply cosetLattice_inj
  ext a
  rw [cosetLattice_vmap, mem_cosetLattice_smul, inv_inv, cosetLattice_sig ϖ hu hϖ, mem_vl_pre_iff_of_single_mem ϖ hϖ he]

theorem vmap_sig_of_single_not_mem (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (hr : (ϖ : F) ∈ (algebraMap O F).range)
    {W : Submodule (ResidueField O) (Fin 4 → ResidueField O)} (he : (Pi.single 0 1 : Fin 4 → ResidueField O) ∉ W) :
    vmap O ϖ hr (sig O ϖ W) = sig O ϖ (W ⊔ Submodule.span (ResidueField O) {Pi.single 0 1}) := by
  apply cosetLattice_inj
  rw [cosetLattice_vmap, cosetLattice_sig ϖ hu hϖ, cosetLattice_sig ϖ hu hϖ, vl_pre_eq_pre_sup_span_of_notMem ϖ hu hϖ he]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {k : Type} [Field k]

theorem e_ne : (Pi.single 0 1 : Fin 4 → k) ≠ 0 := by
  intro h0
  have := congrFun h0 0
  simp at this

theorem finrank_of_fib {U W : Submodule k (Fin 4 → k)} (he : (Pi.single 0 1 : Fin 4 → k) ∉ W)
    (hU : W ⊔ Submodule.span k {Pi.single 0 1} = U) : Module.finrank k W + 1 = Module.finrank k U := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span k {(Pi.single 0 1 : Fin 4 → k)})
  rw [hU, ((Submodule.disjoint_span_singleton' e_ne).2 he).eq_bot, finrank_bot,
    finrank_span_singleton e_ne] at h
  omega

theorem card_fib [Finite k] (U : Submodule k (Fin 4 → k)) (heU : (Pi.single 0 1 : Fin 4 → k) ∈ U) :
    Nat.card {W : Submodule k (Fin 4 → k) // (Pi.single 0 1 : Fin 4 → k) ∉ W ∧
      W ⊔ Submodule.span k {Pi.single 0 1} = U} = Nat.card k ^ (Module.finrank k U - 1) := by
  generalize he_def : (Pi.single 0 1 : Fin 4 → k) = e at heU ⊢
  have hne : e ≠ 0 := he_def ▸ e_ne
  let e' : U := ⟨e, heU⟩
  have hne' : e' ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have P1 : ∀ φ : Module.Dual k U, φ e' = 1 → e ∉ (LinearMap.ker φ).map U.subtype := by
    rintro φ hφ ⟨x, hx, hxe⟩
    have : x = e' := Subtype.ext hxe
    rw [SetLike.mem_coe, LinearMap.mem_ker, this, hφ] at hx
    exact one_ne_zero hx
  have P2 : ∀ φ : Module.Dual k U, φ e' = 1 →
      (LinearMap.ker φ).map U.subtype ⊔ Submodule.span k {e} = U := by
    intro φ hφ
    apply le_antisymm
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 heU)
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    · intro y hy
      have hy' : (⟨y, hy⟩ : U) - φ ⟨y, hy⟩ • e' ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφ, smul_eq_mul, mul_one, sub_self]
      have : y = (((⟨y, hy⟩ : U) - φ ⟨y, hy⟩ • e' : U) : Fin 4 → k) + φ ⟨y, hy⟩ • e := by
        simp [e']
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, hy', rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)))
  let f1 : {φ : Module.Dual k U // φ e' = 1} →
      {W : Submodule k (Fin 4 → k) // e ∉ W ∧ W ⊔ Submodule.span k {e} = U} :=
    fun φ => ⟨(LinearMap.ker φ.1).map U.subtype, P1 φ.1 φ.2, P2 φ.1 φ.2⟩
  have hf1 : Function.Bijective f1 := by
    constructor
    · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
      have h' : (LinearMap.ker φ).map U.subtype = (LinearMap.ker ψ).map U.subtype :=
        congrArg Subtype.val h
      apply Subtype.ext
      ext y
      have hy : y - φ y • e' ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφ, smul_eq_mul, mul_one, sub_self]
      have h3 : ((y - φ y • e' : U) : Fin 4 → k) ∈ (LinearMap.ker ψ).map U.subtype :=
        h' ▸ ⟨_, hy, rfl⟩
      obtain ⟨z, hz, hze⟩ := h3
      have h4 : z = y - φ y • e' := Subtype.ext hze
      rw [SetLike.mem_coe, h4, LinearMap.mem_ker, map_sub, map_smul, hψ, smul_eq_mul, mul_one,
        sub_eq_zero] at hz
      exact hz.symm
    · rintro ⟨W, heW, hWU⟩
      have hWU' : W ≤ U := hWU ▸ le_sup_left
      let i : k →ₗ[k] U := LinearMap.toSpanSingleton k U e'
      have hi : Function.Injective i := smul_left_injective k hne'
      have hr : LinearMap.range i = Submodule.span k {e'} := (LinearMap.span_singleton_eq_range k U e').symm
      have hc : IsCompl (LinearMap.range i) (W.comap U.subtype) := by
        rw [hr]
        constructor
        · rw [disjoint_comm, Submodule.disjoint_span_singleton' hne']
          exact heW
        · rw [codisjoint_iff, eq_top_iff]
          rintro ⟨y, hy⟩ -
          have hy2 := hy
          rw [← hWU, Submodule.mem_sup] at hy2
          obtain ⟨w, hw, z, hz, hwz⟩ := hy2
          obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 hz
          have hwU : w ∈ U := hWU' hw
          have h5 : (⟨y, hy⟩ : U) = l • e' + ⟨w, hwU⟩ := Subtype.ext (by
            simp [e', ← hwz, add_comm])
          rw [h5]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
            (Submodule.mem_sup_right hw)
      let φ : Module.Dual k U := LinearMap.linearProjOfIsCompl _ i hi hc
      have hφ : φ e' = 1 := by
        have := LinearMap.linearProjOfIsCompl_apply_left (W.comap U.subtype) i hi hc 1
        simpa [i] using this
      refine ⟨⟨φ, hφ⟩, Subtype.ext ?_⟩
      show (LinearMap.ker φ).map U.subtype = W
      rw [LinearMap.ker_linearProjOfIsCompl, Submodule.map_comap_subtype, inf_eq_right.2 hWU']
  rw [← Nat.card_eq_of_bijective f1 hf1]
  obtain ⟨φ1, h1⟩ : ∃ φ : Module.Dual k U, φ e' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne' ((Module.forall_dual_apply_eq_zero_iff k e').1 hcon)
  let φ0 : Module.Dual k U := (φ1 e')⁻¹ • φ1
  have h0 : φ0 e' = 1 := by simp [φ0, h1]
  let ev : Module.Dual k U →ₗ[k] k := Module.Dual.eval k U e'
  have hev : ∀ φ, ev φ = φ e' := fun _ => rfl
  let f2 : LinearMap.ker ev → {φ : Module.Dual k U // φ e' = 1} := fun ψ =>
    ⟨ψ.1 + φ0, by
      have := LinearMap.mem_ker.1 ψ.2
      rw [hev] at this
      rw [LinearMap.add_apply, this, h0, zero_add]⟩
  have hf2 : Function.Bijective f2 := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    · rintro ⟨φ, hφ⟩
      refine ⟨⟨φ - φ0, ?_⟩, Subtype.ext (sub_add_cancel _ _)⟩
      rw [LinearMap.mem_ker, hev, LinearMap.sub_apply, hφ, h0, sub_self]
  rw [← Nat.card_eq_of_bijective f2 hf2]
  have hfin : Module.finrank k (LinearMap.ker ev) = Module.finrank k U - 1 := by
    have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨c • φ0, by rw [hev, LinearMap.smul_apply, h0, smul_eq_mul, mul_one]⟩
    have := LinearMap.finrank_range_add_finrank_ker ev
    rw [hrange, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq] at this
    omega
  rw [Module.natCard_eq_pow_finrank (K := k), hfin]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour

def signedTriangularPower (q i : ℕ) : ℤ := (-1) ^ i * (q : ℤ) ^ (i * (i - 1) / 2)

theorem coef_shift (q d : ℕ) (h1 : 1 ≤ d) (h4 : d ≤ 4) :
    ((q ^ (d - 1) : ℕ) : ℤ) * signedTriangularPower q (5 - d) = -((q : ℤ) ^ 3 * signedTriangularPower q (4 - d)) := by
  interval_cases d <;> simp [signedTriangularPower] <;> ring

variable {k : Type} [Field k] [Finite k]

instance subFinite : Finite (Submodule k (Fin 4 → k)) :=
  Finite.of_injective (fun W : Submodule k (Fin 4 → k) => (W : Set (Fin 4 → k))) SetLike.coe_injective

instance subFintype : Fintype (Submodule k (Fin 4 → k)) := Fintype.ofFinite _

def subspaceCoefficient (q : ℕ) (W : Submodule k (Fin 4 → k)) : ℤ :=
  if (Pi.single 0 1 : Fin 4 → k) ∈ W then signedTriangularPower q (4 - finrank k W) else 0

theorem finrank_sub_le (W : Submodule k (Fin 4 → k)) : finrank k W ≤ 4 := by
  simpa using Submodule.finrank_le W

theorem comb {A : Type} [AddCommGroup A] (h1 h2 : Submodule k (Fin 4 → k) → A)
    (hout : ∀ W : Submodule k (Fin 4 → k), (Pi.single 0 1 : Fin 4 → k) ∉ W →
      h1 W = h2 (W ⊔ Submodule.span k {Pi.single 0 1})) (q : ℕ) (hq : Nat.card k = q) :
    ∑ i ∈ range 5, signedTriangularPower q i • ∑ W ∈ univ.filter (fun W : Submodule k (Fin 4 → k) => finrank k W = 4 - i), h1 W =
      ∑ W, subspaceCoefficient q W • h1 W - (q : ℤ) ^ 3 • ∑ W, subspaceCoefficient q W • h2 W := by
  have stepA : ∑ i ∈ range 5, signedTriangularPower q i •
      ∑ W ∈ univ.filter (fun W : Submodule k (Fin 4 → k) => finrank k W = 4 - i), h1 W =
      ∑ W : Submodule k (Fin 4 → k), signedTriangularPower q (4 - finrank k W) • h1 W := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm' (s' := fun W : Submodule k (Fin 4 → k) => {4 - finrank k W}) (t' := Finset.univ)]
    · simp
    · intro i W
      have := finrank_sub_le W
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        and_true]
      omega
  have stepB : ∑ W : Submodule k (Fin 4 → k), signedTriangularPower q (4 - finrank k W) • h1 W =
      ∑ W, subspaceCoefficient q W • h1 W +
        ∑ W ∈ univ.filter (fun W : Submodule k (Fin 4 → k) => (Pi.single 0 1 : Fin 4 → k) ∉ W),
          signedTriangularPower q (4 - finrank k W) • h1 W := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : (Pi.single 0 1 : Fin 4 → k) ∈ W <;> simp [subspaceCoefficient, h]
  have stepC : ∑ W ∈ univ.filter (fun W : Submodule k (Fin 4 → k) => (Pi.single 0 1 : Fin 4 → k) ∉ W),
      signedTriangularPower q (4 - finrank k W) • h1 W = -((q : ℤ) ^ 3 • ∑ W, subspaceCoefficient q W • h2 W) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun W : Submodule k (Fin 4 → k) => W ⊔ Submodule.span k {(Pi.single 0 1 : Fin 4 → k)})
      (fun _ _ => Finset.mem_univ _), Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : (Pi.single 0 1 : Fin 4 → k) ∈ U
    · have hcard : ((univ.filter (fun W : Submodule k (Fin 4 → k) => (Pi.single 0 1 : Fin 4 → k) ∉ W)).filter
          (fun W => W ⊔ Submodule.span k {(Pi.single 0 1 : Fin 4 → k)} = U)).card = q ^ (finrank k U - 1) := by
        rw [← hq, ← card_fib U hU, Nat.card_eq_fintype_card]
        refine (Fintype.card_of_subtype _ fun W => ?_).symm
        simp [Finset.mem_filter]
      have hterm : ∀ W ∈ (univ.filter (fun W : Submodule k (Fin 4 → k) => (Pi.single 0 1 : Fin 4 → k) ∉ W)).filter
          (fun W => W ⊔ Submodule.span k {(Pi.single 0 1 : Fin 4 → k)} = U),
          signedTriangularPower q (4 - finrank k W) • h1 W = signedTriangularPower q (5 - finrank k U) • h2 U := by
        intro W hW
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
        have hf := finrank_of_fib hW.1 hW.2
        have hd := finrank_sub_le U
        rw [hout W hW.1, hW.2, show 4 - finrank k W = 5 - finrank k U by omega]
      have hpos : 1 ≤ finrank k U := by
        refine Nat.pos_of_ne_zero fun h => ?_
        have hb : U = ⊥ := Submodule.finrank_eq_zero.1 h
        rw [hb, Submodule.mem_bot] at hU
        exact e_ne hU
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, ← natCast_zsmul, smul_smul, coef_shift q _ hpos
        (finrank_sub_le U), subspaceCoefficient, if_pos hU, smul_smul, neg_smul]
    · rw [Finset.sum_eq_zero]
      · simp [subspaceCoefficient, hU]
      · intro W hW
        simp only [Finset.mem_filter] at hW
        exact absurd (hW.2 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hU
  rw [stepA, stepB, stepC, sub_eq_add_neg]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix Finset Module IsLocalRing
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

variable (O) in
abbrev Orb (ϖ : Fˣ) (i : ℕ) : Set (GL (Fin 4) F ⧸ integralGLFour O F) :=
  MulAction.orbit (integralGLFour O F) (QuotientGroup.mk (diagPrefix ϖ i))

theorem mem_orb_sig (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) {i : ℕ} (hi : i < 5) :
    sig O ϖ W ∈ Orb O ϖ i ↔ i = 4 - finrank (ResidueField O) W := by
  constructor
  · intro h
    obtain ⟨W', hW', e⟩ := orbit_sig ϖ hu hϖ (by omega) h
    have := sig_inj ϖ hu hϖ e
    subst this
    omega
  · rintro rfl
    exact sig_mem ϖ W

theorem e_mem_sig (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) :
    (Pi.single 0 1 : Fin 4 → F) ∈ CosetLattice O (sig O ϖ W) ↔ (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W := by
  have h : (Pi.single 0 1 : Fin 4 → F) = emb (Pi.single 0 1 : Fin 4 → O) := by rw [emb_single, map_one]
  rw [cosetLattice_sig ϖ hu hϖ, h, mem_pre_emb, red_single, map_one, one_smul]

theorem orb_smul (ϖ : Fˣ) (i : ℕ) {c : GL (Fin 4) F} (h : c ∈ integralGLFour O F) (y : GL (Fin 4) F ⧸ integralGLFour O F) :
    c • y ∈ Orb O ϖ i ↔ y ∈ Orb O ϖ i := by
  constructor
  · rintro ⟨⟨g, hg⟩, e⟩
    refine ⟨⟨c⁻¹ * g, mul_mem (inv_mem h) hg⟩, ?_⟩
    have e' : g • (QuotientGroup.mk (diagPrefix ϖ i) : GL (Fin 4) F ⧸ integralGLFour O F) = c • y := e
    show (c⁻¹ * g) • (QuotientGroup.mk (diagPrefix ϖ i) : GL (Fin 4) F ⧸ integralGLFour O F) = y
    rw [mul_smul, e', inv_smul_smul]
  · rintro ⟨⟨g, hg⟩, e⟩
    refine ⟨⟨c * g, mul_mem h hg⟩, ?_⟩
    have e' : g • (QuotientGroup.mk (diagPrefix ϖ i) : GL (Fin 4) F ⧸ integralGLFour O F) = y := e
    show (c * g) • (QuotientGroup.mk (diagPrefix ϖ i) : GL (Fin 4) F ⧸ integralGLFour O F) = c • y
    rw [mul_smul, e']

theorem smul_mem_cosetLattice (y : GL (Fin 4) F ⧸ integralGLFour O F) {c : F} (hc : c ∈ (algebraMap O F).range) {b : Fin 4 → F}
    (hb : b ∈ CosetLattice O y) : c • b ∈ CosetLattice O y := by
  show (y.out⁻¹).val *ᵥ (c • b) ∈ Lo O
  rw [Matrix.mulVec_smul]
  exact Lo_smul hc hb

theorem e_mem_smul {c : GL (Fin 4) F} (hK : c ∈ integralGLFour O F) (hP : c ∈ klingenParabolic F) (y : GL (Fin 4) F ⧸ integralGLFour O F) :
    (Pi.single 0 1 : Fin 4 → F) ∈ CosetLattice O (c • y) ↔ (Pi.single 0 1 : Fin 4 → F) ∈ CosetLattice O y := by
  obtain ⟨h1, h2⟩ := isIntegralMatrixFour_of_mem hK
  rw [mem_cosetLattice_smul, klingenParabolic_mulVec_single (inv_mem hP)]
  constructor
  · intro h
    have := smul_mem_cosetLattice y (h1 0 0) h
    rwa [smul_single', mul_one, mul_comm, klingenParabolic_inv_entry_mul_entry hP] at this
  · intro h
    have := smul_mem_cosetLattice y (h2 0 0) h
    rwa [smul_single'] at this

variable (O) in
def betaZeroFun (q : ℕ) (ϖ : Fˣ) (y : GL (Fin 4) F ⧸ integralGLFour O F) : ℤ :=
  ∑ i ∈ range 5, if y ∈ Orb O ϖ i ∧ (Pi.single 0 1 : Fin 4 → F) ∈ CosetLattice O y then signedTriangularPower q i else 0

theorem bfun_smul_of_mem_klingenParabolic (q : ℕ) (ϖ : Fˣ) {c : GL (Fin 4) F} (hK : c ∈ integralGLFour O F) (hP : c ∈ klingenParabolic F)
    (y : GL (Fin 4) F ⧸ integralGLFour O F) : betaZeroFun O q ϖ (c • y) = betaZeroFun O q ϖ y := by
  simp only [betaZeroFun, orb_smul ϖ _ hK, e_mem_smul hK hP]

section fin
variable [Finite (ResidueField O)]

theorem bfun_sig_eq_coefW (q : ℕ) (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ)
    (W : Submodule (ResidueField O) (Fin 4 → ResidueField O)) : betaZeroFun O q ϖ (sig O ϖ W) = subspaceCoefficient q W := by
  have h : ∀ i ∈ range 5, (if sig O ϖ W ∈ Orb O ϖ i ∧ (Pi.single 0 1 : Fin 4 → F) ∈ CosetLattice O (sig O ϖ W)
      then signedTriangularPower q i else 0) = if i = 4 - finrank (ResidueField O) W then subspaceCoefficient q W else 0 := by
    intro i hi
    rw [mem_orb_sig ϖ hu hϖ W (mem_range.1 hi), e_mem_sig ϖ hu hϖ, subspaceCoefficient]
    by_cases h1 : i = 4 - finrank (ResidueField O) W <;>
      by_cases h2 : (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W <;> simp [h1, h2]
  rw [betaZeroFun, Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos (mem_range.2 (by omega))]

theorem support_bfun_subset_range_sig (q : ℕ) (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) :
    Function.support (betaZeroFun O q ϖ) ⊆ Set.range (sig O ϖ) := by
  intro y hy
  by_contra hn
  apply hy
  refine Finset.sum_eq_zero fun i hi => if_neg ?_
  rintro ⟨h, -⟩
  obtain ⟨W, -, e⟩ := orbit_sig ϖ hu hϖ (by have := mem_range.1 hi; omega) h
  exact hn ⟨W, e.symm⟩

theorem finite_support_bfun (q : ℕ) (ϖ : Fˣ) {u : O} (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) :
    (Function.support (betaZeroFun O q ϖ)).Finite :=
  (Set.finite_range _).subset (support_bfun_subset_range_sig q ϖ hu hϖ)

end fin

variable (O) in
def betaZero (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite) : (GL (Fin 4) F ⧸ integralGLFour O F) →₀ ℤ :=
  Finsupp.ofSupportFinite _ hf

theorem betaZero_apply (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite)
    (y : GL (Fin 4) F ⧸ integralGLFour O F) : betaZero O q ϖ hf y = betaZeroFun O q ϖ y := rfl

theorem map_betaZero (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite) {c : GL (Fin 4) F}
    (hK : c ∈ integralGLFour O F) (hP : c ∈ klingenParabolic F) :
    Finsupp.mapDomain (fun z => c • z) (betaZero O q ϖ hf) = betaZero O q ϖ hf := by
  ext y
  have hy : y = c • (c⁻¹ • y) := (smul_inv_smul c y).symm
  conv_lhs => rw [hy]
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective c), betaZero_apply, betaZero_apply,
    bfun_smul_of_mem_klingenParabolic q ϖ (inv_mem hK) (inv_mem hP)]

variable (O) in
def ptP (x : GL (Fin 4) F ⧸ integralGLFour O F) : GL (Fin 4) F := (iwasawaX (O := O) x).choose

theorem ptP_mem_klingenParabolic (x : GL (Fin 4) F ⧸ integralGLFour O F) : ptP O x ∈ klingenParabolic F := (iwasawaX (O := O) x).choose_spec.1

theorem eq_mk_ptP (x : GL (Fin 4) F ⧸ integralGLFour O F) : x = QuotientGroup.mk (ptP O x) :=
  (iwasawaX (O := O) x).choose_spec.2

variable (O) in
def betaCosetFinsupp (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite) (x : GL (Fin 4) F ⧸ integralGLFour O F) :
    (GL (Fin 4) F ⧸ integralGLFour O F) →₀ ℤ :=
  Finsupp.mapDomain (fun z => ptP O x • z) (betaZero O q ϖ hf)

theorem beta_of (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite) {p : GL (Fin 4) F}
    (hp : p ∈ klingenParabolic F) : betaCosetFinsupp O q ϖ hf (QuotientGroup.mk p) = Finsupp.mapDomain (fun z => p • z) (betaZero O q ϖ hf) := by
  set P := ptP O (QuotientGroup.mk p : GL (Fin 4) F ⧸ integralGLFour O F) with hPdef
  have hP : P ∈ klingenParabolic F := ptP_mem_klingenParabolic _
  have hK : P⁻¹ * p ∈ integralGLFour O F := QuotientGroup.eq.1 (eq_mk_ptP (O := O) (QuotientGroup.mk p)).symm
  have hKP : P⁻¹ * p ∈ klingenParabolic F := mul_mem (inv_mem hP) hp
  have hcomp : (fun z : GL (Fin 4) F ⧸ integralGLFour O F => p • z) =
      (fun z => P • z) ∘ (fun z => (P⁻¹ * p) • z) := by
    funext z
    simp [mul_smul]
  rw [hcomp, Finsupp.mapDomain_comp, map_betaZero q ϖ hf hK hKP]
  rfl

theorem beta_smul (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite) {p : GL (Fin 4) F}
    (hp : p ∈ klingenParabolic F) (x y : GL (Fin 4) F ⧸ integralGLFour O F) :
    betaCosetFinsupp O q ϖ hf (p • x) (p • y) = betaCosetFinsupp O q ϖ hf x y := by
  set P := ptP O x with hPdef
  have hP : P ∈ klingenParabolic F := ptP_mem_klingenParabolic _
  have hx : x = QuotientGroup.mk P := eq_mk_ptP x
  have e1 : p • x = QuotientGroup.mk (p * P) := by
    rw [hx, MulAction.Quotient.smul_mk, smul_eq_mul]
  have e2 : p • y = (p * P) • (P⁻¹ • y) := by simp [mul_smul]
  have e3 : y = P • (P⁻¹ • y) := (smul_inv_smul P y).symm
  rw [e1, beta_of q ϖ hf (mul_mem hp hP), e2, Finsupp.mapDomain_apply_of_injective (MulAction.injective (p * P))]
  show _ = Finsupp.mapDomain (fun z => P • z) (betaZero O q ϖ hf) y
  conv_rhs => rw [e3]
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective P)]

theorem sum_beta {A : Type} [AddCommGroup A] (q : ℕ) (ϖ : Fˣ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite)
    {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F) (H : (GL (Fin 4) F ⧸ integralGLFour O F) → ℤ → A) :
    (betaCosetFinsupp O q ϖ hf (QuotientGroup.mk p)).sum H = (betaZero O q ϖ hf).sum fun z c => H (p • z) c := by
  rw [beta_of q ϖ hf hp, Finsupp.sum_mapDomain_index_inj (MulAction.injective p)]

theorem sum_betaZero [Finite (ResidueField O)] {A : Type} [AddCommGroup A] (q : ℕ) (ϖ : Fˣ) {u : O}
    (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite)
    (H : (GL (Fin 4) F ⧸ integralGLFour O F) → ℤ → A) (hH : ∀ z, H z 0 = 0) :
    (betaZero O q ϖ hf).sum H = ∑ W, H (sig O ϖ W) (subspaceCoefficient q W) := by
  have hs : (betaZero O q ϖ hf).support ⊆ univ.image (sig O ϖ) := by
    intro y hy
    have : y ∈ Function.support (betaZeroFun O q ϖ) := Finsupp.mem_support_iff.1 hy
    obtain ⟨W, rfl⟩ := support_bfun_subset_range_sig q ϖ hu hϖ this
    exact mem_image_of_mem _ (mem_univ _)
  rw [Finsupp.sum_of_support_subset _ hs H fun i _ => hH i,
    Finset.sum_image fun a _ b _ h => sig_inj ϖ hu hϖ h]
  exact Finset.sum_congr rfl fun W _ => by rw [betaZero_apply, bfun_sig_eq_coefW q ϖ hu hϖ]

theorem hecke_eq [Finite (ResidueField O)] {A : Type} [AddCommGroup A] (ϖ : Fˣ) {u : O} (hu : Irreducible u)
    (hϖ : algebraMap O F u = ϖ) (p : GL (Fin 4) F) {i : ℕ} (hi : i < 5)
    (Fn : (GL (Fin 4) F ⧸ integralGLFour O F) → A) :
    heckeI (integralGLFour O F) ϖ i Fn (QuotientGroup.mk p) =
      ∑ W ∈ univ.filter (fun W : Submodule (ResidueField O) (Fin 4 → ResidueField O) =>
        finrank (ResidueField O) W = 4 - i), Fn (p • sig O ϖ W) := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (integralGLFour O F) p
  have hcK : (c : GL (Fin 4) F) ∈ integralGLFour O F := c.2
  have hbij : Set.BijOn (fun W => (c : GL (Fin 4) F)⁻¹ • sig O ϖ W)
      (↑(univ.filter (fun W : Submodule (ResidueField O) (Fin 4 → ResidueField O) =>
        finrank (ResidueField O) W = 4 - i))) (Orb O ϖ i) := by
    refine ⟨fun W hW => ?_, fun W _ W' _ h => ?_, fun z hz => ?_⟩
    · have hW' : finrank (ResidueField O) W = 4 - i := by simpa using hW
      rw [orb_smul ϖ i (inv_mem hcK), mem_orb_sig ϖ hu hϖ W hi]
      omega
    · exact sig_inj ϖ hu hϖ (MulAction.injective _ h)
    · obtain ⟨W, hW, e⟩ := orbit_sig ϖ hu hϖ (by omega) ((orb_smul ϖ i hcK z).2 hz)
      refine ⟨W, by simpa using hW, ?_⟩
      show (c : GL (Fin 4) F)⁻¹ • sig O ϖ W = z
      rw [← e, inv_smul_smul]
  have hev : ∀ W ∈ ((univ.filter (fun W : Submodule (ResidueField O) (Fin 4 → ResidueField O) =>
      finrank (ResidueField O) W = 4 - i) : Finset _) : Set _), Fn (p • sig O ϖ W) =
      Fn (QuotientGroup.mk (Quotient.out (QuotientGroup.mk p : GL (Fin 4) F ⧸ integralGLFour O F) *
        Quotient.out ((c : GL (Fin 4) F)⁻¹ • sig O ϖ W))) := by
    intro W _
    congr 1
    have h1 : (QuotientGroup.mk (p * (c : GL (Fin 4) F) * Quotient.out ((c : GL (Fin 4) F)⁻¹ • sig O ϖ W)) :
        GL (Fin 4) F ⧸ integralGLFour O F) = (p * (c : GL (Fin 4) F)) • ((c : GL (Fin 4) F)⁻¹ • sig O ϖ W) := by
      conv_rhs => rw [← QuotientGroup.out_eq' ((c : GL (Fin 4) F)⁻¹ • sig O ϖ W)]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    have h2 : Quotient.out (QuotientGroup.mk p : GL (Fin 4) F ⧸ integralGLFour O F) = p * (c : GL (Fin 4) F) := hc
    rw [h2, h1, mul_smul, smul_inv_smul]
  rw [heckeI, ← finsum_mem_eq_of_bijOn _ hbij hev, finsum_mem_coe_finset]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour
end
end
section
open Matrix Finset Module IsLocalRing
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeIwasawaGLFour
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

theorem diagPrefix_one_mem_klingenParabolic (ϖ : Fˣ) : diagPrefix ϖ 1 ∈ klingenParabolic F := mem_klingen_of_mulVec_single (c := (ϖ : F)) (by
  funext j
  rw [diagPrefix_mulVec]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [if_neg (by intro h; apply hj; ext; simp at h ⊢; omega), one_mul, Pi.single_eq_of_ne hj,
      Pi.single_eq_of_ne hj])

theorem sum_beta_smul [Finite (ResidueField O)] {A : Type} [AddCommGroup A] (q : ℕ) (ϖ : Fˣ) {u : O}
    (hu : Irreducible u) (hϖ : algebraMap O F u = ϖ) (hf : (Function.support (betaZeroFun O q ϖ)).Finite)
    {p : GL (Fin 4) F} (hp : p ∈ klingenParabolic F) (g : (GL (Fin 4) F ⧸ integralGLFour O F) → A) :
    (betaCosetFinsupp O q ϖ hf (QuotientGroup.mk p)).sum (fun z c => c • g z) =
      ∑ W, subspaceCoefficient q W • g (p • sig O ϖ W) := by
  rw [sum_beta q ϖ hf hp, sum_betaZero q ϖ hu hϖ hf (fun z c => c • g (p • z)) (fun _ => zero_smul _ _)]

end ArithmeticGroupCohomology.LatticeIwasawaGLFour

namespace ArithmeticGroupCohomology
open LatticeIwasawaGLFour

theorem localLatticeIdentityGLFour : LocalLatticeIdentityGLFour₂ := by
  unfold LocalLatticeIdentityGLFour₂
  rintro F O _ _ _ _ _ _ ϖ q ⟨u, hu, hϖ⟩ hc hq
  have hcard : Nat.card (ResidueField O) = q := hc
  haveI : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (by omega)
  have hr : (ϖ : F) ∈ (algebraMap O F).range := ⟨u, hϖ⟩
  have hf := finite_support_bfun (O := O) q ϖ hu hϖ
  refine ⟨vmap O ϖ hr, betaCosetFinsupp O q ϖ hf, vertexMap_one ϖ hr, fun p hp x => vmap_klingenParabolic_smul ϖ hr hp x,
    fun p hp x y => beta_smul q ϖ hf hp x y, ?_⟩
  intro A _ f x
  obtain ⟨P, hP, rfl⟩ := iwasawaX (O := O) x
  have hone : (QuotientGroup.mk P : GL (Fin 4) F ⧸ integralGLFour O F) = P • QuotientGroup.mk 1 := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have hv : vmap O ϖ hr (QuotientGroup.mk P) = QuotientGroup.mk (P * (diagPrefix ϖ 1)⁻¹) := by
    rw [hone, vmap_klingenParabolic_smul ϖ hr hP, vertexMap_one ϖ hr, MulAction.Quotient.smul_mk, smul_eq_mul]
  have hPt : P * (diagPrefix ϖ 1)⁻¹ ∈ klingenParabolic F := mul_mem hP (inv_mem (diagPrefix_one_mem_klingenParabolic ϖ))
  refine ⟨?_, ?_⟩
  · rw [hv, sum_beta_smul q ϖ hu hϖ hf hPt, sum_beta_smul q ϖ hu hϖ hf hP]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases he : (Pi.single 0 1 : Fin 4 → ResidueField O) ∈ W
    · rw [vmap_klingenParabolic_smul ϖ hr hP, vmap_sig_of_single_mem ϖ hu hϖ hr he, mul_smul]
    · simp [subspaceCoefficient, he]
  · have hout : ∀ W : Submodule (ResidueField O) (Fin 4 → ResidueField O),
        (Pi.single 0 1 : Fin 4 → ResidueField O) ∉ W →
        f (vmap O ϖ hr (P • sig O ϖ W)) =
          f (P • sig O ϖ (W ⊔ Submodule.span (ResidueField O) {Pi.single 0 1})) := by
      intro W he
      rw [vmap_klingenParabolic_smul ϖ hr hP, vmap_sig_of_single_not_mem ϖ hu hϖ hr he]
    have hcomb := comb (fun W => f (vmap O ϖ hr (P • sig O ϖ W))) (fun W => f (P • sig O ϖ W)) hout q hcard
    rw [sum_beta_smul q ϖ hu hϖ hf hP, sum_beta_smul q ϖ hu hϖ hf hP]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hcomb
    rw [hecke_eq ϖ hu hϖ P (mem_range.1 hi)]
    rfl

end ArithmeticGroupCohomology
end
end
