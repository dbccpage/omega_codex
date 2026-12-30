import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.MeanValue
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.DworkRobba
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem mem_regular {x : Fin d → F} {b : F} :
    b ∈ regular x ↔ ∀ z : Point F, (∀ i, x i ∈ z.ring) → b ∈ z.ring := by
  simp_rw [← SetLike.mem_coe (x := x _), ← Set.range_subset_iff]
  exact Point.isIntegral_iff (Set.finite_range x)

theorem gauss_algebraMap {x : Fin d → F} {w : AbsoluteValue F ℝ} (hw : IsGauss v x w) (c : Qbar) :
    w (algebraMap Qbar F c) = v c := by
  have h : ∀ α, v ((MvPolynomial.C c : MvPolynomial (Fin d) Qbar).coeff α) ≤ v c := fun α => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp
  rw [← MvPolynomial.aeval_C x, hw.apply_aeval]
  exact le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 h⟩ 0 (by simp))

theorem hasRadius_mono {C : Coordinates F d} {w : F → ℝ} (hw : ∀ f, 0 ≤ w f) {r r' : ℝ} {b : F}
    (h : HasRadius C w r b) (h₀ : 0 ≤ r') (hr : r' ≤ r) : HasRadius C w r' b :=
  h.imp fun _ hM α => le_trans (by have := hw (taylorCoeff C α b); gcongr) (hM α)

theorem adjoin_sub (x : Fin d → F) (a : Fin d → Qbar) :
    IntermediateField.adjoin Qbar (Set.range fun i => x i - algebraMap Qbar F (a i)) =
      IntermediateField.adjoin Qbar (Set.range x) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro _ ⟨i, rfl⟩
  · exact sub_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (algebraMap_mem _ _)
  · rw [← sub_add_cancel (x i) (algebraMap Qbar F (a i))]
    exact add_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (algebraMap_mem _ _)

def translate (C : Coordinates F d) (a : Fin d → Qbar) : Coordinates F d where
  x i := C.x i - algebraMap Qbar F (a i)
  D := C.D
  isAlgebraic := by rw [adjoin_sub]; exact C.isAlgebraic
  D_x i j := by simp [C.D_x]

variable (C : Coordinates F d) {Z : IntermediateField Qbar F}

theorem translate_mem (hx : ∀ i, C.x i ∈ Z) (a : Fin d → Qbar) (i : Fin d) : (translate C a).x i ∈ Z :=
  sub_mem (hx i) (algebraMap_mem _ _)

theorem translate_mem_ring (a : Fin d → Qbar) (z : Point F) (i : Fin d) :
    (translate C a).x i ∈ z.ring ↔ C.x i ∈ z.ring :=
  ⟨fun h => by simpa [translate] using add_mem h (z.algebraMap_mem (a i)),
    fun h => sub_mem h (z.algebraMap_mem _)⟩

theorem value_translate (a : Fin d → Qbar) {z : Point F} {i : Fin d} (h : C.x i ∈ z.ring) :
    z ((translate C a).x i) = z (C.x i) - a i := by
  simp [translate, z.value_sub h (z.algebraMap_mem _)]

theorem inPolydisc_translate {z : Point F} (h : ∀ i, C.x i ∈ z.ring) :
    InPolydisc v (translate C fun i => z (C.x i)).x 1 z := fun i =>
  ⟨(translate_mem_ring C _ z i).2 (h i), by simp [value_translate C _ (h i)]⟩

@[simp] theorem regular_translate (a : Fin d → Qbar) : regular (translate C a).x = regular C.x := by
  ext b
  simp only [mem_regular, translate_mem_ring]

theorem essFiniteType (h : Z.FG) : Algebra.EssFiniteType Qbar Z :=
  IntermediateField.essFiniteType_iff.2 h

variable (hx : ∀ i, C.x i ∈ Z)

include hx in
theorem isAlgebraic : Algebra.IsAlgebraic Z F :=
  ⟨fun f => (C.isAlgebraic.1 f).tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin Qbar (Set.range C.x)).toSubalgebra) (B := Z.toSubalgebra)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hx))⟩

def restrict : Coordinates Z d where
  x i := ⟨C.x i, hx i⟩
  D i := Derivation.mk'
    { toFun := fun b => ⟨C.D i b, C.D_mem hx i b.2⟩
      map_add' := fun a b => Subtype.ext (map_add (C.D i) a.1 b.1)
      map_smul' := fun c b => Subtype.ext ((C.D i).map_smul c b.1) }
    fun a b => Subtype.ext ((C.D i).leibniz a.1 b.1)
  isAlgebraic := (IsTranscendenceBasis.of_comp (x := fun i => (⟨C.x i, hx i⟩ : Z)) Z.val
    Subtype.val_injective C.isTranscendenceBasis).isAlgebraic_field
  D_x i j := Subtype.ext ((C.D_x i j).trans (by split_ifs <;> rfl))

@[simp] theorem coe_restrict_x (i : Fin d) : ((restrict C hx).x i : F) = C.x i := rfl

@[simp] theorem coe_restrict_D (i : Fin d) (b : Z) : ((restrict C hx).D i b : F) = C.D i b := rfl

@[simp] theorem coe_jacobian (y : Fin d → Z) :
    ((restrict C hx).jacobian y : F) = C.jacobian fun i => y i :=
  (algebraMap Z F).map_det _

@[simp] theorem coe_taylorCoeff (α : Fin d →₀ ℕ) (b : Z) :
    (taylorCoeff (restrict C hx) α b : Z) = taylorCoeff C α b :=
  (taylorCoeff_map (restrict C hx) C Z.val (fun _ => rfl) α b).symm

theorem mem_regular_restrict {b : Z} : b ∈ regular (restrict C hx).x ↔ b.1 ∈ regular C.x := by
  rw [mem_regular, mem_regular, (Point.comap_surjective Z.val).forall]
  rfl

theorem image_monomials (j : ℕ) :
    Z.val '' (insert 1 (Set.range (restrict C hx).x) ^ j) = insert 1 (Set.range C.x) ^ j := by
  rw [Set.image_pow, Set.image_insert_eq, ← Set.range_comp]
  rfl

theorem dominated_restrict {b : Z} {j : ℕ} {c : ℝ} :
    Dominated v (insert 1 (Set.range (restrict C hx).x) ^ j) c b ↔
      Dominated v (insert 1 (Set.range C.x) ^ j) c b.1 := by
  rw [← dominated_comap_iff Z.val, image_monomials]
  rfl

theorem mem_degreeLE_iff {x : Fin d → F} {b : F} {j : ℕ} (hv : IsNonarchimedean v) :
    b ∈ degreeLE x j ↔ ∃ c, Dominated v (insert 1 (Set.range x) ^ j) c b := by
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => h.mem_sections trivial⟩
  have hf : ∀ j, (insert 1 (Set.range x) ^ j).Finite := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; exact ih.mul ((Set.finite_range x).insert 1)
  obtain ⟨n, -, hn⟩ := exists_dominated (hf j) (Set.insert_nonempty _ _).pow h
  exact ⟨_, (hn v).1 hv⟩

theorem mem_degreeLE_restrict {b : Z} {j : ℕ} :
    b ∈ degreeLE (restrict C hx).x j ↔ b.1 ∈ degreeLE C.x j := by
  have hv := Place.isNonarchimedean (w := (some ⟨2, Nat.prime_two⟩, 1)) (Option.some_ne_none _)
  simp only [mem_degreeLE_iff hv, dominated_restrict]

theorem inPolydisc_restrict {z : Point F} {R : ℝ} :
    InPolydisc v (restrict C hx).x R (z.comap Z.val) ↔ InPolydisc v C.x R z := by
  simp [InPolydisc]

theorem exists_isGauss_extend {w : AbsoluteValue Z ℝ} (hw : IsGauss v (restrict C hx).x w) :
    ∃ w', IsGauss v C.x w' ∧ ∀ b : Z, w' b = w b :=
  haveI := isAlgebraic C hx
  hw.exists_extend F

theorem gaussLE_restrict {b : Z} {c : ℝ} : GaussLE v (restrict C hx).x c b ↔ GaussLE v C.x c b.1 := by
  refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · refine h (w.comp (algebraMap Z F).injective) ⟨fun a b => hw.isNonarchimedean a.1 b.1, fun Q => ?_⟩
    rw [← hw.apply_aeval]
    exact congrArg w (MvPolynomial.comp_aeval_apply _ Z.val Q)
  · obtain ⟨w', hw', e⟩ := exists_isGauss_extend C hx hw
    exact e b ▸ h w' hw'

theorem mem_integers_restrict (hv : IsAbove v ℓ) {b : Z} :
    b ∈ integers v (restrict C hx).x ↔ b.1 ∈ integers v C.x := by
  rw [mem_integers_iff _ hv, mem_integers_iff _ hv, mem_regular_restrict, gaussLE_restrict]

theorem hasRadius_restrict {r : ℝ} (h : ∀ w, IsGauss v C.x w → ∀ b ∈ Z, HasRadius C w r b)
    (w : AbsoluteValue Z ℝ) (hw : IsGauss v (restrict C hx).x w) (b : Z) :
    HasRadius (restrict C hx) w r b := by
  obtain ⟨w', hw', e⟩ := exists_isGauss_extend C hx hw
  simpa only [HasRadius, ← e, coe_taylorCoeff] using h w' hw' b b.2

theorem hasRadius_comap {r : ℝ} {z : Point F} {b : Z} :
    HasRadius (restrict C hx) (v ∘ z.comap Z.val) r b ↔ HasRadius C (v ∘ z) r b.1 := by
  simp [HasRadius]

theorem exists_radius_level {p : ℕ} [Fact p.Prime] (A : PeriodMap p F) (hX : ∀ i, C.x i ∈ A.X) :
    ∃ c > 0, c ≤ 1 ∧ ∃ κ : ℕ, ∀ v, IsAbove v p → ∀ (a : Fin d → Qbar) (R : ℝ), 1 ≤ R → (∀ i, v (a i) ≤ R) →
      ∀ Z : IntermediateField Qbar F, Z.FG → ∀ᶠ n : ℕ in atTop, ∀ w, IsGauss v (translate C a).x w →
        ∀ b ∈ Z ⊔ A.level n, HasRadius C w (c / R ^ κ / p ^ n) b := by
  obtain ⟨c, hc, κ, h⟩ := exists_radius C p (A.level_fg 4)
  refine ⟨min c 1, by positivity, min_le_right _ _, κ, fun v hv a R hR ha Z hZ => ?_⟩
  obtain ⟨c', hc', κ', h'⟩ := exists_radius C p hZ
  have hp : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have hlim : Tendsto (fun n : ℕ => min c 1 / R ^ κ / p ^ n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
  filter_upwards [hlim.eventually_le_const (show 0 < c' / R ^ κ' by positivity)] with n hn w hw
  rw [sup_comm]
  refine hasRadius_sup C hw.isNonarchimedean (by positivity) (fun i => A.le_level n (hX i)) ?_
    fun b hb => hasRadius_mono w.nonneg (h' v hv a R hR ha w hw b hb) (by positivity) hn
  refine hasRadius_level A C hX hw.isNonarchimedean ?_ (by positivity) (fun b hb => ?_) n
  · rw [← hv.apply_eq, ← gauss_algebraMap hw, map_natCast (algebraMap Qbar F)]
  · exact hasRadius_mono w.nonneg (h v hv a R hR ha w hw b hb) (by positivity)
      (by gcongr; exact min_le_left _ _)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
