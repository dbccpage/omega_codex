import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Module Filter Topology IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_semilinear_coordinates {R L C : Type} [Field R] [Field L] [Field C] [Algebra R L] [Algebra L C] [Algebra R C] [IsScalarTower R L C] [FiniteDimensional R L] {s : Set C} (h : s.Finite) : FiniteDimensional R ((Submodule.span L s).restrictScalars R) ∧
    ∃ (n : ℕ) (w : Fin n → C) (φ : Fin n → C →ₗ[R] C), (∀ x ∈ Submodule.span L s, x = ∑ i, w i * φ i x) ∧ ∀ i x, (∃ a, algebraMap L C a = φ i x) ∧ ∀ a, φ i (algebraMap L C a * x) = algebraMap L C a * φ i x := by
  have := FiniteDimensional.span_of_finite L h
  let b := finBasis L (Submodule.span L s)
  choose φ hφ using fun i => (b.coord i).exists_extend
  have fd : Module.Finite R (Submodule.span L s) := .trans L _
  refine ⟨fd, _, (b ·), fun i => (Algebra.linearMap L C ∘ₗ φ i).restrictScalars R, fun x m => ?_, fun i x => ⟨⟨_, rfl⟩, fun a => by simp [← Algebra.smul_def]⟩⟩
  refine (congrArg Subtype.val (b.sum_repr ⟨x, m⟩).symm).trans ((Submodule.coe_sum ..).trans (Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans ((mul_comm _ _).trans ?_)))
  exact congrArg (_ * algebraMap L C ·) (LinearMap.congr_fun (hφ i) ⟨x, m⟩).symm
theorem k1_fg {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g n P) {O : Subgroup P} (o : IsOpen (O : Set P)) :
    ∃ T : Finset O, ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ y ∈ T, y ∈ D) → ∀ y, y ∈ D := by
  classical
  let G := Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (.ofAdd 1))
  have : Group.FG G := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, rfl, Set.toFinite _⟩)
  have := O.quotient_finite_of_isOpen o
  have : O.FiniteIndex := O.finiteIndex_of_finite_quotient
  obtain ⟨T, e⟩ := (Subgroup.fg_of_index_ne_zero (O.subgroupOf G)).1
  let f : O.subgroupOf G →* O := (G.subtype.comp (Subgroup.subtype _)).codRestrict O fun x => x.2
  have d : Dense (G : Set P) := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S G.topologicalClosure G.isClosed_topologicalClosure (fun i => subset_closure (Subgroup.subset_closure (by simp))) (fun i => subset_closure (Subgroup.subset_closure (by simp)))
    fun i => subset_closure (Subgroup.subset_closure (.inr ⟨i, rfl⟩))
  exact ⟨T.image f, fun D c h y => c.closure_subset_iff.2 (fun x m => (e.ge.trans ((Subgroup.closure_le (D.comap f)).2 fun z w => h _ (Finset.mem_image_of_mem f w))) (Subgroup.mem_top ⟨⟨x, m⟩, x.2⟩)) (d.preimage o.isOpenMap_subtype_val y)⟩
section
variable {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] (ψ : O →* ℂ_[p]) (d : O)
def k1k (y : O) : ψ.ker := ⟨y * d * y⁻¹ * d⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ _), ← map_mul, mul_assoc, ← map_mul]; simp⟩
variable {ψ}
theorem commutator_comp_mem_crossedHoms {N l} (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p N) (l4 : ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) : l ∘ k1k ψ d ∈ ContinuousTwistedCocycles ψ ∧ ∀ x : ψ.ker, l (k1k ψ d x) = (1 - ψ d) * l x := by
  refine ⟨Submodule.subset_span ⟨h.1.comp (Continuous.subtype_mk (by fun_prop) _), fun u v => ?_⟩, fun x => ?_⟩
  · simp only [Function.comp_apply]
    rw [← l4, add_comm, ← h.2.1]
    exact congrArg l (Subtype.ext (by simp [k1k, mul_assoc]))
  have := h.2.1 (k1k ψ d x) (MulAut.conjNormal d x)
  rw [l4, show k1k ψ d x * MulAut.conjNormal d x = x from Subtype.ext (by simp [k1k, mul_assoc])] at this
  linear_combination -this
omit [IsTopologicalGroup O] in
theorem crossedHom_restrict_ker_equivariant {c} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ (↑) ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set ψ.ker) ∧ ∀ (d : O) (x : ψ.ker), c (MulAut.conjNormal d x).1 = ψ d * c x :=
  ⟨⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun x y => ((continuous_and_cocycle_of_mem_Zc₂ m).2 x y).trans (by rw [show ψ x = 1 from x.2, one_mul]; rfl), by simp⟩, fun d x => by
    have := (continuous_and_cocycle_of_mem_Zc₂ m).2 (MulAut.conjNormal d x).1 d
    rw [show ψ _ = 1 from (MulAut.conjNormal d x).2, one_mul, show (MulAut.conjNormal d x).1 * d = d * x by simp, (continuous_and_cocycle_of_mem_Zc₂ m).2, add_comm] at this
    exact (add_right_cancel this).symm⟩
omit [IsTopologicalGroup O]
variable {T : Finset O} (gn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ y ∈ T, y ∈ D) → ∀ y, y ∈ D) {L : IntermediateField ℚ_[p] ℂ_[p]} (v : ∀ y, ψ y ∈ L) {f : O → ℂ_[p]} (m : f ∈ ContinuousTwistedCocycles ψ)
include gn v m
theorem k1_in (W : Submodule L ℂ_[p]) (c : IsClosed (W : Set ℂ_[p])) (h : ∀ y ∈ T, f y ∈ W) (y) : f y ∈ W := by
  have z : f 1 = 0 := by simpa using (continuous_and_cocycle_of_mem_Zc₂ m).2 1 1
  refine gn ⟨⟨⟨{y | f y ∈ W}, fun {a b} s t => show f _ ∈ W from (continuous_and_cocycle_of_mem_Zc₂ m).2 a b ▸ add_mem s (W.smul_mem ⟨_, v a⟩ t)⟩, show f _ ∈ W from z ▸ zero_mem _⟩, fun {a} s => ?_⟩ (c.preimage (continuous_and_cocycle_of_mem_Zc₂ m).1) h y
  have := (continuous_and_cocycle_of_mem_Zc₂ m).2 a⁻¹ a
  rw [inv_mul_cancel, z] at this
  exact show f _ ∈ W from eq_neg_of_add_eq_zero_left this.symm ▸ neg_mem (W.smul_mem ⟨_, v _⟩ s)
theorem crossedHom_mem_span_rational_values [FiniteDimensional ℚ_[p] L] : f ∈ Submodule.span ℂ_[p] {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∀ y, c y ∈ L ∧ (f y = 0 → c y = 0)} := by
  obtain ⟨fd, n, b, φ, h1, h2⟩ := exists_semilinear_coordinates (R := ℚ_[p]) (L := L) (T.finite_toSet.image f)
  have w := k1_in gn v m _ (Submodule.closed_of_finiteDimensional ((Submodule.span L (f '' T)).restrictScalars ℚ_[p])) fun y o => Submodule.subset_span ⟨y, o, rfl⟩
  refine Set.mem_of_eq_of_mem (funext fun y => (h1 _ (w y)).trans (Finset.sum_apply y _ fun i => b i • φ i ∘ f).symm) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.subset_span
    ⟨((φ i).domRestrict ((Submodule.span L (f '' T)).restrictScalars ℚ_[p])).continuous_of_finiteDimensional.comp ((continuous_and_cocycle_of_mem_Zc₂ m).1.subtype_mk w), fun x y => ?_⟩, fun y => ⟨(h2 i _).1.elim fun a o => Set.mem_of_eq_of_mem o.symm a.2, fun o => by simp [o]⟩⟩))
  exact (congrArg (φ i) ((continuous_and_cocycle_of_mem_Zc₂ m).2 x y)).trans ((map_add ..).trans (congrArg _ ((h2 i _).2 ⟨_, v x⟩)))
end
section
variable {F : Type} [Field F] {ζ : ℕ → F} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) {m : ℕ}
include z
theorem k1_z {a : ℤ_[p]} {n : ℕ} : ζ m ^ a.appr m = ζ m ^ n ↔ PadicInt.toZModPow m a = n := AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq (z m) (pow_ne_zero _ hp.1.ne_zero)
theorem exists_kummer_exponent_of_fixed [IsAlgClosed F] (c : ∀ m, ζ (m + 1) ^ p = ζ m) (γ : F →+* F) (h : ∀ m, γ (ζ m) = ζ m) {x} (x0 : x ≠ 0) (e : γ x = x) : ∃ a : ℤ_[p], ∀ m y, y ^ p ^ m = x → γ y = ζ m ^ a.appr m * y := by
  have n0 : ∀ m, NeZero (p ^ m) := fun m => ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have y0 : ∀ {m y}, y ^ p ^ m = x → y ≠ 0 := fun o q => x0 (by rw [← o, q, zero_pow (n0 _).1])
  have al : ∀ m y y' w, y ^ p ^ m = x → y' ^ p ^ m = x → γ y = w * y → γ y' = w * y' := fun m y y' w a b q => by
    obtain ⟨i, -, o⟩ := (z m).eq_pow_of_pow_eq_one (ξ := y' / y) (by rw [div_pow, a, b, div_self x0])
    rw [← div_mul_cancel₀ y' (y0 a), ← o, map_mul, map_pow, h, q, mul_left_comm]
  have cl : ∀ m (S : Set (ZMod (p ^ m))), IsClosed (PadicInt.toZModPow m ⁻¹' S) := fun m S => ((IsLocallyConstant.iff_eventually_eq _).2 fun a => mem_of_superset (Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-m : ℤ))) fun b o =>
    (RingHom.sub_mem_ker_iff _).1 ((PadicInt.ker_toZModPow m).ge ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 o)))) Sᶜ |>.isClosed_compl |> (compl_compl (_ ⁻¹' S) ▸ ·)
  obtain ⟨a, q⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => PadicInt.toZModPow m ⁻¹' {t | ∀ y, y ^ p ^ m = x → γ y = ζ m ^ t.val * y}) (fun m a o y q => by
      obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp.1.pos
      rw [map_pow, o w (by rwa [pow_succ', pow_mul]), mul_pow, pow_right_comm, c]
      congr 1
      rw [AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq (z m) (n0 _).1, ZMod.natCast_val, ZMod.natCast_zmod_val, PadicInt.cast_toZModPow _ _ m.le_succ]) (fun m => by
      obtain ⟨y, o⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.1.pos m)
      obtain ⟨i, l, q⟩ := (z m).eq_pow_of_pow_eq_one (ξ := γ y / y) (by rw [div_pow, ← map_pow, o, e, div_self x0])
      exact ⟨i, fun y' w => al m y y' _ o w (by rw [map_natCast, ZMod.val_natCast_of_lt l, q, div_mul_cancel₀ _ (y0 o)])⟩) (cl _ _).isCompact fun m => cl _ _
  exact ⟨a, fun m y o => (Set.mem_iInter.1 q m y o).trans (by rw [(k1_z z).2 (ZMod.natCast_zmod_val _).symm])⟩
theorem exists_continuous_kummer_character₂ [IsAlgClosed F] [Algebra ℚ_[p] F] (c : ∀ m, ζ (m + 1) ^ p = ζ m) (γ : F ≃ₐ[ℚ_[p]] F) (h : ∀ m, γ (ζ m) = ζ m) : ∃ κ : ℚ_[p] → ℤ_[p], ContinuousAt κ 1 ∧ (∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y) ∧
    ∀ x ≠ 0, ∀ m y, y ^ p ^ m = algebraMap _ _ x → γ y = ζ m ^ (κ x).appr m * y := by
  choose! κ hκ using fun (x : ℚ_[p]) (o : x ≠ 0) => exists_kummer_exponent_of_fixed z c γ.toRingEquiv.toRingHom h ((map_ne_zero _).2 o) (γ.commutes x)
  replace hκ : ∀ x ≠ 0, ∀ m y, y ^ p ^ m = algebraMap _ _ x → γ y = ζ m ^ (κ x).appr m * y := hκ
  have rt : ∀ (m : ℕ) (y : ℚ_[p]), y ≠ 0 → ‖κ (y ^ p ^ m)‖ ≤ (p : ℝ) ^ (-m : ℤ) := fun m y o => by
    have := hκ _ (pow_ne_zero _ o) m _ (map_pow _ y _).symm
    rw [γ.commutes, right_eq_mul₀ ((map_ne_zero _).2 o), ← pow_zero (ζ m), k1_z z, Nat.cast_zero] at this
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 ((PadicInt.ker_toZModPow m).le this)
  have mu : ∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y := fun x a y b => PadicInt.ext_of_toZModPow.1 fun m => by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap _ F x) (pow_pos hp.1.pos m)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap _ F y) (pow_pos hp.1.pos m)
    have e : (u * w) ^ p ^ m = algebraMap _ _ (x * y) := by rw [mul_pow, hu, hw, map_mul]
    have := hκ _ (mul_ne_zero a b) m _ e
    rw [map_mul, hκ x a m u hu, hκ y b m w hw, mul_mul_mul_comm, ← pow_add, mul_left_inj' (ne_zero_pow (pow_ne_zero _ hp.1.ne_zero) (e.trans_ne ((map_ne_zero _).2 (mul_ne_zero a b)))), eq_comm, k1_z z] at this
    rw [this, map_add, Nat.cast_add]; rfl
  refine ⟨κ, Metric.tendsto_nhds.2 fun ε e => ?_, mu, hκ⟩
  obtain ⟨m, l⟩ := PadicInt.exists_pow_neg_lt p e
  have := (hasStrictDerivAt_pow (p ^ m) (1 : ℚ_[p])).map_nhds_eq (by simp [hp.1.ne_zero])
  rw [one_pow] at this
  rw [show κ 1 = 0 by simpa using mu 1 one_ne_zero 1 one_ne_zero, ← this, eventually_map]
  exact (eventually_ne_nhds one_ne_zero).mono fun y o => (dist_zero_right _).trans_lt ((rt m y o).trans_lt l)
end
end ProPGrothendieck.MotivicMarkedExtensions.G
