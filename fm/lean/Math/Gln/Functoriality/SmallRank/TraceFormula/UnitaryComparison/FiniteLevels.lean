import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

instance lcB : LocallyCompactSpace (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).isClosedEmbedding.locallyCompactSpace
instance scB : SecondCountableTopology (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).secondCountableTopology

theorem unitsProj_val (w : Pl E) (x : FiniteAdelicUnits E B) : (prF w x).val = pr B w x.val := rfl
theorem unitsProj_inv_val (w : Pl E) (x : FiniteAdelicUnits E B) : ((prF w x)⁻¹).val = pr B w (x⁻¹).val := rfl
theorem unitsProj_continuous (w : Pl E) : Continuous (prF (E := E) (B := B) w) := Continuous.units_map _ (continuous_auxiliary w)
theorem finiteAdelicUnits_ext (x y : FiniteAdelicUnits E B) (h : ∀ w, prF w x = prF w y) : x = y :=
  Units.ext (ext_localComponent₂ fun w => congrArg Units.val (h w))
variable (L : Lev E)
theorem mem_localCongruenceUnits {w} {x : (LocalAlgebraAt B w)ˣ} : x ∈ LocalCongruenceUnits Z L w ↔
    x.val ∈ Z.F.O w ∧ (x⁻¹).val ∈ Z.F.O w ∧ ∃ y ∈ Z.F.O w, x.val - 1 = L.M w • y := Iff.rfl
theorem mem_Jw_of_level_eq_one {w} (h : L.M w = 1) {x : (LocalAlgebraAt B w)ˣ} (a : x.val ∈ Z.F.O w) (b : (x⁻¹).val ∈ Z.F.O w) :
    x ∈ LocalCongruenceUnits Z L w := ⟨a, b, _, sub_mem a (one_mem _), by rw [h, one_smul]⟩
theorem isOpen_localCongruenceUnits (w) : IsOpen (LocalCongruenceUnits Z L w : Set (LocalAlgebraAt B w)ˣ) := by
  have e : (LocalCongruenceUnits Z L w : Set (LocalAlgebraAt B w)ˣ) = Units.val ⁻¹' Z.F.O w ∩ ((fun x => (x⁻¹).val) ⁻¹' Z.F.O w ∩
      (fun x => ((L.M w : E)⁻¹) • (x.val - 1)) ⁻¹' Z.F.O w) := by
    have h0 : (L.M w : E) ≠ 0 := Nat.cast_ne_zero.2 (L.pos w).ne'
    ext x
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨y, a, b⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
    · change _ • _ ∈ Z.F.O w
      rwa [b, ← Nat.cast_smul_eq_nsmul E, inv_smul_smul₀ h0]
    · rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ h0]
  rw [e]
  refine ((Z.F.opn w).preimage Units.continuous_val).inter
    (((Z.F.opn w).preimage Units.continuous_coe_inv).inter ((Z.F.opn w).preimage ?_))
  simp only [Algebra.smul_def]
  exact continuous_const.mul (Units.continuous_val.sub continuous_const)
theorem mem_finiteAdelicCongruenceUnits_iff_forall {x : FiniteAdelicUnits E B} : x ∈ FiniteAdelicCongruenceUnits Z L ↔ ∀ w, prF w x ∈ LocalCongruenceUnits Z L w := by simp [FiniteAdelicCongruenceUnits]
theorem mem_unitaryLevel_iff_forall {x : FiniteAdelicUnitaryGroup₄ B C} : x ∈ UL Z L ↔ ∀ w, prG C w x ∈ LocalCongruenceUnits Z L w := by simp [UL]
theorem J_open : IsOpen (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B)) := by
  have e : (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B)) = Units.val ⁻¹' Z.F.hat ∩ ((fun x => (x⁻¹).val) ⁻¹' Z.F.hat ∩
      ⋂ w ∈ {w | L.M w ≠ 1}, prF w ⁻¹' LocalCongruenceUnits Z L w) := by
    ext x
    simp only [SetLike.mem_coe, mem_finiteAdelicCongruenceUnits_iff_forall, Set.mem_inter_iff, Set.mem_preimage, Frame.mem_hat, Set.mem_iInter]
    refine ⟨fun h => ⟨fun w => (h w).1, fun w => (h w).2.1, fun w _ => h w⟩, fun ⟨a, b, c⟩ w => ?_⟩
    by_cases h : L.M w = 1
    exacts [mem_Jw_of_level_eq_one Z L h (a w) (b w), c w h]
  rw [e]
  exact (Z.F.hat_open.preimage Units.continuous_val).inter ((Z.F.hat_open.preimage
    Units.continuous_coe_inv).inter (L.fin.isOpen_biInter fun w _ => (isOpen_localCongruenceUnits Z L w).preimage (unitsProj_continuous w)))
theorem J_cpt : IsCompact (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B)) :=
  (AutomorphicRepresentationsGL.unit_cpt Z.F.hat_cpt Z.F.hat_cpt).of_isClosed_subset ((FiniteAdelicCongruenceUnits Z L).isClosed_of_isOpen (J_open Z L))
    fun _ h => ⟨Z.F.mem_hat.2 fun w => ((mem_finiteAdelicCongruenceUnits_iff_forall Z L).1 h w).1, Z.F.mem_hat.2 fun w => ((mem_finiteAdelicCongruenceUnits_iff_forall Z L).1 h w).2.1⟩
theorem U_open : IsOpen (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have e : (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) = Subtype.val ⁻¹' (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B)) :=
    Set.ext fun x => (mem_unitaryLevel_iff_forall Z L).trans (mem_finiteAdelicCongruenceUnits_iff_forall Z L).symm
  rw [e]; exact (J_open Z L).preimage continuous_subtype_val
theorem U_le : UL Z L ≤ Z.F.K := fun _ h => (Z.H.mem_K _).2 fun w => ((mem_unitaryLevel_iff_forall Z L).1 h w).1
theorem U_cpt : IsCompact (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) :=
  Z.H.K_cpt.of_isClosed_subset ((UL Z L).isClosed_of_isOpen (U_open Z L)) (U_le Z L)
theorem ae (x : FiniteAdelicUnits E B) : {w | prF w x ∉ LocalCongruenceUnits Z L w}.Finite :=
  ((Z.H.ae x.val).union ((Z.H.ae (x⁻¹).val).union L.fin)).subset fun w h => by
    by_contra a
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at a
    exact h (mem_Jw_of_level_eq_one Z L a.2.2 a.1 a.2.1)
theorem glue (y : ∀ w, (LocalAlgebraAt B w)ˣ) (h : {w | y w ∉ LocalCongruenceUnits Z L w}.Finite) : ∃ x : FiniteAdelicUnits E B, ∀ w, prF w x = y w := by
  obtain ⟨a, ha⟩ := Z.H.glue (fun w => (y w).val) (h.subset fun w a b => a b.1)
  obtain ⟨b, hb⟩ := Z.H.glue (fun w => ((y w)⁻¹).val) (h.subset fun w a b => a b.2.1)
  exact ⟨⟨a, b, ext_localComponent₂ fun w => by simp [ha, hb], ext_localComponent₂ fun w => by simp [ha, hb]⟩,
    fun w => Units.ext (ha w)⟩
theorem inc (w : Pl E) : ∃ j : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnits E B, Continuous j ∧ (∀ x, prF w (j x) = x) ∧
    ∀ x u, u ≠ w → prF u (j x) = 1 := by
  have a : ∀ x : LocalAlgebraAt B w, pr B w (1 + singleAdelicAlgebra w (x - 1)) = x := fun x => by rw [map_add, pr_singleAdelicAlgebra]; simp
  have b : ∀ (x : LocalAlgebraAt B w) u, u ≠ w → pr B u (1 + singleAdelicAlgebra w (x - 1)) = 1 := fun x u h => by
    rw [map_add, pr_singleAdelicAlgebra_ne h]; simp
  let f : LocalAlgebraAt B w →* Ad E ⊗[E] B :=
    { toFun := fun x => 1 + singleAdelicAlgebra w (x - 1)
      map_one' := by simp
      map_mul' := fun x y => ext_localComponent₂ fun u => by
        by_cases h : u = w
        · subst h; rw [map_mul, a, a, a]
        · rw [map_mul, b _ _ h, b _ _ h, b _ _ h, one_mul] }
  exact ⟨Units.map f, Continuous.units_map _
    (continuous_const.add ((cont_singleAdelicAlgebra w).comp (continuous_id.sub continuous_const))),
    fun x => Units.ext (a _), fun x u h => Units.ext (b _ u h)⟩
theorem involution_component_congr {w u : Pl E} (h : conjPlace E w = u) {x y : Ad E ⊗[E] B} (e : pr B w x = pr B w y) :
    pr B u (dag B (adc C) x) = pr B u (dag B (adc C) y) := by rw [pr_dagger_eq_localDagger C h, pr_dagger_eq_localDagger C h, e]
theorem unitsProj_adjoint_congr (w) (x y : FiniteAdelicUnits E B) (h : prF w x = prF w y) :
    prF (conjPlace E w) (dgF C x) = prF (conjPlace E w) (dgF C y) := Units.ext (involution_component_congr rfl (congrArg Units.val h))
theorem unitsProj_adjoint_mem_localCongruenceUnits (w) (x : FiniteAdelicUnits E B) (h : prF w x ∈ LocalCongruenceUnits Z L w) : prF (conjPlace E w) (dgF C x) ∈ LocalCongruenceUnits Z L (conjPlace E w) := by
  obtain ⟨a, b, y, c, d⟩ := h
  refine ⟨Z.F.stab w _ a, Z.F.stab w _ b, _, Z.F.stab w (singleAdelicAlgebra w y) (by simpa using c), ?_⟩
  have := involution_component_congr (C := C) rfl (x := x.val - 1) (y := L.M w • singleAdelicAlgebra w y) (by
    rw [map_nsmul, pr_singleAdelicAlgebra, ← d, map_sub, map_one]; rfl)
  rw [map_sub, map_sub, dagger_one, map_one, map_nsmul, map_nsmul] at this
  rw [L.cj]; exact this
include Z in
theorem lift (h : Half E) (y : FiniteAdelicUnits E B) : (∀ w ∈ h.W, prG C w (UnitaryTraceComparison.lift C h y) = prF w y) ∧
    ∀ w, conjPlace E w = w → prG C w (UnitaryTraceComparison.lift C h y) = 1 := by
  refine Classical.epsilon_spec (p := fun g : FiniteAdelicUnitaryGroup₄ B C => (∀ w ∈ h.W, prG C w g = prF w y) ∧
    ∀ w, conjPlace E w = w → prG C w g = 1) ?_
  obtain ⟨x, hx⟩ := Z.H.glue (fun u => if u ∈ h.W then pr B u y.val else if conjPlace E u ∈ h.W then
      pr B u (dag B (adc C) (y⁻¹).val) else 1)
    (((Z.H.ae y.val).union (Z.H.ae (dag B (adc C) (y⁻¹).val))).subset fun u a => by
      by_contra b
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at a b
      split_ifs at a
      exacts [a b.1, a b.2, a (one_mem _)])
  have k : ∀ u, pr B u (dag B (adc C) x) * pr B u x = 1 ∧ pr B u x * pr B u (dag B (adc C) x) = 1 := fun u => by
    have p := hx u
    have q := hx (conjPlace E u)
    by_cases a : u ∈ h.W
    · rw [if_neg (h.disj u a), cPl_cPl, if_pos a] at q
      rw [if_pos a] at p
      rw [involution_component_congr (cPl_cPl u) q, adjointInvolution_adjointInvolution, p, ← map_mul, ← map_mul]; simp
    by_cases b : conjPlace E u ∈ h.W
    · rw [if_pos b] at q
      rw [if_neg a, if_pos b] at p
      rw [involution_component_congr (cPl_cPl u) q, p, ← map_mul, ← adjointInvolution_mul, ← map_mul, ← adjointInvolution_mul]; simp [dagger_one]
    · rw [if_neg b, cPl_cPl, if_neg a, ← map_one (pr B _)] at q
      rw [if_neg a, if_neg b] at p
      rw [involution_component_congr (cPl_cPl u) q, p]; simp [dagger_one]
  refine ⟨mkG C x (ext_localComponent₂ fun u => by rw [map_mul, (k u).1, map_one])
    (ext_localComponent₂ fun u => by rw [map_mul, (k u).2, map_one]), fun w a => Units.ext ?_, fun w a => Units.ext ?_⟩
  · exact (hx w).trans (if_pos a)
  · have := (h.spec w).not.1 (not_not.2 a)
    exact (hx w).trans (by rw [if_neg fun b => this (.inl b), if_neg fun b => this (.inr b)]; rfl)
theorem unitaryAdelic_ext_of_half (h : Half E) (g g' : FiniteAdelicUnitaryGroup₄ B C) (e : ∀ w, w ∈ h.W ∨ conjPlace E w = w → prG C w g = prG C w g') :
    g = g' := G_ext C fun u => by
  by_cases a : u ∈ h.W ∨ conjPlace E u = u
  · exact congrArg Units.val (e u a)
  have b : conjPlace E u ∈ h.W := (((h.spec u).1 fun c => a (.inr c)).resolve_left fun c => a (.inl c))
  have c : prG C (conjPlace E u) g⁻¹ = prG C (conjPlace E u) g'⁻¹ := by rw [map_inv, map_inv, e _ (.inl b)]
  have := involution_component_congr (C := C) (cPl_cPl u) (x := (g⁻¹).1.1) (y := (g'⁻¹).1.1) (congrArg Units.val c)
  rwa [dagger_eq_inv_of_unitary, dagger_eq_inv_of_unitary, inv_inv, inv_inv] at this
theorem up (w) (g : FiniteAdelicUnitaryGroup₄ B C) : prF w (UnitaryTraceComparison.up (B := B) C w g) = prG C w g ∧
    ∀ u, u ≠ w → prF u (UnitaryTraceComparison.up C w g) = 1 := by
  obtain ⟨j, -, a, b⟩ := inc (B := B) w
  exact Classical.epsilon_spec (p := fun y : FiniteAdelicUnits E B => prF w y = prG C w g ∧ ∀ u, u ≠ w → prF u y = 1)
    ⟨j _, a _, b _⟩
theorem unitaryEmbedding_injective : Function.Injective (jG B C) := fun _ _ h =>
  Subtype.ext (incl_inj (E := E) (congrArg (fun g : FiniteAdelicUnitaryGroup₄ B C => g.1.1) h))
theorem stab (a : FiniteAdelicUnitaryGroup₄ B C) : Finite {γ : unitary B // a⁻¹ * jG B C γ * a ∈ UL Z L} := by
  have := (Z.fs a).to_subtype
  refine Finite.of_injective (β := {k | k ∈ Z.F.K ∧ a * k * a⁻¹ ∈ RationalPoints B C})
    (fun γ => ⟨_, U_le Z L γ.2, range_jG_eq_rationalPoints (B := B) (C := C) ▸ ⟨γ.1, by group⟩⟩) fun x y h => ?_
  exact Subtype.ext (unitaryEmbedding_injective (C := C) (by simpa using h))
theorem cl : ∃ X, IsCl Z L X := by
  obtain ⟨X, hX⟩ := Z.fc
  obtain ⟨Y, hY⟩ := Z.H.K_cpt.elim_finite_subcover (fun a => {h | a⁻¹ * h ∈ UL Z L})
    (fun a => (U_open Z L).preimage (continuous_const_mul _)) fun h _ => Set.mem_iUnion.2 ⟨h, by simp⟩
  let r : Setoid (FiniteAdelicUnitaryGroup₄ B C) :=
    { r := fun g a => ∃ γ : unitary B, ∃ u ∈ UL Z L, g = jG B C γ * a * u
      iseqv := ⟨fun a => ⟨1, 1, one_mem _, by simp⟩,
        fun ⟨γ, u, h, e⟩ => ⟨γ⁻¹, u⁻¹, inv_mem h, by rw [e, map_inv]; group⟩,
        fun ⟨γ, u, h, e⟩ ⟨γ', u', h', e'⟩ => ⟨γ * γ', u' * u, mul_mem h' h, by rw [e, e', map_mul]; group⟩⟩ }
  refine ⟨(X ×ˢ Y).image fun p => (Quotient.mk r (p.1 * p.2)).out, fun g => ?_⟩
  obtain ⟨γ, hγ, a, ha, k, hk, e⟩ := hX g
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hY hk)
  obtain ⟨γ, rfl⟩ : γ ∈ (jG B C).range := range_jG_eq_rationalPoints (B := B) (C := C) ▸ hγ
  have q : Quotient.mk r g = Quotient.mk r (a * y) := Quotient.sound ⟨γ, _, h, by rw [e]; group⟩
  refine ⟨(Quotient.mk r (a * y)).out, ⟨Finset.mem_image.2 ⟨(a, y), Finset.mem_product.2 ⟨ha, hy⟩, rfl⟩,
    Quotient.exact (s := r) (q.trans (Quotient.out_eq _).symm)⟩, fun b ⟨h1, h2⟩ => ?_⟩
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1
  rw [← q, Quotient.sound (s := r) h2, Quotient.out_eq]
theorem O_cpt (w) : IsCompact (Z.F.O w : Set (LocalAlgebraAt B w)) := by
  convert Z.F.hat_cpt.image (continuous_auxiliary w) using 1
  ext y
  refine ⟨fun h => ⟨singleAdelicAlgebra w y, Z.F.mem_hat.2 fun u => ?_, pr_singleAdelicAlgebra w y⟩, fun ⟨x, a, b⟩ => b ▸ Z.F.mem_hat.1 a w⟩
  by_cases a : u = w
  · subst a; simpa using h
  · rw [pr_singleAdelicAlgebra_ne a]; exact zero_mem _
theorem div_zero {w} {x : LocalAlgebraAt B w} (h : ∀ N : ℕ, 0 < N → ∃ y ∈ Z.F.O w, x = N • y) : x = 0 := by
  let l := Ideal.absNorm w.asIdeal
  have hl : Valued.v (l : Ew E w) < 1 := by
    rw [← map_natCast (algebraMap E _), v_alg, ← map_natCast (algebraMap (𝓞 E) E),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  by_contra x0
  have t := (O_cpt Z w).eventually_forall_of_forall_eventually (x₀ := (0 : Ew E w))
    (P := fun a y => a • y ≠ x) fun y _ =>
      (isOpen_ne_fun continuous_smul continuous_const).mem_nhds (by simpa using Ne.symm x0)
  obtain ⟨r, hr⟩ := ((Valued.tendsto_zero_pow_of_v_lt_one hl).eventually t).exists
  obtain ⟨y, a, b⟩ := h (l ^ r) (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)) _)
  exact hr y a (by rw [b, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul])
def levelAtConjugatePair (w : Pl E) (N : ℕ) (h : 0 < N) : Lev E where
  M u := if u = w ∨ u = conjPlace E w then N else 1
  pos u := by split_ifs; exacts [h, one_pos]
  cj u := if_congr ⟨fun a => a.elim (fun a => .inr (cPl_symm a).symm) fun a => .inl (cPl_inj a),
    fun a => a.elim (fun a => .inr (congrArg _ a)) fun a => .inl (by rw [a, cPl_cPl])⟩ rfl rfl
  fin := (Set.toFinite {w, conjPlace E w}).subset fun u a => by
    by_contra b
    exact a (if_neg b)
def levelMul (L L' : Lev E) : Lev E where
  M u := L.M u * L'.M u
  pos u := mul_pos (L.pos u) (L'.pos u)
  cj u := by rw [L.cj, L'.cj]
  fin := (L.fin.union L'.fin).subset fun u a => by
    by_contra b
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at b
    exact a (by rw [b.1, b.2])
theorem U_mono {L L' : Lev E} (h : ∀ w, L.M w ∣ L'.M w) : UL Z L' ≤ UL Z L := fun g hg =>
  (mem_unitaryLevel_iff_forall Z L).2 fun w => by
    obtain ⟨a, b, y, c, d⟩ := (mem_unitaryLevel_iff_forall Z L').1 hg w
    obtain ⟨k, e⟩ := h w
    exact ⟨a, b, k • y, nsmul_mem c k, by rw [d, e, mul_smul]⟩
theorem U_basis (V) (hV : V ∈ 𝓝 (1 : FiniteAdelicUnitaryGroup₄ B C)) : ∃ L, (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ V := by
  have : Nonempty (Lev E) := ⟨⟨fun _ => 1, fun _ => one_pos, fun _ => rfl, by simp⟩⟩
  refine exists_subset_nhds_of_isCompact' (V := fun L : Lev E => (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (fun L L' => ⟨levelMul L L', U_mono Z fun _ => dvd_mul_right _ _, U_mono Z fun _ => dvd_mul_left _ _⟩)
    (U_cpt Z) (fun L => (UL Z L).isClosed_of_isOpen (U_open Z L)) (mem_nhdsSet_iff_forall.2 fun g hg => ?_)
  have : g = 1 := G_ext C fun w => by
    rw [← sub_eq_zero]
    refine div_zero Z fun N hN => ?_
    obtain ⟨-, -, y, a, b⟩ := (mem_unitaryLevel_iff_forall Z _).1 (Set.mem_iInter.1 hg (levelAtConjugatePair w N hN)) w
    refine ⟨y, a, ?_⟩
    rw [show (levelAtConjugatePair w N hN).M w = N from if_pos (.inl rfl)] at b
    rw [← b]; congr 1
  rwa [this]
end UnitaryTraceComparison.AdelicTopologyLemmas
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

abbrev RR : Type := (A.I → Matrix (Fin n) (Fin n) ℂ) × (Ad E ⊗[E] B)
def val : AdelicAlgebraUnits A →* RR A where
  toFun h := (fun i => (h.1 i).val, h.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl
def jR : B →+* RR A :=
  (RingHom.pi A.ψ).prod (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom
theorem val_rat (b : Bˣ) : val A (rationalToAdelicUnits A b) = jR A b := rfl
theorem val_cont : Continuous (val A) := by
  have a : Continuous fun h : AdelicAlgebraUnits A => fun i => (h.1 i).val :=
    continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)
  have b : Continuous fun h : AdelicAlgebraUnits A => h.2.val := Units.continuous_val.comp continuous_snd
  exact a.prodMk b
theorem val_two (k : ℤ) (h : AdelicAlgebraUnits A) :
    val A (two A ^ k * h) = (((2 : ℝ) ^ k) • (val A h).1, (val A h).2) := by
  refine Prod.ext (funext fun i => ?_) (by simp [val, two])
  change ((Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k : GL (Fin n) ℂ)).val *
    (h.1 i).val = ((2 : ℝ) ^ k) • (h.1 i).val
  rw [← map_zpow]
  change Matrix.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero ^ k).val * _ = _
  ext p q
  simp
theorem two_comm (h : AdelicAlgebraUnits A) : Commute (two A) h :=
  Prod.ext (funext fun i => Units.ext (Matrix.scalar_commute (2 : ℂ) (fun _ => Commute.all _ _) (h.1 i).val))
    (by simp [two])
theorem mem_Gam {g : AdelicAlgebraUnits A} : g ∈ Gam A ↔ ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalToAdelicUnits A b := by
  let T : Subgroup (AdelicAlgebraUnits A) :=
    { carrier := {g | ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalToAdelicUnits A b}
      one_mem' := ⟨0, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k, b, rfl⟩ ⟨l, c, rfl⟩
        refine ⟨k + l, b * c, ?_⟩
        rw [map_mul, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (rationalToAdelicUnits A b),
          ← ((two_comm A _).zpow_left l).eq, mul_assoc]
      inv_mem' := by
        rintro _ ⟨k, b, rfl⟩
        exact ⟨-k, b⁻¹, by rw [((two_comm A _).zpow_left _).eq, mul_inv_rev, map_inv, zpow_neg]⟩ }
  refine ⟨fun h => (sup_le ?_ ?_ : Gam A ≤ T) h, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨0, b, by simp⟩
  · rintro _ ⟨k, rfl⟩; exact ⟨k, 1, by simp⟩
  · rintro ⟨k, b, rfl⟩
    exact mul_mem (Subgroup.mem_sup_right ⟨k, rfl⟩) (Subgroup.mem_sup_left ⟨b, rfl⟩)
theorem cnt : Countable (Gam A) := by
  have : Countable B := (Module.finBasis E B).equivFun.injective.countable
  have : Countable Bˣ := Units.val_injective.countable
  refine ((Set.countable_range fun p : ℤ × Bˣ => two A ^ p.1 * rationalToAdelicUnits A p.2).mono fun g h => ?_).to_subtype
  obtain ⟨k, b, e⟩ := (mem_Gam A).1 h
  exact ⟨(k, b), e.symm⟩
theorem val_cpt {Q Q' : Set (RR A)} (h : IsCompact Q) (h' : IsCompact Q') :
    ∃ K : Set (AdelicAlgebraUnits A), IsCompact K ∧ ∀ g, val A g ∈ Q → val A g⁻¹ ∈ Q' → g ∈ K :=
  ⟨_, (isCompact_univ_pi fun i => AutomorphicRepresentationsGL.unit_cpt (h.image ((continuous_apply i).comp continuous_fst))
    (h'.image ((continuous_apply i).comp continuous_fst))).prod
    (AutomorphicRepresentationsGL.unit_cpt (h.image continuous_snd) (h'.image continuous_snd)),
    fun _ a b => ⟨fun _ _ => ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩⟩
include Z
theorem ex_l {ι : Type} (e : Module.Basis ι E B) (i : A.I) (k : ι) :
    ∃ l : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ, ∀ b, l (A.ψ i b) = A.φ i (e.repr b k) := by
  let := (A.φ i).toAlgebra
  obtain ⟨Ψ, h⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
  refine ⟨(e.baseChange ℂ).coord k ∘ₗ Ψ.symm.toLinearMap, fun b => ?_⟩
  have := h 1 b
  rw [one_smul] at this
  simp [← this, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
theorem finite_rational_mem_of_isCompact {Q : Set (RR A)} (h : IsCompact Q) : {b : B | jR A b ∈ Q}.Finite := by
  let e := Module.finBasis E B
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (h.image continuous_snd)
  choose l hl using ex_l Z A e
  choose σ hσ using fun φ : E →+* ℂ => A.bij.2 (InfinitePlace.mk φ)
  choose c hc using fun i k => h.exists_bound_of_continuousOn (f := fun x => l i k (x.1 i))
    ((l i k).continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_fst)).continuousOn
  refine (fin_bd e M hM fun φ k => c (σ φ) k).subset fun b hb => ⟨hM' _ ⟨_, hb, rfl⟩, fun φ k => ?_⟩
  rw [← InfinitePlace.apply, ← hσ φ, InfinitePlace.apply, ← hl]
  exact hc _ _ _ hb
theorem disc (hn : 0 < n) (Q : Set (AdelicAlgebraUnits A)) (h : IsCompact Q) : (Q ∩ Gam A).Finite := by
  have c : ∀ {Q : Set (AdelicAlgebraUnits A)}, IsCompact Q → {b : Bˣ | ∃ k : ℤ, 0 ≤ k ∧ two A ^ k * rationalToAdelicUnits A b ∈ Q}.Finite := by
    intro Q h
    have := finite_rational_mem_of_isCompact Z A (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.image (val_cont A))).image
      (f := fun p => (p.1 • p.2.1, p.2.2)) (by fun_prop))
    refine (this.preimage Units.val_injective.injOn).subset fun b ⟨k, a, a'⟩ =>
      ⟨((2 : ℝ) ^ (-k), _), ⟨⟨by positivity, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩, _, a', rfl⟩, ?_⟩
    beta_reduce
    rw [← val_two, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, val_rat]
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  have c1 : ∀ {Q : Set (AdelicAlgebraUnits A)}, IsCompact Q → ∃ M : ℤ, ∀ k : ℤ, two A ^ k ∈ Q → k ≤ M := by
    intro Q h
    obtain ⟨M, hM⟩ := h.exists_bound_of_continuousOn (f := fun x => (val A x).1 i ⟨0, hn⟩ ⟨0, hn⟩)
      (Continuous.continuousOn (by have := val_cont A; fun_prop))
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
    refine ⟨m, fun k hk => ?_⟩
    have := hM _ hk
    rw [← mul_one (two A ^ k), val_two, map_one] at this
    have : (2 : ℝ) ^ k ≤ M := by simpa [norm_zpow] using this
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).1 (this.trans_lt (by exact_mod_cast hm))).le
  have c2 : ∀ b : Bˣ, {k : ℤ | two A ^ k * rationalToAdelicUnits A b ∈ Q}.Finite := fun b => by
    have q := h.image (continuous_mul_const (rationalToAdelicUnits A b)⁻¹)
    obtain ⟨M, a⟩ := c1 q
    obtain ⟨M', a'⟩ := c1 q.inv
    refine (Set.finite_Icc (-M') M).subset fun k hk => ⟨?_, a k ⟨_, hk, by simp⟩⟩
    exact neg_le.1 (a' (-k) (Set.mem_inv.2 ⟨_, hk, by simp⟩))
  refine (((c h).union (c h.inv).inv).biUnion fun b _ =>
    (c2 b).image fun k => two A ^ k * rationalToAdelicUnits A b).subset fun g ⟨a, a'⟩ => ?_
  obtain ⟨k, b, rfl⟩ := (mem_Gam A).1 a'
  refine Set.mem_biUnion (x := b) ?_ ⟨k, a, rfl⟩
  rcases le_total 0 k with p | p
  · exact .inl ⟨k, p, a⟩
  · refine .inr (Set.mem_inv.2 ⟨-k, by omega, Set.mem_inv.2 ?_⟩)
    rwa [((two_comm A _).zpow_left _).eq, mul_inv_rev, map_inv, zpow_neg, inv_inv, inv_inv]
omit Z
theorem adelicAdjoint_continuous : Continuous (dgH (A := A) C) := by
  have a : Continuous (dgI (n := n)) := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_conjTranspose, Units.continuous_coe_inv.matrix_conjTranspose⟩
  have b1 : Continuous fun x : FiniteAdelicUnits E B => dag B (adc C) x.val := (cont_groupAlgebraAdjoint C).comp Units.continuous_val
  have b2 : Continuous fun x : FiniteAdelicUnits E B => dag B (adc C) (x⁻¹).val := (cont_groupAlgebraAdjoint C).comp Units.continuous_coe_inv
  have b : Continuous (dgF (B := B) C) := Units.continuous_iff.2 ⟨b1, b2⟩
  exact (continuous_pi fun i => a.comp ((continuous_apply i).comp continuous_fst)).prodMk (b.comp continuous_snd)
end AdelicTopologyLemmas
open AdelicTopologyLemmas

theorem tSoft : UnitaryAdelicPropertiesHold := fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A hn _ =>
  { tgF := inferInstance
    t2F := inferInstance
    tg := inferInstance
    lc := inferInstance
    t2 := inferInstance
    sc := inferInstance
    cnt := cnt A
    disc := disc Z A hn.pos
    J_open := J_open Z
    J_cpt := J_cpt Z
    U_open := U_open Z
    U_cpt := U_cpt Z
    U_basis := U_basis Z
    continuousLocalProjection := unitsProj_continuous
    extF := finiteAdelicUnits_ext
    ae := ae Z
    glue := glue Z
    inc := inc
    continuousInvolution := adelicAdjoint_continuous A
    involutionInvolution := fun x => Prod.ext (funext fun i => Units.ext (Matrix.conjTranspose_conjTranspose _))
      (Units.ext (adjointInvolution_adjointInvolution _ _))
    dg_mul := fun x y => Prod.ext (funext fun i => Units.ext (Matrix.conjTranspose_mul _ _))
      (Units.ext (adjointInvolution_mul _ _ _ _))
    involutionRational := fun b => Prod.ext (funext fun i => Units.ext (A.adj i b).symm) (Units.ext (dagger_one_tmul C _))
    involutionTwo := Prod.ext (funext fun i => Units.ext (by
      simp [dgH, dgI, two, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_conjTranspose]))
      (Units.ext (dagger_one _ _))
    involutionMemCongruenceUnits := unitsProj_adjoint_mem_localCongruenceUnits Z
    involutionLocal := unitsProj_adjoint_congr
    lift := AdelicTopologyLemmas.lift Z
    extW := unitaryAdelic_ext_of_half
    up := AdelicTopologyLemmas.up
    cl := cl Z
    stab := stab Z }
end UnitaryTraceComparison
end
end
