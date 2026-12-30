import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open IntermediateField
theorem exists_eq_algebraMap_mul_of_pow_eq_pow {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {p : ℕ} (hp : 0 < p) {x y : K} (h : x ^ p = y ^ p) (z : y ≠ 0) : ∃ c : k, x = algebraMap k K c * y := by
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k (x / y) (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (IsIntegral.of_pow hp (by
    rw [div_pow, h, div_self (pow_ne_zero _ z)]; exact isIntegral_one))))
  exact ⟨c, by rw [e, div_mul_cancel₀ _ z]⟩
theorem trdeg_eq_of_isAlgebraic_tower (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    (Algebra.IsAlgebraic K L → Algebra.trdeg k K = Algebra.trdeg k L) ∧ (Algebra.IsAlgebraic k K → Algebra.trdeg K L = Algebra.trdeg k L) :=
  ⟨fun _ => by rw [← trdeg_add_eq k K (A := L), trdeg_eq_zero (R := K), add_zero], fun _ => by rw [← trdeg_add_eq k K (A := L), trdeg_eq_zero (R := k), zero_add]⟩
theorem exists_residue_ringHom_eq_iff {k L : Type} [Field k] [Field L] [Algebra k L] (v : Valuation L (WithZero (Multiplicative ℤ))) (c1 : ∀ c : k, v (algebraMap k L c) ≤ 1)
    (c2 : ∀ a, v a ≤ 1 → ∃ c : k, v (a - algebraMap k L c) < 1) : ∃ ρ : v.valuationSubring →+* k, ∀ a c, ρ a = c ↔ v (a - algebraMap k L c) < 1 := by
  have := Valuation.IsTrivialOn.of_le_one _ c1
  choose ρ h using fun a : v.valuationSubring => c2 a a.2
  have u : ∀ a c, ρ a = c ↔ v (a - algebraMap k L c) < 1 := fun a c => ⟨fun e => e ▸ h a, fun e => by_contra fun n => (v.map_sub_lt e (h a)).ne (by
    rw [sub_sub_sub_cancel_left, ← map_sub, this.eq_one _ (sub_ne_zero.2 n)])⟩
  refine ⟨⟨⟨⟨ρ, (u _ _).2 (by simp)⟩, fun a b => (u _ _).2 ?_⟩, (u _ _).2 (by simp), fun a b => (u _ _).2 ?_⟩, u⟩
  · convert v.map_add_lt (x := (a - algebraMap k L (ρ a)) * b) (y := (b - algebraMap k L (ρ b)) * algebraMap k L (ρ a)) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (h a) b.2)
      (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (h b) (c1 _)) using 2
    simp; ring
  · convert v.map_add_lt (h a) (h b) using 2
    simp; ring
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finitelyManyClassesModPowers_of_finite_extensions (ri : RiemannInequality₂) (pa : PowerValuesAtPlaces) {p : ℕ} [hp : Fact p.Prime] {k k₀ L Ω : Type} [Field k] [IsAlgClosed k] [Field k₀] [Field L] [Field Ω] [Algebra k k₀] [Algebra k L] [Algebra k₀ L] [IsScalarTower k k₀ L]
    [Algebra k Ω] [Algebra k₀ Ω] [Algebra L Ω] [IsScalarTower k k₀ Ω] [IsScalarTower k₀ L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] (h0 : (p : k) ≠ 0) (fg : (⊤ : IntermediateField k₀ L).FG)
    (td : Algebra.trdeg k₀ L = 1) (ih : ∀ K : IntermediateField k₀ (algebraicClosure k₀ Ω), FiniteDimensional k₀ K → ∀ A : Finset K, FinitelyManyClassesModPowers p (Kv p k A)) (A : Finset L) : FinitelyManyClassesModPowers p (Kv p k A) := by
  classical
  let k' := algebraicClosure k₀ Ω
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed k₀
  have pn : ∀ (K : Type) [Field K], (k →+* K) → (p : K) ≠ 0 := fun K _ f => by simpa using (map_ne_zero f).2 h0
  obtain ⟨S, hS⟩ := id fg
  let L' := adjoin k' (S.image (algebraMap L Ω) : Set Ω)
  have mi : ∀ a, algebraMap L Ω a ∈ L' := fun a => (hS.ge.trans (adjoin_le_iff (T := (L'.restrictScalars k₀).comap (IsScalarTower.toAlgHom k₀ L Ω)).2 fun x h =>
    subset_adjoin _ _ (Finset.mem_image_of_mem _ h))) trivial
  let i : L →+* L' := (algebraMap L Ω).codRestrict _ mi
  let _ := i.toAlgebra
  have : IsScalarTower L L' Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L' Ω := .tower_top (K := L) _
  have ik : ∀ c, i (algebraMap k₀ L c) = algebraMap k' L' (algebraMap k₀ k' c) := fun c => Subtype.ext (IsScalarTower.algebraMap_apply k₀ L Ω c).symm
  obtain ⟨I, v, pd⟩ := ri k' L' (fg_top_iff.2 (essFiniteType_iff.2 ⟨_, rfl⟩)) (by
    rw [(trdeg_eq_of_isAlgebraic_tower k' L' Ω).1 ‹_›, (trdeg_eq_of_isAlgebraic_tower k₀ k' Ω).2 inferInstance, ← (trdeg_eq_of_isAlgebraic_tower k₀ L Ω).1 ‹_›, td])
  obtain ⟨T₁, t1⟩ := pa p k' L' I v (A.image i) (pn _ (algebraMap _ _)) pd
  obtain ⟨_, r2, N, ex⟩ := r2_holds k' L' I v pd
  obtain ⟨-, c1, c2, c3, c4, -⟩ := pd
  choose! D d1 d2 using c4
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (A.biUnion fun a => (D (i a)).support)
  obtain ⟨b, b1, b2⟩ := ex (.single x (N.toNat + 1)) (by rw [Finsupp.degree_single]; omega) x
  replace b2 : 1 < v x b := by rw [b2, ← exp_zero, exp_lt_exp, Finsupp.single_eq_same]; omega
  obtain ⟨ρ, hρ⟩ := exists_residue_ringHom_eq_iff (v x) (c1 x) (c2 x)
  let O := (v x).valuationSubring.comap i
  let r₀ : O →+* k' := ρ.comp (i.restrict _ _ fun _ h => h)
  have ok : ∀ c, algebraMap k₀ L c ∈ O := fun c => show v x (i _) ≤ 1 from ik c ▸ c1 x _
  have rk : ∀ c, r₀ ⟨_, ok c⟩ = algebraMap k₀ k' c := fun c => (hρ _ _).2 (show v x (i _ - _) < 1 by simp [ik])
  have un : ∀ y : O, r₀ y ≠ 0 ↔ v x (i y) = 1 := fun y => ((hρ _ _).not).trans (show ¬ v x (i y - _) < 1 ↔ _ by
    simpa using ⟨le_antisymm y.2, Eq.ge⟩)
  let K : IntermediateField k₀ k' := ⟨⟨r₀.range.toSubsemiring, fun c => ⟨_, rk c⟩⟩, by
    rintro _ ⟨y, rfl⟩
    by_cases z : r₀ y = 0
    · exact ⟨0, by simp [z]⟩
    refine ⟨⟨y.1⁻¹, show v x (i _) ≤ 1 by simp [(un y).1 z]⟩, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← map_mul, ← map_one r₀]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ fun e => z (by rw [show y = 0 from Subtype.ext e, map_zero])))⟩
  let r : O →+* K := r₀.codRestrict K fun y => ⟨y, rfl⟩
  have rs : Function.Surjective r := fun c => c.2.imp fun _ e => Subtype.ext e
  have fd := field_statement_holds k₀ L K O r (fun e => by
    have := Valuation.IsTrivialOn.of_le_one (k := L) (v x) fun a => e.ge trivial
    exact Valuation.transcendental_of_ne_one L b (by rintro rfl; simp at b2) b2.ne' ((isAlgebraic_algebraMap_iff (algebraMap L' Ω).injective).1 (Algebra.IsAlgebraic.isAlgebraic _))) rs
    (fun c => ⟨⟨_, ok c⟩, rfl, Subtype.ext (rk c)⟩) fg td
  have oa : ∀ a ∈ A, a ∈ O := fun a m => by
    by_cases z : a = 0
    · exact z ▸ zero_mem _
    · exact ((d1 _ ((map_ne_zero i).2 z) x).trans (by rw [Finsupp.notMem_support_iff.1 fun c => hx (Finset.mem_biUnion.2 ⟨a, m, c⟩)]; rfl)).le
  obtain ⟨T₂, t2⟩ := ih K fd (A.attach.image fun a : A => r ⟨a.1, oa a.1 a.2⟩)
  obtain ⟨G, hG⟩ := Module.finite_def.1 fd
  let M := adjoin L ((insert b.1 (G.image (·.1.1)) : Finset Ω) : Set Ω)
  have km : ∀ c : K, c.1.1 ∈ M := fun c => span_induction (p := fun c _ => c.1.1 ∈ M) (fun c h => subset_adjoin _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))) (zero_mem _)
    (fun _ _ _ _ => add_mem) (fun t c _ h => (M.restrictScalars k₀).smul_mem h) (hG.ge (mem_top (x := c)))
  have kk : ∀ c : k, algebraMap k L c ∈ O := fun c => IsScalarTower.algebraMap_apply k k₀ L c ▸ ok _
  refine finitelyManyClassesModPowers_of_finite_fibres (J := T₁ × T₂) ((kf_holds p L M (pn _ (algebraMap _ _))).2 (finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _))
    (fun f j => ∃ (a : L) (u : O) (w : K) (h : L'), u = a ^ p * f ∧ r u ≠ 0 ∧ r u = j.2 * w ^ p ∧ i u = j.1 * h ^ p) (fun f h => ?_) ?_
  · obtain ⟨a, e⟩ := h O kk oa
    let u : O := ⟨_, (O.valuation_le_one_iff _).1 e.le⟩
    have u0 : r u ≠ 0 := (((O.valuation_eq_one_iff u).2 e).map r).ne_zero
    have a0 : a ≠ 0 := by rintro rfl; simp [hp.out.ne_zero] at e
    have ku : Kv p k A u := fun O' m n => (h O' m n).elim fun c e => ⟨c / a, by rwa [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ a0]⟩
    obtain ⟨s, m, w, e1⟩ := t2 _ (residuePowerClasses_holds p k L K O r A _ u hp.out.pos rs (fun c => ⟨⟨_, ok _⟩, (IsScalarTower.algebraMap_apply k k₀ L c).symm, Subtype.ext (Subtype.ext
      ((congrArg Subtype.val (rk _)).trans (IsScalarTower.algebraMap_apply k k₀ Ω c).symm))⟩) (fun a m => ⟨_, rfl, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, m⟩)⟩) u0 ku)
    obtain ⟨t, n, y, e2⟩ := t1 (i u) fun O' m n => (ku (O'.comap i) (fun c => show i _ ∈ O' by rw [IsScalarTower.algebraMap_apply k k₀ L, ik]; exact m _) fun a c => n _ (Finset.mem_image_of_mem _ c)).elim fun c e =>
      ⟨i c, by
        rw [← map_pow, ← map_mul]
        exact (O'.valuation_eq_one_iff _).1 ((((O'.comap i).valuation_eq_one_iff ⟨_, ((O'.comap i).valuation_le_one_iff _).1 e.le⟩).2 e).map (i.restrict _ O' fun _ h => h))⟩
    exact ⟨(⟨t, n⟩, ⟨s, m⟩), a, u, w, y, rfl, u0, e1, e2⟩
  rintro f f' ⟨t, s⟩ - hf ⟨a, u, w, h, e1, e2, e3, e4⟩ ⟨a', u', w', h', e1', e2', e3', e4'⟩
  refine ⟨f / f', ?_, (mul_div_cancel₀ _ (fieldElement_ne hf)).symm⟩
  have v1 := (un u).1 fun e => e2 (Subtype.ext e)
  have v2 := (un u').1 fun e => e2' (Subtype.ext e)
  have z1 : u.1 ≠ 0 := fun e => by simp [e] at v1
  have z2 : u'.1 ≠ 0 := fun e => by simp [e] at v2
  have hH : (h / h') ^ p = i (u / u') := by rw [map_div₀, e4, e4', div_pow, mul_div_mul_left _ _ (left_ne_zero_of_mul (e4 ▸ (map_ne_zero i).2 z1))]
  generalize h / h' = H at hH
  have vH : v x H = 1 := (pow_eq_one_iff_left hp.out.ne_zero).1 (by rw [← map_pow, hH, map_div₀, map_div₀, v1, v2, div_one])
  have H0 : H ≠ 0 := fun e => by simp [e] at vH
  have w0 : w ≠ 0 := fun e => e2 (by simp [e3, e, hp.out.ne_zero])
  have w1 : w' ≠ 0 := fun e => e2' (by simp [e3', e, hp.out.ne_zero])
  obtain ⟨ζ, hζ⟩ := exists_eq_algebraMap_mul_of_pow_eq_pow (k := k) hp.out.pos (x := ρ ⟨H, vH.le⟩) (y := (w / w').1) (mul_right_cancel₀ (b := r₀ u') (fun e => e2' (Subtype.ext e)) (by
    refine Eq.trans ?_ (congrArg Subtype.val (show r u = (w / w') ^ p * r u' by rw [e3, e3', div_pow]; field_simp))
    rw [← map_pow]
    exact (map_mul ρ _ _).symm.trans (congrArg ρ (Subtype.ext (show H ^ p * i u' = i u by rw [hH, ← map_mul, div_mul_cancel₀ _ z2]))))) fun e => div_ne_zero w0 w1 (Subtype.ext e)
  have : Algebra.IsAlgebraic M Ω := .tower_top (K := L) _
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨y, hy⟩ := ((kf_holds p M Ω (pn _ ((algebraMap L M).comp (algebraMap k L)))).1 inferInstance H.1 fun σ => by
    have sl : ∀ a, σ (algebraMap L Ω a) = algebraMap L Ω a := (σ.restrictScalars L).commutes
    let τ : Ω →ₐ[k₀] Ω := (σ.restrictScalars L).toAlgHom.restrictScalars k₀
    have sk : ∀ c : k', σ c ∈ k' := fun c => (map_mem_algebraicClosure_iff τ).2 c.2
    let s : L' →+* L' := τ.toRingHom.restrict _ _ fun z m => adjoin_induction k' (p := fun z _ => σ z ∈ L') (fun z m => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m; exact (sl a).symm ▸ mi a) (fun c => L'.algebraMap_mem ⟨_, sk c⟩) (fun _ _ _ _ a b => map_add σ _ _ ▸ add_mem a b)
      (fun _ _ a => map_inv₀ σ _ ▸ inv_mem a) (fun _ _ _ _ a b => map_mul σ _ _ ▸ mul_mem a b) m
    have sb : b ∉ (v x).valuationSubring.comap s := fun m => b2.not_ge ((Subtype.ext (σ.commutes ⟨_, subset_adjoin _ _ (Finset.mem_insert_self _ _)⟩) : s b = b) ▸ (m : v x (s b) ≤ 1))
    obtain ⟨y, e⟩ := c3 _ (fun e => sb (e.ge trivial)) fun c => c1 x ⟨_, sk c⟩
    obtain rfl : y = x := by_contra fun n => sb (e.ge (by simpa [n] using ((r2 _).2.1 b).1 b1 y))
    have eq : ((v y).comap s).IsEquiv (v y) := (Valuation.isEquiv_iff_valuationSubring _ _).2 e
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_pow_eq_pow (k := k') hp.out.pos (x := s H) (by rw [← map_pow, hH]; exact Subtype.ext (sl _)) H0
    have l := (hρ _ _).1 hζ
    have l' := eq.lt_one_iff_lt_one.2 l
    rw [Valuation.comap_apply, map_sub, show s (algebraMap k' L' (algebraMap k k' ζ * (w / w').1)) = algebraMap k' L' (algebraMap k k' ζ * (w / w').1) from Subtype.ext (σ.commutes ⟨_, km (algebraMap k K ζ * (w / w'))⟩)] at l'
    have := (v y).map_sub_lt l' l
    rw [sub_sub_sub_cancel_right, hc, ← sub_one_mul, map_mul, vH, mul_one] at this
    rw [((hρ ⟨_, c1 y c⟩ c).2 (by simp)).symm.trans ((hρ ⟨_, c1 y c⟩ 1).2 (by simpa using this)), map_one, one_mul] at hc
    exact congrArg Subtype.val hc).2 ⟨algebraMap L M (u / u'), (congrArg Subtype.val hH).symm⟩
  have hy : y ^ p = algebraMap L M (u / u') := Subtype.ext ((congrArg (· ^ p) hy).trans (congrArg Subtype.val hH))
  have := left_ne_zero_of_mul (e1 ▸ z1)
  have := left_ne_zero_of_mul (e1' ▸ z2)
  exact ⟨y * algebraMap L M (a' / a), by rw [mul_pow, hy, ← map_pow, ← map_mul, e1, e1', div_pow]; congr 1; field_simp⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem statement_of_riemann_inequality (ri : RiemannInequality₂) (pa : PowerValuesAtPlaces) : FV := by
  intro p hp k L _ _ _ _ A h0 fg
  have := fg_top_iff.1 fg
  obtain ⟨s, s1, -⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Algebra.trdeg k L = d := ⟨s.card, by simpa using s1.cardinalMk_eq_trdeg.symm⟩
  clear s1 s fg
  induction d generalizing L with
  | zero =>
    have := trdeg_eq_zero_iff.1 hd
    refine ⟨{1}, fun f _ => ?_⟩
    obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L)).2 f
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    exact ⟨1, by simp, algebraMap k L c, by simp⟩
  | succ d ih =>
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k L
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans hd)
    have i := hx.1.comp _ (e.symm.injective.comp (Fin.succ_injective d))
    let k₀ := adjoin k (Set.range (x ∘ e.symm ∘ Fin.succ))
    have t : Algebra.trdeg k k₀ = d := by
      have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin d) k)) (nonZeroDivisors (MvPolynomial (Fin d) k))
      rw [← i.aevalEquivField.trdeg_eq, ← trdeg_add_eq k (MvPolynomial (Fin d) k), trdeg_eq_zero (R := MvPolynomial _ _)]; simp
    have : Algebra.EssFiniteType k k₀ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_range _))
    refine finitelyManyClassesModPowers_of_finite_extensions ri pa (k₀ := k₀) (Ω := AlgebraicClosure L) h0 (fg_top_iff.2 (.of_comp k k₀ L)) ?_ (fun K _ A => ih K A (.comp k k₀ K) ?_) A
    · have := trdeg_add_eq k k₀ (A := L)
      rwa [t, hd, Nat.cast_succ, add_comm, add_comm _ 1, Cardinal.add_nat_inj] at this
    · rw [← (trdeg_eq_of_isAlgebraic_tower k k₀ K).1 (.of_finite _ _), t]
end ProPGrothendieck.MarkedExtensions₂
