import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SplitPrimeResidues
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.IntegralActionsConjugate
import Gln.GaussianModel.AllRanks.Heights.Pencil.ResidueField

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Function Far 𝔸 Matrix NumberField Lifting
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {ε : ℝ} (t : FarTest L n)

theorem exists_line (pos : 0 < ε) (A : ℕ) : ∃ ν : ℝ, ∀ p (𝕜 : Residue W p) (c : Crossing n p) g β S, #S ≤ A → 1 ≤ density g → (∀ x ∈ S, IsLow p x) →
    Set.InjOn (res p β) S → ∃ (k : ℤ) (d : c.α ⬝ᵥ (β + k • c.π) = 0) (bad : Finset _), #bad ≤ ν ∧ ∀ a ∉ bad, (∀ x ∈ S, res p (c.shear d a).π x = 0 → res p β x = 0) ∧
      𝕜.countOn t 1 S (res p (c.shear d a).π) (orders t g) ≤ 𝕜.countOn t 1 S (res p β) (orders t g) + ε := by
  classical
  choose C le using fun s => (t.label s).1.hasCompactSupport.exists_bound_of_continuous (by fun_prop)
  obtain ⟨κ, k0, large⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun s =>
    (eventually_ge_atTop (C s)).and (eventually_ge_atTop (2 * A / (t.kind (t.frame s)).1)))).exists
  refine ⟨A + (A ^ 2 + 4 * (A * κ) * κ * t.weight ^ 2 / ε ^ 2) + 1, fun p 𝕜 c g β S card one low inj => ?_⟩
  let T : Finset (ZMod p) := {b | 𝕜.countOn t 1 S (res p β) (orders t g) + ε ≤ 𝕜.countOn t 1 S (fun x => res p β x + b * res p c.π x) (orders t g)}
  have sc (w : Pos) := (𝕜.frames.scale_width (mul_pos w.2 one_pos)).trans (mul_one _)
  have few := 𝕜.card_solCount_le (fun s => 𝕜.frames.frame (t.kind (t.frame s) * 1)) (fun s => (sc _).ge.trans_lt' (t.kind _).2) t.frame (𝕜.neutral t.coeff)
    (fun s => (t.label s).2 / t.kind (t.frame s)) S (res p β) (res p c.π) (orders t g) (D := A * κ) (h := κ) pos (fun s => by
      have w := (t.kind (t.frame s)).2
      grw [sc, mul_sum, ← card, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x _ => (le_div_iff₀' w).1 (max_le ?_ (by positivity))
      exact div_le_div₀ k0 ((le_abs_self _).trans ((le ..).trans (large s).1)) w (le_mul_of_one_le_right w.le one))
    (fun s => by have w := (t.kind (t.frame s)).2; grw [sc, card, (large s).2]) inj (s := T) fun _ m => (mem_filter.1 m).2
  refine ⟨-c.α ⬝ᵥ β, by rw [dotProduct_add, dotProduct_smul, c.dot]; simp,
    insert 0 (((S.image fun x => -res p β x / res p c.π x) ∪ T).image fun b => (b + (c.α ⬝ᵥ β : ℤ))⁻¹), ?_, fun a good => ?_⟩
  · rw [weightOf_map, ← le_div_iff₀ (by positivity), sub_le_iff_le_add'] at few
    grw [card_insert_le, card_image_le, card_union_le, card_image_le]; push_cast; grw [few, card]; rfl
  have ne : a ≠ 0 := fun e => good (by simp [e])
  have good : a⁻¹ - (c.α ⬝ᵥ β : ℤ) ∉ _ ∪ T := fun m => good (mem_insert_of_mem (mem_image.2 ⟨_, m, by simp⟩))
  have eq x (m : x ∈ S) : res p (c.π + (a.val : ℤ) • (β + (-c.α ⬝ᵥ β) • c.π)) x = a * (res p β x + (a⁻¹ - (c.α ⬝ᵥ β : ℤ)) * res p c.π x) := by
    simp only [(low x m).res_add, (low x m).res_smul, Int.cast_natCast, ZMod.natCast_zmod_val, neg_dotProduct, Int.cast_neg]; field_simp; ring
  refine ⟨fun x m z => ?_, (𝕜.countOn_congr t one_pos ne eq).trans_le (not_lt.1 fun h => good (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h.le⟩)))⟩
  have z := (mul_eq_zero.1 ((eq x m).symm.trans z)).resolve_left ne
  by_cases o : res p c.π x = 0
  · simpa [o] using z
  exact (good (mem_union_left _ (mem_image.2 ⟨x, m, by rw [div_eq_iff o]; linear_combination -z⟩))).elim

omit [HasField n] in
theorem continuous_address (x : Fin n → ℚ) : Continuous fun g => address g x := by simp only [address_apply]; fun_prop

omit [HasField n] in
theorem continuous_dual : Continuous (dualGL (ι := Fin n)) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem exists_direction (pos : 0 < ε) (h : GL (Fin n) 𝔸) {K} (k : IsCompact K) : ∃ (β : _) (S : Finset _), intDir β ∈ linearAt h ∧
    FarPoint.count W ⟨h, intDir β⟩ t ≤ leastCount W t h + ε ∧ (∀ᶠ p in largeSplit n, ∀ 𝕜 : Residue W p, Set.InjOn (res p (resDir 𝕜 (intDir β))) S) ∧
      ∀ᶠ g in 𝓝 h, (∀ x, address g x ∈ K → x ∈ S) ∧ ∀ p (𝕜 : Residue W p) a, 𝕜.countOn t 1 S a (orders t g) ≤ 𝕜.countOn t 1 S a (orders t h) + ε := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  obtain ⟨C, c, near⟩ := exists_compact_mem_nhds h⁻¹.1
  have f := finite_address 1 ((c.prod k).image (f := fun x => x.1 *ᵥ x.2) (by fun_prop))
  obtain ⟨β, lin, inj, le⟩ := exists_int_direction W (fun _ : Unit => t) h (f.image (address h)).isCompact pos
  obtain ⟨η, η0, fine⟩ := exists_pos_mul_lt pos t.weight
  refine ⟨β, f.toFinset, lin, le (), ?_, ?_⟩
  · refine (f.toFinset.eventually_all.2 fun x a => f.toFinset.eventually_all.2 fun y b => (?_ : ∀ᶠ p in _, ∀ 𝕜 : Residue W p,
      res p (resDir 𝕜 (intDir β)) x = res p (resDir 𝕜 (intDir β)) y → x = y)).mono fun p h 𝕜 x a y b => h x a y b 𝕜
    obtain rfl | ne := eq_or_ne x y
    · simp
    have ne := inj.ne ⟨x, f.mem_toFinset.1 a, rfl⟩ ⟨y, f.mem_toFinset.1 b, rfl⟩ ne
    rw [Lifting.site_intDir, Lifting.site_intDir, (embeddingInAlgebraicClosure₂ n).injective.ne_iff, ← sub_ne_zero] at ne
    filter_upwards [eventually_not_has W ne, eventually_splits, largeSplit_le ((eventually_isLow x).and (eventually_isLow y))] with p no split low 𝕜 e
    have has {t} := has_site (x := ⟨h, intDir β⟩) (t := t) (has_resDir 𝕜 split β)
    refine (no 𝕜 ?_).elim
    rw [map_sub, ← Lifting.site_intDir h, ← Lifting.site_intDir h, ← sub_eq_zero.2 e]; exact has_sub (has low.1) (has low.2)
  have _ s x : Continuous (orders t · s x) := ((t.label s).1.continuous.comp (continuous_address x)).div
    (continuous_const.mul (continuous_absDet.inv₀ fun g => (absDet_pos g).ne')) fun g => (mul_pos (t.kind _).2 (density_pos g)).ne'
  filter_upwards [Units.continuous_coe_inv.tendsto h near, eventually_all.2 fun s =>
    (Continuous.tendsto' (f := fun g => ∑ x ∈ f.toFinset, |orders t g s x - orders t h s x|) (by fun_prop) h 0 (by simp)).eventually_le_const η0] with g m l
  exact ⟨fun x a => f.mem_toFinset.2 ⟨(_, _), ⟨m, a⟩, by rw [← inv_mul_cancel g, address_mul]; rfl⟩, fun p 𝕜 a => (𝕜.countOn_le t l).trans (by linarith)⟩

omit [HasField n] in
theorem exists_reduced {R} (r : R ∈ recedingFilter n) : ∃ R' ∈ recedingFilter n, ∀ D, ∃ C ⊆ R, IsCompact C ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ g ∈ R', finiteGL g ∈ integralGL _ → density g ≤ D →
    ∃ γ, g * ratGL γ ∈ C ∧ ∀ i, ∃ z : Fin n → ℤ, (N : ℚ) • γ⁻¹.1 i = (z · : _ → ℚ) := by
  obtain ⟨K, k, good⟩ := hasBasis_recedingFilter_dual.mem_iff.1 r
  obtain ⟨O, o, sub⟩ := exists_compact_superset (k.insert 0)
  refine ⟨_, hasBasis_recedingFilter_dual.mem_of_mem o, fun D => ?_⟩
  have dual (h : GL (Fin n) 𝔸) x : rat x ᵥ* h⁻¹.1 = address (dualGL h) x := (mulVec_transpose ..).symm
  simp only [Set.mem_ofPred_eq, dual] at good ⊢
  obtain ⟨C, compact, reduce⟩ := mahler (mem_interior_iff_mem_nhds.1 (sub (.inl rfl))) D
  obtain ⟨N, z, _, int⟩ := exists_integer (isCompact_iUnion fun i => compact.image (continuous_address (Pi.single i 1)))
  refine ⟨_, ?_, (compact.image continuous_dual).inter_right (isClosed_iInter fun x => isClosed_iInter fun _ : x ≠ 0 =>
    (isOpen_interior (s := O)).isClosed_compl.preimage ((continuous_address x).comp continuous_dual)), N, z, fun g apart i bound => ?_⟩
  · exact fun h c => good fun x m => by_contra fun ne => Set.mem_iInter₂.1 c.2 x ne (sub (.inr m))
  obtain ⟨γ, mem⟩ := reduce (dualGL g) ((absDet_dualGL g).trans_le bound) apart
  let δ : GL (Fin n) ℚ := ⟨γ⁻¹.1ᵀ, γ.1ᵀ, by rw [← transpose_mul, γ.mul_inv, transpose_one], by rw [← transpose_mul, γ.inv_mul, transpose_one]⟩
  have e : dualGL (g * ratGL δ) = dualGL g * ratGL γ := map_mul ..
  refine ⟨δ, ⟨⟨_, mem, by rw [← e, dualGL_dualGL]⟩, Set.mem_iInter₂.2 fun x ne m => ne (mulVec_injective_iff_isUnit.2 γ.isUnit
    ((apart _ (by rw [← address_mul_rat, ← e]; exact interior_subset m)).trans (mulVec_zero _).symm))⟩, fun j => ?_⟩
  exact (int _ (integral_dual i) (δ⁻¹.1 j) (Set.mem_iUnion_of_mem j ⟨_, mem, (address_mul_rat γ).trans (congrArg _ (mulVec_single_one ..))⟩)).imp fun _ => And.left

theorem exists_directions (pos : 0 < ε) : ∃ R ∈ recedingFilter n, ∀ D K, IsCompact K → ∃ (J : Finset (GL (Fin n) 𝔸)) (π : _ → Fin n → 𝓞 (Fld n)) (A : ℕ),
    ∀ᶠ p in largeSplit n, ∀ 𝕜 : Residue W p,
      (∀ h ∈ J, t.value 𝕜.neutral (𝕜.farModel h (resDir 𝕜 (intDir (π h))) (density h)⁻¹) ≤ FarPoint.count W ⟨h, intDir (π h)⟩ t + ε) →
      ∀ g ∈ R, IsStable g → finiteGL g ∈ integralGL _ → density g ≤ D → ∃ (β : Fin n → ℤ) (S : _), (∃ b ∈ linearAt g, ∀ i, 𝕜.Has (b i) (β i)) ∧ #S ≤ A ∧
        (∀ x, address g x ∈ K → x ∈ S) ∧ (∀ s, vectors g (t.label s).1 ⊆ S) ∧
        (∀ x ∈ S, IsLow p x) ∧ Set.InjOn (res p β) S ∧ 𝕜.countOn t 1 S (res p β) (orders t g) ≤ genericCount W t + 4 * ε := by
  obtain ⟨R, r, reduce⟩ := exists_reduced (eventually_stableRecedingFilter.1 ((tendsto_leastCount W t).eventually_le_const (lt_add_of_pos_right _ pos)))
  refine ⟨R, r, fun D K k => ?_⟩
  obtain ⟨C, good, compact, N, z, reduce⟩ := reduce D
  choose π S lin least inj near using fun h => exists_direction W t pos h (k.union (isCompact_iUnion fun s => (t.label s).1.hasCompactSupport))
  obtain ⟨J, centre, cover⟩ := compact.elim_nhds_subcover _ fun h _ => (eventually_linear h).and (near h)
  refine ⟨J, π, J.sup fun h => #(S h), ?_⟩
  filter_upwards [J.eventually_all.2 fun h _ => (inj h).and (Eventually.filter_mono largeSplit_le ((S h).eventually_all.2 fun x _ =>
    (eventually_isLow x).and (eventually_isLow_of_compact (compact.image (continuous_address x))))), eventually_splits,
    (eventually_unit (Nat.cast_ne_zero.2 z)).filter_mono largeSplit_le] with p large split unit 𝕜 small g far stable int bound
  obtain ⟨γ, mem, rows⟩ := reduce g far int bound
  choose Z rows using rows
  let f : (Fin n → ℚ) ≃ _ := ⟨(γ.1 *ᵥ ·), (γ⁻¹.1 *ᵥ ·), fun _ => by simp, fun _ => by simp⟩
  have addr x : address (g * ratGL γ) x = address g (f x) := address_mul_rat γ
  have same : density (g * ratGL γ) = density g := by simp [density]
  obtain ⟨h, j, act, all, le⟩ := Set.mem_iUnion₂.1 (cover mem)
  obtain ⟨stable', act⟩ := act (stable.mul_rat γ)
  obtain ⟨inj, low⟩ := large h j
  have low' x (m : x ∈ S h) : IsLow p (f x) := (low x m).2 _ _ int ⟨_, mem, addr x⟩
  let b : FarPoint n := ⟨g, (N : Qbar) • intDir (π h) ᵥ* γ⁻¹.1.map (↑)⟩
  have has i : 𝕜.Has (b.α i) ((resDir 𝕜 (intDir (π h)) ᵥ* .of Z) i) := by
    have e k : (Z k i : Qbar) = N * γ⁻¹.1 k i := by exact_mod_cast (congrFun (rows k) i).symm
    convert has_sum (S := univ) fun k => has_mul (has_resDir 𝕜 split (π h) k) (𝕜.has_int (Z k i)) using 1
    · simp only [b, e, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum, map_apply, mul_left_comm (N : Qbar)]
    · simp [vecMul, dotProduct]
  have eq x (m : x ∈ S h) : res p (resDir 𝕜 (intDir (π h)) ᵥ* .of Z) (f x) = (N : ℤ) * res p (resDir 𝕜 (intDir (π h))) x := by
    refine has_unique (has_site has (low' x m)) ?_
    convert has_mul (𝕜.has_int N) (has_site (x := ⟨h, _⟩) (has_resDir 𝕜 split (π h)) (low x m).1) using 1
    have : γ⁻¹.1.map (↑) *ᵥ (f x · : _ → Qbar) = (x · : _ → Qbar) := funext fun i =>
      ((Rat.castHom Qbar).map_mulVec γ⁻¹.1 (f x) i).symm.trans congr(($(f.left_inv x) i : Qbar))
    change (f x · : _ → Qbar) ⬝ᵥ (N : Qbar) • _ = _
    rw [dotProduct_smul, dotProduct_comm, ← dotProduct_mulVec, this, dotProduct_comm, Int.cast_natCast]; rfl
  refine ⟨_, (S h).map f, ⟨b.α, Submodule.smul_mem _ _ (vecMul_mem_linearAt (lin h) fun c => by rw [act, stable.multAt_mul_rat, Units.mul_inv_cancel_right]), has⟩,
    (card_map _).trans_le (le_sup (f := fun h => #(S h)) j), f.surjective.forall.2 fun x m => ?_, fun s => f.surjective.forall.2 fun x m => ?_, forall_mem_map.2 low', ?_, ?_⟩
  · exact mem_map_of_mem _ (all x (.inl (addr x ▸ m)))
  · exact mem_map_of_mem _ (all x (.inr (Set.mem_iUnion_of_mem s (subset_tsupport _ (addr x ▸ mem_vectors.1 m)))))
  · rw [coe_map]; exact .image_of_comp fun x a y b e => inj 𝕜 a b (mul_left_cancel₀ unit ((eq x a).symm.trans (e.trans (eq y b))))
  have small := small h j
  rw [𝕜.value_eq_countOn t fun s x m => (near h).self_of_nhds.1 x (.inr (Set.mem_iUnion_of_mem s (subset_tsupport _ (mem_vectors.1 m)))),
    inv_mul_cancel₀ (density_pos h).ne'] at small
  rw [𝕜.countOn_map, f.coe_toEmbedding, 𝕜.countOn_congr t one_pos unit eq]
  refine le_trans (le_of_eq (congrArg _ (by ext; simp only [orders, addr, same]))) ((le p 𝕜 _).trans ?_)
  linarith [least h, good (centre h j) stable']

theorem second_pencil [NeZero n] (pos : 0 < ε) : ∀ᶠ B in atTop, ∀ D, ∃ (J : Finset (GL (Fin n) 𝔸)) (π : _ → Fin n → 𝓞 (Fld n)) (ν : ℝ),
    ∀ᶠ p in largeSplit n, ∀ 𝕜 : Residue W p,
      (∀ h ∈ J, t.value 𝕜.neutral (𝕜.farModel h (resDir 𝕜 (intDir (π h))) (density h)⁻¹) ≤ FarPoint.count W ⟨h, intDir (π h)⟩ t + ε) →
      ∀ (c : Crossing n p) y, 𝕜.Lifts (twist n * c.h) c.π y → c.Apart B → density c.h ≤ D → ∃ (e : _) (d : c.α ⬝ᵥ e = 0) (bad : Finset _), #bad ≤ ν ∧ ∀ a ∉ bad,
        (c.shear d a).swap.Apart B ∧ (∃ y, 𝕜.Lifts (twist n * c.h) (c.shear d a).π y) ∧
          t.value 𝕜.neutral (𝕜.farModel (twist n * c.h) (c.shear d a).π (density c.h)⁻¹) ≤ genericCount W t + 6 * ε := by
  obtain ⟨R, r, h⟩ := exists_directions W t pos
  filter_upwards [Lifting.eventually_far ((eventually_value_agree W t pos).and
    ((eventually_of_agree (((tendsto_density (n := n)).eventually_ge_atTop 1).and r)).prod_inr _))] with B far D
  obtain ⟨J, π, A, h⟩ := h D _ ((𝔸.split _).symm.isCompact_preimage.2 ((isCompact_closedBall 0 B).prod (isCompact_lattice (q := 1))))
  obtain ⟨ν, line⟩ := exists_line W t pos A
  refine ⟨J, π, ν, h.mono fun p h 𝕜 small c y l apart bound => ?_⟩
  obtain ⟨near, far⟩ := far p c apart
  obtain ⟨one, far⟩ := far p y.g l.agree
  have same := (density_twist_mul c.h).symm.trans l.agree.density_eq
  obtain ⟨β, S, ⟨b, lin, has⟩, card, all, sub, low, inj, le⟩ := h 𝕜 small y.g far l.linear.stable l.agree.2 (same ▸ bound)
  obtain ⟨k, d, bad, few, good⟩ := line p 𝕜 c y.g β S card one low inj
  refine ⟨_, d, bad, few, fun a m => ⟨(Crossing.apart_iff _).2 ⟨apart.le, fun z short dvd => ?_⟩,
    ⟨⟨y.g, y.α + ((a.val : ℤ) : Qbar) • (b + (k : Qbar) • y.α)⟩, ⟨l.linear.stable, add_mem l.linear.mem (Submodule.smul_mem _ _ (add_mem lin (Submodule.smul_mem _ _ l.linear.mem)))⟩,
      l.agree, fun i => ?_⟩, ?_⟩⟩
  · have mem := all (z ·) ⟨mem_closedBall_zero_iff.2 (show ‖real (address y.g _)‖ ≤ B by rw [← l.agree.real_address, address_mul, norm_real_twist]; exact short),
      (address_mem_lattice l.agree.2).2 (ratToFinite_mem_lattice.2 (by simp))⟩
    simpa [funext_iff] using inj mem (all 0 (by rw [map_zero]; exact ⟨Metric.mem_closedBall_self ((norm_nonneg _).trans short), zero_mem _⟩))
      (((good a m).1 _ mem ((res_int z).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dvd))).trans (by simp [res]))
  · convert has_add (l.has i) (has_mul (𝕜.has_int a.val) (has_add (has i) (has_mul (𝕜.has_int k) (l.has i)))) using 1 <;> simp [-ZMod.natCast_val, mul_add]
  have near := le_of_abs_le (near y.g l.agree 𝕜 (c.shear d a).π (density y.g)⁻¹)
  rw [𝕜.value_eq_countOn t sub, inv_mul_cancel₀ (density_pos _).ne', ← same] at near
  linarith [(good a m).2]

end Grand.Mirror
