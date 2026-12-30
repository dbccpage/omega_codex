import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.MeasureExtension
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Germs

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Support Set Filter Topology
open scoped Matrix
open Function (update)

instance {ι : Type*} {F : Filter ι} [CountableInterFilter F] (Z : Sizes F) : Values.IsComplete Z.germs where
  out {X} := by
    rintro ⟨_, C, bC, rfl⟩ h
    choose x b e using fun j => (X j).2
    obtain rfl : X = fun j => ⟨_, x j, b j, rfl⟩ := funext fun j => Subtype.ext (e j)
    have all : ∀ᶠ t in F, ∀ i j, i ≤ j → |x j t - x i t| ≤ (i + 1 : ℝ)⁻¹ • C t := by simp only [eventually_countable_forall]; exact h
    have lim (t : ι) : ∃ y, |y| ≤ |x 0 t| + |C t| ∧
        ((∀ i j, i ≤ j → |x j t - x i t| ≤ (i + 1 : ℝ)⁻¹ • C t) → ∀ i : ℕ, |y - x i t| ≤ (i + 1 : ℝ)⁻¹ • C t) := by
      refine (em _).elim (fun h => (Values.IsComplete.out (x := (x · t)) (C := C t) h).imp fun y l => ⟨?_, fun _ => l⟩) fun h => ⟨x 0 t, by simp, (h · |>.elim)⟩
      have := l 0
      simp only [Nat.cast_zero, zero_add, inv_one, one_smul] at this
      linarith [abs_sub_abs_le_abs_sub y (x 0 t), le_abs_self (C t)]
    choose y le near using lim
    exact ⟨⟨_, y, (b 0).of_le bC le, rfl⟩, fun i => all.mono fun t h => near t h i⟩

namespace Half
variable {n j : ℕ} [HasField n] {P : Type} [Divisors P] {E : Type*} [Values E] [Values.IsComplete E] {S : Support P n} (I : Degree S E)
  {c : P → Chain n} {w : ℝ} {u u' : P → ℝ} {l : Multiset (P → ℝ)} {K : Set (Fin (j + 1) → Fin n → 𝔸)} {f : (Fin (j + 1) → Fin n → 𝔸) → ℝ}
  {v : Fin (j + 1) → Fin n → 𝔸} (h : Leg S c w)

def measure (l : Multiset (P → ℝ)) {j : ℕ} : ((Fin (j + 1) → Fin n → 𝔸) → ℝ) →ₗ[ℝ] E := (exists_isMeasure I h l j).choose

theorem isMeasure (l) {j} : IsMeasure (j := j) I c w l (measure I h l) := (exists_isMeasure I h l j).choose_spec

omit [HasField n] in
theorem div_of_mem_domain : v ∈ domain S c w l → ∀ u ∈ l, S.IsDiv u | ⟨_, _, V⟩, u, m => V.div u (by simp [m])

theorem eventually_measure (m : v ∈ domain S c w l) :
    ∀ᶠ g in shrinking v, S.Proper (factors c w .univ g + l) ∧ measure I h l (tensor g) = I.deg (factors c w .univ g + l) :=
  have ⟨K, o, s, k⟩ := local_compact_nhds (isOpen_domain.mem_nhds m)
  eventually_shrinking.2 ⟨K, o, fun g sub => ⟨(tame_compact I h (div_of_mem_domain m) k s).proper sub,
    (isMeasure I h l).eq (div_of_mem_domain m) k s _ (Submodule.subset_span ⟨g, sub, rfl⟩)⟩⟩

theorem measure_ext {Ω L} (b : IsBounded Ω L) (o : IsOpen Ω) (k : IsCompact K) (hf : IsWeight K f)
    (loc : ∀ v ∈ K, v ∈ domain S c w l ∧ v ∈ Ω ∧ ∀ᶠ g in shrinking v, I.deg (factors c w .univ g + l) = L (tensor g)) : measure I h l f = L f :=
  (isMeasure I h l).bounded.ext b isOpen_domain o k hf fun v m => have ⟨a, b, e⟩ := loc v m
    ⟨a, b, ((eventually_measure I h a).and e).mono fun _ e => e.1.2.trans e.2⟩

omit [HasField n] in
theorem mem_domain_of_eventually (z : ∀ i, v i ≠ 0) (H : ∀ᶠ g in shrinking v, S.Proper (factors c w .univ g + l)) : v ∈ domain S c w l := by
  obtain ⟨U, o, H⟩ := eventually_shrinking.1 H
  rw [nhds_pi, mem_pi'] at o
  obtain ⟨_, N, o, sub⟩ := o
  choose g b using fun i => Chain.exists_bump_at (inter_mem (o i) (compl_singleton_mem_nhds (z i)))
  exact ⟨g, fun i => ⟨(b i).nonneg, (b i).eq_zero (·.2 rfl), (b i).eq_one rfl ▸ one_pos⟩,
    H g fun y z => sub fun i _ => (not_imp_comm.1 (b i).eq_zero (Finset.prod_ne_zero_iff.1 z i (by simp))).1⟩

theorem measure_ext' {Ω L} (b : IsBounded Ω L) (o : IsOpen Ω) (k : IsCompact K) (hf : IsWeight K f) (s : K ⊆ Ω) {l'} (s' : K ⊆ domain S c w l')
    (loc : ∀ v ∈ K, ∀ᶠ g in shrinking v, S.Proper (factors c w .univ g + l) ∧ I.deg (factors c w .univ g + l) = L (tensor g)) : measure I h l f = L f :=
  measure_ext I h b o k hf fun v m => have e := eventually_and.1 (loc v m); ⟨mem_domain_of_eventually (ne_zero_of_mem_domain · (s' m)) e.1, s m, e.2⟩

theorem measure_add (k : IsCompact K) (a : K ⊆ domain S c w (u ::ₘ l)) (b : K ⊆ domain S c w (u' ::ₘ l)) (hf : IsWeight K f) :
    measure I h ((u + u') ::ₘ l) f = measure I h (u ::ₘ l) f + measure I h (u' ::ₘ l) f :=
  measure_ext' I h ((isMeasure I h _).bounded.add (isMeasure I h _).bounded) (isOpen_domain.inter isOpen_domain) k hf (subset_inter a b) a fun v m => by
    filter_upwards [eventually_measure I h (a m), eventually_measure I h (b m)] with g ⟨x, e⟩ ⟨y, e'⟩
    simp only [LinearMap.add_apply, e, e', Multiset.add_cons] at x y ⊢
    exact ⟨proper_add x y, I.add x y⟩

theorem measure_smul (r : ℝ) (k : IsCompact K) (a : K ⊆ domain S c w (u ::ₘ l)) (hf : IsWeight K f) :
    measure I h ((r • u) ::ₘ l) f = r • measure I h (u ::ₘ l) f :=
  measure_ext' I h ((isMeasure I h _).bounded.smul r) isOpen_domain k hf a a fun v m => (eventually_measure I h (a m)).mono fun g ⟨x, e⟩ => by
    simp only [LinearMap.smul_apply, e, Multiset.add_cons] at x ⊢
    exact ⟨proper_of_le x ((x.div u (by simp)).smul r) |r| (by simp), I.smul r x⟩

theorem measure_unit (m : u ∈ units P) (k : IsCompact K) (a : K ⊆ domain S c w l) (hf : IsWeight K f) : measure I h (u ::ₘ l) f = 0 :=
  measure_ext' I h .zero isOpen_domain k hf a a fun v x => (eventually_measure I h (a x)).mono fun g ⟨x, _⟩ => by
    rw [Multiset.add_cons]
    exact ⟨proper_cons x (.of_divisor (.of_unit m)), I.flat x (.of_unit m) (.of_unit (neg_mem m)) (null_of_small .zero (by simp))⟩

theorem measure_null (k : IsCompact K) (a : K ⊆ domain S c w l) (hf : IsWeight K f) (N : ∀ v ∈ K, ∃ g : Fin (j + 1) → Test (Fin n) ℝ,
    (∀ i, (∀ y, 0 ≤ g i y) ∧ g i 0 = 0 ∧ 0 < g i (v i)) ∧ S.Null (factors c w .univ g + l)) : measure I h l f = 0 := by
  refine measure_ext' I h .zero isOpen_domain k hf a a fun v m => ?_
  obtain ⟨χ, b, N⟩ := N v m
  filter_upwards [eventually_measure I h (a m), eventually_shrinking.2 ⟨_, eventually_all.2 fun i : Fin (j + 1) =>
    ((continuous_apply i).tendsto v).eventually (((χ i).continuous.tendsto (v i)).eventually (le_mem_nhds (half_lt_self (b i).2.2))), fun _ => id⟩] with g ⟨V, _⟩ s
  obtain ⟨i, z⟩ | all := tensor_cases g
  · exact (deg_of_zero (I := I) h (div_of_mem_domain (a m)) z).imp_right (congrArg Prod.snd)
  exact ⟨V, I.null V.div (isLower_null N (.add (Multiset.forall_mem_map_iff.2 fun i e => ⟨_, Multiset.mem_map_of_mem _ e, _, fun p =>
    (abs_half_le _ (b i).2.1 (abs_le_mul_of_subset (b i).1 (half_pos (b i).2.2) fun y z => (all i y z).elim fun v e => e.2 ▸ s v e.1 i)).trans_eq
    (congrArg _ (abs_of_nonneg (half_nonneg _ (b i).1 (b i).2.1)).symm)⟩) .rfl))⟩

theorem measure_cons {φ : Test (Fin n) ℝ} (k : IsCompact K) (a : K ⊆ domain S c w l) (hf : IsWeight K f) (cφ : HasCompactSupport φ) (z : 0 ∉ tsupport φ) :
    measure I h (halves c w φ ::ₘ l) f = measure I h l fun v : Fin (j + 2) → _ => φ (v 0) * f (Fin.tail v) := by
  have big {K : Set (Fin (j + 1) → Fin n → 𝔸)} (k : IsCompact K) (s : K ⊆ domain S c w l) :
      ∃ K', IsCompact K' ∧ K' ⊆ domain S c w l ∧ ∀ v : Fin (j + 2) → _, φ (v 0) ≠ 0 → Fin.tail v ∈ K → v ∈ K' := by
    refine ⟨_, (IsCompact.prod cφ k).image (continuous_fst.finCons (A := fun _ => _) continuous_snd), forall_mem_image.2 fun y m => ?_,
      fun v a b => ⟨(v 0, Fin.tail v), ⟨subset_tsupport _ a, b⟩, by simp⟩⟩
    obtain ⟨g, b, V⟩ := s m.2
    obtain ⟨χ, B⟩ := Chain.exists_bump_at (compl_singleton_mem_nhds (ne_of_mem_of_not_mem m.1 z))
    exact ⟨Fin.cons χ g, Fin.cases ⟨B.nonneg, B.eq_zero (· rfl), one_pos.trans_eq (B.eq_one rfl).symm⟩ b, by
      rw [factors_succ, Multiset.cons_add]; exact proper_cons V (h.isDiv _)⟩
  let T : ((Fin (j + 1) → Fin n → 𝔸) → ℝ) →ₗ[ℝ] (Fin (j + 2) → Fin n → 𝔸) → ℝ := .pi fun v => φ (v 0) • .proj (Fin.tail v)
  refine measure_ext' I h (L := measure I h l ∘ₗ T) (fun K s k => ?_) isOpen_domain k hf a a fun v m => ?_
  · obtain ⟨K', k, s, H⟩ := big k s
    obtain ⟨C, B⟩ := (isMeasure I h l).bounded K' s k
    exact ⟨_, fun f hf le => IsWeight.abs_le (w := fun v => φ (v 0) * f (Fin.tail v))
      ⟨by have := hf.1; fun_prop, fun z => H _ (left_ne_zero_of_mul z) (hf.mem (right_ne_zero_of_mul z))⟩ B (φ.seminorm_nonneg 0)
      fun v => (abs_mul ..).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (le _)).trans (φ.norm_le_seminorm 0 _))⟩
  obtain ⟨K, o, s, k⟩ := local_compact_nhds (isOpen_domain.mem_nhds (a m))
  obtain ⟨K', k, s, H⟩ := big k s
  filter_upwards [eventually_measure I h (a m), eventually_shrinking.2 ⟨_, o, fun _ => id⟩] with g ⟨V, _⟩ sub
  have e : tensor (Fin.cons φ g) = T (tensor g) := funext fun _ => Fin.prod_univ_succ _
  rw [Multiset.add_cons]
  refine ⟨proper_cons V (h.isDiv _), Eq.symm <| (isMeasure I h l).eq (div_of_mem_domain (a m)) k s (_, _) (Submodule.subset_span ⟨Fin.cons φ g, ?_⟩)⟩
  rw [e, factors_succ, Multiset.cons_add]
  exact ⟨fun v z => H _ (left_ne_zero_of_mul z) (sub _ (right_ne_zero_of_mul z)), rfl⟩

theorem measure_comp {T T' : (Fin (j + 1) → Fin n → 𝔸) → Fin (j + 1) → Fin n → 𝔸} (a : Continuous T) (b : Continuous T') (e : ∀ v, T' (T v) = v)
    (k : IsCompact K) (hf : IsWeight K f) (loc : ∀ v ∈ K, v ∈ domain S c w l ∧ T' v ∈ domain S c w l ∧
      ∀ᶠ g in shrinking v, I.deg (factors c w .univ g + l) = measure I h l (tensor g ∘ T)) : measure I h l f = measure I h l (f ∘ T) :=
  measure_ext I h (L := measure I h l ∘ₗ .funLeft ℝ ℝ T) (fun _ s k => ((isMeasure I h l).bounded _ (image_subset_iff.2 s) (k.image b)).imp
    fun _ B _ hf le => B _ ⟨hf.1.comp a, fun z => ⟨_, hf.mem z, e _⟩⟩ fun _ => le _) (isOpen_domain.preimage b) k hf loc

theorem swap_swap {G : Type*} [AddCommGroup G] {i k : Fin (j + 1)} (ne : k ≠ i) (v : Fin (j + 1) → G) : swap i k (swap i k v) = v := by simp [swap, ne]

theorem measure_swap {i k : Fin (j + 1)} (ne : k ≠ i) (cK : IsCompact K) (s : ∀ v ∈ K, v ∈ domain S c w l ∧ v k ≠ v i) (hf : IsWeight K f) :
    measure I h l f = measure I h l (f ∘ swap i k) := by
  have cont : Continuous (swap i k (G := Fin n → 𝔸)) := by unfold swap; fun_prop
  refine measure_comp I h cont cont (swap_swap ne) cK hf fun v m => ?_
  obtain ⟨m, z⟩ := s v m
  have m' := (exists_swap I h ne m z).1
  obtain ⟨-, U, o, U', o', B, hB⟩ := exists_swap I h ne m' (by simpa [swap, ne, eq_comm (a := v k)] using ne_zero_of_mem_domain i m)
  obtain ⟨K', o, sub, k'⟩ := local_compact_nhds (inter_mem o (isOpen_domain.mem_nhds m'))
  obtain ⟨K, o, s, cK⟩ := local_compact_nhds (interior_mem_nhds.2 o)
  obtain ⟨sU, sD⟩ := subset_inter_iff.1 sub
  obtain ⟨C, hC⟩ := (isMeasure I h l).bounded K' sD k'
  refine ⟨m, m', eventually_shrinking.2 ⟨_, inter_mem (swap_swap ne v ▸ o') (cont.tendsto v o), fun g hg =>
    sub_eq_zero.1 (Values.eq_zero (y := B + C) fun ε hε => ?_)⟩⟩
  have W : IsWeight K (tensor g ∘ swap i k) := ⟨(tensor_mem hg).1.comp cont, fun {y} z => swap_swap ne y ▸ (hg _ z).2⟩
  obtain ⟨z, mem, wz, near⟩ := exists_tensors I cK s W c w l hε
  have := ((W.mono (s.trans interior_subset)).sub wz).abs_le hC hε.le near
  rw [map_sub, (isMeasure I h l).eq (div_of_mem_domain m) k' sD z mem, abs_sub_comm] at this
  grw [← sub_add_sub_cancel _ z.2, abs_add_le, this, hB g (hg · · |>.1) z (tensors_mono I sU mem) ε hε near, smul_add]

def scale (i : Fin (j + 1)) (a : (Fld n)ˣ) (v : Fin (j + 1) → Fin n → 𝔸) : Fin (j + 1) → Fin n → 𝔸 := update v i ((multGL n a).1 *ᵥ v i)

include h in
omit [Values.IsComplete E] in
theorem deg_scale {g : Fin (j + 1) → Test (Fin n) ℝ} (i a) (V : S.Proper (factors c w .univ g + l)) :
    S.Proper (factors c w .univ (update g i (multGL n a • g i)) + l) ∧
    I.deg (factors c w .univ (update g i (multGL n a • g i)) + l) = I.deg (factors c w .univ g + l) := by
  have split (φ : Test (Fin n) ℝ) : factors c w .univ (update g i φ) + l = halves c w φ ::ₘ (factors c w .univ (g ∘ i.succAbove) + l) := by
    rw [factors, Fin.univ_succAbove _ i, Finset.cons_val, Multiset.map_cons, Multiset.cons_add, Finset.map_val, Multiset.map_map]
    simp [factors, Function.comp_def]
  have e := split (g i)
  rw [Function.update_eq_self] at e
  rw [e] at V
  rw [e, split]
  have s := h.small (tiny_half_mult h.units h.fixed h.pos a (g i))
  exact ⟨⟨Multiset.forall_mem_cons.2 ⟨h.isDiv _, (Multiset.forall_mem_cons.1 V.div).2⟩, vertical_of_le V.vertical s (Multiset.forall_mem_cons.2
    ⟨fun p => ⟨_, Multiset.mem_cons_self .., norm_le_norm_add_norm_sub' (E := ℝ) ..⟩, fun u x p => ⟨u, Multiset.mem_cons_of_mem x, by simp⟩⟩)⟩,
    deg_congr I V (h.isDiv _) (null_of_small s (Multiset.mem_cons_self ..))⟩

include I h in
omit [Values.IsComplete E] in
theorem scale_mem (i a) : v ∈ domain S c w l → scale i a v ∈ domain S c w l
  | ⟨g, b, V⟩ => ⟨_, fun k => by obtain rfl | ne := eq_or_ne k i <;> simp [scale, *], (deg_scale I h i a V).1⟩

theorem measure_scale (i a) (k : IsCompact K) (s : K ⊆ domain S c w l) (hf : IsWeight K f) : measure I h l f = measure I h l (f ∘ scale i a) := by
  have cont (a : (Fld n)ˣ) : Continuous (scale i a) := by unfold scale; fun_prop
  have inv (v : Fin (j + 1) → Fin n → 𝔸) : scale i a⁻¹ (scale i a v) = v := by simp [scale]
  refine measure_comp I h (cont a) (cont a⁻¹) inv k hf fun v m => ⟨s m, scale_mem I h i _ (s m), ?_⟩
  obtain ⟨U, o, H⟩ := eventually_shrinking.1 (eventually_measure I h (scale_mem I h i a⁻¹ (s m)))
  filter_upwards [eventually_measure I h (s m), eventually_shrinking.2 ⟨_, (cont a⁻¹).tendsto v o, fun _ => id⟩] with g ⟨V, _⟩ sub
  have e : tensor (update g i (multGL n a⁻¹ • g i)) = tensor g ∘ scale i a :=
    funext fun v => Finset.prod_congr rfl fun k _ => by obtain rfl | ne := eq_or_ne k i; exacts [by simp [scale], by simp [scale, ne]]
  rw [← e, (H _ fun y z => inv y ▸ sub (scale i a y) (by rwa [e] at z)).2, (deg_scale I h i _ V).2]

end Half
end FormsAsCovers.Boundary
