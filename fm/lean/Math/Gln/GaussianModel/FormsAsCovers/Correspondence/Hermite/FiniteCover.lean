import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.NoSmallElements
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.BoundedExponent
import Gln.GaussianModel.Foundations.Main
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations Filter Topology FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (DegOne)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z} {ε : ℝ} {A B : Set Z}

def ker (π : Z.Hom Y) : Subgroup Z := π.1.1.ker

@[simp] theorem mem_ker {π : Z.Hom Y} {z} : z ∈ ker π ↔ π z = 1 := .rfl

instance (π : Z.Hom Y) : (ker π).Normal := π.1.1.normal_ker

theorem pos_of_ker {π : Z.Hom Y} {z} (h : z ∈ ker π) : Z.pos z = 0 := by rw [← π.pos_map, mem_ker.1 h, Y.pos_one]

theorem exists_lie {P : Subgroup Z → Prop} (h : ∀ᶠ T in tiny Z, P T) : ∃ (Y : Flow) (π : Z.Hom Y), Y.Lie ∧ P (ker π) :=
  have ⟨_, n, h⟩ := eventually_smallSets.1 (eventually_comap.1 h)
  have ⟨Y, π, lie, sub⟩ := Integers.exists_lie_hom n
  ⟨Y, π, lie, h (ker π) sub _ rfl⟩

theorem eventually_le (π : Z.Hom Y) (lie : Y.Lie) : ∀ᶠ T in tiny Z, T ≤ ker π :=
  have : Lie.IsLie Y := ⟨lie⟩
  eventually_le_ker _ (map_continuous π)

theorem eventually_pos : ∀ᶠ T in tiny Z, T ≤ Z.ker :=
  have ⟨_, π, lie, _⟩ := exists_lie (eventually_true (tiny Z))
  (eventually_le π lie).mono fun _ h _ m => pos_of_ker (h m)

theorem eventually_subgroupOf {H : Subgroup Z} {G : Type} [Group G] [TopologicalSpace G] [Lie.IsLie G] (ρ : H →ₜ* G) :
    ∀ᶠ T in tiny Z, T.subgroupOf H ≤ ρ.ker := by
  obtain ⟨s, n, h⟩ := eventually_smallSets.1 (Lie.IsLie.eventually_le_ker ρ.1 ρ.2)
  obtain ⟨u, n, le⟩ := (mem_nhds_subtype ..).1 n
  exact ((eventually_smallSets_subset.2 n).comap _).mono fun T k => h s le_rfl _ fun _ m => le (k m)

theorem index_ne_zero {V : Subgroup Z} (o : IsOpen (V : Set Z)) : V.index ≠ 0 := by
  have := QuotientGroup.discreteTopology o
  have : Finite (Z ⧸ V) := .of_finite_univ <| (Z.isCompact_ker.image QuotientGroup.continuous_mk).finite_of_discrete.subset <| by
    rintro ⟨z⟩ -
    exact ⟨_, Z.pos_phase z, by
      simpa using! TotallyDisconnectedSpace.eq_of_continuous (fun t => (↑(Z.real t * Z.phase z) : Z ⧸ V)) (QuotientGroup.continuous_mk.comp (by fun_prop)) 0 (Z.pos z)⟩
  exact V.index_ne_zero_of_finite

open scoped IsMulCommutative in
theorem finite_closure {G : Type} [Group G] {s : Set G} (f : s.Finite) (c : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (t : ∀ a ∈ Subgroup.closure s, IsOfFinOrder a) : (Subgroup.closure s : Set G).Finite := by
  have := Subgroup.isMulCommutative_closure fun a m b n _ => c a m b n
  have := f.to_subtype
  exact CommGroup.finite_of_fg_isMulTorsion (Subgroup.closure s) fun a => Submonoid.isOfFinOrder_coe.1 (t a a.2)

theorem index_sup_dvd {G : Type} [Group G] (A : Subgroup G) [A.Normal] (K T : Subgroup G) : (A ⊔ K ⊓ T).index ∣ K.relIndex T * (A ⊔ T).index := by
  have e (U : Subgroup G) : (A ⊔ U).index = (U.map (QuotientGroup.mk' A)).index := by simp [Subgroup.index_map, sup_comm]
  rw [e, e, ← Subgroup.relIndex_mul_index (Subgroup.map_mono inf_le_right), ← Subgroup.relIndex_comap, ← K.inf_relIndex_right]
  exact mul_dvd_mul_right (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map ..)) _

theorem index_normalCore_dvd {G : Type} [Group G] {U : Subgroup G} {n : ℕ} (ne : n ≠ 0) (h : U.index ∣ n) : U.normalCore.index ∣ n.factorial := by
  have : U.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero ne h⟩
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
  exact (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_perm.dvd.trans (Nat.factorial_dvd_factorial (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h)))

variable (R Fr) in
def Tight (A : Set Z) : Prop := ∀ ε > 0, ∃ s : Set Z, s.Finite ∧ ∀ x ∈ A, ∃ a ∈ s, a⁻¹ * x ∈ small R Fr ε

namespace Tight

theorem mono (h : Tight R Fr A) (s : B ⊆ A) : Tight R Fr B := fun ε p => (h ε p).imp fun _ => .imp_right fun h x m => h x (s m)

theorem of_finite (h : (QuotientGroup.mk' (fixingSubgroup₂ R Fr) '' A).Finite) : Tight R Fr A := fun _ p =>
  ⟨_, h.image Quotient.out, fun x m => ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, small_mono (QuotientGroup.eq (s := fixingSubgroup₂ R Fr).1 (Quotient.out_eq _)) p.le⟩⟩

theorem mul (h : Tight R Fr A) (k : Tight R Fr B) : Tight R Fr (A * B) := fun ε p => by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  obtain ⟨t, g, k⟩ := k _ (half_pos p)
  refine ⟨_, f.mul g, ?_⟩
  rintro _ ⟨x, m, y, n, rfl⟩
  obtain ⟨a, m, h⟩ := h x m
  obtain ⟨b, n, k⟩ := k y n
  exact ⟨_, Set.mul_mem_mul m n, by simpa [mul_assoc] using mul_small (conj_small h b⁻¹) k⟩

theorem inv (h : Tight R Fr A) : Tight R Fr A⁻¹ := fun ε p =>
  have ⟨_, f, h⟩ := h ε p
  ⟨_, f.inv, fun x m => have ⟨a, m, h⟩ := h x⁻¹ m; ⟨a⁻¹, by simpa, by simpa [mul_assoc] using conj_small (inv_small h) a⟩⟩

theorem finite (h : Tight R Fr A) {T : Subgroup Z} (sub : A ⊆ T) (p : 0 < ε) (gap : ∀ t ∈ T, t ∈ small R Fr ε → t ∈ fixingSubgroup₂ R Fr) :
    (QuotientGroup.mk' (fixingSubgroup₂ R Fr) '' A).Finite := by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  refine (f.biUnion (t := fun a => QuotientGroup.mk' (fixingSubgroup₂ R Fr) '' {x ∈ A | a⁻¹ * x ∈ small R Fr (ε / 2)}) fun a _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩
    exact QuotientGroup.eq.2 (gap _ (mul_mem (inv_mem (sub m.1)) (sub n.1)) (by simpa [mul_assoc] using inv_mul_small R m.2 n.2))
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨a, n, k⟩ := h x m
    exact Set.mem_biUnion n ⟨x, ⟨m, k⟩, rfl⟩

theorem eventually (h : Tight R Fr A) (p : 0 < ε) : ∀ᶠ x in 𝓝 1, x ∈ A → x ∈ small R Fr ε := by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  have (a : Z) : ∀ᶠ x in 𝓝 1, a⁻¹ * 1 ∉ small R Fr (ε / 2) → a⁻¹ * x ∉ small R Fr (ε / 2) := eventually_imp_distrib_left.2
    ((isCompact_small R).isClosed.isOpen_compl.preimage (continuous_const_mul a⁻¹)).eventually_mem
  filter_upwards [f.eventually_all.2 fun a _ => this a] with x k m
  obtain ⟨a, m, h⟩ := h x m
  simpa using inv_mul_small R (not_imp_not.1 (k a m) h) h

end Tight

variable (R) (c : IsChebotarev Fr)
include c

section
variable (π : Z.Hom Y) (lie : Y.Lie) (p : 0 < ε)
include lie p

theorem eventually_lift : ∀ᶠ z in 𝓝 1, ∃ η ∈ small R Fr ε, π η = π (Z.phase z) := by
  simpa [Flow.phase_apply] using ((map_continuous π).tendsto' 1 1 (map_one π)).eventually (eventually_small R c π lie p)

theorem exists_net (sub : A ⊆ {z | Z.pos z = 0}) : ∃ s ⊆ A, s.Finite ∧ ∀ x ∈ A, ∃ a ∈ s, ∃ η ∈ small R Fr ε, π (a * η) = π x := by
  obtain ⟨r, q, h⟩ := Metric.eventually_nhds_iff.1 (eventually_lift R c π lie p)
  obtain ⟨s, le, f, k⟩ := Metric.finite_approx_of_totallyBounded (Z.isCompact_ker.totallyBounded.subset sub) r q
  refine ⟨s, le, f, fun x m => ?_⟩
  obtain ⟨a, n, d⟩ := Set.mem_iUnion₂.1 (k m)
  obtain ⟨η, s, e⟩ := @h (a⁻¹ * x) (by rwa [← dist_mul_left a, mul_inv_cancel_left, mul_one])
  exact ⟨a, n, η, s, by simp [e, Flow.phase_apply, (sub m).out, (sub (le n)).out]⟩

theorem tight_closure (gap : ∀ t ∈ ker π, t ∈ small R Fr (3 * ε) → t ∈ fixingSubgroup₂ R Fr) :
    Tight R Fr (Subgroup.closure (small R Fr ε)) := by
  have tight : Tight R Fr (small R Fr ε) := fun δ q => by
    obtain ⟨s, le, f, h⟩ := exists_net R c π lie (lt_min p q) (A := small R Fr ε) fun _ => And.left
    refine ⟨s, f, fun x m => ?_⟩
    obtain ⟨a, n, η, k, e⟩ := h x m
    have := gap _ (by simp [← e]) (small_mono (mul_small (inv_small k) (mul_small (inv_small (le n)) m)) (by linarith [min_le_left ε δ]))
    exact ⟨a, n, by simpa using mul_small (small_mono k (min_le_right ..)) this⟩
  set Γ := Subgroup.closure (small R Fr ε)
  obtain ⟨X, sub, one, tx, net⟩ : ∃ X ⊆ (Γ : Set Z), 1 ∈ X ∧ Tight R Fr X ∧ ∀ g ∈ Γ, ∃ x ∈ X, π x = π g := by
    obtain ⟨s, le, f, h⟩ := exists_net R c π lie p (A := Γ) ((Subgroup.closure_le Z.ker).2 fun _ => And.left)
    exact ⟨insert 1 s * small R Fr ε, Subgroup.mul_subset (Set.insert_subset Γ.one_mem le) Subgroup.subset_closure,
      ⟨1, .inl rfl, 1, one_small p.le, one_mul 1⟩, .mul (.of_finite ((f.insert 1).image _)) tight,
      fun g m => have ⟨a, n, η, k, e⟩ := h g m; ⟨_, Set.mul_mem_mul (.inr n) k, e⟩⟩
  let q := QuotientGroup.mk' (fixingSubgroup₂ R Fr)
  let D : Set Z := X⁻¹ * small R Fr ε * X ∩ (Γ ⊓ ker π : Subgroup Z)
  have fin : (Subgroup.closure (q '' D) : Set (Z ⧸ fixingSubgroup₂ R Fr)).Finite := by
    refine finite_closure ((((tx.inv.mul tight).mul tx).mono Set.inter_subset_left).finite (fun _ m => m.2.2) (by positivity) gap) ?_ fun a m => ?_
    · rintro _ ⟨g, m, rfl⟩ _ ⟨t, n, rfl⟩
      refine Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.closure_le (.comap q (.centralizer {q t}))).2 (fun b s => ?_) m.2.1)
      refine Subgroup.mem_centralizer_singleton_iff.2 (QuotientGroup.eq.2 (gap _ (by simp [mem_ker.1 n.2.2]) ?_))
      simpa [mul_assoc] using small_mono (δ := 3 * ε) (mul_small (conj_small (inv_small s) t⁻¹) s) (by linarith)
    · obtain ⟨t, n, rfl⟩ := (Subgroup.closure_le ((ker π).map q)).2 (Set.image_mono fun _ m => m.2.2) m
      obtain ⟨k, -, s⟩ := (exists_pow_small R c (ε := 3 * ε) (by positivity)).choose_spec t (pos_of_ker n)
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, k.2, (QuotientGroup.eq_one_iff _).2 (gap _ (pow_mem n _) s)⟩
  refine (tx.mul (.of_finite (fin.subset (Set.image_preimage_subset ..)))).mono fun g m => ?_
  have step (b) (s : b ∈ small R Fr ε) (g) : g ∈ X * q ⁻¹' Subgroup.closure (q '' D) → b * g ∈ X * q ⁻¹' Subgroup.closure (q '' D) := by
    rintro ⟨x, m, d, n, rfl⟩
    have mem : b ∈ Γ := Subgroup.subset_closure s
    obtain ⟨y, k, e⟩ := net _ (mul_mem mem (sub m))
    exact ⟨y, k, y⁻¹ * b * x * d, Subgroup.mul_mem (.closure (q '' D)) (x := q (y⁻¹ * b * x)) (y := q d) (Subgroup.subset_closure ⟨y⁻¹ * b * x, ⟨Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 k) s) m,
      Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (sub k)) mem) (sub m), by simp [e]⟩, rfl⟩) n, by simp [mul_assoc]⟩
  induction m using Subgroup.closure_induction_left with
  | one => exact ⟨1, one, 1, Subgroup.one_mem _, one_mul 1⟩
  | mul_left b s g _ ih => exact step b s g ih
  | inv_mul_cancel b s g _ ih => exact step _ (inv_small s) g ih

end

theorem exists_open_on {H : Subgroup Z} (large : ∀ᶠ T in tiny Z, T ≤ H) (d : ℕ) :
    ∃ (Y : Flow) (π : Z.Hom Y), Y.Lie ∧ ∃ n ≠ 0, ∀ f ∈ space R Fr, HasRankOn H d f →
      ∃ V : Subgroup Z, V.Normal ∧ IsOpen (V : Set Z) ∧ V.index ∣ n ∧ V ⊓ ker π = kernel f ⊓ ker π := by
  obtain ⟨ε, p, gap⟩ := exists_gap R c
  have third : 0 < ε / 3 := by positivity
  let Γ := Subgroup.closure (small R Fr (ε / 3))
  have tight : Tight R Fr Γ :=
    have ⟨_, π, lie, h⟩ := exists_lie gap
    tight_closure R c π lie third (by rwa [mul_div_cancel₀ _ three_ne_zero])
  have : Γ.Normal := ⟨fun _ m g => (Subgroup.closure_le (Γ.comap (MulAut.conj g).toMonoidHom)).2 (fun _ s => Subgroup.subset_closure (conj_small s g)) m⟩
  have isOpen {U : Subgroup Z} (h : ∀ᶠ T in tiny Z, T ≤ U) : IsOpen ((Γ.comap Z.phase ⊔ U : Subgroup Z) : Set Z) := by
    obtain ⟨_, π, lie, le⟩ := exists_lie h
    refine Subgroup.isOpen_of_mem_nhds _ ((eventually_lift R c π lie third).mono fun z ⟨η, s, e⟩ => ?_)
    convert Subgroup.mul_mem_sup (S := Γ.comap Z.phase) (x := Z.real (Z.pos z) * η) (by simpa [Flow.phase_apply, s.1, Z.real_neg] using! Subgroup.subset_closure s)
      (@le (η⁻¹ * Z.phase z) (by simp [e]))
    simp [mul_assoc]; rfl
  obtain ⟨e, two, pow⟩ := exists_exponent R c
  obtain ⟨Y, π, lie, sub, gap, pow, near⟩ := exists_lie (large.and (gap.and (pow.and ((eventually_smallSets_forall.2 (tight.eventually p)).comap _))))
  obtain ⟨n, ne, index⟩ := open scoped Matrix.Norms.L2Operator in exists_index (Matrix (Fin d) (Fin d) ℂ) two
  have big := eventually_le π lie
  refine ⟨Y, π, lie, _, (n * (Γ.comap Z.phase ⊔ ker π).index).factorial_ne_zero, fun f m ⟨ρ, rank⟩ => ?_⟩
  let U := Γ.comap Z.phase ⊔ stab f ⊓ ker π
  have o : IsOpen (U : Set Z) := isOpen <| by
    filter_upwards [big, eventually_subgroupOf ρ] with T a b t k using ⟨rank ⟨t, sub (a k)⟩ (b k), a k⟩
  have : U.FiniteIndex := ⟨index_ne_zero o⟩
  refine ⟨U.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen o)),
    index_normalCore_dvd (mul_ne_zero ne (index_ne_zero (isOpen big))) ((index_sup_dvd ..).trans (mul_dvd_mul_right ?_ _)),
    le_antisymm (le_inf (le_kernel fun t ⟨v, k⟩ => ?_) inf_le_right)
      (le_inf (Subgroup.normal_le_normalCore.2 (le_sup_of_le_right (inf_le_inf_right _ kernel_le_stab))) inf_le_right)⟩
  · have : CompactSpace (ker π) := isCompact_iff_compactSpace.1 (π.isProperMap.isCompact_preimage isCompact_singleton)
    exact index (ρ.1.comp (Subgroup.inclusion sub)) _ (fun t => rank _)
      (((isClosed_stab m.1).preimage continuous_subtype_val).isCompact.image (ρ.2.comp (continuous_inclusion sub))).isClosed
      fun t => kernel_le_stab (fixer_le m (pow t t.2 (pos_of_ker t.2)))
  · obtain ⟨g, a, u, b, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (U.normalCore_le v)
    have k : g ∈ ker π := ((ker π).mul_mem_cancel_right b.2).1 k
    exact mul_mem (kernel_le_stab (fixer_le m (gap g k (near g k (by simpa [Flow.phase_apply, pos_of_ker k] using a))))) b.1

theorem exists_open (d : ℕ) :
    ∃ (Y : Flow) (π : Z.Hom Y), Y.Lie ∧ ∃ n ≠ 0, ∀ f ∈ space R Fr, HasRank d f →
      ∃ V : Subgroup Z, V.Normal ∧ IsOpen (V : Set Z) ∧ V.index ∣ n ∧ V ⊓ ker π = kernel f ⊓ ker π :=
  have ⟨Y, π, lie, n, ne, h⟩ := exists_open_on R c eventually_pos d
  ⟨Y, π, lie, n, ne, fun f m k => h f m k.on⟩

end FormsAsCovers.Close.Hermite
