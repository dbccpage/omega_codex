import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.Sheaf
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.HahnBanach
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.AcyclicCarriers
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.PadicKroneckerClass
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' n'' I I' : Type} [Fintype n] [Fintype n']
  [Fintype n''] {S : Smoothing k n} {U : I → Set (n → Af k)} {T T' Z : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]}
  {R : Subring ℂ_[p]} {r : ℕ}
variable {a : ℂ_[p]} {s : List I} {c : List I → Fn k p n}

variable (X T) in
structure IsMeas (m : Fn k p n →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  bound : ∀ F ∈ O X T ⊤, ∀ a, F ∈ FunctionsZeroModulo X T a → ‖m F‖ ≤ ‖a‖
  witt : ∀ F ∈ O X T (Witt p), m F ∈ Witt p

theorem dense (t : X.IsTube T) (M : Submodule ℂ_[p] (Fn k p n)) (le : ∀ F ∈ O X T (Witt p), F ∈ M) (h : F ∈ O X T ⊤) (ha : a ≠ 0) :
    ∃ G ∈ M, G ∈ O X T ⊤ ∧ F - G ∈ FunctionsZeroModulo X T a := by
  obtain ⟨r, hr⟩ := (O.sec h t).1.bounded
  obtain ⟨m, c, G, h₁, h₂⟩ := t.exists_witt (O.sec h t) hr (norm_pos_iff.2 ha)
  exact ⟨∑ i, c i • G i, sum_mem fun i _ => M.smul_mem _ (le _ (O.of (h₁ i).2)),
    sum_mem fun i _ => O.smul (Subring.mem_top _) (O.top (O.of (h₁ i).2)), by simpa [mem_small_iff_norm_le] using h₂⟩

theorem le_of_ne {y : ℂ_[p]} (h : ∀ b : ℂ_[p], b ≠ 0 → ‖a‖ ≤ ‖b‖ → ‖y‖ ≤ ‖b‖) : ‖y‖ ≤ ‖a‖ := by
  obtain ne | rfl := ne_or_eq a 0
  · exact h a ne le_rfl
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p_lt).norm fun m => h _ (NeZero.ne _) (by simp)

theorem exists_meas (t : X.IsTube T) (l : Fn k p n →+ ℂ_[p]) (lin : ∀ w ∈ Witt p, ∀ F, l (w • F) = w * l F)
    (mem : ∀ F ∈ O X T (Witt p), l F ∈ Witt p) : ∃ m, IsMeas X T m ∧ ∀ F ∈ O X T (Witt p), m F = l F := by
  obtain ⟨G, gen, bound⟩ : ∃ G : Submodule ℂ_[p] (Fn k p n × ℂ_[p]), (∀ F ∈ O X T (Witt p), (F, l F) ∈ G) ∧
      ∀ z ∈ G, ∀ a, z.1 ∈ FunctionsZeroModulo X T a → ‖z.2‖ ≤ ‖a‖ := by
    refine ⟨.span _ ((fun F => (F, l F)) '' O X T (Witt p)), fun F h => Submodule.subset_span ⟨F, h, rfl⟩, fun z hz a sm => ?_⟩
    by_contra! lt
    obtain ⟨f, fl, fK, fB, no⟩ := exists_sep (norm_pos_iff.1 ((norm_nonneg _).trans_lt lt))
    obtain ⟨F, h₁, h₂, h₃⟩ : ∃ F ∈ O X T ⊤, l F = f z.2 ∧ ∀ x ∈ T ∩ zeroAt X.conn, F x = f (z.1 x) := by
      clear sm lt fB no
      induction hz using Submodule.closure_induction with
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ u v =>
        obtain ⟨F, u⟩ := u; obtain ⟨F', v⟩ := v
        exact ⟨F + F', add_mem u.1 v.1, by simp [u.2.1, v.2.1], fun x h => by simp [u.2.2 x h, v.2.2 x h]⟩
      | smul_mem c _ h =>
        obtain ⟨F, h, rfl⟩ := h
        obtain ⟨w, hw, ne, hc⟩ := fK c
        have e : ∀ y ∈ Witt p, f (c * y) = f c * y := fun y h => by rw [mul_comm, fl y h, mul_comm]
        refine ⟨f c • F, O.smul (Subring.mem_top _) (O.top h), mul_left_cancel₀ ne ?_, fun x m => (e _ ((O.sec h t).2 x m)).symm⟩
        rw [← lin w hw, smul_smul, lin _ hc, mul_assoc, ← e _ (mem F h)]; rfl
    exact no (h₂ ▸ mem F (O.of ⟨(O.sec h₁ t).1, fun x m => h₃ x m ▸ fB _ ((sm x (etale_core m)).trans_lt lt)⟩))
  have um : ∀ {x y a : ℂ_[p]}, ‖x‖ ≤ ‖a‖ → ‖y‖ ≤ ‖a‖ → ‖x + y‖ ≤ ‖a‖ := fun u v => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  obtain ⟨H, hH⟩ : ∃ H : Submodule ℂ_[p] (Fn k p n × ℂ_[p]), ∀ z, z ∈ H ↔ ∀ a ≠ 0, ∃ y ∈ G, (z - y).1 ∈ FunctionsZeroModulo X T a ∧ ‖(y - z).2‖ ≤ ‖a‖ := by
    refine ⟨⟨⟨⟨{z | ∀ a ≠ 0, ∃ y ∈ G, (z - y).1 ∈ FunctionsZeroModulo X T a ∧ ‖(y - z).2‖ ≤ ‖a‖}, fun u v a ha => ?_⟩, fun _ _ => ⟨0, by simp⟩⟩,
      fun c z u a ha => ?_⟩, fun _ => .rfl⟩
    · obtain ⟨y, u⟩ := u a ha; obtain ⟨y', v⟩ := v a ha
      exact ⟨y + y', add_mem u.1 v.1, by simp only [add_sub_add_comm, Prod.snd_add]; exact ⟨add_mem u.2.1 v.2.1, um u.2.2 v.2.2⟩⟩
    obtain rfl | ne := eq_or_ne c 0
    · exact ⟨0, by simp⟩
    obtain ⟨y, u⟩ := u _ (div_ne_zero ha ne)
    exact ⟨c • y, G.smul_mem c u.1, by simpa [← smul_sub, mem_small_iff_norm_le, le_div_iff₀' (norm_pos_iff.2 ne)] using u.2⟩
  have bound' : ∀ z ∈ H, ∀ a, z.1 ∈ FunctionsZeroModulo X T a → ‖z.2‖ ≤ ‖a‖ := fun z h a sm => le_of_ne fun b ne le => by
    obtain ⟨y, h₁, h₂, h₃⟩ := (hH z).1 h b ne
    simpa using um (bound y h₁ b (by simpa using sub_mem (mem_small_iff_norm_le.2 fun x m => (sm x m).trans le) h₂)) ((norm_neg _).trans_le h₃)
  obtain ⟨m, hm⟩ := exists_of_graph H fun h => absurd (bound' _ h 0 (zero_mem _)) (by simp)
  have eq : ∀ F ∈ O X T (Witt p), m F = l F := fun F h => hm _ _ ((hH _).2 fun a _ => ⟨_, gen F h, by simp⟩)
  refine ⟨m, ⟨fun F h => ?_, fun F h => eq F h ▸ mem F h⟩, eq⟩
  have : ∀ j : ℕ, ∃ y ∈ G, F - y.1 ∈ FunctionsZeroModulo X T (p ^ j) := fun j => by
    obtain ⟨_, ⟨y, hy, rfl⟩, -, sm⟩ := dense t (G.map (.fst _ _ _)) (fun F h => ⟨_, gen F h, rfl⟩) h (NeZero.ne ((p : ℂ_[p]) ^ j))
    exact ⟨y, hy, sm⟩
  choose y hy sm using this
  obtain ⟨z, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun j => (y j).2) _ 1 (p_lt (p := p)) fun j => by
    have le : ‖(p : ℂ_[p]) ^ (j + 1)‖ ≤ ‖(p : ℂ_[p]) ^ j‖ := by simpa only [norm_pow] using pow_le_pow_of_le_one (norm_nonneg _) p_lt.le j.le_succ
    have := sub_mem ((mem_small_iff_norm_le (F := F - (y (j + 1)).1)).2 fun x m => (sm _ x m).trans le) (sm j)
    simpa [dist_eq_norm] using bound _ (sub_mem (hy j) (hy (j + 1))) (p ^ j) (by simpa using this))
  have : (F, z) ∈ H := (hH _).2 fun a ha => by
    obtain ⟨j, u, v⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt (p := p))).norm.eventually_le_const (u := ‖a‖) (by simpa)).and
      ((lim.sub_const z).norm.eventually_le_const (u := ‖a‖) (by simpa))).exists
    exact ⟨_, hy j, fun x m => (sm j x m).trans u, v⟩
  rw [hm _ _ this]; exact bound' _ this

variable (k p n I) in
abbrev Ch : Type := (List I → Fn k p n) →ₗ[ℂ_[p]] ℂ_[p]

def coboundaryLinearMap₂ : (List I → Fn k p n) →ₗ[ℂ_[p]] List I → Fn k p n := { cobHom with map_smul' := fun a _ => funext fun _ => cob_smul a }
@[simp] theorem coboundaryLinearMap_apply : coboundaryLinearMap₂ c = cob c := rfl
def bd : Ch k p n I →+ Ch k p n I := .mk' (· ∘ₗ coboundaryLinearMap₂) fun _ _ => rfl
@[simp] theorem bd_apply (φ : Ch k p n I) : bd φ c = φ (cob c) := rfl

variable (X U r) in
def Chain : AddSubgroup (Ch k p n I) := .closure {φ | ∃ s m, s.length = r ∧ IsMeas X (meet U s) m ∧ ∀ c, φ c = m (c s)}

variable (X S U) in
def Null : AddSubgroup (Ch k p n I) where
  carrier := {φ | ∀ c, c [] = 0 → (∀ s, c s ∈ SheafSections₂ X S (meet U s) ⊤) → φ c = 0}
  zero_mem' := by simp
  add_mem' a b c h m := by simp [a c h m, b c h m]
  neg_mem' := by simp

variable {φ : Ch k p n I}

theorem Chain.supp (h : φ ∈ Chain X U r) : ∀ᶠ J : Finset I in atTop, ∀ a c,
    (∀ s : List I, s.length = r → (∀ i ∈ s, i ∈ J) → c s ∈ O X (meet U s) ⊤ ∧ c s ∈ FunctionsZeroModulo X (meet U s) a) → ‖φ c‖ ≤ ‖a‖ := by
  classical
  induction h using AddSubgroup.closure_induction with
  | mem φ h =>
    obtain ⟨s, m, l, hm, e⟩ := h
    filter_upwards [eventually_ge_atTop s.toFinset] with J le a c h
    rw [e]; exact (h s l fun i m => le (by simpa)).elim (hm.bound _ · a)
  | zero => simp
  | add _ _ _ _ u v =>
    filter_upwards [u, v] with J u v a c h
    rw [LinearMap.add_apply]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u a c h) (v a c h))
  | neg _ _ u => simpa only [LinearMap.neg_apply, norm_neg] using u

theorem Chain.bound (h : φ ∈ Chain X U r) (m : ∀ s, s.length = r → c s ∈ O X (meet U s) ⊤ ∧ c s ∈ FunctionsZeroModulo X (meet U s) a) : ‖φ c‖ ≤ ‖a‖ :=
  (Chain.supp h).exists.elim fun _ b => b a c fun s l _ => m s l

theorem Chain.witt (h : φ ∈ Chain X U r) (m : ∀ s, s.length = r → c s ∈ O X (meet U s) (Witt p)) : φ c ∈ Witt p := by
  induction h using AddSubgroup.closure_induction with
  | mem φ h => obtain ⟨s, _, l, hm, e⟩ := h; rw [e]; exact hm.witt _ (m s l)
  | zero => simp
  | add _ _ _ _ u v => exact add_mem u v
  | neg _ _ u => exact neg_mem u

theorem exists_lists (J : Finset I) (r : ℕ) : ∃ L : Finset (List I), ∀ s, s ∈ L ↔ s.length = r ∧ ∀ i ∈ s, i ∈ J :=
  Finite.exists_finset (s := {s : List I | s.length = r ∧ ∀ i ∈ s, i ∈ J}) <|
    ((List.finite_length_eq J r).image (.map Subtype.val)).subset fun s h => ⟨s.attachWith _ h.2, by simp [h.1]⟩

theorem SheafSections₂.cob (h : ∀ s, c s ∈ SheafSections₂ X S (meet U s) R) (s) : cob c s ∈ SheafSections₂ X S (meet U s) R := cob_mem fun t ht _ => SheafSections₂.anti (meet_anti ht) (h t)

theorem Cov.null (C : Cov X S U Z) (hr : r ≠ 0) (h : φ ∈ Chain X U r) (z : ∀ c, (∀ s, c s ∈ SheafSections₂ X S (meet U s) (Witt p)) → φ c = 0) :
    φ ∈ Null X S U := fun c _ m => by
  classical
  obtain ⟨e, he⟩ := exists_proj C.good
  obtain ⟨J, hJ⟩ := (Chain.supp h).exists
  obtain ⟨L, hL⟩ := exists_lists J r
  have st : ∀ s ∈ L, ST X S (meet U s) := fun s h => st_meet C.tube (((hL s).1 h).1.trans_ne hr)
  refine norm_le_zero_iff.1 ((le_of_ne (a := 0) fun a ha _ => ?_).trans norm_zero.le)
  choose! G G₁ G₂ G₃ using fun s hs => dense (st s hs).1 (φ ∘ₗ .single _ _ s ∘ₗ e).ker (fun F h => z (Pi.single s (e F)) fun t => by
    by_cases e : t = s <;> simp [e, he.mem (st s hs) (.inl rfl) h]) (m s).1 ha
  have := hJ a (c - ∑ s ∈ L, Pi.single s (e (G s))) fun s l j => by
    have hs := (hL s).2 ⟨l, j⟩
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, if_pos hs]
    exact ⟨sub_mem (m s).1 (he.mem (st s hs) (.inr rfl) (G₂ s hs)).1, by
      simpa using add_mem (FunctionsZeroModulo.zero (he.fix (st s hs) (m s))) (he.small (st s hs) (sub_mem (m s).1 (G₂ s hs)) (G₃ s hs))⟩
  rwa [map_sub, map_sum, Finset.sum_eq_zero (by exact G₁), sub_zero] at this

theorem Cov.cycle_bound (C : Cov X S U Z) (low : Z = ∅ ∨ r < dim k n) (hr : r ≠ 0) (h : φ ∈ Chain X U r) (z : bd φ ∈ Null X S U) :
    ∃ L : Finset (List I), (∀ s ∈ L, s.length = r + 1) ∧
      ∀ a c, (∀ s, c s ∈ SheafSections₂ X S (meet U s) ⊤) → (∀ s ∈ L, cob c s ∈ FunctionsZeroModulo X (meet U s) a) → ‖φ c‖ ≤ ‖a‖ := by
  obtain ⟨J₀, cov⟩ := C.cover
  obtain ⟨J, hJ, le⟩ := ((Chain.supp h).and (eventually_ge_atTop J₀)).exists
  obtain ⟨L, hL⟩ := exists_lists J (r + 1)
  refine ⟨L, fun s h => ((hL s).1 h).1, fun a c m sm => ?_⟩
  have C' : Cov X S (fun i : J => U i) Z := ⟨C.good, C.fin, C.stable, fun _ => C.tube _, .univ, fun x h =>
    let ⟨i, u, v⟩ := mem_iUnion₂.1 (cov h); mem_iUnion₂.2 ⟨⟨i, le u⟩, Finset.mem_univ _, v⟩⟩
  have ex := C'.ex low (.inr rfl) (Subring.mem_top a) hr fun s => c (s.map Subtype.val)
  simp only [← meet_map Subtype.val, ← cob_map Subtype.val c] at ex
  obtain ⟨b, b₀, b₁, b₂⟩ := ex (fun _ _ => m _) fun s l => sm _ ((hL _).2 ⟨by simpa, List.forall_mem_map.2 fun i _ => i.2⟩)
  have e := (Subtype.val_injective (p := (· ∈ J))).list_map.extend_apply b 0
  have mem : ∀ s, (List.map Subtype.val).extend b 0 s ∈ SheafSections₂ X S (meet U s) ⊤ := fun s => by
    obtain ⟨s, rfl⟩ | no := em (∃ t : List J, t.map Subtype.val = s)
    exacts [by rw [e]; exact b₁ s, by rw [Function.extend_apply' _ _ _ no]; exact zero_mem _]
  rw [← sub_zero (φ c), ← z _ ((e []).trans b₀) mem, bd_apply, ← map_sub]
  refine hJ a _ fun s l j => ⟨sub_mem (m s).1 (SheafSections₂.cob mem s).1, ?_⟩
  lift s to List J using j
  simpa only [Pi.sub_apply, cob_map, e] using b₂ s (by simpa using l)

theorem Cov.exact (C : Cov X S U Z) (low : Z = ∅ ∨ r < dim k n) (hr : r ≠ 0) : Exact bd (Chain X U) (Null X S U) r := fun φ h z => by
  classical
  obtain ⟨L, len, bound⟩ := C.cycle_bound low hr h z
  have st : ∀ s ∈ L, X.IsTube (meet U s) := fun s h => (st_meet C.tube (by rw [len s h]; simp)).1
  obtain ⟨l, lin, mem, eq⟩ := exists_factor coboundaryLinearMap₂ φ (.pi univ fun s => SheafSections₂ X S (meet U s) (Witt p))
    (.pi L fun s => (O X (meet U s) (Witt p)).toAddSubgroup) (fun w hw c m s h => SheafSections₂.smul hw (m s h)) (fun w hw c m s h => O.smul hw (m s h))
    fun c w _ _ u v => ⟨Chain.witt h fun s _ => (u s trivial).1, bound w _ (fun s => SheafSections₂.top (u s trivial)) fun s hs x hx => by
      have := O.sec (v s hs) (st s hs)
      rw [← coboundaryLinearMap_apply, map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((st s hs).norm_le ⟨x, hx.1⟩ this.1 etale_core (fun y m => witt_le (this.2 y m)) x hx)⟩
  choose! m hm em using fun s hs => exists_meas (st s hs) (l.comp (.single (fun _ => Fn k p n) s)) (fun w hw F => by simp [Pi.single_smul, lin w hw])
    fun F h => mem _ fun t _ => by by_cases e : t = s <;> simp [e, h]
  have ch : ∑ s ∈ L, m s ∘ₗ .proj s ∈ Chain X U (r + 1) ⊓ (Chain X U r).comap bd := sum_mem fun s hs =>
    ⟨AddSubgroup.subset_closure ⟨s, _, len s hs, hm s hs, fun _ => rfl⟩, by
      have : bd (m s ∘ₗ .proj s : Ch k p n I) = cob (fun t => m s ∘ₗ .proj t) s := LinearMap.ext fun c =>
        (map_cob (m s) c s).trans (map_cob (LinearMap.evalAddMonoidHom c) (fun t => (m s ∘ₗ .proj t : Ch k p n I)) s).symm
      refine AddSubgroup.mem_comap.2 (this ▸ cob_mem fun t ht l => AddSubgroup.subset_closure ⟨t, m s, by simpa [len s hs] using l, ?_, fun _ => rfl⟩)
      exact ⟨fun F u a v => (hm s hs).bound F (O.anti (meet_anti ht) u) a (FunctionsZeroModulo.anti (meet_anti ht) v), fun F u => (hm s hs).witt F (O.anti (meet_anti ht) u)⟩⟩
  refine ⟨_, ch.1, C.null hr (sub_mem h (AddSubgroup.mem_comap.1 ch.2)) fun c hc => ?_⟩
  have : ‖l (cob c - ∑ s ∈ L, Pi.single s (cob c s))‖ ≤ ‖(0 : ℂ_[p])‖ :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p_lt).norm fun j => by
      rw [← smul_inv_smul₀ (NeZero.ne ((p : ℂ_[p]) ^ j)) (cob c - _), lin _ (pow_mem (natCast_mem _ p) j), norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (witt_le (mem _ fun s (hs : s ∈ L) => by simp [hs]))
  simpa [← eq c fun s _ => hc s, Finset.sum_congr rfl fun s hs => em s hs _ (SheafSections₂.cob hc s).1] using this

end ArtinSoluble.Z.K.PadicKroneckerClass
