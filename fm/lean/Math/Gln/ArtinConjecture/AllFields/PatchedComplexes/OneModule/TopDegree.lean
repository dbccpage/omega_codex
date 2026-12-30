import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.ColonIdeals
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
namespace ArtinAllFields.CyclicPatchedModules.OneModule₂
open Ideal IsLocalRing
variable {A M M' ι : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  {b c : Ideal A} {x x' : A} {X : Cx A} {i j k : ℤ}

abbrev sm (b : Ideal A) (M : Type) [AddCommGroup M] [Module A M] : Submodule A M := b • ⊤
theorem sc {N : Submodule A M} (x : A) {m} (h : m ∈ N) : x • m ∈ N := N.smul_mem x h
theorem smul_mem_idealSmulTop (h : x ∈ b) (m : M) : x • m ∈ sm b M := Submodule.smul_mem_smul h trivial
theorem idealSmulTop_mono (h : b ≤ c) : sm b M ≤ sm c M := Submodule.smul_mono_left h
theorem map_mem_idealSmulTop (f : M →ₗ[A] M') {m} (h : m ∈ sm b M) : f m ∈ sm b M' := Submodule.smul_top_le_comap_smul_top b f h
theorem mem_idealSmulTop_sup_span_iff {m} : m ∈ sm (b ⊔ span {x}) M ↔ ∃ w, m - x • w ∈ sm b M := by
  rw [sm, Submodule.sup_smul, Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
  constructor
  · rintro ⟨y, h, _, ⟨w, -, rfl⟩, rfl⟩; exact ⟨w, by simpa using h⟩
  · rintro ⟨w, h⟩; exact ⟨_, h, x • w, ⟨w, trivial, rfl⟩, by simp⟩
theorem mem_idealSmulTop_iff_forall_dual [Module.Free A M] {m} : m ∈ sm b M ↔ ∀ f : M →ₗ[A] A, f m ∈ b := by
  refine ⟨fun h f => by simpa [sm] using map_mem_idealSmulTop f h, fun h => ?_⟩
  let e := Module.Free.chooseBasis A M
  rw [← e.linearCombination_repr m, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun a _ => smul_mem_idealSmulTop (h (e.coord a)) _
theorem smul_mem_sm_iff_of_col (ff : IsTermwiseFiniteFree X) (h : Col b x c) {m : X.X i} : x • m ∈ sm b _ ↔ m ∈ sm c _ := by
  have := (ff i).2
  simp only [mem_idealSmulTop_iff_forall_dual, map_smul, smul_eq_mul, h _]

theorem dd (m) : dif X j k (dif X i j m) = 0 := congrArg (·.hom m) (X.d_comp_d i j k)
theorem mem_cycles_iff (e : i + 1 = j) {m} : m ∈ cyc X b i ↔ dif X i j m ∈ sm b _ := by subst e; rfl
theorem mem_boundaries_iff₂ (e : i + 1 = j) {m} : m ∈ boundary₂ X b j ↔ ∃ w, dif X i j w - m ∈ sm b _ := by
  obtain rfl : i = j - 1 := by omega
  rw [boundary₂, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, y, h, rfl⟩; exact ⟨w, by simpa using h⟩
  · rintro ⟨w, h⟩; exact ⟨_, ⟨w, rfl⟩, _, neg_mem h, by simp⟩
theorem mem_boundaries_iff_pred {m} : m ∈ boundary₂ X b j ↔ ∃ w, dif X (j - 1) j w - m ∈ sm b _ := mem_boundaries_iff₂ (by omega)
theorem smB : sm b (X.X i) ≤ boundary₂ X b i := le_sup_right
theorem boundary_le_cycle : boundary₂ X b i ≤ cyc X b i := fun m h => by
  obtain ⟨w, h⟩ := mem_boundaries_iff_pred.1 h
  simpa [mem_cycles_iff rfl, dd] using map_mem_idealSmulTop (dif X i (i + 1)) h
theorem Zmono (h : b ≤ c) : cyc X b i ≤ cyc X c i := fun _ H => idealSmulTop_mono h H
theorem boundaries_mono (h : b ≤ c) : boundary₂ X b i ≤ boundary₂ X c i := sup_le_sup_left (idealSmulTop_mono h) _
theorem conn (e : i + 1 = j) {y} (hy : y ∈ cyc X (b ⊔ span {x}) i) : ∃ z, dif X i j y - x • z ∈ sm b _ :=
  mem_idealSmulTop_sup_span_iff.1 ((mem_cycles_iff e).1 hy)

section
variable (ff : IsTermwiseFiniteFree X) (h : Col b x c)
include ff h
theorem mem_cycles_colon_of_smul_mem {m : X.X i} (H : x • m ∈ cyc X b i) : m ∈ cyc X c i := by
  rwa [mem_cycles_iff rfl, map_smul, smul_mem_sm_iff_of_col ff h] at H
theorem smul_mem_boundaries_of_mem_colon {m : X.X i} (H : m ∈ boundary₂ X c i) : x • m ∈ boundary₂ X b i := by
  obtain ⟨w, H⟩ := mem_boundaries_iff_pred.1 H
  exact mem_boundaries_iff_pred.2 ⟨x • w, by by_mem (smul_mem_sm_iff_of_col ff h).2 H⟩
theorem mid {y} (hy : y ∈ cyc X b i) (H : y ∈ boundary₂ X (b ⊔ span {x}) i) : ∃ z ∈ cyc X c i, y - x • z ∈ boundary₂ X b i := by
  obtain ⟨w, H⟩ := mem_boundaries_iff_pred.1 H
  obtain ⟨z, H⟩ := mem_idealSmulTop_sup_span_iff.1 H
  have : y - x • -z ∈ boundary₂ X b i := mem_boundaries_iff_pred.2 ⟨w, by by_mem H⟩
  exact ⟨-z, mem_cycles_colon_of_smul_mem ff h (by by_mem sub_mem hy (boundary_le_cycle this)), this⟩
theorem connecting_mem_cycles (e : i + 1 = j) {y z} (H : dif X i j y - x • z ∈ sm b _) : z ∈ cyc X c j :=
  mem_cycles_colon_of_smul_mem ff h (boundary_le_cycle ((mem_boundaries_iff₂ e).2 ⟨y, H⟩))
theorem connecting_mem_boundaries (e : i + 1 = j) {y z} (hy : y ∈ boundary₂ X (b ⊔ span {x}) i) (H : dif X i j y - x • z ∈ sm b _) :
    z ∈ boundary₂ X c j := by
  obtain ⟨w, hy⟩ := mem_boundaries_iff_pred.1 hy
  obtain ⟨v, hy⟩ := mem_idealSmulTop_sup_span_iff.1 hy
  have := map_mem_idealSmulTop (dif X i j) hy
  simp only [map_sub, dd] at this
  exact (mem_boundaries_iff₂ e).2 ⟨-v, (smul_mem_sm_iff_of_col ff h).1 (by by_mem add_mem H this)⟩
theorem inj (ex : cyc X (b ⊔ span {x}) (k - 1) ≤ boundary₂ X (b ⊔ span {x}) (k - 1)) {z} :
    x • z ∈ boundary₂ X b k ↔ z ∈ boundary₂ X c k := by
  refine ⟨fun H => ?_, smul_mem_boundaries_of_mem_colon ff h⟩
  obtain ⟨y, H⟩ := mem_boundaries_iff_pred.1 H
  exact connecting_mem_boundaries ff h (by omega) (ex ((mem_cycles_iff (by omega)).2 (mem_idealSmulTop_sup_span_iff.2 ⟨z, H⟩))) H
theorem surj (ex : cyc X c (i + 1) ≤ boundary₂ X c (i + 1)) (s : cyc X b i ≤ cyc X ⊥ i ⊔ boundary₂ X b i) :
    cyc X (b ⊔ span {x}) i ≤ cyc X ⊥ i ⊔ boundary₂ X (b ⊔ span {x}) i := fun y hy => by
  obtain ⟨z, H⟩ := conn rfl hy
  obtain ⟨w, hw⟩ := (mem_boundaries_iff₂ rfl).1 (ex (connecting_mem_cycles ff h rfl H))
  have : y - x • w ∈ cyc X b i := (mem_cycles_iff rfl).2 (by by_mem sub_mem H ((smul_mem_sm_iff_of_col ff h).2 hw))
  have := sup_le_sup_left (boundaries_mono (X := X) (i := i) (le_sup_left (a := b) (b := span {x}))) _ (s this)
  by_mem add_mem this (Submodule.mem_sup_right (smB (smul_mem_idealSmulTop self_mem w)))
end

structure Fine (X : Cx A) (k : ℤ) (b : Ideal A) : Prop where
  ex : ∀ i > k, cyc X b i ≤ boundary₂ X b i
  surj : ∀ i ≥ k, cyc X b i ≤ cyc X ⊥ i ⊔ boundary₂ X b i
  inj : ∀ i ≥ k, cyc X ⊥ i ⊓ boundary₂ X b i ≤ boundary₂ X ⊥ i ⊔ b • cyc X ⊥ i

theorem Fine.ex_of (f : Fine X k b) (h : b ≤ c) (s : ∀ i ≥ k, cyc X c i ≤ cyc X ⊥ i ⊔ boundary₂ X c i) :
    ∀ i > k, cyc X c i ≤ boundary₂ X c i := fun i hi =>
  (s i hi.le).trans (sup_le (((Zmono bot_le).trans (f.ex i hi)).trans (boundaries_mono h)) le_rfl)

theorem Fine.step (f : Fine X k b) (ff : IsTermwiseFiniteFree X) (h : Col b x c) (s : ∀ i ≥ k, cyc X c i ≤ cyc X ⊥ i ⊔ boundary₂ X c i) :
    Fine X k (b ⊔ span {x}) := by
  have S := fun i (hi : i ≥ k) =>
    OneModule₂.surj ff h (f.ex_of (fun z hz => (h z).1 (b.mul_mem_left x hz)) s (i + 1) (by omega)) (f.surj i hi)
  refine ⟨f.ex_of le_sup_left S, S, fun i hi y ⟨(h1 : y ∈ cyc X ⊥ i), h2⟩ => ?_⟩
  obtain ⟨z, hz0, H⟩ := mid ff h (Zmono bot_le h1) h2
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 (s i hi hz0)
  have : y - x • z ∈ boundary₂ X b i := by by_mem add_mem H (smul_mem_boundaries_of_mem_colon ff h hw)
  have := sup_le_sup_left (Submodule.smul_mono_left (N := cyc X ⊥ i) (le_sup_left (a := b) (b := span {x}))) _ (f.inj i hi ⟨sub_mem h1 (sc x hz), this⟩)
  by_mem add_mem this (Submodule.mem_sup_right (Submodule.smul_mem_smul self_mem hz))
theorem Fine.reg (f : Fine X k b) (ff : IsTermwiseFiniteFree X) (h : Reg b x) : Fine X k (b ⊔ span {x}) := f.step ff (col_reg h) f.surj
theorem Fine.pair (f : Fine X k b) (ff : IsTermwiseFiniteFree X) (h : Ann b x x') (h' : Ann b x' x)
    (ex : ∀ i > k, cyc X (b ⊔ span {x}) i ≤ boundary₂ X (b ⊔ span {x}) i) : Fine X k (b ⊔ span {x}) :=
  f.step ff h fun i hi => OneModule₂.surj ff h' (ex _ (by omega)) (f.surj i hi)

theorem ex_nil (ff : IsTermwiseFiniteFree X) {e : ℕ} (h : Ann b x (x ^ e)) (ex : cyc X (b ⊔ span {x}) i ≤ boundary₂ X (b ⊔ span {x}) i) :
    cyc X b i ≤ boundary₂ X b i := by
  have : ∀ m ≤ e + 1, cyc X (b ⊔ span {x ^ m}) i ≤ boundary₂ X (b ⊔ span {x ^ m}) i := fun m hm => by
    induction m with
    | zero => simp [boundary₂]
    | succ m ih =>
      intro y hy
      have C := col_pow h (m := m) (by omega)
      obtain ⟨z, hz, H⟩ := mid ff C hy (boundaries_mono (sup_le_sup_right le_sup_left _)
        (ex (Zmono (sup_le_sup_left (span_singleton_le_span_singleton.2 (dvd_pow_self x (by omega))) _) hy)))
      by_mem add_mem H (smul_mem_boundaries_of_mem_colon ff C (ih (by omega) hz))
  have := this _ le_rfl
  rwa [pow_succ', sup_of_mem (ann_mul h)] at this

variable [IsLocalRing A] [IsNoetherianRing A] (ff : IsTermwiseFiniteFree X)
include ff
theorem ex_reg' (hx : x ∈ maximalIdeal A) (h : Reg b x) (ex : cyc X b i ≤ boundary₂ X (b ⊔ span {x}) i) : cyc X b i ≤ boundary₂ X b i :=
  have := (ff i).1
  le_of_nakayama hx fun _ hy => mid ff (col_reg h) hy (ex hy)
theorem ex_reg (hx : x ∈ maximalIdeal A) (h : Reg b x) (ex : cyc X (b ⊔ span {x}) i ≤ boundary₂ X (b ⊔ span {x}) i) :
    cyc X b i ≤ boundary₂ X b i := ex_reg' ff hx h ((Zmono le_sup_left).trans ex)

variable [Finite ι] {p q : ℕ} {u : ι → A} {σ : ι} (hu : IsUnits p q u σ)
include hu
theorem cycles_le_boundaries_primeParameterIdeal (ex : cyc X (PrimeParameterIdeal p u .univ) i ≤ boundary₂ X (PrimeParameterIdeal p u .univ) i) (J) : cyc X (PrimeParameterIdeal p u J) i ≤ boundary₂ X (PrimeParameterIdeal p u J) i := by
  obtain ⟨J, rfl⟩ := compl_surjective J
  induction J, J.toFinite using Set.Finite.induction_on with
  | empty => rwa [Set.compl_empty]
  | @insert a J ha _ ih =>
    rw [PJ_compl_eq_sup_span ha] at ih
    by_cases h : a = σ
    · subst h; exact ex_nil ff (hu.free _ (by simp)) ih
    · exact ex_reg ff (hu.u_mem a) (hu.reg _ a h (by simp)) ih

variable (ex : ∀ i > k, cyc X (PrimeParameterIdeal p u .univ) i ≤ boundary₂ X (PrimeParameterIdeal p u .univ) i)
include ex
theorem fine_span (J) : Reg (span (u '' J)) (p : A) ∧ Fine X k (span (u '' J)) := by
  have E : ∀ J, Reg (span (u '' J)) (p : A) → ∀ i > k, cyc X (span (u '' J)) i ≤ boundary₂ X (span (u '' J)) i :=
    fun J h i hi => ex_reg ff hu.p_mem h (by rw [sup_comm]; exact cycles_le_boundaries_primeParameterIdeal ff hu (ex i hi) J)
  induction J, J.toFinite using Set.Finite.induction_on with
  | empty =>
    have := E ∅
    rw [Set.image_empty, span_empty] at this ⊢
    exact ⟨hu.reg_p, this hu.reg_p, fun _ _ => le_sup_left, fun _ _ => inf_le_right.trans le_sup_left⟩
  | @insert a J ha _ ih =>
    have E := E (insert a J)
    rw [span_image_insert] at E ⊢
    by_cases h : a = σ
    · subst h
      obtain ⟨w, hw⟩ := exists_norm hu.toIsRoot
      have F := hu.free J ha
      rw [sup_comm] at F
      have e : Ideal.Quotient.mk (span (u '' J) ⊔ span {(p : A)}) (u a ^ (q - 1) + p * w) = Ideal.Quotient.mk _ (u a ^ (q - 1)) :=
        Ideal.Quotient.eq.2 (mem_sup.2 ⟨w, by simp⟩)
      generalize u a ^ (q - 1) + p * w = N at hw e
      have s1 := swap (x := u a) (y := N) hu.p_mem ih.1 (by simp [hw]) (by rwa [ann_quot, e, ← ann_quot])
      have s2 := swap (x := N) (y := u a) hu.p_mem ih.1 (by simp [mul_comm N, hw]) (by
        rw [ann_quot, e, ← ann_quot]; exact ann_symm F)
      exact ⟨s1.2, ih.2.pair ff s1.1 s2.1 (E s1.2)⟩
    · have s := swap (x := u a) (y := 0) hu.p_mem ih.1 (by simp) (by rw [ann_zero, sup_comm]; exact hu.reg J a h ha)
      exact ⟨s.2, ih.2.reg ff (ann_zero.1 s.1)⟩

theorem primeParameterIdeal_fine (J) : Fine X k (PrimeParameterIdeal p u J) := by
  rw [PrimeParameterIdeal, sup_comm]; exact (fine_span ff hu ex J).2.reg ff (fine_span ff hu ex J).1
theorem fine_pow {J} (h : σ ∉ J) : Fine X k (PrimeParameterIdeal p u J ⊔ span {u σ ^ (q - 1)}) :=
  (primeParameterIdeal_fine ff hu ex J).step (c := PrimeParameterIdeal p u J ⊔ span {u σ}) ff (ann_symm (hu.free J h)) (by
    rw [← PJ_insert_eq_sup_span]; exact (primeParameterIdeal_fine ff hu ex _).surj)
end ArtinAllFields.CyclicPatchedModules.OneModule₂
