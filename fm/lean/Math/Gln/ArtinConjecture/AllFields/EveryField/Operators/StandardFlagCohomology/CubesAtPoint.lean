import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.ClosedSupportChains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.ProductOfLattices
noncomputable section
open scoped Classical
open Module Filter Submodule
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Kron (kuhn)
open Kron.Lin (Pos kernelCubeValue kerP join)
open ArtinSoluble.Z.K (cob prism)
variable {k E E' V Λ : Type} [Field k] [Infinite k] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [CompleteLattice Λ] {m d d' : ℕ}

def posOf (X Y : Submodule k E) : Pos (fun ξ : Dual k E => ξ.ker) where
  core F := if F ≤ X then ⊥ else F
  ok ξ := ¬ Y ≤ ξ.ker
  mono F G h := by dsimp only; split_ifs with a b b; exacts [le_rfl, bot_le, (a (h.trans b)).elim, h]
  le F := by split_ifs <;> simp
  idem F := by split_ifs <;> simp
  proper ξ h e := h (e ▸ le_top)
  cone W η good ok le := by
    simp only [ite_eq_right_iff] at good ⊢
    by_cases h : W ≤ X
    swap
    · exact ⟨pure η, inferInstance, ⟨ok, le⟩, fun F _ l k => (h ((le_inf le l).trans k)).elim⟩
    obtain rfl := good h
    obtain ⟨𝓕, ne, gen⟩ : ∃ 𝓕 : Filter (Dual k E), 𝓕.NeBot ∧ ∀ x ≠ 0, ∀ᶠ ξ in 𝓕, ξ x ≠ 0 := by
      refine ⟨⨅ x : {x : E // x ≠ 0}, 𝓟 {ξ | ξ x ≠ 0}, (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {T} fin => ?_,
        fun x h => mem_iInf_of_mem ⟨x, h⟩ (mem_principal_self _)⟩
      have := fin.to_subtype
      obtain ⟨ξ, h⟩ := exists_dual_forall_apply_ne_zero (K := k) (fun x : T => x.1.1) fun x => x.1.2
      exact ⟨ξ, Set.mem_iInter₂.2 fun x m => h ⟨x, m⟩⟩
    obtain ⟨y, hy, y0⟩ := SetLike.not_le_iff_exists.1 ok
    refine ⟨𝓕, ne, (gen y fun e => y0 (by simp [e])).mono fun _ h => ⟨fun l => h (l hy), bot_le⟩, fun F good _ => ?_⟩
    by_cases z : F ⊓ X = ⊥
    · exact .of_forall fun ξ h => (bot_unique ((le_inf inf_le_right h).trans z.le)).symm
    obtain ⟨g, hg, g0⟩ := exists_mem_ne_zero_of_ne_bot z
    refine (gen _ g0).mono fun ξ hξ h => ?_
    rw [← good fun f hf => (X.sub_mem_iff_left (X.smul_mem (ξ f / ξ g) hg.2)).1 (h ⟨by simp [hξ], F.sub_mem hf (F.smul_mem _ hg.1)⟩), inf_bot_eq]

theorem not_null {X Y : Submodule k E} {s} : ¬ (posOf X Y).Null s ↔ Y ≤ ⨆ F ∈ s, F ∧ ⨅ F ∈ s, F ≤ X := by
  rw [Pos.Null, not_or, not_not, and_comm, Pos.base]
  refine and_congr ?_ (ite_eq_left_iff.trans ⟨fun h => not_not.1 fun n => n (h n ▸ bot_le), fun h n => (n h).elim⟩)
  have (U : Submodule k E) (ξ) : ξ ∈ U.dualAnnihilator ↔ U ≤ ξ.ker := mem_dualAnnihilator ξ
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff, SetLike.le_def]
  simp only [this, iSup_le_iff, Pos.Low, posOf, not_exists, not_and, not_imp_not]

variable [FiniteDimensional k E] [FiniteDimensional k E']

omit [Infinite k] in
theorem exists_coords {t : List (Dual k E)} (h : ⨅ ξ ∈ t, ξ.ker = ⊥) (hd : finrank k E = d) :
    d ≤ t.length ∧ (t.length = d → ∃ e : Basis (Fin d) k E, t = .ofFn e.coord) := by
  have inj : Function.Injective (LinearMap.pi t.get) := (injective_iff_map_eq_zero _).2 fun x e => h.le (by
    simp only [Submodule.mem_iInf, List.forall_mem_iff_get]; exact congrFun e)
  refine ⟨by simpa [hd] using LinearMap.finrank_le_finrank_of_injective inj, ?_⟩
  rintro rfl
  exact ⟨.ofEquivFun (LinearMap.linearEquivOfInjective _ inj (by simpa)), t.ofFn_get.symm.trans (congrArg _ (by ext; simp))⟩

theorem principal {L : Type} [SemilatticeInf L] [WellFoundedLT L] (P : L → Prop) (h : ∀ a b, P (a ⊓ b) ↔ P a ∧ P b) {a} (pa : P a) : ∃ x, ∀ b, P b ↔ x ≤ b := by
  obtain ⟨x, m⟩ := exists_minimal_of_wellFoundedLT P ⟨a, pa⟩
  exact ⟨x, fun b => ⟨fun pb => (m.2 ((h x b).2 ⟨m.1, pb⟩) inf_le_left).trans inf_le_right, fun l => ((h x b).1 ((inf_of_le_left l).symm ▸ m.1)).2⟩⟩

def sp (e : Basis (Fin d) k E) (e' : Basis (Fin d') k E') (T : Set (Fin d ⊕ Fin d')) : Submodule k E × Submodule k E' :=
  (span k (e '' (Sum.inl ⁻¹' T)), span k (e' '' (Sum.inr ⁻¹' T)))

theorem spans_of_lattice (hd : finrank k E = d) (hd' : finrank k E' = d') (le : m ≤ d + d') (sub : V → Λ) (vx : Submodule k E × Submodule k E' → V)
    (sup : ∀ U W, sub (vx (U ⊔ W)) = sub (vx U) ⊔ sub (vx W)) (inf : ∀ U W, sub (vx (U ⊓ W)) = sub (vx U) ⊓ sub (vx W)) (onto : ∀ v, ∃ U, sub (vx U) = sub v)
    (has kills : Λ → Prop) (hi : ∀ U W, has (U ⊓ W) ↔ has U ∧ has W) (ks : ∀ U W, kills (U ⊔ W) ↔ kills U ∧ kills W) (h0 : ¬ has (sub (vx ⊥)))
    (k1 : kills (sub (vx (⊤, ⊥))) → Subsingleton E) (k2 : kills (sub (vx (⊥, ⊤))) → Subsingleton E') {𝒵}
    (mem : ∀ (o : Fin d ⊕ Fin d' ≃ Fin m) e e', (∀ T ≠ ∅, T ≠ .univ → ¬ has (sub (vx (sp e e' T))) ∧ ¬ kills (sub (vx (sp e e' T)))) →
      (fun T => vx (sp e e' {i | o i ∈ T})) ∈ 𝒵) : Spans (fun s => has (⨆ v ∈ s, sub v) ∧ kills (⨅ v ∈ s, sub v)) m 𝒵 := by
  intro M _ c rel cl deg cu
  choose g hg using onto
  have hm {U W} (l : U ≤ W) (h : has U) : has W := ((hi U W).1 (by rwa [inf_of_le_left l])).2
  have km {U W} (l : U ≤ W) (h : kills W) : kills U := ((ks U W).1 (by rwa [sup_of_le_right l])).1
  have mono : Monotone fun U => sub (vx U) := .of_map_inf inf
  have lat (s : List V) : has (⨆ v ∈ s, sub v) ∧ kills (⨅ v ∈ s, sub v) → s ≠ [] := by rintro h rfl; exact h0 (hm (by simp) h.1)
  by_cases ne : has (sub (vx ⊤)) ∧ kills (sub (vx ⊥))
  swap
  · exact ⟨fun _ => 0, rfl, fun _ _ => rfl, fun s => by
      rw [rel s fun h => ne ⟨hm (iSup₂_le fun v _ => hg v ▸ mono le_top) h.1, km (le_iInf₂ fun v _ => hg v ▸ mono bot_le) h.2⟩, ArtinSoluble.Z.K.cob_zero]⟩
  obtain ⟨Y, hY⟩ := principal (fun U => has (sub (vx U))) (fun _ _ => by rw [inf, hi]) ne.1
  obtain ⟨X, hX⟩ : ∃ X, ∀ U, kills (sub (vx U)) ↔ U ≤ X :=
    principal (L := (Submodule k E × Submodule k E')ᵒᵈ) (fun U => kills (sub (vx U))) (fun a b => (iff_of_eq (congrArg kills (sup a b))).trans (ks _ _)) ne.2
  let π := (posOf X.1 Y.1).prod (posOf X.2 Y.2)
  have im {α β γ : Type} [CompleteLattice γ] (f : α → β) (F : β → γ) (s : List α) : ⨆ v ∈ s.map f, F v = ⨆ v ∈ s, F (f v) ∧ ⨅ v ∈ s.map f, F v = ⨅ v ∈ s, F (f v) :=
    ⟨eq_of_forall_ge_iff (by simp), eq_of_forall_le_iff (by simp)⟩
  have null (s) : π.Null s ↔ ¬ (has (⨆ v ∈ s.map vx, sub v) ∧ kills (⨅ v ∈ s.map vx, sub v)) := by
    refine iff_not_comm.1 (.trans (b := has (sub (vx (⨆ U ∈ s, U))) ∧ kills (sub (vx (⨅ U ∈ s, U)))) ?_ ?_)
    · obtain _ | ⟨U, s⟩ := s
      · exact iff_of_false (fun h => lat _ h rfl) (by simp [h0])
      suffices sub (vx (⨆ W ∈ U :: s, W)) = ⨆ W ∈ U :: s, sub (vx W) ∧ sub (vx (⨅ W ∈ U :: s, W)) = ⨅ W ∈ U :: s, sub (vx W) by simp only [im, this]
      induction s generalizing U with
      | nil => simp
      | cons W s ih => simp only [List.mem_cons (b := U), iSup_or, iInf_or, iSup_sup_eq, iInf_inf_eq, iSup_iSup_eq_left, iInf_iInf_eq_left, sup, inf, ih, and_self]
    rw [Pos.null_prod, not_or, not_null, not_null, hX, hY]
    simp only [im, Prod.le_def, Prod.fst_iSup, Prod.snd_iSup, Prod.fst_iInf, Prod.snd_iInf]; exact and_and_and_comm
  have punct : π.Punct := by
    refine ⟨Prod.ext (ite_eq_right_iff.2 fun h => have := k1 ((hX _).2 ⟨h, bot_le⟩); Subsingleton.elim _ _)
      (ite_eq_right_iff.2 fun h => have := k2 ((hX _).2 ⟨bot_le, h⟩); Subsingleton.elim _ _), not_forall_not.1 fun h => h0 ((hY _).2 ⟨fun x m => ?_, fun x m => ?_⟩)⟩
    exacts [(forall_dual_apply_eq_zero_iff k x).1 fun ξ => not_not.1 (h (.inl ξ)) m, (forall_dual_apply_eq_zero_iff k x).1 fun ξ => not_not.1 (h (.inr ξ)) m]
  refine (punct.exact (c := fun s => c (s.map vx)) (fun s n => rel _ ((null s).1 n)) (fun s => by rw [← ArtinSoluble.Z.K.cob_map, cl]) fun t gen => ?_).elim fun h ⟨a, b⟩ => ?_
  swap
  · have le {r s : List V} (m : ∀ v ∈ r, ∃ w ∈ s, sub v = sub w) : has (⨆ v ∈ r, sub v) ∧ kills (⨅ v ∈ r, sub v) → has (⨆ v ∈ s, sub v) ∧ kills (⨅ v ∈ s, sub v) :=
      .imp (hm (iSup₂_mono' fun v h => (m v h).imp fun _ h => ⟨h.1, h.2.le⟩)) (km (iInf₂_mono' fun v h => (m v h).imp fun _ h => ⟨h.1, h.2.ge⟩))
    refine ⟨fun s => h (s.map g) + prism (vx ∘ g) id c s, by simp [prism, a [] ((null _).2 fun h => lat _ h rfl)], fun s n => ?_, fun s => ?_⟩
    · dsimp only
      rw [a _ ((null _).2 (mt (le (List.forall_mem_map.2 (List.forall_mem_map.2 fun v m => ⟨v, m, hg v⟩))) n)), zero_add]
      exact ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup M)) fun r m _ => rel r (mt (le fun v h => (m v h).imp fun w => .imp_right (by rintro (rfl | rfl); exacts [hg _, rfl])) n)
    · rw [ArtinSoluble.Z.K.cob_add, ← ArtinSoluble.Z.K.cob_map, b, ArtinSoluble.Z.K.cob_prism,
        show prism (vx ∘ g) id (cob c) s = 0 from ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup M)) fun r _ _ => cl r]; simp
  by_cases l : t.length = m
  swap; · exact Kron.Lin.lattice_cube_mem_addSubgroup (Q := ⊥) _ fun s h _ => deg _ (by simpa [h])
  by_contra nz
  obtain ⟨u, u', perm, len, b, b'⟩ := Kron.Lin.exists_join_bot (not_not.1 fun h => nz (gen.lattice_cube_eq_zero_of_iInf_ker_ne_bot h fun s n => rel _ ((null s).1 n)))
  obtain ⟨l1, b⟩ := exists_coords b hd
  obtain ⟨l2, b'⟩ := exists_coords b' hd'
  obtain rfl : m = d + d' := by omega
  obtain ⟨e, rfl⟩ := b (by omega)
  obtain ⟨e', rfl⟩ := b' (by omega)
  rw [show Kron.Lin.join (.ofFn e.coord) (.ofFn e'.coord) = .ofFn fun i => Sum.map e.coord e'.coord (finSumFinEquiv.symm i) by
    rw [Kron.Lin.join, List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append]; exact congrArg _ (funext (Fin.addCases (by simp) (by simp)))] at perm
  have mt (i) : Sum.map e.coord e'.coord i ∈ t := perm.mem_iff.2 (List.mem_ofFn.2 ⟨finSumFinEquiv i, by simp⟩)
  have eq (T) : sp e e' T = ⨅ i ∈ Tᶜ, kerP (fun ξ : Dual k E => ξ.ker) (fun ξ : Dual k E' => ξ.ker) (Sum.map e.coord e'.coord i) := by
    ext <;> simp [sp, Prod.fst_iInf, Prod.snd_iInf, kerP, Basis.mem_span_image, Set.subset_def, not_imp_comm]
  refine nz (Kron.Lin.lattice_cube_eq_zero_of_perm perm _ (.trans ?_ (cu _ (mem finSumFinEquiv e e' fun T a b => ⟨fun h => ?_, fun h => ?_⟩))))
  · rw [Kron.Lin.lattice_cube_ofFn_eq_kuhn, Kron.kuhn_map]; simp [eq, ← finSumFinEquiv.iInf_comp]
  · obtain ⟨i, n⟩ := (Set.ne_univ_iff_exists_notMem T).1 b
    rw [hY, eq, le_iInf₂_iff] at h
    obtain i | i := i
    exacts [gen.1 _ (mt (.inl i)) (h _ n).1, gen.1 _ (mt (.inr i)) (h _ n).2]
  · have := gen.2 (Sum.map e.coord e'.coord '' Tᶜ) (Set.image_subset_iff.2 fun i _ => mt i)
    rw [iInf_image, ← eq, show π.core _ = ⊥ from Prod.ext (if_pos ((hX _).1 h).1) (if_pos ((hX _).1 h).2)] at this
    obtain ⟨i | i, m⟩ := Set.nonempty_iff_ne_empty.2 a
    exacts [e.ne_zero i (this.ge.1 (subset_span ⟨i, m, rfl⟩)), e'.ne_zero i (this.ge.2 (subset_span ⟨i, m, rfl⟩))]

end ArtinAllFields.EF.Op.StandardFlagCohomology
