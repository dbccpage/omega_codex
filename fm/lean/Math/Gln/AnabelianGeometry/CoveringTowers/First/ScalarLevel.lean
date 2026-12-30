import Gln.AnabelianGeometry.CoveringTowers.First.Powerful
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First.ScalarLevel

open PowerSeries Congruence
open scoped commutatorElement

variable {F G : Type*} [Field F] [Group G]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def reduce : Matrix ι ι F⟦X⟧ →+* Matrix ι ι F := constantCoeff.mapMatrix

@[simp]
theorem reduce_smul (c : F⟦X⟧) (B : Matrix ι ι F⟦X⟧) : reduce (c • B) = constantCoeff c • reduce B := by
  ext; simp [reduce]

theorem exists_of_reduce_eq {M N : Matrix ι ι F⟦X⟧} (h : reduce M = reduce N) :
    ∃ B : Matrix ι ι F⟦X⟧, M = N + (X : F⟦X⟧) • B :=
  exists_eq_add_smul_iff.2 fun i j => by simpa [X_dvd_iff, sub_eq_zero, reduce] using congr_fun₂ h i j

theorem adjoin_eq_top {s : Set (Matrix ι ι F⟦X⟧)} (h : Algebra.adjoin F (reduce '' s) = ⊤) :
    Algebra.adjoin F⟦X⟧ s = ⊤ := by
  have lift : (Algebra.adjoin F (reduce '' s)).toSubring ≤ (Algebra.adjoin F⟦X⟧ s).toSubring.map reduce := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact ⟨C c • 1, Subalgebra.smul_mem _ (one_mem _) _, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · exact ⟨B, Algebra.subset_adjoin hB, rfl⟩
  rw [← Algebra.toSubmodule_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) fun M _ => ?_
  obtain ⟨N, hN, e⟩ := lift (x := reduce M) (h.ge trivial)
  obtain ⟨B, rfl⟩ := exists_of_reduce_eq e.symm
  exact Submodule.add_mem_sup hN (Submodule.smul_mem_smul (by simp [isUnit_iff_constantCoeff]) trivial)

def scalarMod {R : Type*} [CommRing R] (σ : G →* Matrix ι ι R) (π : R) : Subgroup G where
  carrier := {g | ∃ (c : R) (B : Matrix ι ι R), σ g = c • 1 + π • B}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, B, hg⟩ ⟨d, B', hh⟩
    refine ⟨c * d, c • B' + B * σ h, ?_⟩
    simp only [map_mul, hg, add_mul, smul_mul_assoc, one_mul]
    linear_combination (norm := module) c • hh
  inv_mem' := by
    rintro g ⟨c, B, hg⟩
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨0, 0, Subsingleton.elim _ _⟩
    have h : c • σ g⁻¹ + π • (B * σ g⁻¹) = 1 := by
      simpa [hg, add_mul] using (map_mul σ g g⁻¹).symm
    have hi : c * σ g⁻¹ i i + π * (B * σ g⁻¹) i i = 1 := by simpa using congr_fun₂ h i i
    refine ⟨σ g⁻¹ i i, (B * σ g⁻¹) i i • σ g⁻¹ - σ g⁻¹ i i • (B * σ g⁻¹), ?_⟩
    linear_combination (norm := module) σ g⁻¹ i i • h - hi • σ g⁻¹

variable (σ : G →* Matrix ι ι F⟦X⟧)

noncomputable def level (a : ℕ) : Subgroup G := scalarMod σ (X ^ a)

def leadingTerms (D : Subgroup G) (a : ℕ) : Set (Matrix ι ι F⟦X⟧) :=
  {B | ∃ g ∈ D, ∃ c : F⟦X⟧, σ g = c • 1 + (X ^ a : F⟦X⟧) • B}

structure IsNonscalar (D : Subgroup G) : Prop where
  normal : D.Normal
  le_level : D ≤ level σ 1
  not_le_level : ∃ a, ¬D ≤ level σ a

variable {σ} {a : ℕ} {g : G} {D : Subgroup G}

theorem map_conj {c π : F⟦X⟧} {B : Matrix ι ι F⟦X⟧} (hg : σ g = c • 1 + π • B) (e : G) :
    σ (e * g * e⁻¹) = c • 1 + π • (σ e * B * σ e⁻¹) := by
  rw [map_mul, map_mul, hg]
  simp [mul_add, add_mul, ← map_mul]

instance instNormalLevel : (level σ a).Normal := ⟨fun _ ⟨_, _, hg⟩ e => ⟨_, _, map_conj hg e⟩⟩

theorem level_antitone : Antitone (level σ) :=
  antitone_nat_of_succ_le fun _ _ ⟨c, B, h⟩ => ⟨c, (X : F⟦X⟧) • B, by rw [h, pow_succ, mul_smul]⟩

theorem mem_level_succ {c : F⟦X⟧} {B : Matrix ι ι F⟦X⟧} (hg : σ g = c • 1 + (X ^ a : F⟦X⟧) • B) {d : F}
    (hB : reduce B = d • 1) : g ∈ level σ (a + 1) := by
  obtain ⟨Z, rfl⟩ := exists_of_reduce_eq (M := B) (N := C d • 1) (by simpa using hB)
  exact ⟨c + X ^ a * C d, Z, by simp only [hg, smul_add, add_smul, pow_succ, mul_smul, add_assoc]⟩

theorem exists_eq_smul_one [Nonempty ι] (h : ∀ a, g ∈ level σ a) : ∃ c : F⟦X⟧, σ g = c • 1 := by
  inhabit ι
  refine ⟨σ g default default, ?_⟩
  ext i j a
  obtain ⟨c, B, hg⟩ := h (a + 1)
  by_cases hij : i = j <;> simp [hg, hij, coeff_X_pow_mul']

theorem pow_mem_level [Nonempty ι] (p : ℕ) [Fact p.Prime] [CharP F p] (hg : g ∈ level σ a) :
    g ^ p ∈ level σ (a * p) := by
  obtain ⟨c, B, hg⟩ := hg
  have : CharP F⟦X⟧ p := charP_of_injective_ringHom (C (R := F)).injective p
  refine ⟨c ^ p, B ^ p, ?_⟩
  rw [map_pow, hg, add_pow_char_of_commute _ ((Commute.one_left _).smul_left _), smul_pow, smul_pow,
    one_pow, pow_mul]

theorem commutator_le_level (hD : D ≤ level σ a) : ⁅D, D⁆ ≤ level σ (a * 2) := by
  refine Subgroup.commutator_le.2 fun g hg h hh => ?_
  obtain ⟨c, B, hg⟩ := hD hg
  obtain ⟨d, B', hh⟩ := hD hh
  exact ⟨1, _, by rw [map_commutator hg hh, one_smul, pow_mul]⟩

theorem isOpen_level [TopologicalSpace G] [IsTopologicalGroup G]
    (hσ : ∀ᶠ e in nhds (1 : G), ∀ i j, X ^ a ∣ (σ e - 1) i j) : IsOpen (level σ a : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ (hσ.mono fun _ h => ⟨1, by simpa using exists_eq_add_smul_iff.2 h⟩)

theorem commute_leadingTerms (hι : (Fintype.card ι : F) ≠ 0) (ha : a ≠ 0)
    (hD : ⁅D, D⁆ ≤ level σ (a * 2 + 1)) {B B' : Matrix ι ι F⟦X⟧} (hB : B ∈ leadingTerms σ D a)
    (hB' : B' ∈ leadingTerms σ D a) : Commute (reduce B) (reduce B') := by
  obtain ⟨g, hg, c, hB⟩ := hB
  obtain ⟨h, hh, d, hB'⟩ := hB'
  obtain ⟨e, Z, hZ⟩ := hD (Subgroup.commutator_mem_commutator hg hh)
  rw [map_commutator hB hB', ← pow_mul] at hZ
  have h₁ : reduce ((B * B' - B' * B) * σ (h * g)⁻¹) = coeff (a * 2) e • 1 := by
    generalize (B * B' - B' * B) * σ (h * g)⁻¹ = W at hZ
    ext i j
    by_cases hij : i = j <;>
      simpa [hij, ha, coeff_X_pow_mul', reduce] using congr(coeff (a * 2) ($hZ i j))
  obtain ⟨u, hu⟩ : ∃ u : F, reduce B * reduce B' - reduce B' * reduce B = u • 1 := by
    have := congr($h₁ * reduce (σ (h * g)))
    rw [← map_mul, mul_assoc, ← map_mul, inv_mul_cancel] at this
    exact ⟨_, by simpa [hB, hB', ha, smul_smul] using this⟩
  obtain rfl : u = 0 := by
    simpa [Matrix.trace_mul_comm (reduce B'), hι] using congr(Matrix.trace $hu)
  exact sub_eq_zero.1 (by simpa using hu)

theorem le_level_succ (hD : D ≤ level σ a)
    (h : ∀ B ∈ leadingTerms σ D a, reduce B ∈ (⊥ : Subalgebra F (Matrix ι ι F))) :
    D ≤ level σ (a + 1) := fun g hg => by
  obtain ⟨c, B, hB⟩ := hD hg
  obtain ⟨d, hd⟩ := Algebra.mem_bot.1 (h B ⟨g, hg, c, hB⟩)
  exact mem_level_succ hB (hd.symm.trans (Algebra.algebraMap_eq_smul_one d))

theorem IsNonscalar.exists_level (hD : IsNonscalar σ D) :
    ∃ a ≠ 0, D ≤ level σ a ∧ ¬D ≤ level σ (a + 1) := by
  by_contra! h
  obtain ⟨a, ha⟩ := hD.not_le_level
  exact ha <| le_trans (Nat.rec (motive := fun a => D ≤ level σ (a + 1)) hD.le_level
    (fun a => h _ a.succ_ne_zero) a) (level_antitone a.le_succ)

theorem IsNonscalar.inf (hD : IsNonscalar σ D) {N : Subgroup G} [N.Normal]
    (h : ¬∀ a, D ⊓ N ≤ level σ a) : IsNonscalar σ (D ⊓ N) :=
  have := hD.normal
  ⟨inferInstance, inf_le_left.trans hD.le_level, not_forall.1 h⟩

end General

open Symplectic

variable {l : Type*} [Fintype l] [DecidableEq l] {σ : G →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧} {D : Subgroup G}
  (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
  (hfull : ∀ v a, ∃ (e : G) (c : F), reduce (σ e) = c • transvection v a)

include hl hfull

theorem adjoin_leadingTerms {a : ℕ} (hD : D.Normal) (h₁ : D ≤ level σ a) (h₂ : ¬D ≤ level σ (a + 1)) :
    Algebra.adjoin F (reduce '' leadingTerms σ D a) = ⊤ := by
  refine (subalgebra_eq_bot_or_top (fun h => hl (by simp [← two_mul, h])) _ fun v b M hM => ?_).resolve_left
    fun h => h₂ (le_level_succ h₁ fun B hB => h.le (Algebra.subset_adjoin ⟨B, hB, rfl⟩))
  have zero : transvection v (0 : F) = 1 := by simp [transvection]
  let u : (Matrix (l ⊕ l) (l ⊕ l) F)ˣ :=
    ⟨transvection v b, transvection v (-b), by simp [transvection_mul, zero], by simp [transvection_mul, zero]⟩
  refine Algebra.adjoin_le (S := (Algebra.adjoin F _).comap
    (MulSemiringAction.toAlgHom F _ (ConjAct.toConjAct u))) ?_ hM
  rintro _ ⟨B, ⟨g, hg, c, hB⟩, rfl⟩
  obtain ⟨e, d, he⟩ := hfull v b
  have he' : (u⁻¹).val = d • reduce (σ e⁻¹) := Units.inv_eq_of_mul_eq_one_right <| by
    rw [mul_smul_comm, ← smul_mul_assoc, ← he, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  refine Algebra.subset_adjoin ⟨_, ⟨_, hD.conj_mem g hg e, c, map_conj hB e⟩, ?_⟩
  change _ = transvection v b * reduce B * (u⁻¹).val
  rw [he']
  simp [he]

theorem not_commutator_le {a : ℕ} (hD : D.Normal) (ha : a ≠ 0) (h₁ : D ≤ level σ a)
    (h₂ : ¬D ≤ level σ (a + 1)) : ¬⁅D, D⁆ ≤ level σ (a * 2 + 1) := by
  refine fun h => h₂ <| le_level_succ h₁ fun B hB =>
    Algebra.IsCentral.out <| Subalgebra.mem_center_iff.2 fun M => ?_
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    ((adjoin_leadingTerms hl hfull hD h₁ h₂).ge trivial)
    (Set.forall_mem_image.2 fun _ => commute_leadingTerms hl ha h hB)).symm

namespace IsNonscalar

theorem commutator (hD : IsNonscalar σ D) : IsNonscalar σ ⁅D, D⁆ := by
  obtain ⟨a, ha, h₁, h₂⟩ := hD.exists_level
  have := hD.normal
  exact ⟨inferInstance, D.commutator_le_self.trans hD.le_level, _, not_commutator_le hl hfull this ha h₁ h₂⟩

theorem inf_of_finiteIndex (hD : IsNonscalar σ D) (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    IsNonscalar σ (D ⊓ N) := by
  refine hD.inf fun h => ?_
  obtain ⟨K, ⟨hKD, hK⟩, min⟩ := exists_minimalFor_of_wellFoundedLT (fun K => K ≤ D ∧ IsNonscalar σ K)
    (fun K => ((↑) '' (K : Set G) : Set (G ⧸ N))) ⟨D, le_rfl, hD⟩
  obtain ⟨a, ha, h₁, h₂⟩ := hK.exists_level
  refine h₂ fun g hg => ?_
  obtain ⟨k, hk, e⟩ := min ⟨K.commutator_le_self.trans hKD, hK.commutator hl hfull⟩
    (Set.image_mono K.commutator_le_self) ⟨g, hg, rfl⟩
  simpa using (level σ (a + 1)).mul_mem (level_antitone (by omega) (commutator_le_level h₁ hk))
    (h _ ⟨hKD (K.mul_mem (K.inv_mem (K.commutator_le_self hk)) hg), QuotientGroup.eq.1 e⟩)

theorem inf_ker [Nonempty l] [TopologicalSpace G] [CompactSpace G] (hD : IsNonscalar σ D)
    (hc : IsClosed (D : Set G)) (hσ : ∀ a, IsOpen (level σ a : Set G)) {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 2 < p) {ι : Type*} [Fintype ι] [DecidableEq ι] {r : G →* Matrix ι ι ℤ_[p]} (hr : Continuous r) :
    IsNonscalar σ (D ⊓ r.ker) := by
  obtain ⟨N, _, _, hN⟩ := exists_powerful hr hc
  have hDN := hD.inf_of_finiteIndex hl hfull N
  obtain ⟨a, ha, h₁, h₂⟩ := hDN.exists_level
  exact hD.inf fun h => not_commutator_le hl hfull hDN.normal ha h₁ h₂ <| hN _ (hσ _) (h _) fun g hg =>
    level_antitone (Nat.mul_lt_mul_of_pos_left hp (Nat.pos_of_ne_zero ha)) (pow_mem_level p (h₁ hg))

theorem exists_pow_smul_mem_span (hD : IsNonscalar σ D) (Y : Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧) :
    ∃ m : ℕ, (X ^ m : F⟦X⟧) • Y ∈ Submodule.span F⟦X⟧ (σ '' D) := by
  obtain ⟨a, -, h₁, h₂⟩ := hD.exists_level
  rw [← Algebra.adjoin_eq_span_of_subset F⟦X⟧ (s := σ '' D) fun M hM =>
    Submodule.subset_span ((D.toSubmonoid.map σ).closure_eq.le hM)]
  simp only [Subalgebra.mem_toSubmodule]
  have hY := (adjoin_eq_top (adjoin_leadingTerms hl hfull hD.normal h₁ h₂)).ge (Algebra.mem_top (x := Y))
  refine Algebra.adjoin_induction ?_ (fun c => ⟨0, by simp⟩) ?_ ?_ hY
  · rintro B ⟨g, hg, c, hB⟩
    refine ⟨a, ?_⟩
    rw [← sub_eq_iff_eq_add'.2 hB]
    exact sub_mem (Algebra.subset_adjoin ⟨g, hg, rfl⟩) (Subalgebra.smul_mem _ (one_mem _) _)
  · rintro M N - - ⟨m, hm⟩ ⟨k, hk⟩
    refine ⟨m + k, ?_⟩
    rw [pow_add, smul_add, mul_smul, mul_smul, smul_comm (X ^ m : F⟦X⟧)]
    exact add_mem (Subalgebra.smul_mem _ hm _) (Subalgebra.smul_mem _ hk _)
  · rintro M N - - ⟨m, hm⟩ ⟨k, hk⟩
    exact ⟨m + k, by rw [pow_add, ← smul_mul_smul_comm]; exact mul_mem hm hk⟩

end IsNonscalar

end MainClauses.AnabelianReciprocity.Tower.First.ScalarLevel
