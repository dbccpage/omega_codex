import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps

noncomputable section
namespace ArtinSoluble.L.Fam.ResidualTwists
open IsLocalRing Iwasawa

theorem mem_radical {R : Type} [CommRing R] [IsNoetherianRing R] {I K : Ideal R} {T a : R} [Bdry.Regular I T] (le : I ≤ K) {x : Bdry I T} {i : ℕ}
    (h : x - algebraMap R _ a * Bdry.inv I T ^ i ∈ Bdry.ideal I T) : x ∈ (K.map (algebraMap R _)).radical ↔ T * a ∈ K.radical := by
  have one : algebraMap R _ T * Bdry.inv I T = 1 := Bdry.T_mul_inv I T
  have key (y) (m : y ∈ K.map (algebraMap R (Bdry I T))) : ∃ n : ℕ, ∃ k ∈ K, algebraMap R _ T ^ n * y - algebraMap R _ k ∈ Bdry.ideal I T := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨k, m, rfl⟩ := h; exact ⟨0, k, m, by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add y z _ _ h h' =>
      obtain ⟨⟨n, k, m, e⟩, n', k', m', e'⟩ := And.intro h h'
      refine ⟨n + n', _, add_mem (K.mul_mem_left (T ^ n') m) (K.mul_mem_left (T ^ n) m'), ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (algebraMap R _ T ^ n') e) (Ideal.mul_mem_left _ (algebraMap R _ T ^ n) e') using 1
      simp only [map_add, map_mul, map_pow]; ring
    | smul c y _ h =>
      obtain ⟨⟨n, k, m, e⟩, b, j, e'⟩ := And.intro h (Bdry.approx_one c)
      refine ⟨n + j, _, K.mul_mem_left b m, ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (algebraMap R _ b) e) (Ideal.mul_mem_left _ (algebraMap R _ T ^ (n + j) * y) e') using 1
      rw [map_mul, smul_eq_mul]
      linear_combination (algebraMap R _ T ^ n * y * algebraMap R _ b) * pow_mul_pow_eq_one j one
  rw [← Submodule.sub_mem_iff_left _ (Ideal.le_radical (Ideal.map_mono le h)), sub_sub_cancel,
    Ideal.mul_unit_mem_iff_mem _ ((IsUnit.of_mul_eq_one_right _ one).pow i)]
  refine ⟨fun ⟨j, m⟩ => ?_, fun m => ?_⟩
  · obtain ⟨n, k, m, e⟩ := key _ m
    simp only [← map_pow, ← map_mul, ← map_sub, Bdry.algebraMap_mem_ideal] at e
    exact ⟨n + j, K.mem_of_dvd ⟨T ^ j * a ^ n, by ring⟩ ((K.sub_mem_iff_left m).1 (le e))⟩
  · rw [← Ideal.unit_mul_mem_iff_mem _ (Bdry.isUnit_T I T), ← map_mul]; exact Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ m)

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (X : Set G)
  (A : Type) {A' : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] [PComplete p A']

def ideal : Ideal (E.𝔸 A) := ((E.I A ⊔ augIdeal A X).map (algebraMap _ _)).radical

def sub : Subgroup G := (Subgroup.closure (E.D₀ ∪ X)).topologicalClosure

instance : IsClosed (sub E X : Set G) := isClosed_closure

def red : Iwasawa A G →+* Iwasawa (ResidueField A) (G ⧸ sub E X) :=
  (push _ ⟨QuotientGroup.mk' (sub E X), QuotientGroup.continuous_mk⟩).toRingHom.comp (mapCoeff G (residue A))

theorem ker_red : RingHom.ker (red E X A) = E.I A ⊔ augIdeal A X := by
  have := charP_residueField A (Fact.out : p.Prime)
  have h := Ideal.comap_map_of_surjective' _ (mapCoeff_surjective (p := p) (G := G) (residue_surjective (R := A))) (augIdeal A (sub E X : Set G))
  rw [ker_mapCoeff (p := p) _ (Ideal.fg_of_isNoetherianRing _), ker_residue, sup_comm] at h
  refine Eq.trans (congrArg (Ideal.comap (mapCoeff G (residue A))) ((ker_push (p := p) _).trans ?_)) (h.trans ?_)
  · simp only [augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
    congr 2; ext g; exact QuotientGroup.eq_one_iff g
  · rw [sub, augIdeal_topologicalClosure (p := p), augIdeal, Set.image_union, Ideal.span_union, ← sup_assoc]; rfl

theorem isPrimary : (E.I A ⊔ augIdeal A X).IsPrimary := by
  have := charP_residueField A (Fact.out : p.Prime)
  rw [← ker_red]
  refine Ideal.IsPrimary.comap (Ideal.isPrimary_iff.2 ⟨bot_ne_top, fun {x y} h => or_iff_not_imp_right.2 fun k => ?_⟩) _
  exact (mem_nonZeroDivisors_of_not_isNilpotent (p := p) (x := y) k).2 x h

variable {E X A} {x y : E.𝔸 A}

theorem notMem : x ∉ ideal E X A ↔ ∃ 𝔫 : Ideal (E.𝔸 A), 𝔫.IsPrime ∧ E.𝕀 A ≤ 𝔫 ∧ x ∉ 𝔫 ∧ ∀ g ∈ X, (E.univ A g).1 - 1 ∈ 𝔫 := by
  simp only [ideal, Ideal.radical_eq_sInf, Ideal.mem_sInf, not_forall, Set.mem_setOf_eq, Ideal.map_sup, sup_le_iff, augIdeal, Ideal.map_span,
    Set.image_image, Ideal.span_le, Set.image_subset_iff, map_sub, map_one]
  exact exists_congr fun _ => ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨c, a, d, b⟩, fun ⟨c, a, d, b⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem spec_mem (f : A →+* A') [IsLocalHom f] : E.spec f x ∈ ideal E X A' ↔ x ∈ ideal E X A := by
  obtain ⟨a, i, ha⟩ := Bdry.approx_one x
  have := (E.extends_spec f).mem ha
  rw [map_sub, E.spec_term] at this
  have e (a) : red E X A' (mapCoeff G f a) = mapCoeff _ (ResidueField.map f) (red E X A a) := by
    simp only [red, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← push_mapCoeff, mapCoeff_mapCoeff]; rfl
  rw [ideal, ideal, mem_radical le_sup_left ha, mem_radical le_sup_left this, ← E.mapCoeff_T f, ← map_mul, ← ker_red, ← ker_red]
  exact exists_congr fun n => by rw [← map_pow, RingHom.mem_ker, e, map_eq_zero_iff _ (mapCoeff_injective (RingHom.injective _))]; rfl

theorem mem_or (h : x * y ∈ ideal E X A) : x ∈ ideal E X A ∨ y ∈ ideal E X A := by
  obtain ⟨a, i, ha⟩ := Bdry.approx_one x
  obtain ⟨b, j, hb⟩ := Bdry.approx_one y
  have := Ideal.mul_sub_mul_mem _ ha hb
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add] at this
  rw [ideal, mem_radical le_sup_left ha, mem_radical le_sup_left hb]
  exact (Ideal.isPrime_radical (isPrimary E X A)).2 (Ideal.mem_of_dvd _ ⟨E.T A, by ring⟩ ((mem_radical le_sup_left this).1 h))

end ArtinSoluble.L.Fam.ResidualTwists
