import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {K : Type} [CommRing K] [PComplete p K]

theorem q_zero (hp : (p : K) = 0) : (F.q : K) = 0 := by
  obtain ⟨n, h, e⟩ := F.q_spec
  simp [e, hp, h.ne']

theorem int_dε_unit (hp : (p : K) = 0) (u μ : Iwasawa K S.LevelClassGroup) :
    S.int (u * μ) F.dε = S.int u F.dε * aug K _ μ + aug K _ u * S.int μ F.dε := by
  rw [int_dε_mul, q_zero hp, zero_mul, add_zero]

theorem int_hom_mul {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (u μ : Iwasawa K S.LevelClassGroup) :
    S.int (u * μ) η = S.int u η * aug K _ μ + aug K _ u * S.int μ η := by
  rw [(isFn_of_mem h).int_mul u μ ![η, 1] ![1, η] (Fin.forall_fin_two.2 ⟨⟨isFn_of_mem h, isFn_one⟩, isFn_one, isFn_of_mem h⟩)
    fun a b => by simp [h.1]]
  simp [Fin.sum_univ_two, int_one]

theorem isFibreTaylorCondition_unit_mul (hp : (p : K) = 0) {u μ : Iwasawa K S.LevelClassGroup} (hu : IsUnit u) (d : IsFibreTaylorCondition S μ) : IsFibreTaylorCondition S (u * μ) := by
  have a0 : aug K _ μ = 0 := by rw [← int_one]; exact d.zero
  have au : IsUnit (aug K _ u) := hu.map _
  refine ⟨by rw [int_one, map_mul, a0, mul_zero], by rw [int_dε_unit hp, a0, d.zero', mul_zero, mul_zero, add_zero], ?_, fun m => d.ne ?_⟩
  · obtain ⟨η, hη, ne⟩ := d.simple
    refine ⟨η, hη, fun h => ne ?_⟩
    rw [int_hom_mul hη, a0, mul_zero, zero_add] at h
    exact au.mul_right_eq_zero.1 h
  · rw [map_mul, int_dε_mul, Pt.aug_taylor, Pt.aug_taylor] at m
    have q0 : (F.q : Iwasawa K S.LevelClassGroup) = 0 := by rw [← map_natCast (algebraMap K _), q_zero hp, map_zero]
    simp only [Pt.univ, RingHom.id_apply, q0, zero_mul, add_zero] at m
    rw [(Ideal.span_singleton_mul_left_unit hu μ)] at m
    have h1 : S.int ((Pt.univ K S.LevelClassGroup).taylor u) F.dε * μ ∈ Ideal.span {μ} ⊔ tors K S.LevelClassGroup :=
      Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self μ))
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 ((Ideal.add_mem_iff_right _ h1).1 m)

theorem hom_torsion {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) {g : F.G} (fin : IsOfFinOrder (S.toCl g)) : η g = 0 := by
  obtain ⟨c, hc⟩ := isFn_of_mem h
  obtain ⟨k, k0, hk⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
  have pw : ∀ m : ℕ, η (g ^ m) = m * η g := fun m => by
    induction m with
    | zero => simpa using h.1 1 1
    | succ m ih => rw [pow_succ, h.1, ih]; push_cast; ring
  have e : η (g ^ k) = η 1 := by rw [hc, Function.comp_apply, Function.comp_apply, map_pow, hk, map_one S.toCl]
  rw [pw, show η 1 = 0 by simpa using h.1 1 1] at e
  exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 k0.ne')

theorem dε_torsion' {g : F.G} (fin : IsOfFinOrder (S.toCl g)) : F.dε g = 0 := by
  obtain ⟨c, hc, -, -, zero, -⟩ := F.exists_cyc
  have e := F.ε_eq g
  rw [(zero g).1 (hom_torsion (hc S) fin), Units.val_one, left_eq_add, mul_eq_zero] at e
  exact e.resolve_left F.cast_q_ne_zero

theorem int_plus {R : Type} [CommRing R] [PComplete p R] {f : F.G → ℤ_[p]} (hf : S.IsFn f) (x y : Iwasawa R S.LevelClassGroup) :
    S.int (x + y) f = S.int x f + S.int y f := by
  obtain ⟨c, rfl⟩ := hf
  simp only [int_comp, moment_add_left _ _ c.continuous]

theorem int_nought {R : Type} [CommRing R] [PComplete p R] {f : F.G → ℤ_[p]} (hf : S.IsFn f) : S.int (0 : Iwasawa R S.LevelClassGroup) f = 0 :=
  left_eq_add.1 ((congrArg (S.int · f) (add_zero 0).symm).trans (int_plus hf 0 0))

theorem mom_sub {R : Type} [CommRing R] [PComplete p R] (x y : Iwasawa R S.LevelClassGroup) (a : C(S.LevelClassGroup, ℤ_[p])) :
    measureIntegral (x - y) a = measureIntegral x a - measureIntegral y a := by
  rw [eq_sub_iff_add_eq, ← moment_add_left _ _ a.continuous, sub_add_cancel]

theorem tors_null (hp : (p : K) = 0) {t : Iwasawa K S.LevelClassGroup} (ht : t ∈ tors K S.LevelClassGroup) :
    aug K _ t = 0 ∧ S.int t F.dε = 0 ∧ (∀ η ∈ S.homs ℤ_[p], S.int t η = 0) ∧
      S.int ((Pt.univ K S.LevelClassGroup).taylor t) F.dε ∈ tors K S.LevelClassGroup := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, rfl⟩ : ∃ h, S.toCl h = g := ⟨S.out g, S.toCl_out g⟩
    have fin : IsOfFinOrder (S.toCl h) := hg
    obtain ⟨a, ha⟩ : S.IsFn F.dε := isFn_dε
    have az : (a : S.LevelClassGroup → ℤ_[p]) (S.toCl h) = 0 := by
      have := congrFun ha h; rw [dε_torsion' fin] at this; exact this.symm
    have a1 : (a : S.LevelClassGroup → ℤ_[p]) 1 = 0 := by
      have := congrFun ha 1; rw [Function.comp_apply, map_one] at this
      rw [← this]; simpa using F.dε_mul 1 1
    refine ⟨by simp, ?_, fun η hη => ?_, ?_⟩
    · rw [ha, int_comp, mom_sub, ← map_one (of K), measureIntegral_of a.continuous, measureIntegral_of a.continuous, az, a1, sub_self]
    · obtain ⟨c, hc⟩ := isFn_of_mem hη
      have cz : (c : S.LevelClassGroup → ℤ_[p]) (S.toCl h) = 0 := by
        have := congrFun hc h; rw [hom_torsion hη fin] at this; exact this.symm
      have c1 : (c : S.LevelClassGroup → ℤ_[p]) 1 = 0 := by
        have := congrFun hc 1; rw [Function.comp_apply, map_one] at this
        rw [← this]; simpa using hη.1 1 1
      rw [hc, int_comp, mom_sub, ← map_one (of K), measureIntegral_of c.continuous, measureIntegral_of c.continuous, cz, c1, sub_self]
    · rw [map_sub, Pt.taylor_of, map_one, ha, int_comp, mom_sub, ← Algebra.smul_def,
        moment_smul_left _ a.continuous, measureIntegral_of a.continuous, ← map_one (of (Iwasawa K S.LevelClassGroup)), measureIntegral_of a.continuous, az, a1]
      simp
  · exact ⟨map_zero _, int_nought isFn_dε, fun η hη => int_nought (isFn_of_mem hη), by rw [map_zero, int_nought isFn_dε]; exact zero_mem _⟩
  · rintro x y - - ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    refine ⟨by rw [map_add, a, a', add_zero], by rw [int_plus isFn_dε, b, b', add_zero],
      fun η hη => by rw [int_plus (isFn_of_mem hη), c η hη, c' η hη, add_zero], ?_⟩
    rw [map_add, int_plus isFn_dε]; exact add_mem d d'
  · intro r x hx ⟨a, b, c, d⟩
    refine ⟨by rw [smul_eq_mul, map_mul, a, mul_zero], by rw [smul_eq_mul, int_dε_unit hp, a, b, mul_zero, mul_zero, add_zero],
      fun η hη => by rw [smul_eq_mul, int_hom_mul hη, a, c η hη, mul_zero, mul_zero, add_zero], ?_⟩
    rw [smul_eq_mul, map_mul, int_dε_mul, Pt.aug_taylor, Pt.aug_taylor]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ d)

theorem isFibreTaylorCondition_of_sub_mem_torsion (hp : (p : K) = 0) {μ ν : Iwasawa K S.LevelClassGroup} (d : IsFibreTaylorCondition S μ) (h : ν - μ ∈ tors K S.LevelClassGroup) : IsFibreTaylorCondition S ν := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ tors K S.LevelClassGroup, ν = μ + t := ⟨_, h, by ring⟩
  obtain ⟨a, b, c, e⟩ := tors_null hp ht
  refine ⟨by rw [int_one, map_add, a, add_zero, ← int_one]; exact d.zero,
    by rw [int_plus isFn_dε, b, add_zero, d.zero'], ?_, fun m => d.ne ?_⟩
  · obtain ⟨η, hη, ne⟩ := d.simple
    exact ⟨η, hη, by rwa [int_plus (isFn_of_mem hη), c η hη, add_zero]⟩
  · have sub : Ideal.span {μ + t} ⊔ tors K S.LevelClassGroup ≤ Ideal.span {μ} ⊔ tors K S.LevelClassGroup :=
      sup_le (Ideal.span_singleton_le_iff_mem _ |>.2 (add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self μ))
        (Ideal.mem_sup_right ht))) le_sup_right
    have := sub m
    rwa [map_add, int_plus isFn_dε, Ideal.add_mem_iff_left _ (Ideal.mem_sup_right e)] at this

theorem map_tors {A : Type} [CommRing A] [PComplete p A] (φ : A →+* K) :
    (tors A S.LevelClassGroup).map (mapCoeff S.LevelClassGroup φ) ≤ tors K S.LevelClassGroup := by
  rw [Ideal.map_le_iff_le_comap]
  refine augIdeal_le.2 fun g hg => ?_
  rw [Ideal.mem_comap, map_sub, map_one, mapCoeff_of]
  exact Ideal.subset_span ⟨g, hg, rfl⟩

theorem isFibreTaylorCondition_mapCoeff_of_congr (hp : (p : K) = 0) {A : Type} [CommRing A] [PComplete p A] (φ : A →+* K) {I : Ideal A} (hI : I ≤ RingHom.ker φ)
    {μ ν u : Iwasawa A S.LevelClassGroup} (hu : IsUnit u) (h : ν - u * μ ∈ I.map (algebraMap A _) ⊔ tors A S.LevelClassGroup)
    (d : IsFibreTaylorCondition S (mapCoeff S.LevelClassGroup φ μ)) : IsFibreTaylorCondition S (mapCoeff S.LevelClassGroup φ ν) := by
  refine isFibreTaylorCondition_of_sub_mem_torsion hp (isFibreTaylorCondition_unit_mul hp (hu.map (mapCoeff S.LevelClassGroup φ)) d) ?_
  have m := Ideal.mem_map_of_mem (mapCoeff S.LevelClassGroup φ) h
  rw [map_sub, map_mul, Ideal.map_sup] at m
  refine sup_le ?_ (map_tors φ) m
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro a ha
  have z : mapCoeff S.LevelClassGroup φ (algebraMap A _ a) = 0 := by rw [mapCoeff_algebraMap, hI ha, map_zero]
  rw [Ideal.mem_comap, RingHom.comp_apply, z]
  exact zero_mem _

end ArtinAllFields.CyclicPatchedModules.S1
