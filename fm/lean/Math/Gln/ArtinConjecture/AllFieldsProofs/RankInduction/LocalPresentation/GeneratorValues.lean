import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}

theorem LocBasis.hom_eq (L : LocBasis v) {M : Type} [Monoid M] (f f' : Dec v →* M)
    (lc : IsLocallyConstant f) (lc' : IsLocallyConstant f') {a : ℕ} (ha : ∀ g, f g ^ p ^ a = 1)
    (ha' : ∀ g, f' g ^ p ^ a = 1) (hs : f L.s = f' L.s) (hg : ∀ i, f (L.g i) = f' (L.g i)) : f = f' := by
  let φ : Dec v →* M × M := f.prod f'
  have e (g) : φ g ^ p ^ a = 1 := Prod.ext (ha g) (ha' g)
  have eu (g) : φ.toHomUnits g ^ p ^ a = 1 := Units.ext (e g)
  let K : Submonoid (M × M) := (MonoidHom.fst M M).eqLocusM (MonoidHom.snd M M)
  have u (g) (h : φ g ∈ K) : φ.toHomUnits g ∈ K.units := by
    refine K.mem_units_of_val_mem_inv_val_mem h ?_
    rw [inv_eq_of_mul_eq_one_right ((mul_pow_sub_one (NeZero.ne _) _).trans (eu g))]
    exact K.pow_mem h _
  have lcφ : IsLocallyConstant φ := lc.prodMk lc'
  have key (g) : φ g ∈ K := by
    refine K.val_mem_of_mem_units (x := φ.toHomUnits g) ((Subgroup.closure_le _).2 ?_
      ((L.gen _ φ.toHomUnits (.desc _ Units.val lcφ Units.val_injective) ?_).le ⟨g, rfl⟩))
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact u _ hs
      · exact u _ (hg i)
    · rintro ⟨_, g, rfl⟩; exact ⟨a, Subtype.ext (eu g)⟩
  exact MonoidHom.ext fun g => key g

omit [Fact p.Prime] in
theorem one_add_pow_sub_one_mem {R : Type} [CommRing R] {I : Ideal R} (hp : (p : R) ∈ I) {z : R} (hz : z ∈ I) (m : ℕ) :
    (1 + z) ^ p ^ m - 1 ∈ I ^ (m + 1) := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    set w := (1 + z) ^ p ^ m - 1 with hw
    have e1 : (1 + z) ^ p ^ (m + 1) = (1 + w) ^ p := by rw [hw, add_sub_cancel, pow_succ, pow_mul]
    obtain ⟨c, hc⟩ : w ∣ (∑ i ∈ Finset.range p, (1 + w) ^ i) - p := by
      have : (∑ i ∈ Finset.range p, (1 + w) ^ i) - p = ∑ i ∈ Finset.range p, ((1 + w) ^ i - 1 ^ i) := by
        simp [Finset.sum_sub_distrib]
      rw [this]
      exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow (1 + w) 1 i
    have e2 : (1 + w) ^ p - 1 = w * p + w * (w * c) := by
      have g := geom_sum_mul (1 + w) p
      rw [add_sub_cancel_left] at g
      linear_combination (-1 : R) * g + w * hc
    rw [e1, e2]
    refine add_mem ?_ ?_
    · rw [pow_succ]; exact Ideal.mul_mem_mul ih hp
    · refine Ideal.pow_le_pow_right (show m + 1 + 1 ≤ (m + 1) + (m + 1) by omega) ?_
      rw [pow_add]; exact Ideal.mul_mem_mul ih (Ideal.mul_mem_right _ _ ih)

section
variable {n : ℕ} {B : Type} [CommRing B]

def reduceHomMod {G : Type} [Group G] [TopologicalSpace G] {t : Fin n → B} {x : G → El n B} (h : ArtinAllFields.EF.RankInduction₂.IsHom t x) (I : Ideal B) :
    G →* TriangularMonoid ((Ideal.Quotient.mk I) ∘ t) where
  toFun g := TriangularMonoid.of _ ((x g).map (Ideal.Quotient.mk I))
  map_one' := by simp only [h.one]; exact congrArg (TriangularMonoid.of _) (El.map_one _)
  map_mul' g g' := by simp only [h.mul]; exact congrArg (TriangularMonoid.of _) (map_groupMul t (Ideal.Quotient.mk I) _ _)

def redChar {G : Type} [Group G] {δ : G → B} (h : ∀ g g', δ (g * g') = δ g * δ g') (h1 : δ 1 = 1) (I : Ideal B) : G →* B ⧸ I where
  toFun g := Ideal.Quotient.mk I (δ g)
  map_one' := by simp [h1]
  map_mul' g g' := by simp [h]

variable [IsLocalRing B]

theorem jac_pow_smul_le (k : ℕ) (N : Submodule B B) : Ring.jacobson B ^ k • N ≤ maximalIdeal B ^ k := by
  rw [ringJacobson_eq_maximalIdeal B, Ideal.smul_eq_mul]; exact Ideal.mul_le_left

theorem isCont_eventually {G : Type} [TopologicalSpace G] {h : G → B} (c : IsCont B h) (k : ℕ) (g : G) :
    ∀ᶠ g' in 𝓝 g, h g' - h g ∈ maximalIdeal B ^ k := by
  obtain ⟨N, -, -, hc⟩ := c
  filter_upwards [hc k g] with g' hg'
  exact jac_pow_smul_le k N hg'

theorem reduceHomMod_lc {G : Type} [Group G] [TopologicalSpace G] {t : Fin n → B} {x : G → El n B} (h : ArtinAllFields.EF.RankInduction₂.IsHom t x) (k : ℕ) :
    IsLocallyConstant (reduceHomMod h (maximalIdeal B ^ k)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hy (i j : Fin (n + 1)) : ∀ᶠ g' in 𝓝 g, (x g').y i j - (x g).y i j ∈ maximalIdeal B ^ k := by
    filter_upwards [isCont_eventually (h.cont (.y i j)) k g] with g' hg'
    simpa [ElementCoordinate.val] using hg'
  have he (j : Fin n) : ∀ᶠ g' in 𝓝 g, (x g').e j - (x g).e j ∈ maximalIdeal B ^ k := by
    filter_upwards [isCont_eventually (h.cont (.e j)) k g] with g' hg'
    simpa [ElementCoordinate.val] using hg'
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hy i), eventually_all.2 he] with g' a b
  show TriangularMonoid.of _ _ = TriangularMonoid.of _ _
  congr 1
  refine El.ext (Matrix.ext fun i j => ?_) (funext fun j => ?_)
  · simpa [Ideal.Quotient.eq] using a i j
  · simpa [Ideal.Quotient.eq] using b j

theorem redChar_lc {G : Type} [Group G] [TopologicalSpace G] {δ : G → B} (h : ∀ g g', δ (g * g') = δ g * δ g') (h1 : δ 1 = 1)
    (c : IsCont B δ) (k : ℕ) : IsLocallyConstant (redChar h h1 (maximalIdeal B ^ k)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [isCont_eventually c k g] with g' hg'
  exact Ideal.Quotient.eq.2 hg'

omit [Fact p.Prime] in
theorem nil_pow (hp : (p : B) ∈ maximalIdeal B) (k : ℕ) :
    Pres.Nil p ((maximalIdeal B).map (Ideal.Quotient.mk (maximalIdeal B ^ k))) :=
  ⟨⟨k, by rw [← Ideal.map_pow, Ideal.map_quotient_self]⟩, by simpa using Ideal.mem_map_of_mem (Ideal.Quotient.mk _) hp⟩

theorem eq_of_forall_pow (sep : IsHausdorff (maximalIdeal B) B) {a b : B} (h : ∀ k, a - b ∈ maximalIdeal B ^ k) : a = b := by
  rw [← sub_eq_zero]
  refine sep.haus _ fun k => ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  exact h k

end

section
open scoped ArtinAllFields.Gal.Pres
variable {n : ℕ} {B : Type} [CommRing B] [IsLocalRing B]

theorem sub_one_mem_el_of_coord_mem {x : El n B} (r : ∀ a : ElementCoordinate n, a.val x ∈ maximalIdeal B) : x - 1 ∈ Pres.el (maximalIdeal B) :=
  ⟨fun i k => by simpa [ElementCoordinate.val] using r (.y i k), fun j => by simpa [ElementCoordinate.val] using r (.e j)⟩

theorem comp_eq (hp : (p : B) ∈ maximalIdeal B) (sep : IsHausdorff (maximalIdeal B) B) (L : LocBasis v)
    {t : Fin n → B} {x x' : Dec v → El n B} (h : ArtinAllFields.EF.RankInduction₂.IsHom t x) (h' : ArtinAllFields.EF.RankInduction₂.IsHom t x')
    (r : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal B) (r' : ∀ g (a : ElementCoordinate n), a.val (x' g) ∈ maximalIdeal B)
    (hs : x L.s = x' L.s) (hg : ∀ i, x (L.g i) = x' (L.g i)) : x = x' := by
  have red_eq (k : ℕ) : reduceHomMod h (maximalIdeal B ^ k) = reduceHomMod h' (maximalIdeal B ^ k) := by
    obtain ⟨a, ha⟩ := (nil_pow hp k).exists_pow_eq_one_of_residually_trivial ((Ideal.Quotient.mk (maximalIdeal B ^ k)) ∘ t)
    refine LocBasis.hom_eq L _ _ (reduceHomMod_lc h k) (reduceHomMod_lc h' k) (a := a)
      (fun g => ha _ (Pres.res_map _ (sub_one_mem_el_of_coord_mem (r g)))) (fun g => ha _ (Pres.res_map _ (sub_one_mem_el_of_coord_mem (r' g)))) ?_ fun i => ?_
    · show TriangularMonoid.of _ _ = TriangularMonoid.of _ _; rw [hs]
    · show TriangularMonoid.of _ _ = TriangularMonoid.of _ _; rw [hg i]
  funext g
  have e (k : ℕ) : (x g).map (Ideal.Quotient.mk (maximalIdeal B ^ k)) = (x' g).map (Ideal.Quotient.mk (maximalIdeal B ^ k)) :=
    congrArg (fun φ : Dec v →* TriangularMonoid ((Ideal.Quotient.mk (maximalIdeal B ^ k)) ∘ t) => (TriangularMonoid.of _).symm (φ g)) (red_eq k)
  refine El.ext (Matrix.ext fun i j => eq_of_forall_pow sep fun k => ?_) (funext fun j => eq_of_forall_pow sep fun k => ?_)
  · exact Ideal.Quotient.eq.1 (by simpa using congrArg (fun z : El n (B ⧸ maximalIdeal B ^ k) => z.y i j) (e k))
  · exact Ideal.Quotient.eq.1 (by simpa using congrArg (fun z : El n (B ⧸ maximalIdeal B ^ k) => z.e j) (e k))

omit [Fact p.Prime] in
theorem Nil.pow_eq_one {R : Type} [CommRing R] {𝔪 : Ideal R} (N : Pres.Nil p 𝔪) : ∃ a : ℕ, ∀ z : R, z - 1 ∈ 𝔪 → z ^ p ^ a = 1 := by
  obtain ⟨⟨k, e⟩, hp⟩ := N
  refine ⟨k, fun z hz => ?_⟩
  have h1 : (1 + (z - 1)) ^ p ^ k - 1 ∈ 𝔪 ^ (k + 1) := one_add_pow_sub_one_mem hp hz k
  have h2 : (1 + (z - 1)) ^ p ^ k - 1 ∈ 𝔪 ^ k := Ideal.pow_le_pow_right (Nat.le_succ k) h1
  rw [e, Ideal.mem_bot, sub_eq_zero, add_sub_cancel] at h2
  exact h2

theorem char_one {G : Type} [Group G] {δ : G → B} (h : ∀ g g', δ (g * g') = δ g * δ g') (r : δ 1 - 1 ∈ maximalIdeal B) : δ 1 = 1 := by
  have u : IsUnit (δ 1) := by
    by_contra hu
    exact (maximalIdeal B).ne_top_iff_one.1 (maximalIdeal.isMaximal B).ne_top
      (by simpa using (maximalIdeal B).sub_mem ((mem_maximalIdeal _).2 hu) r)
  have e : δ 1 * δ 1 = δ 1 * 1 := by rw [mul_one, ← h, one_mul]
  exact u.mul_left_cancel e

theorem char_eq (hp : (p : B) ∈ maximalIdeal B) (sep : IsHausdorff (maximalIdeal B) B) (L : LocBasis v)
    {δ δ' : Dec v → B} (h : IsChar δ) (h' : IsChar δ') (r : ∀ g, δ g - 1 ∈ maximalIdeal B) (r' : ∀ g, δ' g - 1 ∈ maximalIdeal B)
    (hg : ∀ i, δ (L.g i) = δ' (L.g i)) : δ = δ' := by
  have red_eq (k : ℕ) : redChar h.mul (char_one h.mul (r 1)) (maximalIdeal B ^ k) = redChar h'.mul (char_one h'.mul (r' 1)) (maximalIdeal B ^ k) := by
    obtain ⟨a, ha⟩ := Nil.pow_eq_one (nil_pow hp k)
    have pw {d : Dec v → B} (rd : ∀ g, d g - 1 ∈ maximalIdeal B) (g) :
        (Ideal.Quotient.mk (maximalIdeal B ^ k) (d g)) ^ p ^ a = 1 :=
      ha _ (by simpa using Ideal.mem_map_of_mem (Ideal.Quotient.mk (maximalIdeal B ^ k)) (rd g))
    refine LocBasis.hom_eq L _ _ (redChar_lc _ _ h.cont k) (redChar_lc _ _ h'.cont k) (a := a) (pw r) (pw r') ?_ fun i => ?_
    · show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; rw [h.tors _ L.s_mem, h'.tors _ L.s_mem]
    · show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; rw [hg i]
  funext g
  refine eq_of_forall_pow sep fun k => Ideal.Quotient.eq.1 ?_
  exact congrArg (fun φ : Dec v →* B ⧸ maximalIdeal B ^ k => φ g) (red_eq k)

end

end ArtinAllFieldsProofs.ErasingSubstitution
