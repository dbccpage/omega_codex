import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace Covers
open Filter

variable (A) in
def largeSubrings : Filter (Subring A) := ⨅ a, 𝓟 {R | a ∈ R}

theorem exists_fg_of_eventually (k : Type) [CommRing k] [Algebra k A] {P : Subring A → Prop}
    (h : ∀ᶠ R in largeSubrings A, P R) : ∃ R : Subalgebra k A, R.FG ∧ P R.toSubring := by
  obtain ⟨s, hs, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  exact ⟨Algebra.adjoin k s, Subalgebra.fg_def.2 ⟨s, hs, rfl⟩,
    h (Set.mem_iInter₂.2 fun a ha => Algebra.subset_adjoin ha)⟩

def seriesOver (R : Subring A) : Subring (Series G n A) := (Series.map R.subtype).range

theorem mem_seriesOver {R : Subring A} {f : Series G n A} : f ∈ seriesOver R ↔ ∀ i j, coeff i j f ∈ R :=
  ⟨fun ⟨g, hg⟩ i j => hg ▸ (coeff i j g).2, fun h => exists_map_eq _ f fun i j => ⟨⟨_, h i j⟩, rfl⟩⟩

theorem eventually_poly_mem (p : A[X]) :
    ∀ᶠ R in largeSubrings A, (poly p : Series G n A) ∈ seriesOver R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.and hq).mono fun R h => by rw [map_add]; exact add_mem h.1 h.2
  | monomial j a =>
    exact mem_iInf_of_mem a fun R ha => ⟨poly (monomial j ⟨a, ha⟩), by rw [map_poly, map_monomial]; rfl⟩

theorem exists_near_idempotent {P : Series G n A → Prop} (hP : ∀ u, P u → P (3 * u ^ 2 - 2 * u ^ 3))
    {ε u : Series G n A} (hε : ε * ε = ε) (h0 : ε ∈ degreeLE G n A 0) (hu : P u)
    (h1 : u - ε ∈ degreeLE G n A (-1)) (k : ℕ) : ∃ v, P v ∧ v - ε ∈ degreeLE G n A (-1 - k) := by
  induction k with
  | zero => exact ⟨u, hu, h1⟩
  | succ k ih =>
    obtain ⟨v, hv, h⟩ := ih
    refine ⟨_, hP v hv, ?_⟩
    have h2 := mul_mem_degreeLE h h
    have e : 3 * v ^ 2 - 2 * v ^ 3 - ε = 3 • ((v - ε) * (v - ε)) - 6 • (ε * ((v - ε) * (v - ε))) -
        2 • ((v - ε) * ((v - ε) * (v - ε))) := by
      linear_combination (4 * ε - 6 * v + 1) * hε
    rw [e]
    exact sub_mem (sub_mem (nsmul_mem (Series.degreeLE_mono (by omega) h2) _)
      (nsmul_mem (Series.degreeLE_mono (by omega) (mul_mem_degreeLE h0 h2)) _))
      (nsmul_mem (Series.degreeLE_mono (by omega) (mul_mem_degreeLE h h2)) _)

variable [Group G] [Fintype G]

theorem eventually_mem_seriesOver {W : Cover G n A} {h : Series G n A} (hh : h ∈ W.dualizing) :
    ∀ᶠ R in largeSubrings A, h ∈ seriesOver R := by
  classical
  simp only [mem_seriesOver]
  refine eventually_all.2 fun i => ?_
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  obtain ⟨ρ, m, hρ, -, hm⟩ := W.exists_projection
  obtain ⟨M, hM⟩ : ∃ M : ℕ, m - M ≤ -1 := ⟨m.natAbs + 1, by omega⟩
  obtain ⟨u, hu⟩ := (isUnit_coord.pow M).dvd (a := ρ (coord ^ M * monomialAt i 0))
  have hW : coord ^ M * u ∈ W.ring := hu ▸ hρ.map_mem _
  have tr {g} (hg : g ∈ W.dualizing) : ∀ᶠ R in largeSubrings A, sheetTrace g ∈ seriesOver R :=
    sheetTrace_dualizing hg ▸ eventually_poly_mem _
  filter_upwards [eventually_all.2 fun l => tr (hf l), eventually_all.2 fun l => tr (dualizing_mul hh (he l)),
    eventually_all.2 fun l => eventually_all.2 fun m => tr (dualizing_mul (dualizing_mul (hf l) hW) (he m))]
    with R h1 h2 h3 j
  let T : AddSubgroup (Series G n A) :=
    ⨅ l, (seriesOver R).toAddSubgroup.comap (sheetTrace ∘ₗ LinearMap.mulLeft A (f l)).toAddMonoidHom
  have hT {g} : g ∈ T ↔ ∀ l, sheetTrace (f l * g) ∈ seriesOver R := AddSubgroup.mem_iInf
  have huT (g) (hg : g ∈ T) : u * g ∈ T := hT.2 fun l => by
    rw [← mul_assoc, hd.sheetTrace_mul]
    refine sum_mem fun m _ => mul_mem (mem_seriesOver.2 fun i j => ?_) (hT.1 hg m)
    simpa only [coeff_sheetTrace, mul_left_comm (f l) (coord ^ M), mul_assoc, coeff_coord_pow_mul,
      sub_add_cancel] using mem_seriesOver.1 (h3 l m) i (j - M)
  obtain ⟨b, hb⟩ := exists_mem_degreeLE h
  obtain ⟨v, hv, hε⟩ := exists_near_idempotent (P := fun u => ∀ g ∈ T, u * g ∈ T)
    (fun u hu g hg => by
      convert sub_mem (nsmul_mem (hu _ (hu _ hg)) 3) (nsmul_mem (hu _ (hu _ (hu _ hg))) 2) using 1
      ring)
    (ε := monomialAt i 0) (by ext; simp [coeff_mul_monomialAt, coeff_monomialAt, ite_and])
    (monomialAt_mem_degreeLE i le_rfl) huT
    (degreeLE_mono hM (coord_pow_mul_mem_degreeLE.1 (by rw [mul_sub, ← hu]; exact sub_mem_comm_iff.1 (hm _))))
    (b + j.natAbs)
  have : sheetTrace (h * (v * 1)) ∈ seriesOver R := by
    rw [hd.sheetTrace_mul]
    exact sum_mem fun l _ => mul_mem (h2 l) (hT.1 (hv 1 (hT.2 (by simpa using h1))) l)
  have e (i') : coeff i' j (h * v) = coeff i' j (h * monomialAt i 0) := by
    simpa only [mul_sub, map_sub, sub_eq_zero] using mul_mem_degreeLE hb hε i' j (by omega)
  simpa [coeff_sheetTrace, e, coeff_mul_monomialAt] using mem_seriesOver.1 this i j

theorem eventually_exists_map_eq (W : Cover G n A) :
    ∀ᶠ R : Subring A in largeSubrings A, ∃ W₀ : Cover G n R, W₀.map R.subtype = W := by
  obtain ⟨ι, _, e, f, he, hf, hd, h0⟩ := exists_isDual W
  filter_upwards [eventually_all.2 fun l => eventually_mem_seriesOver (W.ring_le_dualizing (he l)),
    eventually_all.2 fun l => eventually_mem_seriesOver (hf l)] with R he₀ hf₀
  choose e₀ he₀ using he₀
  choose f₀ hf₀ using hf₀
  have inj := injective_map (G := G) (n := n) R.subtype_injective
  have hρ (g) : Series.map R.subtype (projection e₀ f₀ g) = projection e f (Series.map R.subtype g) := by
    simp only [projection_apply, map_sum, map_mul, map_poly, ← tracePoly_map, he₀, hf₀]
  have hd₀ : IsDual e₀ f₀ := fun g => inj (by simpa [map_sheetTrace, he₀, hf₀] using hd _)
  have hid {w} (hw : w ∈ W.ring) : projection e f w = w := by
    simpa only [projection_apply, sheetTrace_dualizing (dualizing_mul (hf _) hw)] using hd w
  obtain ⟨m, hm⟩ := exists_sub_projection_mem e₀ f₀
  let S : Subalgebra R (Series G n R) := ⟨W.ring.toSubsemiring.comap (Series.map R.subtype), fun a =>
    show Series.map R.subtype _ ∈ W.ring by rw [Series.map_algebraMap]; exact algebraMap_mem _ _⟩
  have hS {g} : g ∈ S ↔ Series.map R.subtype g ∈ W.ring := .rfl
  let W₀ : Cover G n R := ⟨S, by simpa [hS] using W.coord_mem, fun γ w hw => W.smul_mem γ _ hw,
    projection e₀ f₀, m, ⟨fun g => hS.2 (by
      rw [hρ, projection_apply]; exact sum_mem fun l _ => mul_mem (he l) (W.poly_mem _)),
      fun g hg => inj ((hρ g).trans (hid hg))⟩,
    fun g hg => inj (by rw [hρ, h0 _ (map_mem_degreeLE _ hg), map_zero]),
    fun g => by simpa only [hd₀ g] using hm g⟩
  refine ⟨W₀, Cover.ext (le_antisymm (Algebra.adjoin_le (Set.image_preimage_subset _ _)) fun w hw => ?_)⟩
  rw [← hid hw, projection_apply]
  exact sum_mem fun l _ => mul_mem (he₀ l ▸ W₀.map_mem _ (hS.2 ((he₀ l).symm ▸ he l))) (Cover.poly_mem _ _)

def inclusionIdeal (W W' : Cover G n A) : Ideal A := (W'.dualizing * W.ring.toSubmodule).map residue

theorem inclusionIdeal_le_ker (W W' : Cover G n A) (φ : A →+* B) :
    inclusionIdeal W W' ≤ RingHom.ker φ ↔ (W.map φ).ring ≤ (W'.map φ).ring := by
  refine Iff.trans ?_ (Algebra.adjoin_le_iff.trans Set.forall_mem_image).symm
  simp only [inclusionIdeal, Submodule.map_le_iff_le_comap, Submodule.mul_le, SetLike.mem_coe, mem_ring_map,
    ← map_mul (Series.map φ), residue_map]
  exact forall₂_comm

end Covers

namespace Cover
open Covers
variable [Group G] [Fintype G] (W : Cover G n A)

theorem exists_fg (k : Type) [Field k] [Algebra k A] :
    ∃ (R : Subalgebra k A) (W₀ : Cover G n R), R.FG ∧ W₀.map (algebraMap R A) = W :=
  let ⟨R, hR, W₀, h⟩ := exists_fg_of_eventually k (eventually_exists_map_eq W)
  ⟨R, W₀, hR, h⟩

theorem exists_ideal_map_eq (W' : Cover G n A) : ∃ I : Ideal A, I.FG ∧
    ∀ (B : Type) [CommRing B] (φ : A →+* B), W.map φ = W'.map φ ↔ I ≤ RingHom.ker φ := by
  obtain ⟨R, hR, ⟨V, rfl⟩, V', rfl⟩ :=
    exists_fg_of_eventually ℤ ((eventually_exists_map_eq W).and (eventually_exists_map_eq W'))
  have : IsNoetherianRing R.toSubring := isNoetherianRing_of_fg hR
  refine ⟨(inclusionIdeal V V' ⊔ inclusionIdeal V' V).map R.toSubring.subtype,
    Ideal.FG.map (IsNoetherian.noetherian _) _, fun B _ φ => ?_⟩
  rw [Cover.map_map, Cover.map_map, Ideal.map_le_iff_le_comap, RingHom.comap_ker, sup_le_iff,
    inclusionIdeal_le_ker, inclusionIdeal_le_ker, Cover.ext_iff, le_antisymm_iff]

end Cover

end MainClauses.AnabelianReciprocity.Forms.Moduli
