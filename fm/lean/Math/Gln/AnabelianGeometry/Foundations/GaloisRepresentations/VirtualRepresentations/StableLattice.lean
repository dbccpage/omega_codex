import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.Basic
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.Lemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.EigenvaluesOfPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.NumberFields.PadicEmbeddings.ValuationFromEmbedding
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLattice
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.AlgebraicNumbersDense
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.StableLattice₂
open HR VirtualRepresentationBasic PadicUnitBallPreimage RationalIntegers TraceDivisibilityCharacters.KOfA TraceDivisibilityCharacters.KOfC
variable {p : ℕ} [Fact p.Prime]
theorem exists_ringHom_mem_iff_norm_le_one (u : ValuationSubring Qb) (hu : u.valuation (p : Qb) < 1) : ∃ j : Qb →+* PadicAlgCl p, ∀ c, c ∈ u ↔ ‖j c‖ ≤ 1 := by
  have hpr : p.Prime := Fact.out
  have := RationalClosureTransport.hA
  let j0 : HE.Cl ℚ →+* PadicAlgCl p := (IsAlgClosed.lift (M := PadicAlgCl p) (R := ℚ) (S := HE.Cl ℚ)).toRingHom
  have h0 := ball_p p j0
  have hpu : RealQuadraticModularity.pu ⊤ (ball p j0) = RealQuadraticModularity.pu ⊤ u := by
    unfold RealQuadraticModularity.pu
    congr 1
    ext x
    obtain ⟨n, hn⟩ := int_of x
    show (ball p j0).valuation _ < 1 ↔ u.valuation _ < 1
    rw [hn, int_iff _ p hpr h0, int_iff u p hpr hu]
  obtain ⟨g, -, hg⟩ := ((CharactersAndValuations.frobenius_exists_holds ⊤ isOpen_univ).2.2 _ u (ValuationFromEmbedding.ne_top _ p hpr h0) (ValuationFromEmbedding.ne_top u p hpr hu)).1 hpu
  exact ⟨j0.comp ((g.symm : HE.GK ℚ) : HE.Cl ℚ →+* HE.Cl ℚ), fun c => by rw [← hg]; rfl⟩
theorem den (j : Qb →+* PadicAlgCl p) (x : PadicAlgCl p) {ε : ℝ} (h : 0 < ε) : ∃ a, ‖x - j a‖ < ε := by
  obtain ⟨a, ha⟩ := (SectionDatumSenTheory.Dn_B_dense ((algebraMap (PadicAlgCl p) ℂ_[p]).comp j)).exists_dist_lt (algebraMap _ _ x) h
  rw [dist_eq_norm, RingHom.comp_apply, ← map_sub] at ha
  exact ⟨a, by rw [← PadicComplex.norm_extends]; exact ha⟩
abbrev OO (p : ℕ) [Fact p.Prime] := ball p (RingHom.id (PadicAlgCl p))
theorem p0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (p_ne p)
theorem dvd_iff {F : Type} [Field F] (j : F →+* PadicAlgCl p) (c : ℕ) (x : ball p j) : (p : ball p j) ^ c ∣ x ↔ ‖j x‖ ≤ ‖(p : PadicAlgCl p)‖ ^ c := by
  constructor
  · rintro ⟨y, rfl⟩
    simpa using mul_le_of_le_one_right (pow_pos p0 c).le y.2
  · intro h
    have : (p : F) ≠ 0 := fun e => p_ne p (by simpa using congrArg j e)
    refine ⟨⟨x / p ^ c, ?_⟩, Subtype.ext (by simp; field_simp)⟩
    simpa [mem_ball, div_le_one (pow_pos p0 c)] using h
theorem exists_ringHom_quotient_extending_reduction (j : Qb →+* PadicAlgCl p) (c : ℕ) : ∃ ρ : OO p →+* ball p j ⧸ Ideal.span {(p : ball p j) ^ c}, ∀ a (h : a ∈ ball p j), ρ ⟨j a, h⟩ = reduceModPrimePow₃ _ p c a := by
  let ψ : ball p j →+* OO p ⧸ Ideal.span {(p : OO p) ^ c} := (Ideal.Quotient.mk _).comp ((j.comp (ball p j).subtype).codRestrict (OO p) fun x => x.2)
  have h1 : Function.Surjective ψ := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := den j x (pow_pos (p0 (p := p)) c)
    have : x.1 - j a ∈ OO p := (mem_ball _ _ _).2 <| ha.le.trans (pow_le_one₀ p0.le (norm_p p).le)
    have h3 : j a ∈ OO p := by simpa using sub_mem x.2 this
    refine ⟨⟨a, h3⟩, Eq.symm ?_⟩
    change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ (⟨j a, h3⟩ : OO p)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_iff]
    exact ha.le
  have h2 : RingHom.ker ψ = Ideal.span {(p : ball p j) ^ c} := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton, dvd_iff, dvd_iff]; rfl
  refine ⟨(ψ.liftOfSurjective h1 ⟨Ideal.Quotient.mk _, by simp [h2]⟩).comp (Ideal.Quotient.mk _), fun a h => ?_⟩
  rw [reduceModPrimePow₃, dif_pos h]
  exact ψ.liftOfSurjective_comp_apply h1 ⟨Ideal.Quotient.mk (Ideal.span {(p : ball p j) ^ c}), by simp [h2]⟩ ⟨a, h⟩
theorem vle (j : Qb →+* PadicAlgCl p) (a b : Qb) : (ball p j).valuation a ≤ (ball p j).valuation b ↔ ‖j a‖ ≤ ‖j b‖ := by
  by_cases h : b = 0
  · rw [h, Valuation.map_zero, le_zero_iff, Valuation.zero_iff]; simp
  rw [← div_le_one₀ (zero_lt_iff.2 (by simpa)), ← Valuation.map_div, ValuationSubring.valuation_le_one_iff, mem_ball, map_div₀, norm_div, div_le_one (by simpa)]
theorem veq (j : Qb →+* PadicAlgCl p) (a : Qb) : (ball p j).valuation a = 1 ↔ ‖j a‖ = 1 := by
  rw [← (ball p j).valuation.map_one, le_antisymm_iff, vle, vle, ← le_antisymm_iff]; simp
def ob : ProductFormulaTraceTheory.PadicAlgClosureIntegers₅ p →+* OO p := (ProductFormulaTraceTheory.PadicAlgClosureIntegers₅ p).toSubring.subtype.codRestrict (OO p) fun x => by
  obtain ⟨q, a, b⟩ := x.2
  let f : ℤ_[p] →+* OO p := (algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (OO p) fun y => by
    change ‖algebraMap ℚ_[p] (PadicAlgCl p) y‖ ≤ 1
    rw [norm_algebraMap']; exact y.2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (OO p) x.1 from ⟨q.map f, a.map f, by rw [eval₂_map]; exact b⟩)
  change x.1 ∈ OO p
  rw [← hy]; exact y.2
variable {R : Type} [CommRing R] (ρ : OO p →+* R)
def rd (x : PadicAlgCl p) : R := if h : x ∈ OO p then ρ ⟨x, h⟩ else 0
theorem reduction_coe₂ (x : OO p) : rd ρ x = ρ x := dif_pos x.2
theorem reduction_pow_mul_of_norm_eq_one {x y : PadicAlgCl p} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (k : ℕ) : rd ρ (x ^ k * y) = rd ρ x ^ k * rd ρ y := by
  lift x to OO p using hx.le
  lift y to OO p using hy.le
  rw [reduction_coe₂, reduction_coe₂, ← map_pow, ← map_mul, ← reduction_coe₂]; rfl
theorem expo (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (hL : FiniteDimensional ℚ_[p] L) : ∃ N : ℕ, ∀ (R : Type) [CommRing R] (ρ : OO p →+* R) c, (p : R) ^ c = 0 →
    ∀ x ∈ L, ‖x‖ = 1 → rd ρ x ^ (N.factorial * p ^ c) = 1 := by
  obtain ⟨t, -, tf, ht⟩ := finite_cover_balls_of_compact (cpt L hL) (p0 (p := p))
  refine ⟨tf.toFinset.card, fun R _ ρ c hc x hx h1 => ?_⟩
  have : ∀ i : ℕ, ∃ y ∈ tf.toFinset, ‖x ^ i - y‖ < ‖(p : PadicAlgCl p)‖ := fun i => by
    simpa [dist_eq_norm] using ht (a := x ^ i) ⟨pow_mem hx i, by simp [h1]⟩
  choose y y1 y2 using this
  have : ∃ a b, a < b ∧ b ≤ tf.toFinset.card ∧ y a = y b := by
    obtain ⟨a, ha, b, hb, hab, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (tf.toFinset.card + 1)) (by simp) fun i _ => y1 i
    rw [Finset.mem_range] at ha hb
    rcases hab.lt_or_gt with h | h
    exacts [⟨a, b, h, by omega, e⟩, ⟨b, a, h, by omega, e.symm⟩]
  obtain ⟨a, b, h, hb, e⟩ := this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h2 : ‖x ^ (k + 1) - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (y2 (a + k + 1)).le ((norm_neg _).trans_le (y2 a).le))
    rw [e, show x ^ (a + k + 1) - y (a + k + 1) + -(x ^ a - y (a + k + 1)) = x ^ a * (x ^ (k + 1) - 1) by ring] at this
    simpa [h1] using this
  obtain ⟨w, hw⟩ := Nat.dvd_factorial (m := k + 1) (by omega) (show _ ≤ tf.toFinset.card by omega)
  lift x to OO p using h1.le
  have h3 := dvd_sub_pow_of_dvd_sub (pow_one (p : OO p) ▸ (dvd_iff _ 1 (x ^ (k + 1) - 1)).2 (by simpa using h2)) c
  have h4 := map_dvd ρ h3
  rw [map_pow, map_natCast, pow_succ, hc, zero_mul, zero_dvd_iff, one_pow, map_sub, map_one, sub_eq_zero, map_pow, map_pow] at h4
  rw [reduction_coe₂, hw, mul_right_comm, pow_mul, pow_mul, h4, one_pow]
theorem lat {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {c : ℕ} (hc : (p : R) ^ c = 0) {I : Set G} (τ : MatrixRepresentation₂ (PadicAlgCl p) G) (h : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I)) :
    ∃ f : G →* Matrix (Fin τ.1) (Fin τ.1) R, IsOpen (f.ker : Set G) ∧ I ⊆ f.ker ∧ ∀ g, (f g).charpolyRev = pp ((τ.charpolyRoots₂ g).map (rd ρ)) := by
  obtain ⟨E, a, b⟩ := common (ι := Fin τ.1 × Fin τ.1) (fun z g => (τ.2 g).val z.1 z.2) fun z => h _ _
  obtain ⟨O, _, _, _, _, _, j, P, hj, hn, hi, ho⟩ := PadicSections.existsStableLattice_holds p G _ τ.2 (fun u v => (h u v).1) ⟨E, a, fun g u v => b (u, v) g⟩
  let j' : O →+* OO p := j.codRestrict _ fun o => by simpa [mem_ball] using (hn o 0).1 (by simp)
  choose M hM using hi
  have hM : ∀ g, j.mapMatrix (Matrix.of (M g)) = (P⁻¹ * τ.2 g * P).val := fun g => by ext u v; exact (hM g u v).symm
  have inj : Function.Injective (j.mapMatrix (m := Fin τ.1)) := Matrix.map_injective hj
  let F : G →* Matrix (Fin τ.1) (Fin τ.1) O := ⟨⟨fun g => Matrix.of (M g), inj (by rw [hM]; simp)⟩, fun x y => inj (by
    rw [map_mul, hM, hM, hM, ← Units.val_mul, map_mul]; congr 1; group)⟩
  refine ⟨(ρ.comp j').mapMatrix.toMonoidHom.comp F, ?_, fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨U, u1, u2⟩ := ho c
    refine Subgroup.isOpen_mono (fun g hg => ?_) u1
    change (ρ.comp j').mapMatrix (F g) = 1
    rw [← sub_eq_zero, ← (ρ.comp j').mapMatrix.map_one, ← map_sub]
    ext u v
    obtain ⟨o, o1, o2⟩ := u2 g hg u v
    rw [← hM, ← j.mapMatrix.map_one, ← map_sub] at o2
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 o1
    change (ρ.comp j') ((Matrix.of (M g) - 1) u v) = 0
    rw [hj o2]; simp [hc]
  · have : τ.2 g = 1 := by ext u v; simpa using (h u v).2.2 g hg
    have : F g = 1 := inj ((hM g).trans (by simp [this]))
    simp [this]
  · obtain ⟨B, hB⟩ := MatrixPowerEigenvalues.exists_multiset_map_eq_of_forall_exists (OO p).subtype (τ.charpolyRoots₂ g) fun b hb => ⟨⟨b, TorsionDistinctUnits.le1 e5_holds τ h g b hb⟩, rfl⟩
    have : (F g).charpoly.map j' = (B.map fun b => X - C b).prod := Polynomial.map_injective _ (OO p).subtype_injective (by
      rw [Polynomial.map_map, ← charpoly_map, show (F g).map ((OO p).subtype.comp j') = _ from hM g, Units.val_mul, Units.val_mul, charpoly_mul_comm, Units.mul_inv_cancel_left,
        (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), ← MatrixRepresentation₂.charpolyRoots₂, ← hB]
      simp [Polynomial.map_multiset_prod])
    rw [← reverse_charpoly, ← reverse_prod_X_sub_C_eq_pp, ← hB]
    congr 1
    refine (charpoly_map (F g) (ρ.comp j')).trans ?_
    rw [← Polynomial.map_map, this]
    simp [Polynomial.map_multiset_prod, reduction_coe₂]
end PadicSections.G.FunctionFieldLanglands.StableLattice₂
