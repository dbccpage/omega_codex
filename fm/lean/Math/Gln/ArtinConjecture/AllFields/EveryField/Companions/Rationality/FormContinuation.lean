import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.JetZeroLocus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.RowCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

open An (NormalClosureIntegers poleMeasure)
variable {Λ B : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (Polynomial (NormalClosureIntegers K)) Λ] [Ring B] [Algebra (Polynomial (NormalClosureIntegers K)) B]

theorem poleMeasure_coeff (Z : (𝒯.G → Pole p (M.Idx N) → B) →ₗ[Polynomial (NormalClosureIntegers K)] Λ) (α v) (U : OpenSubgroup 𝒯.G) (g : 𝒯.G) :
    (Iwasawa.proj U (poleMeasure Z α v)).coeff g = Z fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0 := by
  let _ (U : OpenSubgroup 𝒯.G) := Fintype.ofFinite (𝒯.G ⧸ U.toSubgroup)
  have key {X Y : Type} [Fintype X] (a : 𝒯.G → X) (π : X → Y) (y) :
      (∑ q, MonoidAlgebra.single (π q) (Z fun c β => if q = a c ∧ β = α then v else 0)).coeff y = Z fun c β => if y = π (a c) ∧ β = α then v else 0 := by
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_filter, ← map_sum]
    congr 1; ext c β
    simp [ite_and, eq_comm]
  refine Classical.epsilon_spec (p := fun x : Iwasawa Λ 𝒯.G => ∀ (U : OpenSubgroup 𝒯.G) (g : 𝒯.G), (Iwasawa.proj U x).coeff g = Z fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0)
    ⟨Iwasawa.mk (fun U => ∑ q : 𝒯.G ⧸ U.toSubgroup, .single q (Z fun c β => if q = c ∧ β = α then v else 0)) fun U V l => ?_, fun U g => ?_⟩ U g
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun y => ?_)
    have := (key (QuotientGroup.mk (s := U.toSubgroup)) (QuotientGroup.map _ V.toSubgroup (.id _) l) y).trans (key (QuotientGroup.mk (s := V.toSubgroup)) (fun q => q) y).symm
    have tr (q) (a : Λ) : Iwasawa.transition Λ l (.single q a) = .single (QuotientGroup.map _ V.toSubgroup (.id _) l q) a := MonoidAlgebra.mapDomain_single
    simp only [map_sum, tr]
    convert this
  · have := key (QuotientGroup.mk (s := U.toSubgroup)) (fun q => q) g
    rw [Iwasawa.proj_mk]
    convert this
    exact QuotientGroup.eq.symm

variable [IsScalarTower (Z2 p) (Polynomial (NormalClosureIntegers K)) Λ]

theorem thetaU_eq [Fintype I] (P : An.Par N) {ρ} (Z : (𝒯.G → Pole p (M.Idx N) → B) →ₗ[Polynomial (NormalClosureIntegers K)] Λ) {f : I → _} {v : I → B} (h : ∀ b, IsRow M P.s m 𝒱 (f b))
    (e : ∀ x, P.hk ρ 1 x = ∑ b, An.integersToAlgebraHom K _ (f b x) * v b) {A : FiniteBanachAlgebra C} {ι : Λ →+* A} (pt : An.IsPt p ι) {χ} (mem : χ ∈ 𝒯.hyp P.s C m) :
    An.thetaU 𝒯.S₀ ι P ρ Z χ = ∑' α, ∑ b, vec M P.s (f b) α χ • ev ι (poleMeasure Z α (v b)) χ := tsum_congr fun α => by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have lin (x) : poleMeasure Z α (P.hk ρ 1 x) = ∑ b, algebraMap _ Λ (f b x) • poleMeasure Z α (v b) := Iwasawa.ext fun U => MonoidAlgebra.coeff_injective <| Finsupp.ext fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [map_sum, map_smul, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, poleMeasure_coeff]
    simp only [IsScalarTower.algebraMap_apply (Z2 p) (Polynomial (NormalClosureIntegers K)) Λ, algebraMap_smul Λ, ← Z.map_smul, ← map_sum Z]
    congr 1; ext c β
    simp only [Finset.sum_apply, Pi.smul_apply]
    split_ifs
    · exact (e x).trans (Finset.sum_congr rfl fun b _ => (Algebra.smul_def ..).symm)
    · simp only [smul_zero, Finset.sum_const_zero]
  have k (x : GL (Fin N) K) : (χ (𝒯.S₀.π x.det) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ = ∑ b, quo (f b) χ x • ev ι (poleMeasure Z α (v b)) χ := by
    change _ • pt.point.evHom χ _ = _
    rw [lin, map_sum, Finset.smul_sum, 𝒯.π₀]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [quo, mul_smul, Algebra.smul_def (algebraMap _ Λ _), map_mul, Algebra.smul_def (algebraMap _ C _), ← IsScalarTower.algebraMap_apply ℂ_[p] C A, ← pt.z2]
    congr 2
    first | exact pt.point.ev_algebraMap .. | exact ev_algebraMap .. | simp
  choose _ _ u using fun b => (h b).under_at mem
  refine Tendsto.limUnder_eq ((tendsto_finset_sum _ fun b _ => (An.tt_lim M (u b) α).smul_const _).congr fun n => ?_)
  simp only [k, Finsupp.sum, Finset.smul_sum, Finset.sum_smul, smul_assoc]
  exact Finset.sum_comm

theorem continues [IsAddTorsionFree Λ] (P : An.Par N) (Q : An.Piece K P.s P.𝒱) (hi : ∀ f, f ∈ Q.hi ↔ ∃ r, f - An.Crit.ofRow P.s P.𝒱 r ∈ Q.lo)
    (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : Polynomial (NormalClosureIntegers K)) • g) {b} (big : P.big ≤ b) (j : CompletedUnramifiedIntegers p K →+* Λ) (h0 : algebraMap (Polynomial (NormalClosureIntegers K)) Λ .X = 0)
    (ok : ∀ a : NormalClosureIntegers K, ∃ m, algebraMap _ Λ (Polynomial.C a) = j ⟨(a : PadicAlgCl p), m⟩) {Z ω} {θ : 𝒯.E₀.𝔸 Λ} (bd : An.HasBdry M P Q.ρ 𝒯.S₀ Z θ)
    (eig : An.Eig M P Q.ρ 𝒯.S₀ Z (P.ctr Q.ρ Blk.primeUnit₂) 1 ω) : Continues P.s j M P.twistedWeights ω (Edge.map 𝒯.hom (.id _) θ) b := by
  have ext (m : Emb p K → ℤ) (hb : ∀ σ ∈ cmType K P.s, b ≤ m σ) (C : CompleteFieldOverPadicComplex p) (A : FiniteBanachAlgebra C) (ι : Λ →+* A) (pt : An.IsPointWithWeightVariable K ι) :
      Ext (C := C) P.s m M P.twistedWeights ω (Edge.map 𝒯.hom (.id _) θ) ι 1 (An.thetaU 𝒯.S₀ ι P Q.ρ Z) := by
    obtain ⟨l, c, sc⟩ := An.exists_isScal_reference (F := M) (s := P.s) (Λ := Λ) (C := C) (A := A) (S := 𝒯.S₀) (b := b) P.strictAnti_wts fun i => by linarith [P.one_le_wts_add_big i]
    exact ext_of_cont pt.1 (sc ι pt.1) (bd.cont Q.isSub pt rfl eig ((P.isScal_iff h0 pt.1 big).2 (sc ι pt.1)) big) hb
  have wpt {C : CompleteFieldOverPadicComplex p} {A : FiniteBanachAlgebra C} {ι : Λ →+* A} (pt : IsCoefficientCompatiblePoint j ι) : An.IsPointWithWeightVariable K ι := ⟨pt.1, fun a => by obtain ⟨m, e⟩ := ok a; rw [e, pt.wi]⟩
  refine ⟨fun m hb C A ι pt => ⟨_, ext m hb C A ι (wpt pt)⟩, fun m hb η cen d k => ?_⟩
  obtain ⟨𝒱, n, f, v, row, e⟩ := exists_rows (M := M) P Q hi lo
  replace row := row m fun σ o => big.trans (hb σ o)
  refine (exists_ideal row (fun b α => poleMeasure Z α (v b)) d cen k).imp fun J h C A ι γ g pt dir ctr x => ?_
  rw [← h C A ι γ pt dir ctr, γ.jet_congr (f := g) fun χ mem => .trans (by simpa using x.unique (ext m hb C A ι (wpt pt)) pt.1 χ mem) (thetaU_eq P Z row e pt.1 mem)]

end ArtinAllFields.EF.Companions₂.OrderRationality
