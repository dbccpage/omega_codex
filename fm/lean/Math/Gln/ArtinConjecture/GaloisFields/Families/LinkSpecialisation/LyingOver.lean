import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
open DworkFamily.St (Qb Ql)
noncomputable section
namespace ArtinGaloisProofs.IntegralLiftHeckePoint

theorem lift_integral {R B Ω : Type} [CommRing R] [CommRing B] [Field Ω] [IsAlgClosed Ω]
    (ι : R →+* B) (hinj : Function.Injective ι) (hint : ∀ z, ι.IsIntegralElem z) (x : R →+* Ω) :
    ∃ χ : B →+* Ω, χ.comp ι = x := by
  letI : Algebra R B := ι.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨fun z => hint z⟩
  haveI hP : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x) (⊥ : Ideal B) (by
    intro r hr
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hr
    have h0 : r = 0 := hinj (by rw [map_zero]; exact hr)
    rw [h0]; exact Ideal.zero_mem _)
  haveI : Q.IsPrime := hQ
  haveI : Q.LiesOver (RingHom.ker x) := ⟨hQP.symm⟩
  letI algO : Algebra (R ⧸ RingHom.ker x) Ω := (RingHom.kerLift x).toAlgebra
  have hinj1 : Function.Injective (algebraMap (R ⧸ RingHom.ker x) (B ⧸ Q)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : algebraMap R B r ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    have h2 : r ∈ RingHom.ker x := by
      rw [← hQP]; exact h1
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hinj2 : Function.Injective (algebraMap (R ⧸ RingHom.ker x) Ω) := RingHom.kerLift_injective x
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker x) (B ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hinj1
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker x) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hinj2
  let L := IsAlgClosed.lift (M := Ω) (R := R ⧸ RingHom.ker x) (S := B ⧸ Q)
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext r
  have e1 : Ideal.Quotient.mk Q (ι r) = algebraMap (R ⧸ RingHom.ker x) (B ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  simp only [RingHom.comp_apply, e1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

theorem powerRootRelation_map {A B : Type} [CommRing A] [CommRing B] (χ : A →+* B) {f : ℕ} {H G : A[X]}
    (h : IsRootPowerPolynomial f H G) : IsRootPowerPolynomial f (H.map χ) (G.map χ) := by
  obtain ⟨n, M, h1, h2⟩ := h
  refine ⟨n, M.map χ, ?_, ?_⟩
  · rw [Matrix.charpoly_map, h1]
  · rw [← Matrix.map_pow, Matrix.charpoly_map, h2]

theorem charpoly_eq_prod_roots {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    A.charpoly = (A.charpoly.roots.map fun a => X - C a).prod :=
  (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic

theorem charpoly_pow_eq {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin m) (Fin m) K) (h : M.charpoly = N.charpoly) (f : ℕ) : (M ^ f).charpoly = (N ^ f).charpoly := by
  rw [charpoly_eq_prod_roots (M ^ f), charpoly_eq_prod_roots (N ^ f), ArtinGaloisProofs.SlopeUniqueness.roots_pow, ArtinGaloisProofs.SlopeUniqueness.roots_pow, h]

theorem powerRootRelation_trans {K : Type} [Field K] [IsAlgClosed K] {a b : ℕ} {H H' G : K[X]}
    (h1 : IsRootPowerPolynomial a H H') (h2 : IsRootPowerPolynomial b H' G) : IsRootPowerPolynomial (a * b) H G := by
  obtain ⟨n, M, hM1, hM2⟩ := h1
  obtain ⟨m, N, hN1, hN2⟩ := h2
  refine ⟨n, M, hM1, ?_⟩
  rw [pow_mul, charpoly_pow_eq (M ^ a) N (hM2.trans hN1.symm) b, hN2]

open ArtinGaloisProofs.TameLinkPieces (F2Props Rigid)


def ResDeg : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)],
  d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f : ℕ,
  DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
  ∃ f₁ f₂ : ℕ, f = f₁ * f₂ ∧ DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f₁ ∧
    DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f₂

def LinkSpecialisationAtFirstPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (ι : Type) (Q : ℕ → FrobeniusTameData ι) ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (P : Ideal Zb) φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ →
    (ρ fun _ => φ⁻¹).val.map ((toPadicAlgClosure S.E).comp (x₁ : S.B.R →+* OE S.E)) = (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ φ⁻¹).val

def IntegralExtensionHeckeMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → Rigid d9 S r₀ d11 Q →
  PropB8_2 d10 → ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries d11.gs (OE S.E)) (o : Sr →+* S.E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 S.E Gm K0 T1 Sr sT sO u o t H1 →
  ∃ (B' : Type) (_ : CommRing B') (ι : S.B.R →+* B') (j : T1 →+* B'), Function.Injective ι ∧
    (∀ z, ι.IsIntegralElem z) ∧
    (∀ s : Sr, ∃ b : S.B.R, j (sT s) = ι b ∧ algebraMap S.E (AutomorphyLiftingStatement.Ql p) (o s) = toPadicAlgClosure S.E (x₁ b)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f₁ f₂ : ℕ,
      DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f₁ → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f₂ →
      ∀ φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ →
        ∃ H' : B'[X], IsRootPowerPolynomial f₁ ((H1 P).map j) H' ∧ IsRootPowerPolynomial f₂ H' ((ρ fun _ => φ⁻¹).val.map ι).charpoly


theorem eq_zero_of_mem_span_pow {p : ℕ} [Fact p.Prime] {E : Cf p} (a : OE E)
    (h : ∀ j : ℕ, a ∈ Ideal.span {(p : OE E) ^ j}) : a = 0 := by
  by_contra ha
  have hv : Valued.v (a : AutomorphyLiftingStatement.Ql p) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact fun h0 => ha (Subtype.ext h0)
  have hp1 : (1 / (p : NNReal)) < 1 := by
    have : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [div_lt_one (zero_lt_one.trans this)]; exact this
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hv) hp1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h j)
  have hc1 : Valued.v (c : AutomorphyLiftingStatement.Ql p) ≤ 1 := by
    have := c.2.2
    exact (Valuation.mem_valuationSubring_iff _ _).mp this
  have e : (a : AutomorphyLiftingStatement.Ql p) = (c : AutomorphyLiftingStatement.Ql p) * (p : AutomorphyLiftingStatement.Ql p) ^ j := by
    rw [← hc]; push_cast; rfl
  have : Valued.v (a : AutomorphyLiftingStatement.Ql p) ≤ (1 / (p : NNReal)) ^ j := by
    rw [e, map_mul, map_pow, PadicAlgCl.valuation_p]
    calc Valued.v (c : AutomorphyLiftingStatement.Ql p) * (1 / (p : NNReal)) ^ j ≤ 1 * (1 / (p : NNReal)) ^ j := by gcongr
      _ = _ := one_mul _
  exact absurd this (not_le.mpr hj)

theorem linkSpecialisationAtFirstPoint_holds : LinkSpecialisationAtFirstPoint := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt ι Q ρ hL P φ hφ
  have hF : S.F ≤ d9.K ⊔ d6.Mt := by
    rw [hAt.F]
    have : d9.F ≤ d9.K := by
      rw [ArtinGalois.Data.I9.K, ArtinGalois.Data.Kf]
      exact (le_sup_right : d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F).trans le_sup_left
    exact this.trans le_sup_left
  have hφF : φ⁻¹ ∈ Gal S.F := inv_mem (IntermediateField.fixingSubgroup_antitone hF hφ.1)
  have hg : (fun _ : ℕ => φ⁻¹) ∈ EventuallyGaloisSequences S.F := Filter.Eventually.of_forall (fun _ => hφF)
  ext i k
  have key : ∀ j : ℕ, ((ρ fun _ => φ⁻¹).val.map (x₁ : S.B.R →+* OE S.E)) i k - (r₁ φ⁻¹).val i k ∈
      Ideal.span {(p : OE S.E) ^ j} := fun j => by
    obtain ⟨n, hn⟩ := (hL.at1 _ hg j).exists
    exact hn i k
  have h0 := fun j => key j
  have h1 := eq_zero_of_mem_span_pow _ h0
  rw [sub_eq_zero] at h1
  simp only [Matrix.map_apply, RingHom.coe_comp, Function.comp_apply] at h1 ⊢
  rw [h1]
  rfl

theorem pointX1_of_split (hR : ResDeg) (hA : LinkSpecialisationAtFirstPoint) (hH : IntegralExtensionHeckeMap) : ArtinGalois.BNodes34.PointX1 := by
  unfold ArtinGalois.BNodes34.PointX1 ArtinGaloisProofs.TameLinkPieces.PointX1
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk hRig hB82 Gm hImp ρ hLink K0 _ hK0 hSol
    T1 Sr _ _ _ _ sT sO u o t H1 hF2
  obtain ⟨B', _, ι, j, hinj, hint, hs, hid⟩ := hH p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk hRig
    hB82 Gm hImp ρ hLink K0 hK0 hSol T1 Sr sT sO u o t H1 hF2
  obtain ⟨χ, hχ⟩ := lift_integral ι hinj hint ((toPadicAlgClosure S.E).comp (x₁ : S.B.R →+* OE S.E))
  refine ⟨χ.comp j, ?_, ?_⟩
  · ext s
    obtain ⟨b, hb1, hb2⟩ := hs s
    have e : χ (ι b) = (toPadicAlgClosure S.E) (x₁ b) := by
      rw [← RingHom.comp_apply, hχ]; rfl
    simp only [RingHom.comp_apply, hb1, e, hb2]
  · intro P hP hp f hf φ hφ
    obtain ⟨f₁, f₂, rfl, h1, h2⟩ := hR p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hK0 hSol P hP hp f hf
    obtain ⟨H', hH1, hH2⟩ := hid P hP hp f₁ f₂ h1 h2 φ hφ
    have e1 := powerRootRelation_map χ hH1
    have e2 := powerRootRelation_map χ hH2
    rw [Polynomial.map_map] at e1
    rw [← Matrix.charpoly_map, Matrix.map_map] at e2
    have e3 : (⇑χ ∘ ⇑ι) = ⇑((toPadicAlgClosure S.E).comp (x₁ : S.B.R →+* OE S.E)) := by
      rw [← RingHom.coe_comp, hχ]
    rw [e3, hA p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11.gs Q ρ hLink P φ hφ] at e2
    exact powerRootRelation_trans e1 e2

end ArtinGaloisProofs.IntegralLiftHeckePoint
