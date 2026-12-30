import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DerivationCorrespondence.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CupInvariantExtension
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.TwoBlockLinking

theorem tate_cinv_zero {p : ℕ} [Fact p.Prime] {K : Subgroup (𝔾 p)} {w : Place p} (A : Type) {X : Type} [CommRing A]
    [AddCommGroup X] [Module A X] : ArtinSoluble.Tate.localInvariantCoeff (K := K) (w := w) A (fun _ _ => (0 : X)) = 0 := by
  have hb : Submodule.span A (Set.range (Function.uncurry fun (_ : ArtinSoluble.Tate.Loc K w) (_ : ArtinSoluble.Tate.Loc K w) => (0 : X))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨_, rfl⟩
    rfl
  unfold ArtinSoluble.Tate.localInvariantCoeff
  refine (Submodule.mem_bot A).1 ?_
  rw [← hb]
  exact Subtype.property _

theorem cup_single_eq_zero {G ι M R : Type} [Mul G] [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]
    (h : G → ι → M) (s : G → R) (t : ι) (ht : ∀ a, h a t = 0) :
    ArtinSoluble.Tate.cup h (fun g => s g • (Pi.single t (1 : R) : ι → R)) = fun _ _ => 0 := by
  funext a b
  unfold ArtinSoluble.Tate.cup
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = t
  · subst hj; rw [ht, smul_zero]
  · simp [hj]

theorem cup_eq_zero_of_right {G ι M R : Type} [Mul G] [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M]
    [Module R M] (h : G → ι → M) (h' : G → ι → R) (hh' : ∀ a, h' a = 0) : ArtinSoluble.Tate.cup h h' = fun _ _ => 0 := by
  funext a b
  unfold ArtinSoluble.Tate.cup
  simp [hh']

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)} [𝔶.IsPrime]

theorem isRep_adjoint_hMod (h : IsBase A 𝔶) (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (T : D.K.Lev) (hST : S ≤ T) :
    ArtinSoluble.MatRep.IsRep (K := D.K.G) (𝒰 O D.K n ⧸ 𝔶) (rhoH C (xRep h hs) : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶)) T.set := by
  have : CA.IsCNL (𝒰 O D.K n ⧸ 𝔶) := ArtinAllFieldsProofs.DerivationTangentSolutions.isCNL_quotient_of_isPrime_of_sols_le 𝔶 inferInstance hs
  have : IsLocalHom (Ideal.Quotient.mk 𝔶) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔶) := ⟨fun a ha => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk 𝔶) a ha⟩
  have hP : IsSol S ((uS O D.K n).map (Ideal.Quotient.mkₐ O 𝔶)) := by
    refine (sols_le_ker _).1 fun a ha => ?_
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hs ha
  have hx : ∀ g, (xk 𝔶).x g = (((uS O D.K n).map (Ideal.Quotient.mkₐ O 𝔶)).x g).map
      (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := fun g => rfl
  have hy : ∀ i l, IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => ((xk 𝔶).x g).y i l := fun i l =>
    (((hP.rep.cont (.y i l)).add (IsCont.const ((1 : ArtinAllFields.Gal.Mat n (𝒰 O D.K n ⧸ 𝔶)) i l))).map (Algebra.linearMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))).congr fun g => by
      rw [hx g]; simp [ElementCoordinate.val, El.map]
  have he : ∀ j, IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => ((xk 𝔶).x g).e j := fun j =>
    ((hP.rep.cont (.e j)).map (Algebra.linearMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))).congr fun g => by
      rw [hx g]; rfl
  have hX : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => xRep h hs g := by
    refine isCont_iff_components.2 ⟨fun i l => (hy i l).congr fun g => rfl, fun j => ?_⟩
    exact ((he j).mul (IsCont.prod (Finset.univ.filter fun i : Fin (n + 1) => j.1 + 1 < i.1)
      fun i _ => (hy i i).comp continuous_inv)).congr fun g => rfl
  have hXi : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => xRep h hs g⁻¹ := hX.comp continuous_inv
  have hinv : ∀ g : D.K.G, Ring.inverse (xRep h hs g) = xRep h hs g⁻¹ := fun g => by
    let u : (MatrixVectorAlgebra n (Kap 𝔶))ˣ := ⟨xRep h hs g, xRep h hs g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
    exact Ring.inverse_unit u
  have hconj : ∀ c : MatrixVectorAlgebra n (Kap 𝔶), IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => xRep h hs g * c * Ring.inverse (xRep h hs g) :=
    fun c => ((hX.mul (IsCont.const c)).mul hXi).congr fun g => by rw [hinv]
  refine ⟨?_, fun a b => ?_, fun g hg => ?_⟩
  · have h𝒰 : ((p : ℕ) : 𝒰 O D.K n) ∈ maximalIdeal (𝒰 O D.K n) := by
      rw [ArtinAllFields.EF.Ser.mem_max_iff, map_natCast]; exact IsScal.p_mem
    have := (map_mem_nonunits_iff (Ideal.Quotient.mk 𝔶) _).2 h𝒰
    simpa using this
  · have hc := isCont_iff_components.1 (hconj (basisH C b).1)
    rcases a with il | u | u
    · exact (hc.1 il.1.1 il.1.2).congr fun g => rfl
    · exact (hc.2 (edgeIndex C)).congr fun g => rfl
    · exact (IsCont.const (basisH C b).2).congr fun g => rfl
  · obtain ⟨w, hwT, hgw⟩ := hg
    have hgS : g ∈ inertiaOff D.K.G S.set := ⟨w, fun hw => hwT (hST hw), hgw⟩
    have hgS' : g⁻¹ ∈ inertiaOff D.K.G S.set := ⟨w, fun hw => hwT (hST hw), by simpa using w.I.inv_mem hgw⟩
    have e1 : (xk 𝔶).x g = (xk 𝔶).x 1 := by rw [hx, hx, hP.unr g hgS, hP.rep.one]
    have e2 : (xk 𝔶).x g⁻¹ = (xk 𝔶).x 1 := by rw [hx, hx, hP.unr _ hgS', hP.rep.one]
    have hX1 : xRep h hs g = 1 := by
      have : xAlg 𝔶 g = xAlg 𝔶 1 := by simp only [xAlg, e1, e2, inv_one]
      exact this.trans (xAlg_one h hs)
    show hMat C (xRep h hs g) = 1
    rw [hX1]; exact hMat_one C

end ArtinAllFieldsProofs.CupInvariantExtension
