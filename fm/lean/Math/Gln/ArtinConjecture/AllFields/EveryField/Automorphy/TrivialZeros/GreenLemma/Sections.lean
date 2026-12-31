import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Centre
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.SectionsHolomorphic
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.SectionsCocycles
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}

attribute [local instance] Companions₂.HyperplaneSections.cnl

theorem sect_pid {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [IsDomain Λ] [n : IsIntegrallyClosed Λ] (h : Ring.DimensionLEOne Λ) : IsPrincipalIdealRing Λ := by
  have : IsDedekindRing Λ := { n with }
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain Λ).out 1 3).2 (inferInstance : IsDedekindDomain Λ)

theorem Order.sect_facts (o : Order (p := p) N R) : IsPrincipalIdealRing N.Λ ∧ Module.Free N.Λ o.B ∧ ThickeningCoordinates.Thick (algebraMap N.Λ o.B) o.res := by
  have pid : IsPrincipalIdealRing N.Λ := sect_pid (.of_isIntegral O N.Λ)
  have : Module.IsTorsionFree N.Λ o.B := .of_smul_eq_zero fun a x h => or_iff_not_imp_left.2 fun ne => o.inj <| by
    have un : IsUnit (o.i (algebraMap _ _ a)) := by rw [o.comm]; exact (Ne.isUnit (a := a.1) fun h => ne (Subtype.ext h)).map (algebraMap C R)
    rw [map_zero, ← un.mul_right_eq_zero, ← map_mul, ← Algebra.smul_def, h, map_zero]
  refine ⟨pid, inferInstance, fun a => Subtype.ext (by rw [← o.res_eq, o.comm]; exact R.r.commutes a.1),
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 fun a (h : o.res a = 0) => (IsNilpotent.map_iff o.inj).1 ?_⟩
  have := IsArtinianRing.of_finite C R
  exact Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 fun u => (u.map R.r).ne_zero (by rw [o.res_eq, h]; rfl)

variable (σ) in
def Order.toQₐ (M : Order (p := p) N R) : σ.𝒯.E.𝔸 (𝕆 M.B) →ₐ[MC.𝔸 M.B σ.𝒯.G] M.Q σ := ⟨M.toQ σ, fun _ => rfl⟩

theorem Order.toQ_inj (M : Order (p := p) N R) : Function.Injective (M.toQₐ σ) := IsFractionRing.injective (σ.𝒯.E.𝔸 (𝕆 M.B)) (FractionRing (σ.𝒯.E.𝔸 (𝕆 M.B)))

open Companions₂.HyperplaneSections in
theorem Order.sect_frac [Fact (7 ≤ p)] (M : Order (p := p) N R) (c : Test σ P i b) : ∀ t ∈ {t | ∃ n d, c.IsGood 𝔈 n d ∧
    t * M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) d) = M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) n)},
    Nonempty (Frac 𝔈 c.γ c.first P.ι ((M.toQₐ σ).toRingHom.comp (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)))) t) := by
  obtain ⟨_, _, th⟩ := M.sect_facts
  have F := ThickeningCoordinates.frames𝕆 (Module.finBasis N.Λ M.B)
  rintro t ⟨n, d, ⟨d0, y, y', f, f', o, o', ne, eq, h, h', j0, dvd, low, -, far⟩, k⟩
  have un : IsUnit (M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) d)) := (th.laurent.edge σ.𝒯.E F _).2 (by rwa [spec_inv th.laurent])
  refine ⟨y, y', ⟨f, h⟩, ⟨f', h'⟩, ⟨o, o'⟩, ne, un.mul_left_cancel ?_, j0, dvd, low, far⟩
  have := congrArg (fun z => M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) z)) eq
  simp only [map_mul] at this
  rw [← mul_assoc, mul_comm _ t, k]; exact this

open Companions₂.HyperplaneSections in
theorem sect_rel [Fact (7 ≤ p)] {v : D.B.PrimesAboveP D.K.K} {𝒯 : Companions₂.Torus v.K} {Λ Q ν J : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Q] [Algebra (MC.𝔸 Λ 𝒯.G) Q] [Fintype ν] [DecidableEq ν] [Fintype J]
    {ρ : MatRep D.K.G ν (𝕀 Λ 𝒯.G)} (h : ρ.IsRep (𝕀 Λ 𝒯.G) S.set) {V : MatRep v.K.fixingSubgroup ν (Iwasawa Λ 𝒯.G)} (eq : cpt ρ v = V.map (Iwasawa.mapCoeff 𝒯.G PowerSeries.C))
    {ctr : MC.𝔸 Λ 𝒯.G →+* C} (reg : MC.Regular (Companions₂.atU ctr) V fun g => padicIntHom p _ (MC.fixingCyclotomicCharacter g)) (q : 𝒯.E.𝔸 (𝕆 Λ) →ₐ[MC.𝔸 Λ 𝒯.G] Q) (q' : 𝒯.E.𝔸 (𝕆 Λ) →+* Q) (hq : ∀ x, q x = q' x)
    (c : J → MC.Form v.K.fixingSubgroup ν (𝒯.E.𝔸 Λ)) (n : J → contCocycles (𝕀 Λ 𝒯.G) (cpt ρ v).lin ∅ →₀ MC.𝔸 Λ 𝒯.G) {𝓖 : Submodule (MC.𝔸 Λ 𝒯.G) Q} :
    letI e (l) := ((c l).map (q'.comp (𝒯.E.spec (algebraMap Λ (𝕆 Λ))))).on ((algebraMap _ _).comp (MC.inc Λ 𝒯.G)) (cpt ρ v)
    letI Z := contCocycles (MC.𝔸 Λ 𝒯.G) (V.map (Iwasawa.mapCoeff 𝒯.G (algebraMap Λ (𝕆 Λ)))).lin ∅
    (∀ z, ∃ s, ctr s ≠ 0 ∧ ∃ t : _ → Q, (∀ j, t j ∈ 𝓖) ∧ ∀ l, s • e l z = ∑ j, t j * Finsupp.linearCombination _ (e l) (n j)) →
    ∃ n : J → Z, ∀ z : contCocycles (Iwasawa Λ 𝒯.G) V.lin ∅, ∃ (s : _) (w : Z) (τ : J → Q), ctr s ≠ 0 ∧ (∀ g i, w.1 g i = s * Iwasawa.mapCoeff 𝒯.G (algebraMap Λ (𝕆 Λ)) (z.1 g i)) ∧
      (∀ k, τ k ∈ 𝓖) ∧ ∀ l, q (cv (algebraMap Λ (𝕆 Λ)) (c l) w.1) = ∑ k, τ k * q (cv (algebraMap Λ (𝕆 Λ)) (c l) (n k).1) := by
  intro H
  have : CA.IsCNL (𝕀 Λ 𝒯.G) := {}
  have : CA.IsCNL (MC.𝔸 Λ 𝒯.G) := {}
  have com := An.Two.Aux.inc_comp (G := 𝒯.G) Λ
  have : IsLocalHom (PowerSeries.constantCoeff (R := Λ)) := ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.2⟩
  have : IsLocalHom (PowerSeries.C (R := Λ)) := ⟨fun _ h => by simpa using h.map PowerSeries.constantCoeff⟩
  have up := map_cpt_mem_contCocycles h eq (Iwasawa.mapCoeff 𝒯.G (PowerSeries.constantCoeff (R := Λ))) (by simp [Iwasawa.mapCoeff_mapCoeff]) reg (MC.inc Λ 𝒯.G) (Iwasawa.mapCoeff 𝒯.G (algebraMap Λ (𝕆 Λ))) com
  generalize MC.inc Λ 𝒯.G = ψ at *
  refine ⟨fun j => Finsupp.linearCombination _ (fun z => ⟨_, up z⟩) (n j), fun z => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : contCocycles (𝕀 Λ 𝒯.G) (cpt ρ v).lin ∅, ∀ g i, ψ (w.1 g i) = Iwasawa.mapCoeff 𝒯.G (algebraMap Λ (𝕆 Λ)) (z.1 g i) := by
    rw [eq, ← com]; exact ⟨⟨_, map_mem_contCocycles₂ (Iwasawa.mapCoeff 𝒯.G (PowerSeries.C (R := Λ))) z.2⟩, fun _ _ => rfl⟩
  obtain ⟨s, ne, t, mem, rel⟩ := H w
  refine ⟨s, s • ⟨_, up w⟩, t, ne, fun g i => by rw [← hw]; rfl, mem, fun l => ?_⟩
  have k (w : contCocycles (𝕀 Λ 𝒯.G) (cpt ρ v).lin ∅) : q (cv (algebraMap Λ (𝕆 Λ)) (c l) fun g i => ψ (w.1 g i)) =
      ((c l).map (q'.comp (𝒯.E.spec (algebraMap Λ (𝕆 Λ))))).on ((algebraMap _ _).comp ψ) (cpt ρ v) w := by
    rw [MC.Form.on, MC.Det.val_map]
    simp only [cv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, q.commutes, Finsupp.sum, RingHom.comp_apply, Function.comp_apply, ← hq]
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, k] using rel l

set_option maxHeartbeats 400000 in
open Companions₂.HyperplaneSections in
theorem Mod.Pos.posGood {M : Mod S x η a} (m : M.Pos) (ok : Ok C k) (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (jet : IsJet σ P i x η)
    (n : MC.Half σ.v × Fin (2 * D.b + 1) → contCocycles (𝕀 M.B σ.𝒯.G) (cpt M.ρ σ.v).lin ∅ →₀ MC.𝔸 M.B σ.𝒯.G) :
    letI v (l) := ((m.c l).map ((M.toQ σ).comp (σ.𝒯.E.spec (algebraMap M.B (𝕆 M.B))))).on ((algebraMap _ _).comp (MC.inc M.B σ.𝒯.G)) (cpt M.ρ σ.v)
    (∀ z, ∃ s, M.ctr c s ≠ 0 ∧ ∃ t : _ → M.Q σ, (∀ j, t j ∈ M.good 𝔈 c) ∧ ∀ l, s • v l z = ∑ j, t j * Finsupp.linearCombination _ (v l) (n j)) →
    c.PosGood 𝔈 (σ.rep x η) := by
  intro H
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  obtain ⟨_, _, th⟩ := M.sect_facts
  let _ := nontriv C
  obtain ⟨nm, na, one, sm⟩ := Companions₂.HyperplaneSections.exists_norm (Module.finBasis C R)
  let _ : NormedCommRing R := { nm.toNormedRing with mul_comm := mul_comm }
  have : IsUltrametricDist R := .isUltrametricDist_of_isNonarchimedean_norm na
  have : NormOneClass R := ⟨one⟩
  let _ : NormedAlgebra C R := ⟨sm⟩
  let _ := NormedAlgebra.restrictScalars (PadicAlgCl p) C R
  have : IsScalarTower (PadicAlgCl p) C R := .of_algebraMap_eq' rfl
  have := FiniteDimensional.complete C R
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have F := ThickeningCoordinates.frames𝕆 (Module.finBasis N.Λ M.B)
  obtain ⟨e, ei, eι⟩ := Companions₂.HyperplaneSections.exists_lift (Module.finBasis N.Λ M.B) M.i ((algebraMap C R).comp P.ι) fun a => by rw [M.comm, RingHom.comp_apply, P.ι_eq]; rfl
  have pt : L.IsPoint e := isPoint_thick th.laurent F (by simpa only [L.IsPoint, RingHom.comp_apply, eι, norm_algebraMap'] using P.point)
  obtain ⟨reg, d, cond⟩ := M.loc_centre ok c hb jet
  rw [show σ.rep x η = fun g => (cpt M.Y σ.v g).map (e.comp (algebraMap M.B _)) from funext fun g => by rw [← M.cpt_eq]; exact congrArg _ (funext ei).symm]
  obtain ⟨n', rel⟩ := sect_rel (C := C) (𝒯 := σ.𝒯) (ρ := M.ρ) (a.r.isRep M.small) a.r.cpt_here reg (M.toQₐ σ) (M.toQ σ) (fun _ => rfl) m.c n H
  have key := fun hj hc => Companions₂.HyperplaneSections.posGood (𝔈 := 𝔈) (γ := c.γ) (first := c.first) (ψ := MC.𝕆.map (algebraMap N.Λ M.B)) pt P.point (injective𝕆 p _) (RingHom.ext eι) (M.toQₐ σ) M.toQ_inj
    (algebraMap M.B (𝕆 M.B)) (j := M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K)) hj (V := cpt M.Y σ.v) (M.small.isRep.cont.pull (D.B.loc D.K.K σ.v.emb).continuous) m.far (by simp [L.Multivectors.AnalyticCoordinates.card_cmType]) R.r (M.ctr c) hc cond n'
    {t | ∃ n d, c.IsGood 𝔈 n d ∧ t * M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) d) = M.toQ σ (σ.𝒯.E.spec (MC.𝕆.map (algebraMap N.Λ M.B)) n)} (M.sect_frac c) rel
  refine key ?_ fun z => ?_
  · obtain ⟨j, eq, h⟩ := ok.wi σ.v
    rw [M.j_eq, ← eq]
    exact RingHom.ext fun u => (ei _).trans ((M.comm _).trans (congrArg (algebraMap C R) ((h _).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C u.1).symm)))
  · refine (pt.map_ev R.r R.r.toLinearMap.continuous_of_finiteDimensional z _).trans (.trans (congrArg (L.ev · z c.γ.χ) (RingHom.ext fun y => ?_)) (L.ev_mapCoeff P.ι (MC.𝕆.map M.res) z _).symm)
    obtain ⟨r, k⟩ := F.span y
    rw [← one_mul y, k]
    simp only [map_sum, map_mul, RingHom.comp_apply, ei, eι, th.laurent.inv, ThickeningCoordinates.map_alg, P.ι_eq]
    exact Finset.sum_congr rfl fun _ _ => congrArg₂ _ (M.res_eq _) (R.r.commutes _)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
