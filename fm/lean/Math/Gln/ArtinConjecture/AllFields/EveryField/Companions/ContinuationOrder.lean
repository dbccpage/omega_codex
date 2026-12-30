import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FormalArcPoints.TruncatedPowerSeries
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FormalArcPoints.FormalArc
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ReferenceFunction.Continuity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.OverconvergentScalars.ScalarUnit
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ReferenceMeasureUnit
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarCancellation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarRules
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ArcContinuation
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
open scoped An
variable [Algebra (Z2 p) Λ] {Λ' : Type} [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {j : CompletedUnramifiedIntegers p K →+* Λ} {M : Loc.Model 𝔈 K} {w : Fin N → ℤ}
  {ω a : Λ} {θ : 𝒯.E.𝔸 Λ} {A : FiniteBanachAlgebra C} {b : ℤ} {k : ℕ} {γ : Path 𝒯 t C m} {g g' : Chars 𝒯.G C → C}

variable (C k) in
theorem exists_trunc : ∃ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), Function.Surjective q ∧ ∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a :=
  ArtinAllFieldsProofs.FormalArcTruncation.exists_trunc C k
theorem IsArc.isCoefficientCompatiblePoint_comp {ι : Λ →+* C⟦X⟧} (h : IsArc j ι) (q : C⟦X⟧ →ₐ[C] A) : IsCoefficientCompatiblePoint j (q.toRingHom.comp ι) :=
  ArtinAllFieldsProofs.FormalArcTruncation.isWeightPoint_comp_of_isArc h q

theorem ext_of_cont {ι : Λ →+* A} (pt : IsPt p ι) {l θ : 𝒯.E₀.𝔸 Λ} {c} {f : Chars 𝒯.G C → A} (sc : An.IsScal C M 𝒯.S₀ t b ι l c (An.ref Λ w))
    (h : An.Cont 𝔈 𝒯.S₀ t b ι l c (ω • Iwasawa.of Λ (𝒯.S₀.π primeUnit₂ ^ N)) θ f) (hb : ∀ σ ∈ cmType K t, b ≤ m σ) :
    Ext t m M w ω (Edge.map 𝒯.hom (.id _) θ) ι 1 f := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have sc' := ArtinAllFieldsProofs.ReferenceFunctionContinuity.isScal_push (S' := 𝒯.S) 𝒯.hom (fun z _ => (congrArg (fun π => π z) 𝒯.π₀)) (RingHom.id Λ) (fun _ => rfl) pt.point
    (c := c) (by simpa using sc) (ArtinAllFieldsProofs.ReferenceFunctionContinuity.isCont_referenceFunction₂ w) (ArtinAllFieldsProofs.ReferenceFunctionContinuity.support_referenceFunction₂ w)
  rw [RingHom.coe_id, Function.id_comp] at sc'
  refine ⟨Torus.holOn_const 1, ?_, b, _, c, hb, sc', ?_, ?_⟩
  · have H := h.hol m hb
    rw [𝒯.π₀] at H
    exact H
  · rw [← map_mul]; exact Edge.isOver_map _ _ h.isOver
  have e := Edge.val_map (C := C) 𝒯.E₀ pt.point 𝒯.hom (RingHom.id Λ) h.isOver
  filter_upwards [(Torus.far_le hb).trans inf_le_right h.value, Torus.far_near.eventually e] with y v k
  rw [← map_mul, k, Pi.one_apply, one_smul, v, RingHom.comp_id, 𝒯.π₀, Algebra.smul_def, ev_single, map_pow y.2,
    Units.val_pow_eq_pow_val]
  rfl

theorem Ext.unique {ι : Λ →+* A} {f f'} (h : Ext t m M w ω θ ι g f) (h' : Ext t m M w ω θ ι g' f') (pt : IsPt p ι) :
    ∀ χ ∈ 𝒯.hyp t C m, g' χ • f χ = g χ • f' χ := by
  obtain ⟨hg, hf, b₁, l, c, hb₁, sc, o, e⟩ := h
  obtain ⟨hg', hf', b₂, l', c', hb₂, sc', o', e'⟩ := h'
  have hol {u : Chars 𝒯.G C → C} {v : Chars 𝒯.G C → A} (hu : HolOn (𝒯.hyp t C m) u) (hv : HolOn (𝒯.hyp t C m) v) :
      HolOn (𝒯.hyp t C m) fun χ => u χ • v χ := by
    simpa only [Algebra.smul_def] using (ArtinAllFieldsProofs.OverconvergentUnitScalar.holOn_algebraMap hu).mul hv
  refine Torus.eqOn_of_far (𝔈 := 𝔈) (hol hg' hf) (hol hg hf') ?_
  have hX := (ArtinAllFieldsProofs.OverconvergentUnitScalar.cross pt.point sc sc' o).filter_mono
    ((Torus.far_le (𝔈 := 𝔈) fun σ hσ => max_le (hb₁ σ hσ) (hb₂ σ hσ)).trans inf_le_left)
  filter_upwards [hX, e, e'] with y x a a'
  rw [a, a', smul_comm (g' y.2), mul_assoc, mul_assoc, x]
theorem Ext.smul {ι : Λ →+* A} {f} (h : Ext t m M w ω θ ι g f) (pt : IsPt p ι) (e : Iwasawa Λ 𝒯.G) :
    Ext t m M w ω (algebraMap _ _ e * θ) ι g fun χ => ev ι e χ * f χ := by
  obtain ⟨hg, hf, b₁, l, c, hb₁, sc, o, eq⟩ := h
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ⟨hg, (Torus.holOn_ev pt.point e).mul hf, b₁, l, c, hb₁, sc, ?_, ?_⟩
  · rw [mul_left_comm]
    exact (Bdry.isOver_algebraMap e).mul o
  filter_upwards [eq, Torus.far_near.eventually ((𝒯.E.val_algebraMap (C := C) pt.point).and
    (𝒯.E.val_mul (C := C) pt.point (Bdry.isOver_algebraMap e) o))] with y a ⟨v₀, v₁⟩
  rw [a, mul_left_comm l, v₁, v₀, mul_smul_comm, mul_left_comm]
theorem Ext.hasOrderLEAlong_iff {ι : Λ →+* C} {f} (h : Ext (C := C) t m M w ω θ ι 1 f) (pt : IsPt p ι) : HasOrderLEAlong M w ω θ ι γ k ↔ ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet f := by
  refine ⟨fun ⟨g', f', h', _, nd⟩ d => ?_, fun nd => ⟨1, f, h, one_ne_zero, nd⟩⟩
  have e := Ext.unique (A := ({ A := C } : FiniteBanachAlgebra C)) h h' pt
  have eq : Set.EqOn f' (g' * f) (𝒯.hyp t C m) := fun χ hχ => by
    have := e χ hχ
    simp only [Pi.one_apply, smul_eq_mul, one_mul] at this
    exact this.symm
  exact nd (by rw [γ.jet_congr eq, γ.jet_mul h'.1 h.2.1]; exact d.mul_left _)

theorem HasOrderLEAlong.map (φ : Λ →+* Λ') [IsLocalHom φ] (z2 : φ.comp (algebraMap (Z2 p) _) = algebraMap _ _) {ι : Λ' →+* C} (pt : IsPt p ι)
    (h : HasOrderLEAlong M w ω θ (ι.comp φ) γ k) : HasOrderLEAlong M w (φ ω) (𝒯.E.spec φ θ) ι γ k := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨g, f, ⟨hg, hf, b, l, c, hb, sc, ov, v⟩, ne, nd⟩ := h
  have sc' := ArtinAllFieldsProofs.ReferenceFunctionContinuity.isScal_push (S' := 𝒯.S) 𝒯.E.isHom_id (fun _ _ => rfl) φ (fun z => RingHom.congr_fun z2 z) pt.point sc
    (ArtinAllFieldsProofs.ReferenceFunctionContinuity.isCont_referenceFunction₂ w) (ArtinAllFieldsProofs.ReferenceFunctionContinuity.support_referenceFunction₂ w)
  rw [ArtinAllFieldsProofs.ReferenceFunctionContinuity.comp_referenceFunction φ z2] at sc'
  refine ⟨g, f, ⟨hg, hf, b, _, c, hb, sc', ?_, ?_⟩, ne, nd⟩
  · rw [← map_mul]; exact Edge.isOver_map _ _ ov
  filter_upwards [v, Torus.far_near.eventually (Edge.val_spec (C := C) 𝒯.E pt.point φ ov)] with y v k
  rw [← map_mul, k]
  exact v

variable [IsDomain Λ] (h : Continues t j M w ω (a • θ) b) (hb : ∀ σ ∈ cmType K t, b ≤ m σ)
include h

theorem Continues.of_map (ne : a ≠ 0) (anti : StrictAnti w) (hi : High t m w) (φ : Λ →+* Λ') [IsLocalHom φ] (z2 : φ.comp (algebraMap (Z2 p) _) = algebraMap _ _)
    {ι : Λ' →+* C} (pt : IsCoefficientCompatiblePoint j (ι.comp φ)) (pt' : IsPoint ι) (o : HasOrderLEAlong M w (φ ω) (𝒯.E.spec φ θ) ι γ k) : HasOrderLEAlong M w ω θ (ι.comp φ) γ k := by
  classical
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have hz : ∀ z : Z2 p, φ (algebraMap _ Λ z) = algebraMap _ Λ' z := fun z => RingHom.congr_fun z2 z
  have pι : IsPoint ι := pt'
  have p1 : IsCoefficientCompatiblePoint j (ι.comp φ) := pt
  have pφ : IsPoint (ι.comp φ) := pι.comp φ
  let AC : FiniteBanachAlgebra C := ⟨C.C⟩
  obtain ⟨F, -, -, b0, l0, c0, -, sc0, ov0, -⟩ := h.ext (fun _ => b) (fun _ _ => le_rfl) C AC (ι.comp φ) p1
  have ov0' : (l0 * θ).IsOver := by
    rw [mul_smul_comm] at ov0
    exact ArtinAllFieldsProofs.OverconvergentValueMap.isOver_of_smul ne ov0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let i0 : Fin N := ⟨N - 1, by omega⟩
  have wle : ∀ i, w i0 ≤ w i := fun i => anti.antitone (Fin.le_def.2 (by have := i.isLt; simp only [i0]; omega))
  have hb1 : ∀ i, 1 ≤ w i + (1 - w i0) := fun i => by linarith [wle i]
  have hb1m : ∀ σ ∈ cmType K t, 1 - w i0 ≤ m σ := fun σ hσ => by linarith [hi σ hσ i0]
  obtain ⟨lu, cu, hsc⟩ := An.exists_isScal_reference M t Λ C.C C.C 𝒯.S anti hb1
  have scu := hsc (ι.comp φ) p1.toIsPt
  have hu := ArtinAllFieldsProofs.OverconvergentValueMap.exists_isUnit_mu_referenceFunction (Λ := Λ) M t 𝒯.S w
  have ovu : (lu * θ).IsOver := ArtinAllFieldsProofs.OverconvergentValueMap.isOver_of_scal sc0 scu hu ov0'
  obtain ⟨g', f', ⟨hg', hf', b', l', c', hb', sc', -, ev'⟩, gne, nd⟩ := o
  refine ⟨g', f', ⟨hg', hf', 1 - w i0, lu, _, hb1m, scu, ovu, ?_⟩, gne, nd⟩
  have href : ∀ x : GL (Fin N) K, φ (An.ref Λ w x) = An.ref Λ' w x := fun x => by
    unfold An.ref; split_ifs <;> simp [hz]
  have hmu : ∀ α, 𝒯.E.spec φ (Op.mu M t 𝒯.S Λ (algebraMap Λ (𝒯.E.𝔸 Λ) ∘ An.ref Λ w) α) =
      Op.mu M t 𝒯.S Λ' (algebraMap Λ' (𝒯.E.𝔸 Λ') ∘ An.ref Λ' w) α := by
    intro α
    rw [Edge.spec, An.map_mu (Edge.isHom_id 𝒯.E) (fun _ _ => rfl) φ hz (An.MeasureScalarRules.cont_algebraMap (ArtinAllFieldsProofs.OverconvergentValueMap.isCont_referenceFunction_maximalIdeal w))
      ((Function.support_comp_subset (map_zero _) _).trans (ArtinAllFieldsProofs.OverconvergentValueMap.referenceFunction_support w))]
    congr 1
    funext x
    simp only [Function.comp, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ 𝒯.G) (𝒯.E.𝔸 Λ), Edge.map_algebraMap]
    simp [← IsScalarTower.algebraMap_apply, href]
  have htn : (⇑ι ∘ An.ref Λ' w) = (⇑(ι.comp φ) ∘ An.ref Λ w) := funext fun x => congrArg ι (href x).symm
  obtain ⟨α, uα⟩ := hu
  set μ := Op.mu M t 𝒯.S Λ (algebraMap Λ (𝒯.E.𝔸 Λ) ∘ An.ref Λ w) α with hμ
  obtain ⟨r, or⟩ := scu.isOver
  obtain ⟨r', or'⟩ := sc'.isOver
  obtain ⟨v, hv⟩ := (scu.unit.mul uα).exists_right_inv
  have oU : (lu * μ).IsOver := (or α).isOver
  have oV : v.IsOver := oU.of_mul_eq_one hv
  have oP : (l' * 𝒯.E.spec φ μ).IsOver := by rw [hmu]; exact (or' α).isOver
  have oSV : (𝒯.E.spec φ v).IsOver := Edge.isOver_map φ (Edge.isHom_id 𝒯.E) oV
  have oSX : (𝒯.E.spec φ (lu * θ)).IsOver := Edge.isOver_map φ (Edge.isHom_id 𝒯.E) ovu
  have split : l' * 𝒯.E.spec φ θ = l' * 𝒯.E.spec φ μ * 𝒯.E.spec φ v * 𝒯.E.spec φ (lu * θ) := by
    calc l' * 𝒯.E.spec φ θ = l' * 𝒯.E.spec φ θ * 𝒯.E.spec φ (lu * μ * v) := by rw [hv, map_one, mul_one]
      _ = _ := by simp only [map_mul]; ring
  have fl := Torus.far_le (𝔈 := 𝔈) (𝒯 := 𝒯) (C := C) hb1m
  have fl' := Torus.far_le (𝔈 := 𝔈) (𝒯 := 𝒯) (C := C) hb'
  have fn := Torus.far_near (𝔈 := 𝔈) (𝒯 := 𝒯) (t := t) (C := C) (m := m)
  filter_upwards [ev', fl (mem_inf_of_left scu.value), fl' (mem_inf_of_left sc'.value),
    fn.eventually (Edge.val_mul 𝒯.E pι (oP.mul oSV) oSX), fn.eventually (Edge.val_mul 𝒯.E pι oP oSV),
    fn.eventually (Edge.val_spec 𝒯.E pι φ oV), fn.eventually (Edge.val_spec 𝒯.E pι φ ovu),
    fn.eventually (Edge.val_mul 𝒯.E pφ oU oV), fn.eventually (Edge.val_one 𝒯.E pφ)] with y hy e1 e2 m1 m2 s1 s2 m3 o1
  rw [hy, split, m1, m2, s1, s2]
  have k2 := e2.2 α
  rw [htn, ← hmu, e1.2 α] at k2
  have k3 : c' y.1 * 𝒯.E.val ι (l' * 𝒯.E.spec φ μ) y.2 = (algebraMap ℂ_[p] C.C ∘ cu) y.1 * 𝒯.E.val (ι.comp φ) (lu * μ) y.2 := k2.symm
  have eq2 : 𝒯.E.val (ι.comp φ) (lu * μ) y.2 * 𝒯.E.val (ι.comp φ) v y.2 = 1 := by rw [← m3, hv, o1]
  simp only [smul_eq_mul, RingHom.comp_apply, Function.comp_apply] at k3 ⊢
  linear_combination (g' y.2 * ((y.2 (𝒯.S.π ArtinSoluble.L.Blk.primeUnit₂) : C.C) ^ N * ι (φ ω)) ^ (y.1.n / 2) *
      𝒯.E.val (ι.comp φ) v y.2 * 𝒯.E.val (ι.comp φ) (lu * θ) y.2) * k3 +
    (g' y.2 * ((y.2 (𝒯.S.π ArtinSoluble.L.Blk.primeUnit₂) : C.C) ^ N * ι (φ ω)) ^ (y.1.n / 2) *
      (algebraMap ℂ_[p] C.C (cu y.1)) * 𝒯.E.val (ι.comp φ) (lu * θ) y.2) * eq2

variable {ι : Λ →+* C⟦X⟧} (ha : IsArc j ι) (ne : ι a ≠ 0) (anti : StrictAnti w) (hi : High t m w)
include hb ha ne anti hi

theorem Continues.arc : ∃ f, ArcExt t m M w ω θ ι f :=
  ArtinAllFieldsProofs.OverconvergentValueMap.arc_aux h hb ne anti hi (exists_trunc C) (fun _ q => ha.isCoefficientCompatiblePoint_comp q)
    (fun _ _ _ _ pt e1 e2 χ hχ => by simpa using Ext.unique e1 e2 pt χ hχ)

theorem Continues.generic {η : 𝒯.G →* Λˣ} (c : IsCentre m j η) (e : ∀ g, ι (η g) = .C (γ.χ g).1) (o : HasOrderLEAlong M w ω θ (ctr ι) γ k) :
    ∃ d ≠ (0 : Λ), ∀ (C' : CompleteFieldOverPadicComplex p) (ι' : Λ →+* C') (γ' : Path 𝒯 t C' m), IsCoefficientCompatiblePoint j ι' → ι' d ≠ 0 → γ'.toDir = γ.toDir → (∀ g, ι' (η g) = γ'.χ g) →
      HasOrderLEAlong M w ω θ ι' γ' k := by
  classical
  have hu := ArtinAllFieldsProofs.OverconvergentValueMap.exists_isUnit_mu_referenceFunction (Λ := Λ) M t 𝒯.S w
  have a0 : a ≠ 0 := fun h0 => ne (by rw [h0, map_zero])
  have cpt : IsCoefficientCompatiblePoint j (ctr ι) := ⟨ha.toIsPt, fun x => by simp [ha.wi]⟩
  obtain ⟨f, hf⟩ := Continues.arc h hb ha ne anti hi
  let AC : FiniteBanachAlgebra C := ⟨C.C⟩
  let q0 : C⟦X⟧ →ₐ[C] AC.A := { PowerSeries.constantCoeff with commutes' := fun r => by simp; rfl }
  have cen : Ext (C := C) t m M w ω θ (ctr ι) 1 (f 0) := by
    have e1 : (fun χ => q0 (PowerSeries.mk fun x => f x χ)) = f 0 := funext fun χ => by simp [q0]
    have := hf.2 AC q0
    rw [e1] at this
    exact this
  have ex : ∃ n, PowerSeries.coeff n (ι a) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact ne (PowerSeries.ext fun i => by simpa using hc i)
  set n0 := Nat.find ex with hn0def
  have hn0 : PowerSeries.coeff n0 (ι a) ≠ 0 := Nat.find_spec ex
  have lt0 : ∀ i < n0, PowerSeries.coeff i (ι a) = 0 := fun i hi => not_not.1 (Nat.find_min ex hi)
  obtain ⟨A, q, qs, qk⟩ := exists_trunc C n0
  set s := Function.surjInv qs
  have hs : ∀ z, q (s z) = z := Function.surjInv_eq qs
  have key : ∀ y y', q y = q y' → PowerSeries.coeff n0 y = PowerSeries.coeff n0 y' := by
    intro y y' e
    have h0 : q (y - y') = 0 := by rw [map_sub, e, sub_self]
    have := (PowerSeries.X_pow_dvd_iff.1 ((qk _).1 h0)) n0 (Nat.lt_succ_self _)
    rwa [map_sub, sub_eq_zero] at this
  let L : A.A →ₗ[C.C] C.C :=
    { toFun := fun z => PowerSeries.coeff n0 (s z)
      map_add' := fun z z' => by
        rw [← map_add]
        exact key _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun r z => by
        simp only [RingHom.id_apply]
        rw [← PowerSeries.coeff_smul]
        exact key _ _ (by rw [map_smul, hs, hs]) }
  have Lq : ∀ y, L (q y) = PowerSeries.coeff n0 y := fun y => key _ _ (hs _)
  have hnt : ∃ x : C.C, 1 < ‖x‖ := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℂ_[p]
    exact ⟨algebraMap ℂ_[p] C.C x, by rwa [norm_algebraMap']⟩
  letI : NontriviallyNormedField C.C := { (inferInstance : NormedField C.C) with non_trivial := hnt }
  have Lc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  let L' : A.A →L[C.C] C.C := ⟨L, Lc⟩
  have jetL : ∀ F : Chars 𝒯.G C.C → A.A, An.HolOn (𝒯.hyp t C m) F →
      γ.jet (fun χ => L (F χ)) = PowerSeries.mk fun i => L (PowerSeries.coeff i (γ.jet F)) := by
    intro F hF
    apply γ.jet_eq
    filter_upwards [γ.hasSum_jet hF] with x hx
    simpa [L', map_smul] using hx.mapL L'
  set u0 := PowerSeries.coeff n0 (ι a)
  have jet0 : γ.jet (fun χ => u0 * f 0 χ) = PowerSeries.C u0 * γ.jet (f 0) := by
    rw [← γ.jet_const u0]
    exact γ.jet_mul (Torus.holOn_const u0) (hf.1 0)
  obtain ⟨J, hJ⟩ := h.isOpen m hb η c γ.toDir k
  have pq : IsCoefficientCompatiblePoint j (q.toRingHom.comp ι) := ha.isCoefficientCompatiblePoint_comp q
  obtain ⟨F, hF⟩ := h.ext m hb C A (q.toRingHom.comp ι) pq
  have hη : ∀ g, (q.toRingHom.comp ι) (η g) = algebraMap C.C A.A (γ.χ g) := fun g => by
    rw [RingHom.comp_apply, e g, ← q.commutes]
    rfl
  have iff := hJ C A (q.toRingHom.comp ι) γ F pq rfl hη hF
  have ext3 := Ext.smul (hf.2 A q) pq.toIsPt (algebraMap Λ (Iwasawa Λ 𝒯.G) a)
  have eθ : algebraMap (Iwasawa Λ 𝒯.G) (𝒯.E.𝔸 Λ) (algebraMap Λ _ a) * θ = a • θ := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ 𝒯.G) (𝒯.E.𝔸 Λ)]
  rw [eθ] at ext3
  have un := Ext.unique hF ext3 pq.toIsPt
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have hFval : ∀ χ ∈ 𝒯.hyp t C m, L (F χ) = u0 * f 0 χ := by
    intro χ hχ
    have h1 := un χ hχ
    simp only [Pi.one_apply, one_smul] at h1
    rw [h1, ev_algebraMap, RingHom.comp_apply]
    change L (q (ι a) * q (PowerSeries.mk fun x => f x χ)) = _
    rw [← map_mul, Lq, PowerSeries.coeff_mul, Finset.sum_eq_single (n0, 0)]
    · simp [u0]
    · rintro ⟨i, i'⟩ hm hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
      have : i < n0 := by
        rcases Nat.lt_or_ge i n0 with h2 | h2
        · exact h2
        · exact absurd (Prod.ext (by omega) (by omega)) hne
      simp [lt0 i this]
    · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) hn
  have notle : ¬ J ≤ RingHom.ker (q.toRingHom.comp ι) := by
    intro hle
    have dv := iff.2 hle
    have h1 : γ.jet (fun χ => L (F χ)) = PowerSeries.C u0 * γ.jet (f 0) := by
      rw [← jet0]; exact γ.jet_congr (fun χ hχ => hFval χ hχ)
    rw [jetL F hF.2.1] at h1
    have h2 : PowerSeries.X ^ (k + 1) ∣ PowerSeries.C u0 * γ.jet (f 0) := by
      rw [← h1, PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [PowerSeries.coeff_mk, (PowerSeries.X_pow_dvd_iff.1 dv) i hi, map_zero]
    have hu0 : IsUnit (PowerSeries.C u0) := (isUnit_iff_ne_zero.2 hn0).map PowerSeries.C
    exact ((Ext.hasOrderLEAlong_iff cen cpt.toIsPt).1 o) ((hu0.dvd_mul_left).1 h2)
  obtain ⟨d0, hd0J, hd0⟩ := SetLike.not_le_iff_exists.1 notle
  have hdZeroNe : d0 ≠ 0 := fun h0 => hd0 (by rw [h0]; exact zero_mem _)
  refine ⟨a * d0, mul_ne_zero a0 hdZeroNe, fun C' ι' γ' hpt hd hdir hη' => ?_⟩
  let A' : FiniteBanachAlgebra C' := ⟨C'.C⟩
  obtain ⟨F', hF'⟩ := h.ext m hb C' A' ι' hpt
  have iff' := hJ C' A' ι' γ' F' hpt hdir (fun g => by rw [hη' g]; rfl) hF'
  rw [map_mul] at hd
  have nd : ¬ PowerSeries.X ^ (k + 1) ∣ γ'.jet F' := by
    rw [iff']
    intro hle
    exact right_ne_zero_of_mul hd (RingHom.mem_ker.1 (hle hd0J))
  obtain ⟨-, hol', b0, l0, c0, hb0, sc0, ov0, ev0⟩ := hF'
  obtain ⟨go, fo, ⟨-, -, bo, lo, co, hbo, sco, ovo, -⟩, -, -⟩ := o
  have ovθ : (l0 * θ).IsOver := ArtinAllFieldsProofs.OverconvergentValueMap.isOver_of_scal sco sc0 hu ovo
  letI : NormedAlgebra ℚ_[p] C'.C := .restrictScalars ℚ_[p] ℂ_[p] C'.C
  have pt' : IsPoint ι' := hpt.toIsPt.point
  refine ⟨fun _ => ι' a, F', ⟨Torus.holOn_const _, hol', b0, l0, c0, hb0, sc0, ovθ, ?_⟩, left_ne_zero_of_mul hd, nd⟩
  filter_upwards [ev0, Torus.far_near.eventually (ArtinAllFieldsProofs.OverconvergentValueMap.val_smul (E := 𝒯.E) pt' ovθ a)] with y hy hv
  rw [hy, mul_smul_comm, hv]
  simp only [Pi.one_apply, one_smul, smul_eq_mul]
  ring

end ArtinAllFields.EF.Companions₂
