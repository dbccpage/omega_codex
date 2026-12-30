import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.Reduction
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CharacteristicPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
section
open scoped NumberField TensorProduct Topology Pointwise Matrix SimpleTraceFormula
open NumberField SimpleTraceFormula Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
section ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)

theorem psi_inv (i : A.I) (b : 𝔅ˣ) : A.ψ i (b⁻¹).val = (A.ψ i b.val)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← map_mul, Units.inv_mul, map_one]

theorem psi_unit (i : A.I) (b : 𝔅ˣ) : IsUnit (A.ψ i b.val).det :=
  isUnit_det_of_right_inverse (B := A.ψ i (b⁻¹).val) (by rw [← map_mul, Units.mul_inv, map_one])

theorem psi_star' (hd : ∀ i p, A.sg i p = 1) (i : A.I) (b : 𝔅) : A.ψ i (star b) = (A.ψ i b)ᴴ := by
  rw [A.adj]; simp [hd]

theorem arch_y (hN : 0 < N) (hd : ∀ i p, A.sg i p = 1) (δ : 𝔅ˣ) (hr : IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ δ)) (he : A.EllI (twistedNorm₂ δ))
    (i : A.I) : ∃ y : GL (Fin N) ℂ, star (star y * Units.map (A.ψ i).toMonoidHom δ * y) *
      (star y * Units.map (A.ψ i).toMonoidHom δ * y) = 1 := by
  have e : A.ψ i (twistedNorm₂ δ).val = ((A.ψ i δ.val)ᴴ)⁻¹ * A.ψ i δ.val := by
    rw [twistedNorm₂, Units.val_mul, map_mul, psi_inv, Units.coe_star, psi_star' A hd]
  have hs : (((A.ψ i δ.val)ᴴ)⁻¹ * A.ψ i δ.val).charpoly.Separable := by
    rw [← e, UnitaryBaseChange.UnitaryGeometricSide.charpoly_psi A hN i _ hr.2]; exact hr.1.map
  obtain ⟨y, hy, h⟩ := UnitaryBaseChange.UnitaryGeometricSide.cong _ (psi_unit A i δ) hs (fun z hz => he i z (e ▸ hz))
  refine ⟨((Matrix.isUnit_iff_isUnit_det y).2 hy).unit, Units.ext ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using h

end ring
end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped NumberField TensorProduct Topology Pointwise Matrix SimpleTraceFormula
open NumberField SimpleTraceFormula Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
section div
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [DivisionRing 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)

def ArchimedeanUnitaryElements : Set (DivisionAlgebraAdelicUnits (archDataWithoutInvolution A)) := Set.univ.pi (fun _ => {g : GL (Fin N) ℂ | star g * g = 1}) ×ˢ {1}

theorem isCompact_Kinf : IsCompact (ArchimedeanUnitaryElements A) := (isCompact_univ_pi fun _ => isCompact_unitaryGroup_GL).prod isCompact_singleton

theorem conj_mem_archimedeanUnitaryElements_mul (hd : ∀ i p, A.sg i p = 1) (β : 𝔅ˣ) (hβ : star β * β = 1) (x : SimpleTraceFormula.FiniteAdelicUnits₂ E 𝔅) :
    (MonoidHom.inr _ _ x : DivisionAlgebraAdelicUnits (archDataWithoutInvolution A))⁻¹ * rationalUnits (archDataWithoutInvolution A) β * MonoidHom.inr _ _ x ∈
      ArchimedeanUnitaryElements A * {MonoidHom.inr _ _ (x⁻¹ * rat (E := E) β * x)} := by
  refine ⟨((rationalUnits (archDataWithoutInvolution A) β).1, 1), ⟨fun i _ => ?_, rfl⟩, _, rfl, Prod.ext (by simp) (by simp; rfl)⟩
  have := congrArg (fun z : DivisionAlgebraAdelicUnits (archDataWithoutInvolution A) => z.1 i) (show rationalUnits (archDataWithoutInvolution A) (star β * β) = 1 by rw [hβ, map_one])
  simp only [map_mul, rationalEmbedding_star_of_definite A hd] at this
  exact this

theorem tw_n (hN : 0 < N) (hd : ∀ i p, A.sg i p = 1) (δ : 𝔅ˣ) (hδ : IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ δ) ∧ A.EllI (twistedNorm₂ δ))
    (x : SimpleTraceFormula.FiniteAdelicUnits₂ E 𝔅) : ∃ y : DivisionAlgebraAdelicUnits (archDataWithoutInvolution A), (MonoidHom.snd _ _) y = x ∧ star y * rationalUnits (archDataWithoutInvolution A) δ * y ∈
      ArchimedeanUnitaryElements A * {MonoidHom.inr _ _ (star x * rat (E := E) δ * x)} := by
  choose Y hY using arch_y A hN hd δ hδ.1 hδ.2
  exact ⟨(Y, x), rfl, ((fun i => star (Y i) * (rationalUnits (archDataWithoutInvolution A) δ).1 i * Y i), 1), ⟨fun i _ => hY i, rfl⟩, _, rfl,
    Prod.ext (funext fun i => by simp; rfl) (by simp; rfl)⟩

end div

theorem definiteDivisionProper_holds : DefiniteDivisionProper := by
  intro h1 hS E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn ⟨hdiv, hd⟩
  have hN : 0 < 2 * n + 1 := by omega
  have sa := hS E 𝔅 (2 * n + 1) A hN
  have : Nontrivial 𝔅 := Module.nontrivial_of_finrank_pos (R := E) (by rw [A.dim]; positivity)
  letI : DivisionRing 𝔅 := DivisionRing.ofIsUnitOrEqZero fun a => (_root_.em (a = 0)).elim Or.inr fun h => Or.inl (hdiv a h)
  obtain ⟨-, lg, -, -, -, -, -, -, disc, uniq, fd, -⟩ :=
    h1 (2 * n + 1) E 𝔅 (archDataWithoutInvolution A) Z.SB (by omega) A.central A.dim Z.div (fun w hw => ⟨Z.ψ w hw⟩)
  haveI := lg
  haveI := sa.2.2.1
  have d := isDiscreteCocompactExtension_rationalEmbedding A sa.2.1 hd disc uniq fd
  have hιs : ∀ x, star (MonoidHom.inr _ _ x : DivisionAlgebraAdelicUnits (archDataWithoutInvolution A)) = MonoidHom.inr _ _ (star x) :=
    fun x => Prod.ext (star_one _) rfl
  refine ⟨⟨fun b _ _ => ?_, fun b _ _ => ?_⟩, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · exact d.twisted_proper_mod_twistedCentralizer b (c := ((rationalUnits (archDataWithoutInvolution A) b).1, 1)) (fun x => Prod.ext (by simp) (by simp; rfl))
      (fun t ht => ⟨t, ht, rfl⟩)
  · refine d.unitary_proper_mod_centralizer hιs (isClosed_eq ((hsH sa.2.1).mul continuous_id) continuous_const) (fun _ => Iff.rfl)
      (isCompact_Kinf A) b.1 (rationalUnitaryInclusion b) rfl (conj_mem_archimedeanUnitaryElements_mul A hd b.1 b.2) (fun u hu hc => ⟨rationalUnitaryInclusion ⟨u, hu⟩, ⟨⟨u, hu⟩, ?_, rfl⟩, rfl⟩)
    show (⟨u, hu⟩ : UnitarySubgroupOfUnits 𝔅) ∈ Subgroup.centralizer {b}
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.1 hc)
  · obtain ⟨F, hF, hFin⟩ := d.tw_fin (isCompact_Kinf A) {δ | IsRegularSemisimpleUnit (E := E) _ (twistedNorm₂ δ) ∧ A.EllI (twistedNorm₂ δ)}
      (fun δ hδ x => tw_n A hN hd δ hδ x) hQ
    refine (hF.image (Quotient.mk (twS 𝔅))).subset fun q ⟨h1', h2', x, hx⟩ => ?_
    obtain ⟨b, hb⟩ := hFin q.out ⟨h1', h2'⟩ ⟨x, hx⟩
    exact ⟨_, hb, (Quotient.sound (s := twS 𝔅) ⟨b, rfl⟩).symm.trans (Quotient.out_eq q)⟩
  · obtain ⟨F, hF, hFin⟩ := d.finite_unitary_conj_classes_meeting_compact hιs (isCompact_Kinf A) (fun β hβ x => conj_mem_archimedeanUnitaryElements_mul A hd β hβ x)
      (hQ.image continuous_subtype_val)
    let π : 𝔅ˣ → ConjClasses (UnitarySubgroupOfUnits 𝔅) := fun f => if h : star f * f = 1 then ConjClasses.mk ⟨f, h⟩ else ConjClasses.mk 1
    refine (hF.image π).subset fun q ⟨_, _, x, hx⟩ => ?_
    obtain ⟨u, hu, hF'⟩ := hFin q.out.1 q.out.2 ⟨x.1, x.2, ⟨_, hx, rfl⟩⟩
    have hf : star (u * q.out.1 * u⁻¹) * (u * q.out.1 * u⁻¹) = 1 :=
      (UnitarySubgroupOfUnits 𝔅).mul_mem ((UnitarySubgroupOfUnits 𝔅).mul_mem hu q.out.2) ((UnitarySubgroupOfUnits 𝔅).inv_mem hu)
    refine ⟨_, hF', ?_⟩
    simp only [π, dif_pos hf]
    conv_rhs => rw [← Quotient.out_eq q]
    refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨(⟨u, hu⟩ : UnitarySubgroupOfUnits 𝔅)⁻¹, Subtype.ext ?_⟩)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group

end UnitaryBaseChange.ConjugationProperness
end
end
