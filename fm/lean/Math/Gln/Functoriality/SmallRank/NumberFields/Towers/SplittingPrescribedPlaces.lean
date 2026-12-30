import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
def SatakeBaseChangeSplit : Prop := ∀ (n : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n))
  (π' : Cusp K' (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) (e : ℤ), Fd K → FieldTower₃ K K' → π.Unitary →
  π'.Unitary → IsWeakBaseChangeOf π π' → loc K P ≤ Gal K' → Sph π P → hp π' e P hP = hp π e P hP

theorem fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem gal_normal {K : Fld} (hK : Fd K) {g h : G} (hg : g ∈ Gal (kp K)) (hh : h ∈ Gal K) :
    g * h * g⁻¹ ∈ Gal K := by
  by_cases gk : g ∈ Gal K
  · exact mul_mem (mul_mem gk hh) (inv_mem gk)
  · have a : g * h ∉ Gal K := fun m => gk (by simpa using mul_mem m (inv_mem hh))
    have b : g⁻¹ ∉ Gal K := fun m => gk (by simpa using inv_mem m)
    have hle : Gal K ≤ Gal (kp K) := Gal_anti hK.1.le
    exact hK.1.two _ (mul_mem hg (hle hh)) _ (inv_mem hg) a b

theorem tower (hFl : K.Fl) (l : ℕ) [Fact l.Prime] {K : Fld} (hK : Fd K) (Q : Finset (Ideal Zb))
    (hQ : ∀ P ∈ Q, P.IsMaximal) : ∃ K', FieldTower₃ K K' ∧ Fd K' ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K' P) ∧ ∀ P ∈ Q, loc K P ≤ Gal K' := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have fF : FiniteDimensional ℚ (kp K) := fd_le hK.1.le
  let pr : Ideal Zb → ℕ := fun P => if h : P.IsMaximal then Classical.choose (@exists_prime_under P h) else 0
  have hpr : ∀ P, P.IsMaximal → (pr P).Prime ∧ ((pr P : ℕ) : Zb) ∈ P := fun P h => by
    simp only [pr, dif_pos h]; exact Classical.choose_spec (@exists_prime_under P h)
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ ((l : Zb) ∈ P ∨ P ∈ Q)}
  obtain ⟨T, -, hT, hTD, hcov⟩ := hFl.2.2.1 D (kp K) (insert l (Q.image pr)) ∅ fF
    (fun P ⟨hP, h⟩ => ⟨hP, fun hoff => by
      rcases h with h | h
      · exact hoff l (Finset.mem_insert_self _ _) (Fact.out) h
      · exact hoff (pr P) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)) (hpr P hP).1 (hpr P hP).2⟩)
    ⟨fun P h => absurd h (Finset.notMem_empty _), fun P h => absurd h (Finset.notMem_empty _)⟩
    (fun P h => absurd h (Finset.notMem_empty _))
  obtain ⟨K', hT', hK', -, -, hsp⟩ := hFl.1 K (kp K) T (fun _ => K) hK fF
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ hT
    (fun P _ => ⟨fK, fun g hg h hh => gal_normal hK hg.2 hh.2⟩)
  have key : ∀ P ∈ D, ∃ P₀ ∈ T, ∃ g ∈ Gal (kp K), P = g • P₀ := fun P hP => by
    have := hcov P hP
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P₀, h₀, g, hg, e⟩ := this
    exact ⟨P₀, h₀, g, hg, e⟩
  refine ⟨K', hT', hK', fun P hP hl => ?_, fun P hPQ x hx => ?_⟩
  · obtain ⟨P₀, h₀, g, hg, rfl⟩ := key P ⟨hP, .inl hl⟩
    exact (hsp P₀ h₀ g hg).1
  · obtain ⟨P₀, h₀, g, hg, rfl⟩ := key P ⟨hQ P hPQ, .inr hPQ⟩
    have hy : g⁻¹ * x * g ∈ loc K P₀ ⊓ Gal K := by
      have hxK := hx.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show (g⁻¹ * x * g) • P₀ = P₀
        have d : x • (g • P₀) = g • P₀ := hx.1
        rw [mul_smul, mul_smul, d, ← mul_smul, inv_mul_cancel, one_smul]
      · simpa using gal_normal hK (inv_mem hg) hxK
      · simpa using gal_normal hK (inv_mem hg) hxK
    have := ((hsp P₀ h₀ g hg).2 _).2 hy
    simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
    exact this.2

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem hom_gen {H : Subgroup G} {r : Rep n (Ol l)} (h : IsHom H r) : IsHom H (gen r) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]

theorem loc_eq {K K' : Fld} (h : K ≤ K') {P : Ideal Zb} (hs : loc K P ≤ Gal K') : loc K' P = loc K P :=
  le_antisymm (loc_anti h P) fun _ hx => ⟨hx.1, hs hx⟩

theorem frobeniusPolynomial_descend_of_local_le {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (h : K ≤ K') {P : Ideal Zb}
    (hP : P.IsMaximal) (hs : loc K P ≤ Gal K') {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {H : ℂ[X]}
    (hF : UnramifiedWithFrobeniusCharpoly ι K' P R H) : UnramifiedWithFrobeniusCharpoly ι K P R H := by
  refine ⟨fun g hg => hF.1 g ⟨hg.1, hs (LocalLiftingRing.B.mem_loc_of_mem_inertia hg)⟩, fun φ hφ => hF.2 φ ⟨hs (LocalLiftingRing.B.frob_loc inferInstance hP hφ), ?_⟩⟩
  have e := ke.residueCard_eq_of_decomposition_eq (inferInstance : FiniteDimensional ℚ K) (inferInstance : FiniteDimensional ℚ K') hP
    (loc_eq h hs).symm
  have h2 := hφ.2
  simp only [GaloisComparison.qq] at e
  rwa [e] at h2

theorem inertialType_descend_of_local_le {K K' : Fld} {P : Ideal Zb} (hs : loc K P ≤ Gal K') {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)}
    {X : Multiset (G → ℂ)} (h : InT ι K' P R X) : InT ι K P R X := by
  obtain ⟨χ, Y, h1, h2⟩ := h
  exact ⟨χ, Y, h1, fun g hg => h2 g ⟨hg.1, hs (LocalLiftingRing.B.mem_loc_of_mem_inertia hg)⟩⟩

theorem box_down {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (h : K ≤ K') {P : Ideal Zb}
    (hs : loc K P ≤ Gal K') {m b : ℕ} {R : Rep m (Ol l)} (hB : TameTaylorWilesSystems.Box m b K' P R) : TameTaylorWilesSystems.Box m b K P R := by
  have e := loc_eq h hs
  obtain ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, M, ⟨⟨-, h5, h6, h7⟩, h8⟩, h9⟩ := hB
  refine ⟨⟨⟨inferInstance, h1, h2, e ▸ h3⟩, fun j hj => ?_⟩, M, ⟨⟨inferInstance, h5, h6, e ▸ h7⟩, fun j hj => ?_⟩, h9⟩
  · have := h4 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this
  · have := h8 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem weight_zero_of_arithmeticProgression {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (h : HasArithmeticProgressionWeights π 1) : π.Wt 0 := fun τ =>
  ⟨fun _ _ _ => le_rfl, by rw [h τ]; exact (univ_map_eq 1 _ fun i => by simp [AutomorphicRepresentationsGL.rhoB]).symm⟩

theorem exists_baseChange_att_cmp (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) {K K' : Fld} [NumberField K] [NumberField K']
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P₁ : Ideal Zb} {R : Rep n (Ol l)} (hr : Rg π) (hs1 : Spl K P₁) (hc1 : IsSupercuspidalAt₂ π P₁)
    (hn1 : (l : Zb) ∉ P₁) (ha : IsAttachedIntegerExponent π ι (hf n) R) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (hT : FieldTower₃ K K')
    (hK' : Fd K') (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K' P)
    (hsp1 : loc K P₁ ≤ Gal K') : ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' ∧ Rg π' ∧
      IsAttachedIntegerExponent π' ι (hf n) R ∧ Cmp π' ι R := by
  have hpos : 0 < n := by have := hr.one; omega
  obtain ⟨π', hu', hbc⟩ := hBc n K K' π P₁ hpos hr.fd hT hr.conjSelfDual₂.1 hc1 hsp1
  have U := hUp n K K' π π' hr.fd hT hr.conjSelfDual₂.1 hu' hbc
  have hrg' := U.2.2.2.2.1 hr
  have ha' := ((hAt l n K ι π (hf n) R hpos hr.conjSelfDual₂.1 ha).1 K' π' (le_of_fieldTower₂ hT)).1 hbc
  have fK' : FiniteDimensional ℚ K' := hK'.1.fd
  refine ⟨π', hu', hbc, hrg', ha', (hAt l n K' ι π' (hf n) R hpos hu' ha').2.2.2.2.2.2.2 P₁ hrg'
    (.inr hell) rfl ((U.2.2.2.2.2.2 P₁).1 hs1) (((U.2.2.2.2.2.2 P₁).2.2.2.2.2.2.2.2 hsp1).2.1 hc1) hn1
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l K K' (gen R) fK' (le_of_fieldTower₂ hT) (hom_gen ha.1.1) hss)⟩

theorem cmp_at (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hSat : SatakeBaseChangeSplit) (hFl : K.Fl) {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P₁ : Ideal Zb} {R : Rep n (Ol l)} (hr : Rg π) (hs1 : Spl K P₁)
    (hc1 : IsSupercuspidalAt₂ π P₁) (hn1 : (l : Zb) ∉ P₁) (ha : IsAttachedIntegerExponent π ι (hf n) R) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    (P : Ideal Zb) (hP : P.IsMaximal) (hO : HasOtherSupercuspidalPlace l π P) :
    ((l : Zb) ∉ P → (Sph π P → UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP)) ∧ ∀ X, IsUnlinkedPrincipalSeries π P X → InT ι K P R X) ∧
    ((l : Zb) ∈ P → π.Wt 0 → Sph π P → TameTaylorWilesSystems.Box n (n - 1) K P R) := by
  obtain ⟨P', sp', sc', n', far'⟩ := hO
  have hP₁ : P₁.IsMaximal := hc1.1
  have hP' : P'.IsMaximal := sc'.1
  obtain ⟨K', hT, hK', hell, hsp⟩ := tower hFl l hr.fd {P, P₁, P'} (by simp [hP, hP₁, hP'])
  have : NumberField K' := nf hK'
  have fK : FiniteDimensional ℚ K := hr.fd.1.fd
  have fK' : FiniteDimensional ℚ K' := hK'.1.fd
  have hle := le_of_fieldTower₂ hT
  obtain ⟨π', hu', hbc, hrg', -, hcmp'⟩ := exists_baseChange_att_cmp hAt hUp hBc hr hs1 hc1 hn1 ha hss hT hK' hell
    (hsp P₁ (by simp))
  have U := hUp n K K' π π' hr.fd hT hr.conjSelfDual₂.1 hu' hbc
  have sP := hsp P (by simp)
  have sP' := hsp P' (by simp)
  have C := hcmp'.2 P hP ⟨P', (U.2.2.2.2.2.2 P').1 sp', ((U.2.2.2.2.2.2 P').2.2.2.2.2.2.2.2 sP').2.1 sc', n', far'⟩
  refine ⟨fun hl => ⟨fun hsph => ?_, fun X hX => inertialType_descend_of_local_le sP ((C.1 hl).2 X ((U.2.2.2.2.2.2 P).2.2.2.1 X hX))⟩,
    fun hl hw hsph => box_down hle sP (C.2 hl (weight_zero_of_arithmeticProgression ((U.2.2.2.2.2.1 1).1 (fun τ => infinitesimalCharacter_of_weight_zero hw τ)))
      ((U.2.2.2.2.2.2 P).2.1 hsph))⟩
  have f' := (C.1 hl).1 ((U.2.2.2.2.2.2 P).2.1 hsph)
  rw [hSat n K K' π π' P hP (hf n) hr.fd hT hr.conjSelfDual₂.1 hu' hbc sP hsph] at f'
  exact frobeniusPolynomial_descend_of_local_le hle hP sP f'

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem gen_one {H : Subgroup G} {R : Rep n (Ol l)} (h : IsHom H R) : gen R 1 = 1 := by
  have e := hom_gen h 1 (one_mem H) 1 (one_mem H)
  rw [one_mul] at e
  exact (mul_eq_left.1 e.symm)

theorem tr_conj {H : Subgroup G} {R : Rep n (Ol l)} (h : IsHom H R) {x g : G} (hx : x ∈ H) (hg : g ∈ H) :
    (gen R (x * g * x⁻¹)).val.trace = (gen R g).val.trace := by
  have hg' := hom_gen h
  rw [hg' _ (mul_mem hx hg) _ (inv_mem hx), hg' _ hx _ hg, Units.val_mul, Units.val_mul,
    Matrix.trace_mul_cycle, ← Units.val_mul, ← hg' _ (inv_mem hx) _ hx, inv_mul_cancel, gen_one h,
    Units.val_one, one_mul]

theorem pol_of (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hFl : K.Fl) (hCh : Chebotarev) {K : Fld}
    [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P₁ : Ideal Zb} {R : Rep n (Ol l)} (hr : Rg π)
    (hs1 : Spl K P₁) (hc1 : IsSupercuspidalAt₂ π P₁) (hn1 : (l : Zb) ∉ P₁) (ha : IsAttachedIntegerExponent π ι (hf n) R)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) : Pol (kp K) K (eps l) (gen R) := by
  obtain ⟨c, hc⟩ := conj_ex
  have cK := conj_mem (K := K) hc
  have cn := hr.fd.1.cx c hc
  have fK : FiniteDimensional ℚ K := hr.fd.1.fd
  have hP₁ : P₁.IsMaximal := hc1.1
  have key : ∀ g ∈ Gal K, eps l g ^ (n - 1) * (gen R (c * g * c⁻¹)).val.trace = (gen R g⁻¹).val.trace := by
    intro g hg
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob hCh fK
      (f := fun g => eps l g ^ (n - 1) * (gen R (c * g * c⁻¹)).val.trace) (f' := fun g => (gen R g⁻¹).val.trace)
      (((GaloisComparison.eps_cont l).continuousOn.pow _).mul (continuous_id.matrix_trace.comp_continuousOn
        (ha.1.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
          fun g hg => gal_normal hr.fd cK hg)))
      (continuous_id.matrix_trace.comp_continuousOn (ha.1.2.comp continuous_inv.continuousOn
        fun g hg => inv_mem hg))
      ⟨∅, fun P hP _ φ hφ => ?_⟩ hg
    obtain ⟨K', hT, hK', hell, hsp⟩ := tower hFl l hr.fd {P, P₁} (by simp [hP, hP₁])
    have : NumberField K' := nf hK'
    obtain ⟨π', -, -, -, -, hcmp'⟩ := exists_baseChange_att_cmp hAt hUp hBc hr hs1 hc1 hn1 ha hss hT hK' hell
      (hsp P₁ (by simp))
    have hφ' : φ ∈ Gal K' := hsp P (by simp) (LocalLiftingRing.B.frob_loc fK hP hφ)
    exact hcmp'.1 c (conj_mem hc) (hK'.1.cx c hc) φ⁻¹ (inv_mem hφ')
  intro s hs sn g hg
  have hh : c⁻¹ * s ∈ Gal K := hr.fd.1.two _ (inv_mem cK) _ hs (fun m => cn (by simpa using inv_mem m)) sn
  have e1 : s * g * s⁻¹ = c * ((c⁻¹ * s) * g * (c⁻¹ * s)⁻¹) * c⁻¹ := by group
  have e2 : eps l ((c⁻¹ * s) * g * (c⁻¹ * s)⁻¹) = eps l g := by
    rw [GaloisComparison.eps_mul, GaloisComparison.eps_mul, mul_comm, ← mul_assoc, ← GaloisComparison.eps_mul, inv_mul_cancel, GaloisComparison.eps_one, one_mul]
  have := key _ (gal_normal hr.fd (Gal_anti hr.fd.1.le hh) hg)
  rw [e2, ← e1, show ((c⁻¹ * s) * g * (c⁻¹ * s)⁻¹)⁻¹ = (c⁻¹ * s) * g⁻¹ * (c⁻¹ * s)⁻¹ by group,
    tr_conj ha.1.1 hh (inv_mem hg)] at this
  exact this

theorem compatible_of_isAttached_of_semisimple (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hSat : SatakeBaseChangeSplit) (hFl : K.Fl) (hCh : Chebotarev)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P₁ : Ideal Zb} (hr : Rg π)
    (hs1 : Spl K P₁) (hc1 : IsSupercuspidalAt₂ π P₁) (hn1 : (l : Zb) ∉ P₁) (R : Rep n (Ol l)) (ha : IsAttachedIntegerExponent π ι (hf n) R)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) : Cmp π ι R :=
  ⟨pol_of hAt hUp hBc hFl hCh hr hs1 hc1 hn1 ha hss,
    fun P hP hO => cmp_at hAt hUp hBc hSat hFl hr hs1 hc1 hn1 ha hss P hP hO⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem schur {H : Subgroup G} {r : Rep n (Ql l)} (hi : Irr H r) {M : Matrix (Fin n) (Fin n) (Ql l)}
    (hM : ∀ h ∈ H, M * (r h).val = (r h).val * M) : ∃ μ : Ql l, M = μ • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨μ, ?_⟩
  let V := Module.End.eigenspace (Matrix.toLin' M) μ
  have inv : ∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V := fun h hh v hv => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM h hh, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hi V inv with h | h
  · exact absurd h hμ
  · ext i j
    have hv : Pi.single j 1 ∈ V := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    have := congrFun hv i
    simp only [Matrix.mulVec_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul, MulOpposite.op_one,
      one_smul, Matrix.col_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem central {μ : Ql l} {Z : GL (Fin n) (Ql l)} (hZ : Z.val = μ • 1) (g : GL (Fin n) (Ql l)) :
    Z * g = g * Z := Units.ext (by simp [hZ])

theorem schur_gl {H : Subgroup G} {r : Rep n (Ql l)} (hi : Irr H r) {Z : GL (Fin n) (Ql l)}
    (hZ : ∀ h ∈ H, Z * r h = r h * Z) : ∃ μ : Ql l, Z.val = μ • 1 :=
  schur hi fun h hh => by rw [← Units.val_mul, hZ h hh, Units.val_mul]

theorem glue {A B C : Subgroup G} {r r' : Rep n (Ql l)} (hC : C ≤ A ⊓ B) (hi : Irr C r) (hA : Iso A r r')
    (hB : Iso B r r') : ∃ X : GL (Fin n) (Ql l), (∀ a ∈ A, r' a = X * r a * X⁻¹) ∧
      ∀ b ∈ B, r' b = X * r b * X⁻¹ := by
  obtain ⟨XA, hXA⟩ := hA
  obtain ⟨XB, hXB⟩ := hB
  obtain ⟨μ, hμ⟩ := schur_gl hi (Z := XB⁻¹ * XA) fun c hc => by
    have e : XA * r c * XA⁻¹ = XB * r c * XB⁻¹ := by
      rw [← hXA c (hC hc).1, ← hXB c (hC hc).2]
    rw [show XB⁻¹ * XA * r c = XB⁻¹ * (XA * r c * XA⁻¹) * XA by group, e]; group
  refine ⟨XA, hXA, fun b hb => ?_⟩
  have hc := central hμ (r b)
  set Z := XB⁻¹ * XA with hZdef
  have eA : XA = XB * Z := by rw [hZdef]; group
  rw [hXB b hb, eA, mul_assoc XB Z, hc]
  group

def sgnTw (H : Subgroup G) (r : Rep n (Ql l)) : Rep n (Ql l) := fun g => if g ∈ H then r g else -r g

theorem conj_hom {H H' : Subgroup G} (hle : H' ≤ H) {t : G} (ht : t ∈ H) (hn : ∀ g ∈ H', t * g * t⁻¹ ∈ H')
    {r : Rep n (Ql l)} (hr : IsHom H r) {h : G} (hh : h ∈ H') : r t * r h = r (t * h * t⁻¹) * r t := by
  rw [← hr t ht h (hle hh), ← hr _ (hle (hn h hh)) t ht]; congr 1; group

theorem sgn {H₂ H₁₂ : Subgroup G} (hle : H₁₂ ≤ H₂) {t : G} (ht : t ∈ H₂)
    (hcos : ∀ g ∈ H₂, g ∉ H₁₂ → t⁻¹ * g ∈ H₁₂) (hnorm : ∀ g ∈ H₁₂, t * g * t⁻¹ ∈ H₁₂) (ht2 : t * t ∈ H₁₂)
    {r r₂ : Rep n (Ql l)} (hr : IsHom H₂ r) (hr₂ : IsHom H₂ r₂) (hi : Irr H₁₂ r) (hiso : Iso H₁₂ r r₂) :
    Iso H₂ r r₂ ∨ Iso H₂ (sgnTw H₁₂ r) r₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl ⟨1, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨X, hX⟩ := hiso
  set Y := (r₂ t)⁻¹ * X * r t with hYdef
  have hY : ∀ h ∈ H₁₂, Y * r h = r₂ h * Y := fun h hh => by
    have c1 := conj_hom hle ht hnorm hr hh
    have c2 := conj_hom hle ht hnorm hr₂ hh
    have x1 := hX _ (hnorm h hh)
    rw [hYdef, mul_assoc, c1, ← mul_assoc, show (r₂ t)⁻¹ * X * r (t * h * t⁻¹) =
      (r₂ t)⁻¹ * (X * r (t * h * t⁻¹) * X⁻¹) * X by group, ← x1,
      show (r₂ t)⁻¹ * r₂ (t * h * t⁻¹) = r₂ h * (r₂ t)⁻¹ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, c2]; group]
    group
  obtain ⟨μ, hμ⟩ := schur_gl hi (Z := X⁻¹ * Y) fun h hh => by
    rw [mul_assoc, hY h hh, hX h hh]; group
  set Z := X⁻¹ * Y with hZdef
  clear_value Z Y
  have cZ : ∀ g, Commute Z g := fun g => central hμ g
  have c := ((cZ (r t)).inv_left).eq
  have e1' : r₂ t = X * r t * Z⁻¹ * X⁻¹ := by rw [hZdef, hYdef]; group
  have e1 : r₂ t = X * (Z⁻¹ * r t) * X⁻¹ := by
    rw [e1', show X * r t * Z⁻¹ * X⁻¹ = X * (r t * Z⁻¹) * X⁻¹ by group, ← c]
  have e2 : Z * Z = 1 := by
    have a := hr₂ t ht t ht
    rw [hX _ ht2, hr t ht t ht, e1] at a
    have a' : X * (r t * r t) * X⁻¹ = X * (Z⁻¹ * r t * (Z⁻¹ * r t)) * X⁻¹ := by rw [a]; group
    have b := mul_left_cancel (mul_right_cancel a')
    have d : r t * r t = Z⁻¹ * Z⁻¹ * (r t * r t) := calc
      r t * r t = Z⁻¹ * r t * (Z⁻¹ * r t) := b
      _ = Z⁻¹ * (r t * Z⁻¹) * r t := by group
      _ = Z⁻¹ * (Z⁻¹ * r t) * r t := by rw [c]
      _ = Z⁻¹ * Z⁻¹ * (r t * r t) := by group
    have e := mul_eq_right.1 d.symm
    rw [← inv_inj, mul_inv_rev, e, inv_one]
  have hμ2 : μ * μ = 1 := by
    have := congrArg (fun x : GL (Fin n) (Ql l) => x.val ⟨0, hn⟩ ⟨0, hn⟩) e2
    simp only [Units.val_mul, hμ, Units.val_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this
  rcases mul_self_eq_one_iff.1 hμ2 with h1 | h1
  · have Z1 : Z = 1 := Units.ext (by rw [hμ, h1, one_smul, Units.val_one])
    refine .inl ⟨X, fun g hg => ?_⟩
    by_cases hg' : g ∈ H₁₂
    · exact hX g hg'
    · have hg2 := hcos g hg hg'
      have eg : g = t * (t⁻¹ * g) := by group
      rw [eg, hr₂ t ht _ (hle hg2), hr t ht _ (hle hg2), e1, Z1, hX _ hg2]
      group
  · have Z1 : Z⁻¹ = -1 := by
      have : Z = -1 := Units.ext (by rw [hμ, h1, neg_smul, one_smul, Units.val_neg, Units.val_one])
      rw [this]; simp
    refine .inr ⟨X, fun g hg => ?_⟩
    by_cases hg' : g ∈ H₁₂
    · simp only [sgnTw, if_pos hg']; exact hX g hg'
    · simp only [sgnTw, if_neg hg']
      have hg2 := hcos g hg hg'
      have eg : g = t * (t⁻¹ * g) := by group
      have a1 : r₂ g = r₂ t * r₂ (t⁻¹ * g) := by rw [← hr₂ t ht _ (hle hg2), ← eg]
      have a2 : r g = r t * r (t⁻¹ * g) := by rw [← hr t ht _ (hle hg2), ← eg]
      rw [a1, a2, e1, Z1, hX _ hg2]
      simp only [neg_mul, one_mul, mul_neg]
      group

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

def indexTwoExtensionRep (H₁ : Subgroup G) (s : G) (Y : GL (Fin n) (Ql l)) (r₁ : Rep n (Ql l)) : Rep n (Ql l) :=
  fun g => if g ∈ H₁ then r₁ g else Y * r₁ (s⁻¹ * g)

def IsIndexTwoExtension (H₁ : Subgroup G) (s : G) (Y : GL (Fin n) (Ql l)) (r₁ : Rep n (Ql l)) : Prop :=
  (∀ g ∈ H₁, Y * r₁ g * Y⁻¹ = r₁ (s * g * s⁻¹)) ∧ Y * Y = r₁ (s * s)

theorem isIndexTwoExtension_neg {H₁ : Subgroup G} {s : G} {Y : GL (Fin n) (Ql l)} {r₁ : Rep n (Ql l)}
    (h : IsIndexTwoExtension H₁ s Y r₁) : IsIndexTwoExtension H₁ s (-Y) r₁ :=
  ⟨fun g hg => by rw [← h.1 g hg]; simp, by rw [neg_mul_neg, h.2]⟩

section
variable {H H₁ : Subgroup G} {s : G} (hle : H₁ ≤ H) (hs : s ∈ H) (hsn : s ∉ H₁)
  (hcos : ∀ g ∈ H, g ∉ H₁ → s⁻¹ * g ∈ H₁) (hnorm : ∀ g ∈ H₁, s * g * s⁻¹ ∈ H₁)
  (hnorm' : ∀ g ∈ H₁, s⁻¹ * g * s ∈ H₁) (hs2 : s * s ∈ H₁) {r₁ : Rep n (Ql l)} (hr : IsHom H₁ r₁)
include hle hs hsn hcos hnorm hnorm' hs2 hr

theorem indexTwoExtensionRep_isHom {Y : GL (Fin n) (Ql l)} (hY : IsIndexTwoExtension H₁ s Y r₁) : IsHom H (indexTwoExtensionRep H₁ s Y r₁) := by
  have com : ∀ g ∈ H₁, r₁ g * Y = Y * r₁ (s⁻¹ * g * s) := fun g hg => by
    have := hY.1 _ (hnorm' g hg)
    rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at this
    rw [← this]; group
  intro a ha b hb
  simp only [indexTwoExtensionRep]
  by_cases ha1 : a ∈ H₁ <;> by_cases hb1 : b ∈ H₁
  · rw [if_pos (mul_mem ha1 hb1), if_pos ha1, if_pos hb1, hr a ha1 b hb1]
  · have hab : a * b ∉ H₁ := fun m => hb1 (by simpa using mul_mem (inv_mem ha1) m)
    have hb2 := hcos b hb hb1
    rw [if_neg hab, if_pos ha1, if_neg hb1, show r₁ a * (Y * r₁ (s⁻¹ * b)) = (r₁ a * Y) * r₁ (s⁻¹ * b) from
      (mul_assoc _ _ _).symm, com a ha1, mul_assoc, ← hr _ (hnorm' a ha1) _ hb2,
      show s⁻¹ * a * s * (s⁻¹ * b) = s⁻¹ * (a * b) by group]
  · have hab : a * b ∉ H₁ := fun m => ha1 (by simpa using mul_mem m (inv_mem hb1))
    have ha2 := hcos a ha ha1
    rw [if_neg hab, if_neg ha1, if_pos hb1, mul_assoc Y, ← hr _ ha2 _ hb1,
      show s⁻¹ * a * b = s⁻¹ * (a * b) by group]
  · have ha2 := hcos a ha ha1
    have hb2 := hcos b hb hb1
    have hab : a * b ∈ H₁ := by
      have := mul_mem (mul_mem (hnorm _ ha2) hs2) hb2
      rwa [show s * (s⁻¹ * a) * s⁻¹ * (s * s) * (s⁻¹ * b) = a * b by group] at this
    rw [if_pos hab, if_neg ha1, if_neg hb1, show Y * r₁ (s⁻¹ * a) * (Y * r₁ (s⁻¹ * b)) =
      Y * (r₁ (s⁻¹ * a) * Y) * r₁ (s⁻¹ * b) by group, com _ ha2,
      show Y * (Y * r₁ (s⁻¹ * (s⁻¹ * a) * s)) * r₁ (s⁻¹ * b) = (Y * Y) * r₁ (s⁻¹ * (s⁻¹ * a) * s) * r₁ (s⁻¹ * b)
        by group, hY.2, ← hr _ hs2 _ (hnorm' _ ha2), ← hr _ (mul_mem hs2 (hnorm' _ ha2)) _ hb2]
    rw [show s * s * (s⁻¹ * (s⁻¹ * a) * s) * (s⁻¹ * b) = a * b by group]

theorem isIndexTwoExtension_ex (hi : Irr H₁ r₁) {X : GL (Fin n) (Ql l)}
    (hX : ∀ g ∈ H₁, r₁ (s * g * s⁻¹) = X * r₁ g * X⁻¹) : ∃ Y, IsIndexTwoExtension H₁ s Y r₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hX' : ∀ g ∈ H₁, X * r₁ g = r₁ (s * g * s⁻¹) * X := fun g hg => by rw [hX g hg]; group
  obtain ⟨μ, hμ⟩ := schur_gl hi (Z := (r₁ (s * s))⁻¹ * (X * X)) fun g hg => by
    have g1 := hnorm g hg
    have w1 : X * X * r₁ g = r₁ (s * (s * g * s⁻¹) * s⁻¹) * (X * X) := by
      rw [mul_assoc, hX' g hg, ← mul_assoc, hX' _ g1]; group
    have w2 : r₁ (s * s) * r₁ g = r₁ (s * (s * g * s⁻¹) * s⁻¹) * r₁ (s * s) := by
      rw [← hr _ hs2 _ hg, ← hr _ (hnorm _ g1) _ hs2]; congr 1; group
    set W := r₁ (s * (s * g * s⁻¹) * s⁻¹)
    set S2 := r₁ (s * s)
    clear_value W S2
    have e3 : S2⁻¹ * W = r₁ g * S2⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, w2]; group
    calc S2⁻¹ * (X * X) * r₁ g = S2⁻¹ * (X * X * r₁ g) := by group
      _ = (S2⁻¹ * W) * (X * X) := by rw [w1]; group
      _ = r₁ g * (S2⁻¹ * (X * X)) := by rw [e3]; group
  have hμ0 : μ ≠ 0 := fun h0 => by
    set M := (r₁ (s * s))⁻¹ * (X * X)
    have := congrArg (fun x : GL (Fin n) (Ql l) => x.val ⟨0, hn⟩ ⟨0, hn⟩) (mul_inv_cancel M)
    simp only [Units.val_mul, hμ, h0, zero_smul, Matrix.zero_mul, Units.val_one, Matrix.zero_apply,
      Matrix.one_apply_eq] at this
    exact zero_ne_one this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hν0 : ν ≠ 0 := fun h0 => hμ0 (by rw [← hν, h0]; norm_num)
  let C : GL (Fin n) (Ql l) := ⟨ν⁻¹ • 1, ν • 1, by simp [smul_smul, inv_mul_cancel₀ hν0, mul_inv_cancel₀ hν0],
    by simp [smul_smul, mul_inv_cancel₀ hν0, inv_mul_cancel₀ hν0]⟩
  have cC : ∀ g, Commute C g := fun g => central (μ := ν⁻¹) rfl g
  refine ⟨X * C, fun g hg => ?_, ?_⟩
  · rw [hX g hg, mul_inv_rev, show X * C * r₁ g * (C⁻¹ * X⁻¹) = X * (C * r₁ g) * C⁻¹ * X⁻¹ by group,
      (cC _).eq]
    group
  · have e : (r₁ (s * s))⁻¹ * (X * X) * C * C = 1 := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hμ, Units.val_one]
      show μ • (1 : Matrix (Fin n) (Fin n) (Ql l)) * (ν⁻¹ • 1) * (ν⁻¹ • 1) = 1
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        smul_smul, ← hν]
      field_simp
      simp)
    calc X * C * (X * C) = X * (C * X) * C := by group
      _ = X * (X * C) * C := by rw [(cC X).eq]
      _ = r₁ (s * s) * ((r₁ (s * s))⁻¹ * (X * X) * C * C) := by group
      _ = r₁ (s * s) := by rw [e, mul_one]

theorem indexTwoExtensionRep_continuousOn (ho : IsOpen (H₁ : Set G)) (hc : ContinuousOn (fun g => (r₁ g).val) H₁)
    (Y : GL (Fin n) (Ql l)) : ContinuousOn (fun g => (indexTwoExtensionRep H₁ s Y r₁ g).val) H := by
  intro g hg
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hg1 : g ∈ H₁
  · refine ((hc g hg1).continuousAt (ho.mem_nhds hg1)).congr ?_
    filter_upwards [ho.mem_nhds hg1] with x hx
    simp only [indexTwoExtensionRep, if_pos (show x ∈ H₁ from hx)]
  · have hg2 := hcos g hg hg1
    have hU : IsOpen ((fun x => s⁻¹ * x) ⁻¹' (H₁ : Set G)) := ho.preimage (continuous_const.mul continuous_id)
    have hcomp : ContinuousAt (fun x => (r₁ (s⁻¹ * x)).val) g :=
      ((hc _ hg2).continuousAt (ho.mem_nhds hg2)).comp (continuous_const.mul continuous_id).continuousAt
    refine ((continuousAt_const (y := Y.val)).mul hcomp).congr ?_
    filter_upwards [hU.mem_nhds hg2] with x hx
    have hx1 : x ∉ H₁ := fun m => hsn (by
      have := mul_mem m (inv_mem hx)
      simpa using this)
    simp [indexTwoExtensionRep, hx1]

end

end hu
end PolarisedDeformation
end
end
