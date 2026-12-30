import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section ss
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {E H : Type} [Field E] [Group H] {n : ℕ}

def dotProductForm (n : ℕ) (E : Type) [Field E] : LinearMap.BilinForm E (Fin n → E) := Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) E)

lemma dotProductForm_apply (v w : Fin n → E) : dotProductForm n E v w = v ⬝ᵥ w := by
  simp [dotProductForm, Matrix.toBilin'_apply']

lemma dotProductForm_nondegenerate : (dotProductForm n E).Nondegenerate := by
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma dotProductForm_isRefl : (dotProductForm n E).IsRefl := fun v w h => by
  rw [dotProductForm_apply] at h ⊢; rwa [dotProduct_comm]

lemma mem_orth {U : Submodule E (Fin n → E)} {v : Fin n → E} :
    v ∈ (dotProductForm n E).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ v = 0 := by
  simp [LinearMap.BilinForm.mem_orthogonal_iff, dotProductForm_apply]

theorem semisimple_dual_of_semisimple {ρ ρ' : H →* WeilDeligneTheory.Mat n E} (hd : ∀ g, ρ' g = (ρ g⁻¹)ᵀ) (h : IsSemisimpleMatrixRep ρ) : IsSemisimpleMatrixRep ρ' := fun U hU => by
  have hd' : ∀ g, ρ' g⁻¹ = (ρ g)ᵀ := fun g => by rw [hd, inv_inv]
  obtain ⟨W, hW, c⟩ := h ((dotProductForm n E).orthogonal U) fun g v hv => mem_orth.2 fun u hu => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hd']
    exact mem_orth.1 hv _ (hU _ _ hu)
  refine ⟨(dotProductForm n E).orthogonal W, fun g v hv => mem_orth.2 fun w hw => ?_, ?_⟩
  · rw [hd, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact mem_orth.1 hv _ (hW _ _ hw)
  · have oo : ∀ V : Submodule E (Fin n → E), (dotProductForm n E).orthogonal ((dotProductForm n E).orthogonal V) = V := fun V =>
      LinearMap.BilinForm.orthogonal_orthogonal dotProductForm_nondegenerate dotProductForm_isRefl V
    have fr : ∀ V : Submodule E (Fin n → E), Module.finrank E ((dotProductForm n E).orthogonal V) + Module.finrank E V
        = Module.finrank E (Fin n → E) := fun V => by
      have := LinearMap.BilinForm.finrank_orthogonal (B := dotProductForm n E) dotProductForm_nondegenerate V
      have le := Submodule.finrank_le V
      omega
    have dis : Disjoint U ((dotProductForm n E).orthogonal W) := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 : x ∈ (dotProductForm n E).orthogonal (((dotProductForm n E).orthogonal U) ⊔ W) := mem_orth.2 fun u hu => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
        rw [add_dotProduct, mem_orth.1 hx' b hb, add_zero, dotProduct_comm]
        exact mem_orth.1 ha x hx
      rw [c.sup_eq_top] at h1
      exact dotProduct_eq_zero_iff.1 fun u => by rw [dotProduct_comm]; exact mem_orth.1 h1 u trivial
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 dis
    have a1 := fr U
    have a2 := fr W
    have a3 := Submodule.finrank_add_eq_of_isCompl c
    omega
end ss

section rep
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {l n : ℕ} [Fact l.Prime]

lemma cyclotomicChar_eq_one_of_mem_inertia₂ {P : Ideal Zb} (hP : P.IsMaximal) (h : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : eps l g = 1 := by
  have := hP
  rw [WeilDeligneTheory.eps_eq, WeilDeligneTheory.epsH_eq_one_of_mem_inertia h hg]; simp

lemma eps_ne' (g : G) : eps l g ≠ 0 := by
  rw [WeilDeligneTheory.eps_eq]; exact ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g).isUnit.map (WeilDeligneTheory.iQ l)).ne_zero
lemma eps_mul'' (g h : G) : eps l (g * h) = eps l g * eps l h := by simp [WeilDeligneTheory.eps_eq]
lemma eps_one' : eps l 1 = 1 := by simp [WeilDeligneTheory.eps_eq]

lemma gen_hom {H : Subgroup G} {R : Rep n (Ol l)} (h : IsHom H R) : IsHom H (gen R) := fun a ha b hb => by
  simp only [gen]; rw [h a ha b hb, map_mul]

theorem dual_conj {K : Fld} (hK : CM (kp K) K) {R : Rep n (Ol l)} (hR : IsHom (Gal K) R)
    (hp : Pol (kp K) K (eps l) (gen R)) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) {s : G} (h1 : s ∈ Gal (kp K))
    (h2 : s ∉ Gal K) : ∃ X : GL (Fin n) (Ql l), ∀ x ∈ Gal K, eps l x = 1 →
      X.val * (gen R (s * x * s⁻¹)).val = (gen R x⁻¹).valᵀ * X.val := by
  have hg := gen_hom hR
  have cj : ∀ x ∈ Gal K, s * x * s⁻¹ ∈ Gal K := fun x hx => mh1.conj_mem_gal_of_cm_kp hK h1 hx
  have cj' : ∀ x ∈ Gal K, s⁻¹ * x * s ∈ Gal K := fun x hx => by
    simpa using mh1.conj_mem_gal_of_cm_kp hK (inv_mem h1) hx
  let ρ0 : Gal K →* WeilDeligneTheory.Mat n (Ql l) := toH hg
  have v0 : ∀ g : Gal K, ρ0 g = (gen R g).val := fun g => rfl
  let ρd : Gal K →* WeilDeligneTheory.Mat n (Ql l) :=
    { toFun := fun g => (ρ0 g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.transpose_mul] }
  let ρ1 : Gal K →* WeilDeligneTheory.Mat n (Ql l) :=
    { toFun := fun g => eps l g ^ (n - 1) • (gen R (s * g * s⁻¹)).val
      map_one' := by
        have e1 : gen R (s * (1 : G) * s⁻¹) = 1 := by
          have := hg 1 (one_mem _) 1 (one_mem _)
          simpa using this
        simp only [OneMemClass.coe_one]
        rw [e1, eps_one']; simp
      map_mul' := fun a b => by
        have e : s * (a * b : G) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
        simp only [Subgroup.coe_mul]
        rw [e, hg _ (cj _ a.2) _ (cj _ b.2), eps_mul'', Units.val_mul, mul_pow, smul_mul_smul_comm] }
  have v1 : ∀ g : Gal K, ρ1 g = eps l g ^ (n - 1) • (gen R (s * g * s⁻¹)).val := fun g => rfl
  have s0 : IsSemisimpleMatrixRep ρ0 := fun U hU => (hs U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩
  have s1 : IsSemisimpleMatrixRep ρ1 := fun U hU => by
    have st : ∀ g ∈ Gal K, ∀ v ∈ U, (gen R g).val *ᵥ v ∈ U := fun g hg v hv => by
      have := hU ⟨s⁻¹ * g * s, cj' g hg⟩ v hv
      rw [v1] at this
      simp only [Matrix.smul_mulVec] at this
      have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
      rw [e] at this
      have c0 : eps l (s⁻¹ * g * s) ^ (n - 1) ≠ 0 := pow_ne_zero _ (eps_ne' _)
      exact (Submodule.smul_mem_iff U c0).1 this
    obtain ⟨W, w, c⟩ := hs U st
    refine ⟨W, fun g v hv => ?_, c⟩
    rw [v1]
    simp only [Matrix.smul_mulVec]
    exact W.smul_mem _ (w _ (cj _ g.2) v hv)
  have sd : IsSemisimpleMatrixRep ρd := semisimple_dual_of_semisimple (ρ := ρ0) (fun g => rfl) s0
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ s1 sd (funext fun g => by
    show (ρ1 g).trace = (ρd g).trace
    rw [v1, Matrix.trace_smul, smul_eq_mul]
    exact (hp s h1 h2 g g.2).trans (Matrix.trace_transpose _).symm)
  refine ⟨X, fun x hx he => ?_⟩
  have := hX ⟨x, hx⟩
  rw [v1] at this
  simpa [he, ρd, v0] using this

def trG {A : Type} [CommRing A] (Y : GL (Fin n) A) : GL (Fin n) A :=
  ⟨(Y⁻¹).valᵀ, Y.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem move_in {K : Fld} {R : Rep n (Ol l)} (hR : IsHom (Gal K) R) {P : Ideal Zb} {g : G} (hg : g ∈ Gal K)
    {Y : GL (Fin n) (Ql l)} {D : G → Matrix (Fin n) (Fin n) (Ql l)}
    (hY : ∀ y ∈ Ine P ⊓ Gal K, (Y * gen R y * Y⁻¹).val = D y) :
    ∃ Y' : GL (Fin n) (Ql l), ∀ x ∈ Ine (g • P) ⊓ Gal K, (Y' * gen R x * Y'⁻¹).val = D (g⁻¹ * x * g) := by
  refine ⟨Y * (gen R g)⁻¹, fun x hx => ?_⟩
  have hy : g⁻¹ * x * g ∈ Ine P ⊓ Gal K :=
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hx.1, mul_mem (mul_mem (inv_mem hg) hx.2) hg⟩
  rw [← hY _ hy]
  have e := gen_hom hR _ hg _ hy.2
  have e2 := gen_hom hR _ hx.2 _ hg
  have e3 : g * (g⁻¹ * x * g) = x * g := by group
  rw [e3, e2] at e
  have e4 : (gen R g)⁻¹ * gen R x * gen R g = gen R (g⁻¹ * x * g) := by
    rw [mul_assoc, e, inv_mul_cancel_left]
  rw [← e4]; congr 1; group

theorem move_out {K : Fld} (hK : CM (kp K) K) {R : Rep n (Ol l)} (hR : IsHom (Gal K) R)
    (hp : Pol (kp K) K (eps l) (gen R)) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) {g : G} (h1 : g ∈ Gal (kp K)) (h2 : g ∉ Gal K)
    {Y : GL (Fin n) (Ql l)} {D : G → Matrix (Fin n) (Fin n) (Ql l)}
    (hY : ∀ y ∈ Ine P ⊓ Gal K, (Y * gen R y * Y⁻¹).val = D y) :
    ∃ Y' : GL (Fin n) (Ql l), ∀ x ∈ Ine (g • P) ⊓ Gal K,
      (Y' * gen R x * Y'⁻¹).val = (D (g⁻¹ * x⁻¹ * g))ᵀ := by
  obtain ⟨X, hX⟩ := dual_conj hK hR hp hs h1 h2
  refine ⟨trG Y * X, fun x hx => ?_⟩
  have cj' : g⁻¹ * x * g ∈ Gal K := by simpa using mh1.conj_mem_gal_of_cm_kp hK (inv_mem h1) hx.2
  have hy : g⁻¹ * x * g ∈ Ine P ⊓ Gal K := Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hx.1, cj'⟩
  have hyi : g⁻¹ * x⁻¹ * g ∈ Ine P ⊓ Gal K := by
    have := inv_mem hy
    simpa [mul_assoc] using this
  have e0 := hX _ cj' (cyclotomicChar_eq_one_of_mem_inertia₂ hP hl hy.1)
  have e1 : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  have e2 : (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g := by group
  rw [e1, e2] at e0
  have hXX : X.val * X⁻¹.val = 1 := Units.mul_inv X
  have e3 : ((trG Y * X) * gen R x * (trG Y * X)⁻¹).val =
      (trG Y).val * ((gen R (g⁻¹ * x⁻¹ * g)).valᵀ * Y.valᵀ) := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      show ((trG Y)⁻¹).val = Y.valᵀ from rfl, Matrix.mul_assoc (trG Y).val, e0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.val, hXX, Matrix.one_mul]
  rw [e3, ← hY _ hyi, Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  rfl

lemma map_diag {ι : Ql l ≃+* ℂ} {A : Matrix (Fin n) (Fin n) (Ql l)} {f : Fin n → ℂ} :
    A.map ι = Matrix.diagonal f ↔ A = Matrix.diagonal fun j => ι.symm (f j) := by
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at this
    rw [ι.eq_symm_apply.2 this]
    by_cases e : i = j
    · simp [e]
    · simp [e]
  · rintro rfl
    ext i j
    by_cases e : i = j
    · simp [e]
    · simp [e]

theorem galoisType_transport_inertia {ι : Ql l ≃+* ℂ} {K : Fld} {P P' : Ideal Zb} {R : Rep n (Ol l)} {e : ℕ} (h : TyG ι K P R e)
    (q : GaloisComparison.qq K P' = GaloisComparison.qq K P) (hm : P'.IsMaximal) (hl : (l : Zb) ∉ P') (T : G → G)
    (t1 : ∀ x ∈ Ine P' ⊓ Gal K, T x ∈ Ine P ⊓ Gal K)
    (t2 : ∀ ϑ : G → ℂˣ, IsHom (Ine P ⊓ Gal K) ϑ → IsHom (Ine P' ⊓ Gal K) (fun x => ϑ (T x)))
    (t3 : ∀ y ∈ Ine P ⊓ Gal K, ∃ x ∈ Ine P' ⊓ Gal K, T x = y)
    (t4 : ∀ N : Fld, FiniteDimensional ℚ N → ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ x ∈ Gal N', T x ∈ Gal N)
    (hD : ∀ (Y : GL (Fin n) (Ql l)) (d : Fin n → G → Ql l),
      (∀ y ∈ Ine P ⊓ Gal K, (Y * gen R y * Y⁻¹).val = Matrix.diagonal fun j => d j y) →
      ∃ Y' : GL (Fin n) (Ql l), ∀ x ∈ Ine P' ⊓ Gal K,
        (Y' * gen R x * Y'⁻¹).val = Matrix.diagonal fun j => d j (T x)) : TyG ι K P' R e := by
  obtain ⟨ep, hJ, el, -, -, ϑ, ⟨a1, ⟨N, fN, a2⟩, a3, g0, hg0, a4⟩, cop, ord, χ, Y, c1, c2⟩ := h
  obtain ⟨N', fN', b⟩ := t4 N fN
  obtain ⟨Y', hY'⟩ := hD Y (fun j y => ι.symm (χ j y)) fun y hy => map_diag.1 (c2 y hy)
  obtain ⟨x0, hx0, e0⟩ := t3 g0 hg0
  refine ⟨ep, hJ, el, hm, hl, fun x => ϑ (T x), ⟨t2 ϑ a1, ⟨N', fN', fun x hx hx' => a2 _ (t1 x hx) (b x hx')⟩,
    fun x hx => a3 _ (t1 x hx), x0, hx0, by show orderOf (ϑ (T x0)) = e; rw [e0]; exact a4⟩, ?_, ?_,
    fun j x => χ j (T x), Y', ?_, fun x hx => ?_⟩
  · rwa [q]
  · rwa [q]
  · have := congrArg (Multiset.map fun (f : G → ℂ) (x : G) => f (T x)) c1
    rw [q]
    simp only [charPowerOrbit, Multiset.map_map, Function.comp_def] at this ⊢
    exact this
  · rw [hY' x hx, map_diag]

theorem tyConj_aux : Z.TypeConjugatePlace := fun l n e _ ι K P R fd cm rep pol ss ty g hg => by
  have hP : P.IsMaximal := ty.2.2.2.1
  have hl : (l : Zb) ∉ P := ty.2.2.2.2.1
  have hm : (g • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  have hl' : (l : Zb) ∉ g • P := fun c => hl (mh1.nat_mem_smul.1 c)
  have q := mk2.residueCard_smul₂ cm hg P
  have inI : ∀ x ∈ Ine (g • P) ⊓ Gal K, g⁻¹ * x * g ∈ Ine P ⊓ Gal K := fun x hx =>
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hx.1, by simpa using mh1.conj_mem_gal_of_cm_kp cm (inv_mem hg) hx.2⟩
  have inI' : ∀ y ∈ Ine P ⊓ Gal K, g * y * g⁻¹ ∈ Ine (g • P) ⊓ Gal K := fun y hy =>
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hy.1), mh1.conj_mem_gal_of_cm_kp cm hg hy.2⟩
  have fin : ∀ N : Fld, FiniteDimensional ℚ N → ∃ N' : Fld, FiniteDimensional ℚ N' ∧
      ∀ x ∈ Gal N', g⁻¹ * x * g ∈ Gal N := fun N fN => by
    obtain ⟨N', hN', hle, hn⟩ := exists_normal N
    exact ⟨N', hN', fun x hx => Gal_anti hle (by simpa using hn g⁻¹ x hx)⟩
  by_cases hgK : g ∈ Gal K
  · refine galoisType_transport_inertia ty q hm hl' (fun x => g⁻¹ * x * g) inI (fun ϑ hϑ a ha b hb => ?_)
      (fun y hy => ⟨_, inI' y hy, by group⟩) fin (fun Y d hY => ?_)
    · show ϑ (g⁻¹ * (a * b) * g) = _
      rw [← hϑ _ (inI a ha) _ (inI b hb)]; congr 1; group
    · exact move_in rep.1 hgK hY
  · refine galoisType_transport_inertia ty q hm hl' (fun x => g⁻¹ * x⁻¹ * g) (fun x hx => ?_) (fun ϑ hϑ a ha b hb => ?_)
      (fun y hy => ⟨_, inI' _ (inv_mem hy), by group⟩) (fun N fN => ?_) (fun Y d hY => ?_)
    · exact inI _ (inv_mem hx)
    · show ϑ (g⁻¹ * (a * b)⁻¹ * g) = _
      rw [mul_comm (ϑ _), ← hϑ _ (inI _ (inv_mem hb)) _ (inI _ (inv_mem ha))]; congr 1; group
    · obtain ⟨N', hN', h⟩ := fin N fN
      exact ⟨N', hN', fun x hx => h _ (inv_mem hx)⟩
    · obtain ⟨Y', h⟩ := move_out cm rep.1 pol ss hP hl hg hgK hY
      exact ⟨Y', fun x hx => by rw [h x hx, Matrix.diagonal_transpose]⟩

end rep
end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open LarsenPink

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Ideal Zb} {p : ℕ}

lemma unit_form' (hP : P.IsMaximal) {t : Zb} (ht : t ∈ P) (t0 : t ≠ 0) (N : Fld)
    [FiniteDimensional ℚ N] (tN : (t : Qb) ∈ N) : ∃ e : ℕ, e ≠ 0 ∧ ∀ y ∈ N, y ≠ 0 →
      ∃ (k : ℤ) (A B : Zb), A ∉ P ∧ B ∉ P ∧ y ^ e / (t : Qb) ^ k * B = A := by
  have := nf N
  set v := placeUnderMaximalIdeal₃ N P
  let tN' : 𝓞 N := ⟨⟨t, tN⟩, by
    have := t.2
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (A := N) (B := Qb) (algebraMap N Qb).injective).1 this⟩
  have e1 : ((tN' : 𝓞 N) : N) = ⟨t, tN⟩ := rfl
  have p0 : (((tN' : 𝓞 N) : N)) ≠ 0 := fun e => t0 (NumberField.RingOfIntegers.ext (by
    have := congrArg (fun x : N => (x : Qb)) e
    simpa [e1] using this))
  have vp : v.valuation N ((tN' : 𝓞 N) : N) ≠ 0 := by simpa using p0
  have lt : v.valuation N ((tN' : 𝓞 N) : N) < 1 :=
    (v.valuation_lt_one_iff_mem (K := N) tN').2 (by
      change algebraMap (𝓞 N) Zb tN' ∈ P
      convert ht using 1
      exact NumberField.RingOfIntegers.ext rfl)
  have lt' : WithZero.log (v.valuation N ((tN' : 𝓞 N) : N)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log vp]; simpa using lt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 lt'.le)
  refine ⟨e, by omega, fun y hy y0 => ?_⟩
  let y' : N := ⟨y, hy⟩
  have vy : v.valuation N y' ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)
  set k := -WithZero.log (v.valuation N y') with hk
  have h1 : v.valuation N (y' ^ e / ((tN' : 𝓞 N) : N) ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, ← WithZero.exp_log vy, ← WithZero.exp_log vp,
      ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp only [nsmul_eq_mul, smul_eq_mul, ← he, hk]; ring
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := N) _ h1.le
  have hb : (b : 𝓞 N) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := N), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := N)).2 hb, mul_one]
  refine ⟨k, algebraMap _ Zb a, algebraMap _ Zb (b : 𝓞 N), ha, hb, ?_⟩
  have := congrArg (fun x : N => (x : Qb)) hab
  push_cast at this
  exact this

lemma no_eig' (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {t : Zb} (ht : t ∈ P) (t0 : t ≠ 0) (N : Fld)
    [FiniteDimensional ℚ N] (tN : (t : Qb) ∈ N) : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = t →
      ∀ g ∈ Ine P, g z = z →
      ∀ y ∈ N, y ≠ 0 → ∀ (ζ : Qb) (r : ℕ), r.Coprime p → ζ ^ r = 1 → ζ * g y = y → ζ = 1 := by
  obtain ⟨e, e0, he⟩ := unit_form' hP ht t0 N tN
  obtain ⟨a, e', hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p hp.ne_one
  have hc' : e'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  refine ⟨e', hc', fun z hz g hg gz y hy y0 ζ r hr hζ hgy => ?_⟩
  obtain ⟨k, A, B, hA, hB, e1⟩ := he y hy y0
  have ep := cop_pos hp hc'
  set x := y ^ p ^ a / z ^ k with hx
  have e2 : (x * B) ^ e' = ((A * B ^ (e' - 1) : Zb) : Qb) := by
    have : x ^ e' = y ^ (p ^ a * e') / (t : Qb) ^ k := by
      rw [hx, div_pow, ← pow_mul, ← hz, ← zpow_natCast z, ← zpow_natCast (z ^ k), ← zpow_mul,
        ← zpow_mul, mul_comm k]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    change _ = (A : Qb) * (B : Qb) ^ (s.succ - 1)
    rw [mul_pow, this, ← e1]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  let C : Zb := ⟨x * B, IsIntegral.of_pow ep (e2 ▸ (A * B ^ (e' - 1)).2)⟩
  have e3 : C ^ e' = A * B ^ (e' - 1) := NumberField.RingOfIntegers.ext e2
  have hC : C ∉ P := fun c => by
    have := P.pow_mem_of_mem c _ ep
    rw [e3] at this
    exact (hP.isPrime.mem_or_mem this).elim hA fun b => hB (hP.isPrime.mem_of_pow_mem _ b)
  obtain ⟨ξ, rfl, hξ⟩ := root_int (cop_pos hp hr) hζ
  have gx : (ξ : Qb) ^ p ^ a * g x = x := by
    rw [hx, map_div₀, map_zpow₀, gz, map_pow, ← mul_div_assoc, ← mul_pow, hgy]
  have e4 : ξ ^ p ^ a * g • C * B = C * g • B := NumberField.RingOfIntegers.ext (by
    change (ξ : Qb) ^ p ^ a * g (x * B) * B = x * B * g B
    rw [map_mul, ← mul_assoc, gx]; ring)
  have e5 : (ξ ^ p ^ a - 1) * (C * B) ∈ P := by
    have := P.sub_mem (P.mul_mem_left C (hg B)) (P.mul_mem_left (ξ ^ p ^ a * B) (hg C))
    convert this using 1
    linear_combination e4
  have e6 : ξ ^ p ^ a - 1 ∈ P := (hP.isPrime.mem_or_mem e5).resolve_right fun c =>
    (hP.isPrime.mem_or_mem c).elim hC hB
  have e7 := kummer_eq (not_mem_cop hP h hr) (y := 1) (y' := ξ ^ p ^ a)
    ((Ideal.ne_top_iff_one P).1 hP.ne_top) (by rw [pow_right_comm, hξ, one_pow, one_pow]) e6
  have : ξ = 1 := (pow_eq_one_iff_of_coprime (hr.pow_right a)).1 ⟨hξ, e7⟩
  rw [this]; rfl

lemma wild' (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {t : Zb} (ht : t ∈ P) (t0 : t ≠ 0) (N : Fld)
    [FiniteDimensional ℚ N] (tN : (t : Qb) ∈ N) : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = t →
      ∀ w ∈ Ine P, w z = z → ∃ b : ℕ, w ^ p ^ b ∈ Gal N := by
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  have : (Gal N').Normal := ⟨fun n hn g => nm g n hn⟩
  have D0 : (Gal N').index ≠ 0 := by
    rw [CharactersWithLocalConditions.Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  obtain ⟨b, M, hc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0 p hp.ne_one
  have hc' : M.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  have M0 := cop_pos hp hc'
  have := fd_cyc M0
  obtain ⟨e, he, H⟩ := no_eig' hP hp h ht t0 (N' ⊔ AutomorphyLiftingStatement.cyc M) ((le_sup_left : N' ≤ _) (le tN))
  refine ⟨e, he, fun z hz w hw wz => ⟨b, mem_Gal.2 fun y hy => ?_⟩⟩
  set g := w ^ p ^ b with hg
  have gI : g ∈ Ine P := pow_mem hw _
  have gz : g z = z := mem_Gal_adjoin.1 (pow_mem (mem_Gal_adjoin.2 wz) _)
  have gM : g ^ M ∈ Gal N' := by rw [hg, ← pow_mul, ← hD]; exact (Gal N').pow_index_mem w
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  let u : ℕ → Qb := fun i => (g ^ i) y
  have uN : ∀ i, u i ∈ N' := fun i => mem_of_fixed fun n hn => by
    have := mem_Gal.1 (nm (g ^ i)⁻¹ n hn) y (le hy)
    rw [inv_inv] at this
    change (n * g ^ i) y = (g ^ i) y
    rw [show n * g ^ i = g ^ i * ((g ^ i)⁻¹ * n * g ^ i) by group, AlgEquiv.mul_apply, this]
  have key : ∀ j : ℕ, g (∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i) =
      ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i := fun j => by
    have hj : (ω ^ j) ^ M = 1 := by rw [pow_right_comm, hω.pow_eq_one, one_pow]
    have e1 := resolv_eig u (g : Qb →+* Qb).toAddMonoidHom hj
      (by simpa [u] using mem_Gal.1 gM y (le hy)) (fun i => by
        change g ((ω ^ j) ^ i * (g ^ i) y) = (ω ^ j) ^ i * (g ^ (i + 1)) y
        rw [map_mul, map_pow, inertia_fixes_root_of_unity hP hp h hc' hj gI, pow_succ' g, AlgEquiv.mul_apply])
    by_cases h0 : ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i = 0
    · rw [h0, map_zero]
    · have e2 := H z hz g gI gz _ (sum_mem fun i _ => mul_mem (pow_mem
        ((le_sup_right : AutomorphyLiftingStatement.cyc M ≤ _) (IntermediateField.subset_adjoin ℚ _ hj)) i)
        ((le_sup_left : N' ≤ _) (uN i))) h0 _ M hc' hj e1
      rw [e2, one_smul] at e1
      rw [e2]; exact e1
  have e3 : g ((M : Qb) • u 0) = (M : Qb) • u 0 := by
    rw [← resolv_sum u hω M0, map_sum]; exact Finset.sum_congr rfl fun j _ => key j
  simpa [u, M0.ne'] using e3

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open LarsenPink

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Ideal Zb} {p : ℕ}

theorem tame_k (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hr : r.Prime) (hc : r.Coprime p)
    {k : Fld} [FiniteDimensional ℚ k] {t : Zb} (ht : t ∈ P) (t0 : t ≠ 0) (tk : (t : Qb) ∈ k)
    {A : Type} [Group A] (σ : G → A) (hσ : IsHom (Ine P ⊓ Gal k) σ) (h1 : ∀ g ∈ Ine P ⊓ Gal k, σ g ^ r = 1)
    (N : Fld) (fN : FiniteDimensional ℚ N) (hN : ∀ g ∈ Ine P ⊓ Gal k, g ∈ Gal N → σ g = 1)
    {y : Qb} (hy : y ^ r = t) :
    ∃ s ∈ Ine P ⊓ Gal k, ∀ g ∈ Ine P ⊓ Gal k, ∃ i : ℕ, σ g = σ s ^ i ∧ g y / y = (s y / y) ^ i := by
  have tQ : (t : Qb) ≠ 0 := fun e => t0 (NumberField.RingOfIntegers.ext e)
  have fM : FiniteDimensional ℚ (N ⊔ k : Fld) := inferInstance
  obtain ⟨e, he, H⟩ := wild' hP hp h ht t0 (N ⊔ k) ((le_sup_right : k ≤ N ⊔ k) tk)
  have hEc : (r * e).Coprime p := Nat.Coprime.mul_left hc he
  have E0 := cop_pos hp hEc
  have : NeZero (r * e) := ⟨E0.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : Qb) E0
  have z0 : z ≠ 0 := fun e => tQ (by rw [← hz, e, zero_pow E0.ne'])
  have gt : ∀ g ∈ Ine P ⊓ Gal k, g (t : Qb) = t := fun g hg => mem_Gal.1 hg.2 _ tk
  have cE : ∀ g ∈ Ine P ⊓ Gal k, (g z / z) ^ (r * e) = 1 := fun g hg => by
    rw [div_pow, ← map_pow, hz, gt g hg, div_self tQ]
  have fix : ∀ g ∈ Ine P ⊓ Gal k, ∀ ζ : Qb, ζ ^ (r * e) = 1 → g ζ = ζ := fun g hg ζ hζ =>
    inertia_fixes_root_of_unity hP hp h hEc hζ hg.1
  have mulc : ∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, (a * b) z / z = (a z / z) * (b z / z) := fun a ha b hb => by
    have e1 : b z = (b z / z) * z := by field_simp
    rw [AlgEquiv.mul_apply, e1, map_mul, fix a ha _ (cE b hb)]
    field_simp
  let I := Ine P ⊓ Gal k
  let f : I →* rootsOfUnity (r * e) Qb := MonoidHom.mk' (fun g => rootsOfUnity.mkOfPowEq _ (cE g g.2)) fun a b => by
    apply Subtype.ext; apply Units.ext
    simp only [Units.val_mul, rootsOfUnity.coe_mkOfPowEq, MulMemClass.coe_mul]
    exact mulc a a.2 b b.2
  have fv : ∀ g : I, (((f g : rootsOfUnity (r * e) Qb) : Qbˣ) : Qb) = (g : G) z / z := fun g => rfl
  obtain ⟨⟨c, s, rfl⟩, gen⟩ := IsCyclic.exists_generator (α := f.range)
  have pw : ∀ g : I, ∃ i : ℕ, f g = f s ^ i := fun g => by
    have := gen ⟨f g, g, rfl⟩
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).2 this
    exact ⟨i, (congrArg Subtype.val hi).symm.trans (by simp)⟩
  have key : ∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, a z = b z → σ a = σ b := fun a ha b hb hab => by
    have hw := mul_mem (inv_mem hb) ha
    have wz : (b⁻¹ * a) z = z := by
      rw [AlgEquiv.mul_apply, hab]; exact b.symm_apply_apply z
    obtain ⟨c, hc'⟩ := H (z ^ r) (by rw [← pow_mul, hz]) _ hw.1 (by rw [map_pow, wz])
    have e1 := hN _ (pow_mem hw _) (Gal_anti le_sup_left hc')
    rw [hσ.pow hw] at e1
    have e2 := (pow_eq_one_iff_of_coprime (hc.pow_right c)).1 ⟨h1 _ hw, e1⟩
    rw [hσ _ (inv_mem hb) _ ha, hσ.inv hb, inv_mul_eq_one] at e2
    exact e2.symm
  have yr : (y / z ^ e) ^ r = 1 := by
    rw [div_pow, hy, ← pow_mul, mul_comm e r, hz, div_self tQ]
  have ze : (z ^ e) ≠ 0 := pow_ne_zero _ z0
  have y0 : y ≠ 0 := fun e => tQ (by rw [← hy, e, zero_pow hr.ne_zero])
  have rat : ∀ g ∈ Ine P ⊓ Gal k, g y / y = (g z / z) ^ e := fun g hg => by
    have e1 : y = y / z ^ e * z ^ e := by field_simp
    have e2 := inertia_fixes_root_of_unity hP hp h hc yr hg.1
    have e3 : g y = y / z ^ e * g z ^ e := by
      conv_lhs => rw [e1, map_mul, e2, map_pow]
    rw [e3, div_pow]
    field_simp
  refine ⟨s, s.2, fun g hg => ?_⟩
  obtain ⟨i, hi⟩ := pw ⟨g, hg⟩
  refine ⟨i, ?_, ?_⟩
  · have : ((s ^ i : I) : G) z = g z := by
      have e1 : f (s ^ i) = f ⟨g, hg⟩ := by rw [map_pow, hi]
      have e2 := congrArg (fun x : rootsOfUnity (r * e) Qb => ((x : Qbˣ) : Qb)) e1
      simp only [fv] at e2
      field_simp at e2
      exact e2
    rw [← hσ.pow s.2 i]
    exact key _ hg _ (pow_mem s.2 i) this.symm
  · have e2 := congrArg (fun x : rootsOfUnity (r * e) Qb => ((x : Qbˣ) : Qb)) hi
    simp only [fv] at e2
    have e3 : (((f s ^ i : rootsOfUnity (r * e) Qb) : Qbˣ) : Qb) = ((s : G) z / z) ^ i := by
      simp [fv]
    rw [e3] at e2
    rw [rat g hg, rat _ s.2, e2, ← pow_mul, ← pow_mul, mul_comm]

theorem exists_inertia_moves_kummer_root (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hr : r.Prime) (hc : r.Coprime p)
    {k : Fld} [NumberField k] [FiniteDimensional ℚ k] (u : kˣ) (ho : ¬ (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) : ∃ g ∈ Ine P ⊓ Gal k, g y ≠ y := by
  by_contra! H
  have := fd_cyc hr.pos
  have := fd_adjoin y
  have y0 : y ≠ 0 := fun e => by
    rw [e, zero_pow hr.ne_zero] at hy
    exact u.ne_zero (Subtype.ext hy.symm)
  have fixu : ∀ g ∈ Gal k, g ((u : k) : Qb) = (u : k) := fun g hg => mem_Gal.1 hg _ (u : k).2
  have hG : GalOver k (k ⊔ (AutomorphyLiftingStatement.cyc r ⊔ IntermediateField.adjoin ℚ {y})) := by
    refine ⟨le_sup_left, fun g hg x hx => ?_⟩
    rw [mem_Gal_sup, mem_Gal_sup, mem_Gal_cyc, mem_Gal_adjoin] at hx ⊢
    refine ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), fun z hz => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx.2.1 _ (by rw [← map_pow, hz, map_one])]
      exact g.apply_symm_apply z
    · have e0 : (g⁻¹ y / y) ^ r = 1 := by
        rw [div_pow, ← map_pow, hy, fixu _ (inv_mem hg), div_self (by exact_mod_cast fun e => u.ne_zero (Subtype.ext e))]
      have e1 : g⁻¹ y = g⁻¹ y / y * y := by field_simp
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul x, hx.2.1 _ e0, hx.2.2, ← e1]
      exact g.apply_symm_apply y
  exact ho (dvd_ord hG (P := P) (fun g hg => mem_Gal_sup.2 ⟨hg.2, mem_Gal_sup.2 ⟨mem_Gal_cyc.2 fun z hz =>
    inertia_fixes_root_of_unity hP hp h hc hz hg.1, mem_Gal_adjoin.2 (H g hg)⟩⟩) (r := r) u (y := y)
    ((le_sup_right : _ ≤ k ⊔ _) ((le_sup_right : _ ≤ AutomorphyLiftingStatement.cyc r ⊔ _)
      (IntermediateField.mem_adjoin_simple_self ℚ y))) hy)

theorem unit_fix (hP : P.IsMaximal) {r : ℕ} (r0 : 0 < r) (hr : (r : Zb) ∉ P) {w : Qb} {A B : Zb}
    (hA : A ∉ P) (hB : B ∉ P) (e : w ^ r * B = A) {g : G} (hg : g ∈ Ine P) {ζ : Qb} (hζ : ζ ^ r = 1)
    (h : ζ * g w = w) : ζ = 1 := by
  have e2 : (w * B) ^ r = ((A * B ^ (r - 1) : Zb) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r0.ne'
    change _ = (A : Qb) * (B : Qb) ^ (s.succ - 1)
    rw [mul_pow, ← e]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  let C : Zb := ⟨w * B, IsIntegral.of_pow r0 (e2 ▸ (A * B ^ (r - 1)).2)⟩
  have e3 : C ^ r = A * B ^ (r - 1) := NumberField.RingOfIntegers.ext e2
  have hC : C ∉ P := fun c => by
    have := P.pow_mem_of_mem c _ r0
    rw [e3] at this
    exact (hP.isPrime.mem_or_mem this).elim hA fun b => hB (hP.isPrime.mem_of_pow_mem _ b)
  obtain ⟨ξ, rfl, hξ⟩ := root_int r0 hζ
  have e4 : ξ * g • C * B = C * g • B := NumberField.RingOfIntegers.ext (by
    change (ξ : Qb) * g (w * B) * B = w * B * g B
    rw [map_mul, ← mul_assoc, h]; ring)
  have e5 : (ξ - 1) * (C * B) ∈ P := by
    have := P.sub_mem (P.mul_mem_left C (hg B)) (P.mul_mem_left (ξ * B) (hg C))
    convert this using 1
    linear_combination e4
  have e6 : ξ - 1 ∈ P := (hP.isPrime.mem_or_mem e5).resolve_right fun c =>
    (hP.isPrime.mem_or_mem c).elim hC hB
  have := hP.isPrime
  have e7 := kummer_eq hr (y := 1) (y' := ξ)
    ((Ideal.ne_top_iff_one P).1 hP.ne_top) (by rw [hξ, one_pow]) e6
  rw [e7]; rfl

theorem kummer_ratio_eq_pow_on_inertia (hP : P.IsMaximal) {r : ℕ} (r0 : 0 < r) (hr : (r : Zb) ∉ P) {c t : Qb} (c0 : c ≠ 0) (t0 : t ≠ 0)
    {γ y : Qb} (hγ : γ ^ r = c) (hy : y ^ r = t) {a : ℕ} {A B : Zb} (hA : A ∉ P) (hB : B ∉ P)
    (e : c / t ^ a * B = A) {g : G} (hg : g ∈ Ine P) (gc : g c = c) (gt : g t = t) :
    g γ / γ = (g y / y) ^ a := by
  have γ0 : γ ≠ 0 := fun e => c0 (by rw [← hγ, e, zero_pow r0.ne'])
  have y0 : y ≠ 0 := fun e => t0 (by rw [← hy, e, zero_pow r0.ne'])
  have gγ0 : g γ ≠ 0 := fun e => γ0 (by simpa using e)
  have gy0 : g y ≠ 0 := fun e => y0 (by simpa using e)
  have w1 : (γ / y ^ a) ^ r * B = A := by
    rw [div_pow, hγ, ← pow_mul, mul_comm a, pow_mul, hy]; exact e
  have ρ1 : (g γ / γ) ^ r = 1 := by rw [div_pow, ← map_pow, hγ, gc, div_self c0]
  have ρ2 : (g y / y) ^ r = 1 := by rw [div_pow, ← map_pow, hy, gt, div_self t0]
  have := unit_fix hP r0 hr hA hB w1 hg (ζ := (g y / y) ^ a / (g γ / γ))
    (by rw [div_pow, ← pow_mul, mul_comm a, pow_mul, ρ2, ρ1, one_pow, div_one])
    (by
      rw [map_div₀, map_pow, div_pow]
      field_simp)
  have e1 := (div_eq_one_iff_eq (div_ne_zero gγ0 γ0)).1 this
  exact e1.symm

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open LarsenPink

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Ideal Zb} {p : ℕ} {k : Fld} [NumberField k]

theorem ex_pow (T : Finset (Ideal Zb)) (hm : ∀ P ∈ T, P.IsMaximal)
    (hi : ∀ P ∈ T, ∀ P' ∈ T, P.under (𝓞 k) = P'.under (𝓞 k) → P = P') (a : Ideal Zb → ℕ) :
    ∃ c : 𝓞 k, c ≠ 0 ∧ ∀ P ∈ T, c ∈ (P.under (𝓞 k)) ^ a P ∧ c ∉ (P.under (𝓞 k)) ^ (a P + 1) := by
  have nb : ∀ P ∈ T, P.under (𝓞 k) ≠ ⊥ := fun P hP => by
    have := hm P hP
    exact under_ne_bot k P
  have nt : ∀ P ∈ T, P.under (𝓞 k) ≠ ⊤ := fun P hP => by
    have := hm P hP
    exact (inferInstance : (P.under (𝓞 k)).IsMaximal).ne_top
  have ex : ∀ P : T, ∃ x : 𝓞 k, x ∈ (P.1.under (𝓞 k)) ^ a P.1 ∧ x ∉ (P.1.under (𝓞 k)) ^ (a P.1 + 1) := fun P =>
    Ideal.exists_mem_pow_notMem_pow_succ _ (nb _ P.2) (nt _ P.2) _
  choose x hx using ex
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun P => P.under (𝓞 k))
    (fun P => a P + 1) (fun P hP => by
      have := hm P hP
      exact Ideal.prime_of_isPrime (nb P hP) inferInstance)
    (fun P hP P' hP' ne e => ne (hi P hP P' hP' e)) x
  have spec : ∀ P ∈ T, y ∈ (P.under (𝓞 k)) ^ a P ∧ y ∉ (P.under (𝓞 k)) ^ (a P + 1) := fun P hP => by
    have d := hy P hP
    have le : (P.under (𝓞 k)) ^ (a P + 1) ≤ (P.under (𝓞 k)) ^ a P := Ideal.pow_le_pow_right (Nat.le_succ _)
    have s1 := hx ⟨P, hP⟩
    refine ⟨?_, fun c => s1.2 ?_⟩
    · have := Ideal.add_mem _ (le d) s1.1
      simpa using this
    · have := Ideal.sub_mem _ c d
      simpa using this
  by_cases h0 : y = 0
  · by_cases hT : T.Nonempty
    · obtain ⟨P, hP⟩ := hT
      exact absurd (h0 ▸ Ideal.zero_mem _) (spec P hP).2
    · refine ⟨1, one_ne_zero, fun P hP => absurd ⟨P, hP⟩ hT⟩
  · exact ⟨y, h0, spec⟩

lemma ord_eq [P.IsMaximal] {c : 𝓞 k} {a : ℕ} (u : kˣ) (hu : (u : k) = c) (h1 : c ∈ (P.under (𝓞 k)) ^ a)
    (h2 : c ∉ (P.under (𝓞 k)) ^ (a + 1)) : ord (placeUnderMaximalIdeal₃ k P) u = a := by
  set v := placeUnderMaximalIdeal₃ k P
  have val : v.valuation k (u : k) = v.intValuation c := by rw [hu]; exact v.valuation_of_algebraMap c
  have ne : v.intValuation c ≠ 0 := by
    rw [← val, Valuation.ne_zero_iff]; exact u.ne_zero
  have a1 : v.intValuation c ≤ WithZero.exp (-(a : ℤ)) := (v.intValuation_le_pow_iff_mem c a).2 h1
  have a2 : ¬ v.intValuation c ≤ WithZero.exp (-((a + 1 : ℕ) : ℤ)) := mt (v.intValuation_le_pow_iff_mem c _).1 h2
  rw [← WithZero.exp_log ne, WithZero.exp_le_exp] at a1 a2
  rw [ord, val]
  push_cast at a2
  omega

lemma unit_of [hP : P.IsMaximal] {a : ℕ} (u w : kˣ) (h1 : ord (placeUnderMaximalIdeal₃ k P) u = a) (h2 : ord (placeUnderMaximalIdeal₃ k P) w = 1) :
    ∃ A B : Zb, A ∉ P ∧ B ∉ P ∧ ((u : k) : Qb) / ((w : k) : Qb) ^ a * B = A := by
  set v := placeUnderMaximalIdeal₃ k P
  have nu : v.valuation k (u : k) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact u.ne_zero
  have nw : v.valuation k (w : k) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact w.ne_zero
  rw [ord, neg_eq_iff_eq_neg] at h1 h2
  have e : v.valuation k ((u : k) / (w : k) ^ a) = 1 := by
    rw [map_div₀, map_pow, ← WithZero.exp_log nu, ← WithZero.exp_log nw, h1, h2, ← WithZero.exp_nsmul,
      ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp
  obtain ⟨a', b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ e.le
  have hb : (b : 𝓞 k) ∉ v.asIdeal := b.2
  have ha : a' ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k), ← hab, map_mul, e,
      (v.valuation_eq_one_iff_notMem (K := k)).2 hb, mul_one]
  refine ⟨algebraMap _ Zb a', algebraMap _ Zb (b : 𝓞 k), ha, hb, ?_⟩
  have := congrArg (fun x : k => (x : Qb)) hab
  push_cast at this
  exact this

theorem inertia_char_eq_pow_kummer_char (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hr : r.Prime) (hc : r.Coprime p)
    [FiniteDimensional ℚ k] {t : Zb} (ht : t ∈ P) (u : kˣ) (hu : ((u : k) : Qb) = t)
    (ho : ¬ (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u) (ϑ : G → ℂˣ) (hϑ : IsHom (Ine P ⊓ Gal k) ϑ)
    (h1 : ∀ g ∈ Ine P ⊓ Gal k, ϑ g ^ r = 1) (hs : LocalLiftingRing.Sm (Ine P ⊓ Gal k) ϑ) {y : Qb} (hy : y ^ r = t)
    (φ : Qb →+* ℂ) : ∃ b : ℕ, ∀ g ∈ Ine P ⊓ Gal k, ((ϑ g : ℂˣ) : ℂ) = φ (g y / y) ^ b := by
  have t0 : t ≠ 0 := fun e => u.ne_zero (Subtype.ext (by rw [e] at hu; simpa using hu))
  have tk : (t : Qb) ∈ k := hu ▸ (u : k).2
  obtain ⟨N, fN, hN⟩ := hs
  obtain ⟨s, hs, H⟩ := tame_k hP hp h hr hc ht t0 tk ϑ hϑ h1 N fN hN hy
  obtain ⟨g1, hg1, m⟩ := exists_inertia_moves_kummer_root hP hp h hr hc u ho (hu ▸ hy)
  have y0 : y ≠ 0 := fun e => t0 (NumberField.RingOfIntegers.ext (by
    change (t : Qb) = 0
    rw [← hy, e, zero_pow hr.ne_zero]))
  have s1 : s y / y ≠ 1 := fun e => by
    obtain ⟨i, -, hi⟩ := H g1 hg1
    rw [e, one_pow, div_eq_one_iff_eq y0] at hi
    exact m hi
  have sr : (s y / y) ^ r = 1 := by
    rw [div_pow, ← map_pow, hy, mem_Gal.1 hs.2 _ tk, div_self]
    exact fun e => t0 (NumberField.RingOfIntegers.ext e)
  have := Fact.mk hr
  have : NeZero r := ⟨hr.ne_zero⟩
  set ζ := φ (s y / y) with hζ
  have z1 : ζ ^ r = 1 := by rw [hζ, ← map_pow, sr, map_one]
  have z2 : ζ ≠ 1 := fun e => s1 (φ.injective (by rw [map_one]; exact e))
  have pr : IsPrimitiveRoot ζ r := by
    have := orderOf_eq_prime z1 z2
    exact this ▸ IsPrimitiveRoot.orderOf ζ
  obtain ⟨b, -, hb⟩ := pr.eq_pow_of_pow_eq_one (ξ := ((ϑ s : ℂˣ) : ℂ)) (by
    rw [← Units.val_pow_eq_pow_val, h1 s hs, Units.val_one])
  refine ⟨b, fun g hg => ?_⟩
  obtain ⟨i, e1, e2⟩ := H g hg
  rw [e1, e2, map_pow, Units.val_pow_eq_pow_val, ← hb, ← pow_mul, ← pow_mul, mul_comm]

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n : ℕ}

lemma sub_mul' {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    (1 : Matrix (Fin n) (Fin n) A).submatrix τ id * M = M.submatrix τ id := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
lemma mul_sub' {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    M * (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id = M.submatrix id τ := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

def pw {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) : GL (Fin n) A :=
  ⟨(1 : Matrix (Fin n) (Fin n) A).submatrix τ id, (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id,
    by rw [mul_sub']; ext i j; simp [Matrix.one_apply],
    by
      have := mul_sub' τ.symm ((1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id)
      rw [Equiv.symm_symm] at this
      rw [this]; ext i j; simp [Matrix.one_apply]⟩

lemma pw_conj_diagonal {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (d : Fin n → A) :
    ((pw τ : GL (Fin n) A).val * Matrix.diagonal d * (pw τ : GL (Fin n) A)⁻¹.val) = Matrix.diagonal (d ∘ τ) := by
  show (1 : Matrix (Fin n) (Fin n) A).submatrix τ id * Matrix.diagonal d *
    (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id = _
  rw [sub_mul', mul_sub']
  ext i j
  simp [Matrix.diagonal_apply]

lemma perm_form {A : Type} [CommRing A] {S : Set G} {ρ : G → GL (Fin n) A} {Y : GL (Fin n) A} {d : Fin n → G → A}
    (τ : Equiv.Perm (Fin n)) (h : ∀ x ∈ S, (Y * ρ x * Y⁻¹).val = Matrix.diagonal fun i => d i x) :
    ∃ Y' : GL (Fin n) A, ∀ x ∈ S, (Y' * ρ x * Y'⁻¹).val = Matrix.diagonal fun i => d (τ i) x := by
  refine ⟨pw τ * Y, fun x hx => ?_⟩
  have := pw_conj_diagonal (A := A) τ (fun i => d i x)
  have e : (pw τ * Y * ρ x * (pw τ * Y)⁻¹ : GL (Fin n) A) = pw τ * (Y * ρ x * Y⁻¹) * (pw τ)⁻¹ := by group
  rw [e, Units.val_mul, Units.val_mul, h x hx, this]
  rfl

variable {l : ℕ} [Fact l.Prime]

lemma res_inj {N : ℕ} (hN : N.Prime) (hl : ¬ l ∣ N) {x y : Ol l} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h : residue (Ol l) x = residue (Ol l) y) : x = y := by
  have N0 := hN.pos
  set ξ := x * y ^ (N - 1) with hξ
  have e1 : ξ ^ N = 1 := by rw [hξ, mul_pow, hx, pow_right_comm, hy, one_pow, one_mul]
  have yy : y ^ (N - 1) * y = 1 := by rw [← pow_succ, Nat.sub_add_cancel N0, hy]
  have e2 : residue (Ol l) ξ = 1 := by
    rw [hξ, map_mul, map_pow, h, ← map_pow, ← map_mul, mul_comm, yy, map_one]
  have e3 : ξ = 1 := by
    by_contra ne
    have g := mul_neg_geom_sum ξ N
    rw [e1, sub_self] at g
    have g2 : ∑ i ∈ Finset.range N, ξ ^ i = 0 :=
      (mul_eq_zero.1 g).resolve_left (sub_ne_zero.2 (Ne.symm ne))
    have g3 := congrArg (residue (Ol l)) g2
    simp only [map_sum, map_pow, e2, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      map_zero] at g3
    exact hl ((CharP.cast_eq_zero_iff (kl l) l N).1 g3)
  calc x = x * (y ^ (N - 1) * y) := by rw [yy, mul_one]
    _ = ξ * y := by rw [hξ, mul_assoc]
    _ = y := by rw [e3, one_mul]

theorem int_conj {S : Set G} (a b : G → GL (Fin n) (Ol l)) (Y : GL (Fin n) (Ql l))
    (hY : ∀ x ∈ S, Y * gn (a x) * Y⁻¹ = gn (b x)) (hd : ∀ x ∈ S, (b x).val.IsDiag) {s : G} (hs : s ∈ S)
    (hinj : ∀ i j, residue (Ol l) ((b s).val i i) = residue (Ol l) ((b s).val j j) → i = j) :
    ∃ V : GL (Fin n) (Ol l), ∀ x ∈ S, V * a x * V⁻¹ = b x := by
  have rowne : ∀ i, ∃ j, Y.val i j ≠ 0 := fun i => by
    by_contra! H
    have : (Y * Y⁻¹).val i i = 0 := by
      rw [Units.val_mul, Matrix.mul_apply]; simp [H]
    simp at this
  have ex : ∀ i, ∃ m, Y.val i m ≠ 0 ∧ ∀ j, ‖Y.val i j‖ ≤ ‖Y.val i m‖ := fun i => by
    obtain ⟨j0, h0⟩ := rowne i
    have : Nonempty (Fin n) := ⟨j0⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun j => ‖Y.val i j‖
    exact ⟨m, fun e => h0 (norm_eq_zero.1 (le_antisymm (by simpa [e] using hm j0) (norm_nonneg _))), hm⟩
  choose m m0 hm using ex
  let c : Fin n → Ql l := fun i => (Y.val i (m i))⁻¹
  have c0 : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (m0 i)
  have inOl : ∀ i j, c i * Y.val i j ∈ Ol l := fun i j => mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hm i j) (norm_nonneg _))
  let Vm : Matrix (Fin n) (Fin n) (Ol l) := fun i j => ⟨c i * Y.val i j, inOl i j⟩
  have vm : Vm.map (algebraMap (Ol l) (Ql l)) = Matrix.diagonal c * Y.val := by
    ext i j; simp [Vm, Matrix.diagonal_mul, c]; rfl
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have com : ∀ x ∈ S, Vm * (a x).val = (b x).val * Vm := fun x hx => by
    apply Matrix.map_injective inj
    show (Vm * (a x).val).map (algebraMap (Ol l) (Ql l)) = ((b x).val * Vm).map (algebraMap (Ol l) (Ql l))
    rw [Matrix.map_mul, Matrix.map_mul, vm]
    have e1 : Y.val * (gn (a x)).val = (gn (b x)).val * Y.val := by
      have := congrArg Units.val (show Y * gn (a x) = gn (b x) * Y by rw [← hY x hx]; group)
      simpa using this
    have e2 : (gn (a x)).val = (a x).val.map (algebraMap (Ol l) (Ql l)) := rfl
    have e3 : (gn (b x)).val = (b x).val.map (algebraMap (Ol l) (Ql l)) := rfl
    rw [← e2, ← e3, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    have d1 : (gn (b x)).val.IsDiag := e3 ▸ (hd x hx).map (map_zero _)
    rw [← d1.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i; exact mul_comm _ _
  set Vb : Matrix (Fin n) (Fin n) (kl l) := Vm.map (residue (Ol l)) with hVb
  set Ab : Matrix (Fin n) (Fin n) (kl l) := (a s).val.map (residue (Ol l)) with hAb
  set lam : Fin n → kl l := fun i => residue (Ol l) ((b s).val i i) with hlam
  have cs : Vb * Ab = Matrix.diagonal lam * Vb := by
    have e := congrArg (fun M => M.map (residue (Ol l))) (com s hs)
    simp only [Matrix.map_mul] at e
    rw [e]
    congr 1
    conv_lhs => rw [← (hd s hs).diagonal_diag]
    ext i j
    by_cases h : i = j
    · simp [h, hlam]
    · simp [h, hlam]
  have row1 : ∀ i, Vb i (m i) = 1 := fun i => by
    have : Vm i (m i) = 1 := Subtype.ext (by
      show c i * Y.val i (m i) = 1
      exact inv_mul_cancel₀ (m0 i))
    simp [hVb, this]
  have li : LinearIndependent (kl l) (fun i => Vb i) :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' Abᵀ) lam (fun i j h => hinj i j h) _ fun i =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
        rw [Matrix.toLin'_apply, Matrix.mulVec_transpose]
        ext j
        have h2 : (Vb * Ab) i j = (Matrix.diagonal lam * Vb) i j := by rw [cs]
        rw [Matrix.diagonal_mul] at h2
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h2), fun e => by
          have := congrFun e (m i)
          rw [row1] at this
          exact one_ne_zero this⟩
  have db : Vb.det ≠ 0 := fun e => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    have := Fintype.linearIndependent_iff.1 li v (by
      ext j
      have := congrFun hv j
      simpa [Matrix.vecMul, dotProduct] using this)
    exact v0 (funext this)
  have dv : IsUnit Vm.det := by
    have : residue (Ol l) Vm.det = Vb.det := by
      rw [hVb, RingHom.map_det]; rfl
    exact (isUnit_map_iff (residue (Ol l)) _).1 (this ▸ db.isUnit)
  have uv : IsUnit Vm := (Matrix.isUnit_iff_isUnit_det _).2 dv
  obtain ⟨V, hV⟩ := uv
  refine ⟨V, fun x hx => ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hV]
  exact com x hx

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

def rho (γ : Qb) (x : G) : Qb := γ / x γ

variable {P : Ideal Zb} {N n u : ℕ}

lemma root_fix (hP : P.IsMaximal) (N0 : 0 < N) (hN : (N : Zb) ∉ P) {z : Qb} (hz : z ^ N = 1) {g : G}
    (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := LarsenPink.root_int N0 hz
  have := hP.isPrime
  exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ hN hy hg)

section rho
variable {γ c : Qb} (N0 : 0 < N) (hγ : γ ^ N = c) (c0 : c ≠ 0)
include N0 hγ c0

lemma gam_ne : γ ≠ 0 := fun e => c0 (by rw [← hγ, e, zero_pow N0.ne'])

lemma rho_pow {x : G} (hx : x c = c) : rho γ x ^ N = 1 := by
  have γ0 := gam_ne N0 hγ c0
  rw [rho, div_pow, ← map_pow, hγ, hx, div_self c0]

lemma rho_ne {x : G} : rho γ x ≠ 0 := by
  have γ0 := gam_ne N0 hγ c0
  exact div_ne_zero γ0 (fun e => γ0 (by simpa using e))

lemma act_eq {x : G} : x γ = (rho γ x)⁻¹ * γ := by
  have γ0 := gam_ne N0 hγ c0
  have : x γ ≠ 0 := fun e => γ0 (by simpa using e)
  rw [rho]; field_simp

lemma rho_mul (hP : P.IsMaximal) (hN : (N : Zb) ∉ P) {a b : G} (ha : a ∈ Ine P) (ac : a c = c) (bc : b c = c) :
    rho γ (a * b) = rho γ a * rho γ b := by
  have γ0 := gam_ne N0 hγ c0
  have h1 := act_eq N0 hγ c0 (x := a)
  have h2 := act_eq N0 hγ c0 (x := b)
  have h3 : a (rho γ b)⁻¹ = (rho γ b)⁻¹ :=
    root_fix hP N0 hN (by rw [inv_pow, rho_pow N0 hγ c0 bc, inv_one]) ha
  have e : (a * b) γ = ((rho γ a)⁻¹ * (rho γ b)⁻¹) * γ := by
    rw [AlgEquiv.mul_apply, h2, map_mul, h3, h1]; ring
  have r1 := rho_ne N0 hγ c0 (x := a)
  have r2 := rho_ne N0 hγ c0 (x := b)
  rw [rho, e]
  field_simp

lemma rho_conj (hP : P.IsMaximal) (hN : (N : Zb) ∉ P) {g y : G} {w : ZMod N} (hg : g c = c) (hy : y ∈ Ine P)
    (yc : y c = c) (hw : ActsOnRootsOfUnityByPow N g w) : rho γ (g * y * g⁻¹) = rho γ y ^ w.val := by
  have γ0 := gam_ne N0 hγ c0
  have gi : g⁻¹ c = c := by
    conv_lhs => rw [← hg]
    exact g.symm_apply_apply c
  have ξ1 : (g⁻¹ γ / γ) ^ N = 1 := by rw [div_pow, ← map_pow, hγ, gi, div_self c0]
  have e1 : g⁻¹ γ = g⁻¹ γ / γ * γ := by field_simp
  have ξ2 := root_fix hP N0 hN ξ1 hy
  have ρ1 := rho_pow N0 hγ c0 yc
  have r1 := rho_ne N0 hγ c0 (x := y)
  have e2 : y (g⁻¹ γ) = (rho γ y)⁻¹ * g⁻¹ γ := by
    conv_lhs => rw [e1, map_mul, ξ2, act_eq N0 hγ c0 (x := y)]
    conv_rhs => rw [e1]
    ring
  have e3 : (g * y * g⁻¹) γ = (g (rho γ y))⁻¹ * γ := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2, map_mul, map_inv₀]
    congr 1
    exact g.apply_symm_apply γ
  have e4 := hw _ ρ1
  have g0 : g (rho γ y) ≠ 0 := fun e => r1 (by simpa using e)
  rw [← e4, rho, e3]
  field_simp

end rho

lemma pow_val_mul {M : Type} [Monoid M] [NeZero N] {x : M} (h : x ^ N = 1) (a b : ZMod N) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul, pow_eq_pow_mod _ h]

lemma shift_perm (hp : Par N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, (u : ZMod N) ^ (τ i).val = a * (u : ZMod N) ^ i.val := by
  obtain ⟨j, hj, rfl⟩ := ha
  have n0 : NeZero n := ⟨hp.np.ne_zero⟩
  have un : (u : ZMod N) ^ n = 1 := hp.ord ▸ pow_orderOf_eq_one _
  refine ⟨Equiv.addRight (⟨j, hj⟩ : Fin n), fun i => ?_⟩
  simp only [Equiv.coe_addRight, Fin.val_add]
  rw [← pow_eq_pow_mod _ un, ← pow_add, add_comm]

lemma map_range_fin {α : Type} (n : ℕ) (f : ℕ → α) :
    (Multiset.range n).map f = Finset.univ.val.map fun i : Fin n => f i.val := by
  have : (Multiset.range n) = ((List.finRange n).map fun i : Fin n => i.val : List ℕ) := by
    rw [List.map_coe_finRange_eq_range]; rfl
  rw [this, Multiset.map_coe, List.map_map]
  rfl

lemma q_perm [Fact N.Prime] (hp : Par N n u) {q : ℕ} (hq : orderOf (q : ZMod N) = n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, (u : ZMod N) ^ (τ j).val = (q : ZMod N) ^ j.val := by
  have := SolubleExtensionTower.range_pow_eq hq hp.ord
  rw [map_range_fin, map_range_fin] at this
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ this
  exact ⟨e, he⟩

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {P : Ideal Zb} {L : Fld}

lemma fermat_V0_inertia_eq_V0_one (F : Fam N n u l j J) (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P) (N0 : 0 < N) {x : G} (hx : x ∈ Ine P ⊓ Gal L) {z : Qb}
    (hz : z ^ N = 1) : F.V0 x z = F.V0 1 z := by
  have xK : x ∈ Gal (K0 N n u) := Gal_anti hK hx.2
  have e := F.v0mul 1 x z 1 (one_mem _) xK hz (one_pow _)
  have g : Good N P 1 0 (Ideal.Quotient.mk P 1) (Ideal.Quotient.mk P 0) :=
    ⟨1, 0, by simp, by simp, fun c => hP.ne_top ((Ideal.eq_top_iff_one _).2 c), fun c => hP.ne_top
      ((Ideal.eq_top_iff_one _).2 (by
        have := P.neg_mem c
        simpa [zero_pow N0.ne'] using this)), rfl, rfl⟩
  have u1 : F.R 1 0 x = 1 := F.unr L 1 0 P _ _ fd hK (one_mem _) (zero_mem _) hP hl hN g x hx
  rw [F.v0R x xK, u1] at e
  simpa using e

theorem fam_diag (F : Fam N n u l j J) (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (N0 : 0 < N)
    {c γ : Qb} (cL : c ∈ L) (c0 : c ≠ 0) (hγ : γ ^ N = c) : ∃ X : GL (Fin n) (Ol l), ∀ P : Ideal Zb, P.IsMaximal →
      (l : Zb) ∉ P → (N : Zb) ∉ P → ∀ x ∈ Ine P ⊓ Gal L, F.R c 0 x = X * F.V0 1 (rho γ x) * X⁻¹ := by
  obtain ⟨X, hX⟩ := F.v0c L c γ fd hK cL hγ c0
  refine ⟨X, fun P hP hl hN x hx => ?_⟩
  rw [hX x hx.2]
  have := fermat_V0_inertia_eq_V0_one F fd hK hP hl hN N0 hx (rho_pow N0 hγ c0 (mem_Gal.1 hx.2 _ cL))
  simp only [rho] at this ⊢
  rw [this]

theorem galoisType_fermatFibre (hN : N.Prime) (hp : Par N n u) (F : Fam N n u l j J) (ι : Ql l ≃+* ℂ)
    (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hNP : (N : Zb) ∉ P)
    (lN : N ≠ l) (jb : PrimeOrderBound n < N) {c γ : Qb} (cL : c ∈ L) (c0 : c ≠ 0) (hγ : γ ^ N = c)
    (cop : N.Coprime (GaloisComparison.qq L P)) (ord : orderOf ((GaloisComparison.qq L P : ℕ) : ZMod N) = n)
    (hs : ∃ s ∈ Ine P ⊓ Gal L, rho γ s ≠ 1) : TyG ι L P (F.R c 0) N := by
  have : Fact N.Prime := ⟨hN⟩
  have N0 := hN.pos
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨e, eu, he⟩ := F.v0z
  obtain ⟨X, hX⟩ := fam_diag F fd hK N0 cL c0 hγ
  set q := GaloisComparison.qq L P with hq
  have fixc : ∀ x ∈ Ine P ⊓ Gal L, x c = c := fun x hx => mem_Gal.1 hx.2 _ cL
  have ne : ∀ x, ι (j (rho γ x)) ≠ 0 := fun x e => rho_ne N0 hγ c0 (x := x)
    (j.injective (ι.injective (by simpa using e)))
  let θ : G → ℂˣ := fun x => Units.mk0 (ι (j (rho γ x))) (ne x)
  have θv : ∀ x, ((θ x : ℂˣ) : ℂ) = ι (j (rho γ x)) := fun x => rfl
  have θN : ∀ x ∈ Ine P ⊓ Gal L, θ x ^ N = 1 := fun x hx => Units.ext (by
    rw [Units.val_pow_eq_pow_val, θv, ← map_pow, ← map_pow, rho_pow N0 hγ c0 (fixc x hx)]; simp)
  have θm : IsHom (Ine P ⊓ Gal L) θ := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, θv, θv, θv, rho_mul N0 hγ c0 hP hNP ha.1 (fixc a ha) (fixc b hb)]; simp)
  let ϑ : G → ℂˣ := fun x => θ x ^ e.val
  have e0 : e.val.Coprime N := by
    have h1 : e ≠ 0 := eu.ne_zero
    have h2 : e.val ≠ 0 := fun h => h1 ((ZMod.val_eq_zero e).1 h)
    exact ((Nat.Prime.coprime_iff_not_dvd hN).2 fun d =>
      h2 (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt e))).symm
  obtain ⟨s, hs, s1⟩ := hs
  have tm : Tm L P N ϑ := by
    refine ⟨fun a ha b hb => ?_, ⟨IntermediateField.adjoin ℚ {γ}, fd_adjoin γ, fun g hg hg' => ?_⟩,
      fun g hg => ?_, s, hs, ?_⟩
    · show θ (a * b) ^ e.val = θ a ^ e.val * θ b ^ e.val
      rw [θm a ha b hb, mul_pow]
    · have : rho γ g = 1 := by
        rw [rho, mem_Gal_adjoin.1 hg', div_self (gam_ne N0 hγ c0)]
      show θ g ^ e.val = 1
      have t1 : θ g = 1 := Units.ext (by rw [θv, this]; simp)
      rw [t1, one_pow]
    · show (θ g ^ e.val) ^ N = 1
      rw [pow_right_comm, θN g hg, one_pow]
    · apply orderOf_eq_prime
      · show (θ s ^ e.val) ^ N = 1
        rw [pow_right_comm, θN s hs, one_pow]
      · intro h
        have := (pow_eq_one_iff_of_coprime e0).1 ⟨h, θN s hs⟩
        exact s1 (j.injective (ι.injective (by
          have e2 := congrArg Units.val this
          rw [θv] at e2
          simpa using e2)))
  obtain ⟨τ, hτ⟩ := q_perm hp ord
  have hb : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), ((gn X)⁻¹ * gen (F.R c 0) x * ((gn X)⁻¹)⁻¹).val =
      Matrix.diagonal fun i : Fin n => j (rho γ x) ^ (e * (u : ZMod N) ^ i.val).val := fun x hx => by
    have e1 : gen (F.R c 0) x = gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹ := by
      rw [gen, hX P hP hl hNP x hx, map_mul, map_mul, map_inv]
    rw [e1, inv_inv, show (gn X)⁻¹ * (gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹) * gn X =
      gn (F.V0 1 (rho γ x)) by group]
    exact he _ (rho_pow N0 hγ c0 (fixc x hx))
  obtain ⟨Y, hY⟩ := perm_form τ hb
  refine ⟨hN, jb, lN, hP, hl, ϑ, tm, cop, ord, fun i g => ((ϑ g ^ q ^ i.val : ℂˣ) : ℂ), Y,
    (map_range_fin n (fun k g => ((ϑ g ^ q ^ k : ℂˣ) : ℂ))).symm, fun x hx => ?_⟩
  rw [hY x hx, Matrix.diagonal_map (map_zero ι)]
  congr 1
  ext i
  have w1 : (ι (j (rho γ x))) ^ N = 1 := by
    rw [← map_pow, ← map_pow, rho_pow N0 hγ c0 (fixc x hx)]; simp
  rw [hτ i, map_pow]
  show _ = (((θ x ^ e.val) ^ q ^ i.val : ℂˣ) : ℂ)
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, θv]
  have w2 : (ι (j (rho γ x)) ^ e.val) ^ N = 1 := by rw [pow_right_comm, w1, one_pow]
  have e3 := pow_val_mul w1 e (((q ^ i.val : ℕ) : ZMod N))
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ w2] at e3
  rw [e3]
  push_cast
  rfl

def Form (N : ℕ) (u : ℕ) (r : Rep n (Ol l)) (j : Qb →+* Ql l) (e : ZMod N) (γ : Qb) (L : Fld) (P : Ideal Zb) : Prop :=
  ∃ Y : GL (Fin n) (Ql l), ∀ x ∈ Ine P ⊓ Gal L, (Y * gen r x * Y⁻¹).val =
    Matrix.diagonal fun i : Fin n => j (rho γ x) ^ (e * (u : ZMod N) ^ i.val).val

theorem form_move (hN : N.Prime) (hp : Par N n u) (hL : Fd L) (hK : K0 N n u ≤ L) {r : Rep n (Ol l)}
    (rep : IsHom (Gal L) r) (pol : Pol (kp L) L (eps l) (gen r)) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r))
    (hP : P.IsMaximal) (lP : (l : Zb) ∉ P) (NP : (N : Zb) ∉ P) {c γ : Qb} (cL : c ∈ kp L) (c0 : c ≠ 0)
    (hγ : γ ^ N = c) {e : ZMod N} (hf : Form N u r j e γ L P) {g : G} (hg : g ∈ Gal (kp L)) :
    Form N u r j e γ L (g • P) := by
  have : Fact N.Prime := ⟨hN⟩
  have N0 := hN.pos
  have : NeZero N := ⟨hN.ne_zero⟩
  have cm := hL.1
  have cL' : c ∈ L := cm.le cL
  have hP' : (g • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  have NP' : (N : Zb) ∉ g • P := fun c => NP (mh1.nat_mem_smul.1 c)
  have gc : g c = c := mem_Gal.1 hg _ cL
  obtain ⟨Y, hY⟩ := hf
  have key : ∀ (T : G → G) (a : ZMod N), MemPowersMod N n u a → ∀ Y' : GL (Fin n) (Ql l),
      (∀ x ∈ Ine (g • P) ⊓ Gal L, (Y' * gen r x * Y'⁻¹).val =
        Matrix.diagonal fun i : Fin n => j (rho γ (T x)) ^ (e * (u : ZMod N) ^ i.val).val) →
      (∀ x ∈ Ine (g • P) ⊓ Gal L, rho γ x = rho γ (T x) ^ a.val) →
      (∀ x ∈ Ine (g • P) ⊓ Gal L, T x c = c) → Form N u r j e γ L (g • P) := fun T a ha Y' h1 h2 h3 => by
    obtain ⟨τ, hτ⟩ := shift_perm hp ha
    obtain ⟨Y'', h⟩ := perm_form (S := ((Ine (g • P) ⊓ Gal L : Subgroup G) : Set G)) τ h1
    refine ⟨Y'', fun x hx => ?_⟩
    rw [h x hx]
    congr 1
    ext i
    have w1 : j (rho γ (T x)) ^ N = 1 := by rw [← map_pow, rho_pow N0 hγ c0 (h3 x hx), map_one]
    rw [h2 x hx, map_pow, pow_val_mul w1, hτ i]
    congr 2
    ring
  have inI : ∀ x ∈ Ine (g • P) ⊓ Gal L, g⁻¹ * x * g ∈ Ine P ⊓ Gal L := fun x hx =>
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hx.1, by simpa using mh1.conj_mem_gal_of_cm_kp cm (inv_mem hg) hx.2⟩
  have fixc : ∀ x ∈ Ine P ⊓ Gal L, x c = c := fun x hx => mem_Gal.1 hx.2 _ cL'
  by_cases hgL : g ∈ Gal L
  · obtain ⟨Y', h⟩ := move_in rep hgL hY
    obtain ⟨a, ha⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN g
    have aA := SolubleExtensionTower.memPowersMod_of_mem_gal_K0 hp hN (Gal_anti hK hgL) ha
    refine key (fun x => g⁻¹ * x * g) a aA Y' h (fun x hx => ?_) fun x hx => fixc _ (inI x hx)
    have := rho_conj N0 hγ c0 hP NP gc (inI x hx).1 (fixc _ (inI x hx)) ha
    rw [← this]
    congr 1
    group
  · obtain ⟨Y', h⟩ := move_out cm rep pol ss hP lP hg hgL hY
    obtain ⟨a, aA, ha⟩ := SolubleExtensionTower.omNeg_aux L N n u hL hp hN hK g hg hgL
    have inI' : ∀ x ∈ Ine (g • P) ⊓ Gal L, g⁻¹ * x⁻¹ * g ∈ Ine P ⊓ Gal L := fun x hx => inI _ (inv_mem hx)
    refine key (fun x => g⁻¹ * x⁻¹ * g) a aA Y' (fun x hx => ?_) (fun x hx => ?_) fun x hx => fixc _ (inI' x hx)
    · rw [h x hx, Matrix.diagonal_transpose]
    · have e1 := rho_conj N0 hγ c0 hP NP gc (inI' x hx).1 (fixc _ (inI' x hx)) ha
      have e2 : g * (g⁻¹ * x⁻¹ * g) * g⁻¹ = x⁻¹ := by group
      rw [e2] at e1
      have fx : ∀ x ∈ Ine (g • P) ⊓ Gal L, x c = c := fun x hx => mem_Gal.1 hx.2 _ cL'
      have e3 := rho_mul N0 hγ c0 hP' NP' hx.1 (fx x hx) (fx _ (inv_mem hx))
      have e4 : rho γ (x * x⁻¹) = 1 := by
        rw [mul_inv_cancel, rho]
        exact div_self (gam_ne N0 hγ c0)
      set ρ := rho γ (g⁻¹ * x⁻¹ * g) with hρ
      have w1 : ρ ^ N = 1 := rho_pow N0 hγ c0 (fixc _ (inI' x hx))
      have e5 : ρ ^ a.val * ρ ^ (-a).val = 1 := by
        rw [← pow_add, pow_eq_pow_mod _ w1, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
      rw [e4, e1] at e3
      have n0 : ρ ^ (-a).val ≠ 0 := pow_ne_zero _ (rho_ne N0 hγ c0)
      exact mul_right_cancel₀ n0 (e3.symm.trans e5.symm)

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u l p : ℕ} [Fact l.Prime] {P : Ideal Zb} {L : Fld}

lemma prime_in (hP : P.IsMaximal) (m : ℕ) : m ≠ 0 → (m : Zb) ∈ P → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (q : Zb) ∈ P := by
  induction m using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ h; exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) hP.ne_top
  | prime q hq => intro _ h; exact ⟨q, hq, dvd_rfl, h⟩
  | mul a b ha hb =>
    intro h0 h
    have a0 : a ≠ 0 := fun e => h0 (by simp [e])
    have b0 : b ≠ 0 := fun e => h0 (by simp [e])
    rw [Nat.cast_mul] at h
    rcases hP.isPrime.mem_or_mem h with h | h
    · obtain ⟨q, q1, q2, q3⟩ := ha a0 h
      exact ⟨q, q1, q2.mul_right _, q3⟩
    · obtain ⟨q, q1, q2, q3⟩ := hb b0 h
      exact ⟨q, q1, q2.mul_left _, q3⟩

lemma almost_unit {k : Fld} [NumberField k] (c : 𝓞 k) (c0 : c ≠ 0) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → UnitAt P ((c : k) : Qb) := by
  set m := Ideal.absNorm (Ideal.span {c}) with hm
  have m0 : m ≠ 0 := fun e => c0 (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 e))
  have mem : (m : 𝓞 k) ∈ Ideal.span {c} := Ideal.absNorm_mem _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 mem
  refine ⟨m.primeFactors, fun P hP hO => ?_⟩
  let cz : Zb := algebraMap (𝓞 k) Zb c
  have cv : (cz : Qb) = ((c : k) : Qb) := rfl
  have cn : cz ∉ P := fun h => by
    have e : (m : Zb) = algebraMap (𝓞 k) Zb d * cz := by
      rw [← map_mul, hd, map_natCast]
    have : (m : Zb) ∈ P := e ▸ P.mul_mem_left _ h
    obtain ⟨q, q1, q2, q3⟩ := prime_in hP m m0 this
    exact hO q (Nat.mem_primeFactors.2 ⟨q1, q2, m0⟩) q1 q3
  have c1 : ((c : k) : Qb) ≠ 0 := fun e => c0 (by
    have : (c : k) = 0 := Subtype.ext e
    exact_mod_cast this)
  exact ⟨c1, ⟨cz, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp [cv]⟩,
    ⟨1, cz, cn, by rw [cv]; simp [c1]⟩⟩

theorem form_nontriv {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {j : Qb →+* Ql l} {e : ZMod N} {γ : Qb}
    (hn : 0 < n) (hN : N.Prime) (ht : TyG ι L P r N) (hf : Form N u r j e γ L P) :
    ∃ s ∈ Ine P ⊓ Gal L, rho γ s ≠ 1 := by
  obtain ⟨-, -, -, -, -, ϑ, ⟨a1, sm, pw, g0, hg0, ord0⟩, cop, ordq, χ, Y1, c1, c2⟩ := ht
  obtain ⟨Y, hY⟩ := hf
  refine ⟨g0, hg0, fun e1 => ?_⟩
  have d1 := hY g0 hg0
  simp only [e1, map_one, one_pow, Matrix.diagonal_one] at d1
  have d2 : Y * gen r g0 * Y⁻¹ = 1 := Units.ext d1
  have d3 : gen r g0 = 1 := by
    have : gen r g0 = Y⁻¹ * (Y * gen r g0 * Y⁻¹) * Y := by group
    rw [this, d2]; group
  have d4 := c2 g0 hg0
  rw [d3, mul_one, mul_inv_cancel, Units.val_one] at d4
  rw [charPowerOrbit] at c1
  have mem : (fun g => ((ϑ g ^ GaloisComparison.qq L P ^ 0 : ℂˣ) : ℂ)) ∈ Finset.univ.val.map χ := by
    rw [c1]
    exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hn, rfl⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 mem
  have d5 := congrFun (congrFun d4 i) i
  simp only [Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.diagonal_apply_eq, hi, pow_zero, pow_one] at d5
  have d6 : ϑ g0 = 1 := Units.ext (by simpa using d5.symm)
  rw [d6, orderOf_one] at ord0
  exact hN.one_lt.ne ord0

theorem rep_data [Fact N.Prime] (hN : N.Prime) (hp : Par N n u) (hL : Fd L) [FiniteDimensional ℚ (kp L)]
    [NumberField (kp L)] {r : Rep n (Ol l)} (ι : Ql l ≃+* ℂ) (j : Qb →+* Ql l) {e : ZMod N} (eu : IsUnit e)
    (hP : P.IsMaximal) (pp : p.Prime) (pP : (p : Zb) ∈ P) (NP : (N : Zb) ∉ P) (hty : TyG ι L P r N) :
    ∃ a : ℕ, ∀ c : 𝓞 (kp L), c ≠ 0 → c ∈ (P.under (𝓞 (kp L))) ^ a → c ∉ (P.under (𝓞 (kp L))) ^ (a + 1) →
      ∀ γ : Qb, γ ^ N = ((c : kp L) : Qb) → Form N u r j e γ L P := by
  have N0 := hN.pos
  have : NeZero N := ⟨hN.ne_zero⟩
  have cm := hL.1
  have hc : N.Coprime p := (Nat.coprime_primes hN pp).2 fun e => NP (e ▸ pP)
  have hI : Ine P ⊓ Gal (kp L) = Ine P ⊓ Gal L :=
    le_antisymm (fun x hx => Subgroup.mem_inf.2 ⟨hx.1, cm.unr P hP hx⟩)
      (fun x hx => Subgroup.mem_inf.2 ⟨hx.1, Gal_anti cm.le hx.2⟩)
  have := hP
  obtain ⟨t, t0, ht⟩ := ex_pow (k := kp L) {P} (by simpa using hP) (by simp) (fun _ => 1)
  obtain ⟨t1, t2⟩ := ht P (by simp)
  have tk0 : (t : kp L) ≠ 0 := by exact_mod_cast t0
  let w : (kp L)ˣ := Units.mk0 (t : kp L) tk0
  have ow : ord (placeUnderMaximalIdeal₃ (kp L) P) w = 1 := by
    have := ord_eq (P := P) (a := 1) w rfl t1 t2
    simpa using this
  let tz : Zb := algebraMap (𝓞 (kp L)) Zb t
  have tv : (tz : Qb) = ((t : kp L) : Qb) := rfl
  have tzP : tz ∈ P := by
    have : t ∈ P.under (𝓞 (kp L)) := by simpa using t1
    exact this
  have ho : ¬ (N : ℤ) ∣ ord (placeUnderMaximalIdeal₃ (kp L) P) w := fun d => by
    rw [ow] at d
    have : N ∣ 1 := by exact_mod_cast d
    exact hN.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (tz : Qb) N0
  obtain ⟨-, -, -, -, -, ϑ, ⟨a1, sm, pw, -, -, -⟩, cop, ordq, χ, Y, c1, c2⟩ := hty
  obtain ⟨b, hb⟩ := inertia_char_eq_pow_kummer_char hP pp pP hN hc tzP w rfl ho ϑ (by rw [hI]; exact a1)
    (fun g hg => pw g (hI ▸ hg)) (by rw [hI]; exact sm) hy (ι.toRingHom.comp j)
  set aZ : ZMod N := -(b : ZMod N) * e⁻¹ with haZ
  refine ⟨aZ.val, fun c c0 h1 h2 γ hγ => ?_⟩
  have ck0 : (c : kp L) ≠ 0 := by exact_mod_cast c0
  let uc : (kp L)ˣ := Units.mk0 (c : kp L) ck0
  have oc := ord_eq (P := P) uc rfl h1 h2
  obtain ⟨A, B, hA, hB, hAB⟩ := unit_of uc w oc ow
  have cq0 : ((c : kp L) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have tq0 : ((t : kp L) : Qb) ≠ 0 := fun e => tk0 (Subtype.ext e)
  have kum : ∀ g ∈ Ine P ⊓ Gal L, g γ / γ = (g y / y) ^ aZ.val := fun g hg => by
    have gk : g ∈ Gal (kp L) := Gal_anti cm.le hg.2
    exact kummer_ratio_eq_pow_on_inertia hP N0 NP cq0 tq0 hγ hy hA hB hAB hg.1 (mem_Gal.1 gk _ (c : kp L).2)
      (mem_Gal.1 gk _ (t : kp L).2)
  set q := GaloisComparison.qq L P with hq
  rw [charPowerOrbit, map_range_fin] at c1
  obtain ⟨e1, he1⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ c1
  obtain ⟨τ, hτ⟩ := q_perm hp ordq
  have hb0 : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), (Y * gen r x * Y⁻¹).val =
      Matrix.diagonal fun i => ι.symm (χ i x) := fun x hx => map_diag.1 (c2 x hx)
  obtain ⟨Y', hY'⟩ := perm_form (τ.symm.trans e1.symm) hb0
  refine ⟨Y', fun x hx => ?_⟩
  rw [hY' x hx]
  congr 1
  ext i
  set i' := τ.symm i with hi'
  have f1 : χ (e1.symm i') x = ((ϑ x ^ q ^ i'.val : ℂˣ) : ℂ) := by
    have := he1 (e1.symm i')
    rw [Equiv.apply_symm_apply] at this
    exact (congrFun this x).symm
  have f2 : (u : ZMod N) ^ i.val = (q : ZMod N) ^ i'.val := by
    have := hτ i'
    rwa [hi', Equiv.apply_symm_apply] at this
  simp only [Equiv.trans_apply]
  rw [← hi', f1, Units.val_pow_eq_pow_val, hb x (by rw [hI]; exact hx), f2]
  set κ := x y / y with hκ
  have y0 : y ≠ 0 := fun e => tq0 (by rw [← tv, ← hy, e, zero_pow N0.ne'])
  have γ0 : γ ≠ 0 := fun e => cq0 (by rw [← hγ, e, zero_pow N0.ne'])
  have xγ0 : x γ ≠ 0 := fun e => γ0 (by simpa using e)
  have ρe : rho γ x = (κ ^ aZ.val)⁻¹ := by rw [← kum x hx, rho, inv_div]
  have κN : κ ^ N = 1 := by
    have gk : x ∈ Gal (kp L) := Gal_anti cm.le hx.2
    rw [hκ, div_pow, ← map_pow, hy, tv, mem_Gal.1 gk _ (t : kp L).2, ← tv, ← hy, div_self]
    exact pow_ne_zero _ y0
  have wN : j κ ^ N = 1 := by rw [← map_pow, κN, map_one]
  have w0 : j κ ≠ 0 := fun e => by
    rw [e, zero_pow N0.ne'] at wN
    exact zero_ne_one wN
  have inv1 : (j κ ^ aZ.val)⁻¹ = j κ ^ (-aZ).val := inv_eq_of_mul_eq_one_right (by
    rw [← pow_add, pow_eq_pow_mod _ wN, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero, pow_zero])
  have e_map_mul : -aZ * (e * (q : ZMod N) ^ i'.val) = (b : ZMod N) * (q : ZMod N) ^ i'.val := by
    have e2 : e⁻¹ * e = 1 := ZMod.inv_mul_of_unit e eu
    rw [haZ]
    linear_combination ((b : ZMod N) * (q : ZMod N) ^ i'.val) * e2
  have l1 : ι.symm (((ι.toRingHom.comp j) κ ^ b) ^ q ^ i'.val) = (j κ ^ b) ^ q ^ i'.val := by
    have : (ι.toRingHom.comp j) κ = ι (j κ) := rfl
    rw [this, ← map_pow, ← map_pow, RingEquiv.symm_apply_apply]
  rw [ρe, map_inv₀, map_pow j, inv1, pow_val_mul wN, e_map_mul, l1, ← pow_mul, pow_eq_pow_mod _ wN,
    ← ZMod.val_natCast]
  push_cast
  rfl

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem cType_aux : Z.KummerParameterTypeMatching := by
  intro N n u p _ jp ιp Jp Fp L _ D r ψ hp hN pN hL hK dv ND rep pol ss ty unr
  have : Fact N.Prime := ⟨hN⟩
  have N0 := hN.pos
  have : NeZero N := ⟨hN.ne_zero⟩
  have cm := hL.1
  have fdL := cm.fd
  have fdk : FiniteDimensional ℚ (kp L) := cm.tr.1
  have : NumberField (kp L) := nf _
  obtain ⟨e, eu, he⟩ := Fp.v0z
  obtain ⟨B, hB⟩ := dv.fin
  obtain ⟨T, hT1, hT2, hT3⟩ := AutomorphyLiftingStatement.reps (F := kp L) fdk (fun P => P ∈ D) B (fun P hP => ⟨dv.max P hP, hB P hP⟩)
  have ex : ∀ P : Ideal Zb, ∃ a : ℕ, P ∈ T → ∀ c : 𝓞 (kp L), c ≠ 0 → c ∈ (P.under (𝓞 (kp L))) ^ a →
      c ∉ (P.under (𝓞 (kp L))) ^ (a + 1) → ∀ γ : Qb, γ ^ N = ((c : kp L) : Qb) → PolarisedTypeConjugation.Form N u r jp e γ L P := fun P => by
    by_cases h : P ∈ T
    · have hD := hT1 P h
      have h2 := hB P hD
      simp only [Off, not_forall, not_not] at h2
      obtain ⟨p', -, pp, pP⟩ := h2
      obtain ⟨a, ha⟩ := rep_data hN hp hL ιp jp eu (dv.max P hD) pp pP (ND P hD) (ty P hD)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose aF haF using ex
  obtain ⟨c', c0, hc⟩ := ex_pow (k := kp L) T (fun P h => dv.max P (hT1 P h)) (fun P h P' h' e => by
    have := (dv.max P (hT1 P h)).isPrime
    have := (dv.max P' (hT1 P' h')).isPrime
    exact hT2 P h P' h' (trans_primes _ P P' e)) aF
  have ck0 : (c' : kp L) ≠ 0 := by exact_mod_cast c0
  have cq0 : ((c' : kp L) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have cmem : ((c' : kp L) : Qb) ∈ kp L := (c' : kp L).2
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((c' : kp L) : Qb) N0
  have allF : ∀ P ∈ D, PolarisedTypeConjugation.Form N u r jp e γ L P := fun P hP => by
    obtain ⟨P', hP', g, hg, rfl⟩ := hT3 P hP
    have hD := hT1 P' hP'
    exact form_move hN hp hL hK rep.1 pol ss (dv.max _ hD) (dv.ne _ hD) (ND _ hD) cmem cq0 hγ
      (haF P' hP' c' c0 (hc P' hP').1 (hc P' hP').2 γ hγ) hg
  have nt : ∀ P ∈ D, ∃ s ∈ Ine P ⊓ Gal L, rho γ s ≠ 1 := fun P hP =>
    form_nontriv hp.np.pos hN (ty P hP) (allF P hP)
  refine ⟨_, cmem, cq0, almost_unit c' c0, fun P hP => ?_, fun l _ jl ιl Jl Fl hcm lN lD P hP => ?_⟩
  · have hPm := dv.max P hP
    have lP := dv.ne P hP
    have NP := ND P hP
    obtain ⟨Y, hY⟩ := allF P hP
    obtain ⟨X, hX⟩ := fam_diag Fp fdL hK N0 (cm.le cmem) cq0 hγ
    obtain ⟨s, hs, s1⟩ := nt P hP
    have fixc : ∀ x ∈ Ine P ⊓ Gal L, x ((c' : kp L) : Qb) = ((c' : kp L) : Qb) := fun x hx =>
      mem_Gal.1 hx.2 _ (cm.le cmem)
    let b : G → GL (Fin n) (Ol p) := fun x => Fp.V0 1 (rho γ x)
    have bd : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), (gn (b x)).val =
        Matrix.diagonal fun i : Fin n => jp (rho γ x) ^ (e * (u : ZMod N) ^ i.val).val := fun x hx =>
      he _ (rho_pow N0 hγ cq0 (fixc x hx))
    have hY2 : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), Y * gn (r x) * Y⁻¹ = gn (b x) := fun x hx =>
      Units.ext ((hY x hx).trans (bd x hx).symm)
    have hd : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), (b x).val.IsDiag := fun x hx i j ne => by
      have := congrFun (congrFun (bd x hx) i) j
      rw [Matrix.diagonal_apply_ne _ ne] at this
      exact Subtype.ext this
    have ent : ∀ i : Fin n, (((b s).val i i : Ol p) : Ql p) = jp (rho γ s) ^ (e * (u : ZMod N) ^ i.val).val := fun i => by
      have := congrFun (congrFun (bd s hs) i) i
      rw [Matrix.diagonal_apply_eq] at this
      exact this
    have wN : jp (rho γ s) ^ N = 1 := by rw [← map_pow, rho_pow N0 hγ cq0 (fixc s hs), map_one]
    have w1 : jp (rho γ s) ≠ 1 := fun e => s1 (jp.injective (by rw [e, map_one]))
    have pr : IsPrimitiveRoot (jp (rho γ s)) N := by
      have := orderOf_eq_prime wN w1
      exact this ▸ IsPrimitiveRoot.orderOf _
    have eN : ∀ i : Fin n, ((b s).val i i) ^ N = 1 := fun i => Subtype.ext (by
      have : (((b s).val i i ^ N : Ol p) : Ql p) = (((b s).val i i : Ol p) : Ql p) ^ N := by simp
      rw [this, ent, pow_right_comm, wN, one_pow]; rfl)
    have hinj : ∀ i j, residue (Ol p) ((b s).val i i) = residue (Ol p) ((b s).val j j) → i = j := fun i j h => by
      have e1 := res_inj hN pN (eN i) (eN j) h
      have e2 := congrArg (fun x : Ol p => (x : Ql p)) e1
      simp only [ent] at e2
      have e3 := pr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e2
      have e4 := ZMod.val_injective N e3
      have e5 : (u : ZMod N) ^ i.val = (u : ZMod N) ^ j.val := eu.mul_left_cancel e4
      have pu : IsPrimitiveRoot (u : ZMod N) n := hp.ord ▸ IsPrimitiveRoot.orderOf (u : ZMod N)
      exact Fin.ext (pu.pow_inj i.2 j.2 e5)
    obtain ⟨V, hV⟩ := int_conj r b Y hY2 hd hs hinj
    refine ⟨Matrix.GeneralLinearGroup.map (residue (Ol p)) (X * V), fun h hh => ?_⟩
    have ψ1 : ψ h = 1 := by
      have := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (unr P hP h hh)
      exact Units.ext (by simpa [TensorProductLifting.dg] using this)
    have tw1 : TensorProductLifting.tw r ψ h = r h := by
      have : TensorProductLifting.dg (fun _ : Fin n => ψ) h = 1 := Units.ext (by
        simp [TensorProductLifting.dg, ψ1])
      rw [TensorProductLifting.tw, this, one_mul]
    simp only [red]
    rw [tw1, hX P hPm lP NP h hh, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    have := hV h hh
    simp only [b] at this
    rw [← this]; group
  · obtain ⟨-, jb, -, hPm, -, -, -, cop, ord, -⟩ := ty P hP
    exact galoisType_fermatFibre hN hp Fl ιl fdL hK hPm (lD P hP) (ND P hP) (fun e => lN (e ▸ dvd_rfl)) jb (cm.le cmem) cq0 hγ
      cop ord (nt P hP)

end PolarisedTypeConjugation
end DworkFamily
end
end
section

theorem DworkFamily.Z.cType : DworkFamily.Z.KummerParameterTypeMatching := DworkFamily.PolarisedTypeConjugation.cType_aux

theorem DworkFamily.Z.tyConj : DworkFamily.Z.TypeConjugatePlace := DworkFamily.PolarisedTypeConjugation.tyConj_aux

end
