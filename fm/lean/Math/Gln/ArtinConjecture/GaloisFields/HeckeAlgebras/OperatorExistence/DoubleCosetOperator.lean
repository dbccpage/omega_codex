import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetSumOperator
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def doubleCosetRepresentativeSum (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → M)
    (g : FiniteAdelicGL₁₁ D) : M :=
  ∑ x ∈ Rs, (if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ LinearMap.id else 0) (f (g * x))

lemma mul_mem_doubleCoset_of_mul_inv_mem {U : Subgroup (FiniteAdelicGL₁₁ D)} {t t' k x : FiniteAdelicGL₁₁ D} (htt : t' * t⁻¹ ∈ U) (hk : k ∈ U)
    (hx : ∃ u ∈ U, ∃ u' ∈ U, x = u * t * u') : ∃ u ∈ U, ∃ u' ∈ U, k * x = u * t' * u' := by
  obtain ⟨u, hu, u', hu', rfl⟩ := hx
  refine ⟨k * u * (t' * t⁻¹)⁻¹, U.mul_mem (U.mul_mem hk hu) (U.inv_mem htt), u', hu', ?_⟩
  group

lemma reidx {U : Subgroup (FiniteAdelicGL₁₁ D)} {t t' k : FiniteAdelicGL₁₁ D} {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)}
    (hRs : IsReps D U t Rs) (hRs' : IsReps D U t' Rs') (htt : t' * t⁻¹ ∈ U) (hk : k ∈ U)
    (F F' : FiniteAdelicGL₁₁ D → M) (h : ∀ x ∈ Rs, ∀ y ∈ Rs', y⁻¹ * (k * x) ∈ U → F x = F' y) :
    ∑ x ∈ Rs, F x = ∑ y ∈ Rs', F' y := by
  have htt' : t * t'⁻¹ ∈ U := by
    have := U.inv_mem htt
    convert this using 1; (try (group))
  have hki : k⁻¹ ∈ U := U.inv_mem hk
  refine Finset.sum_bij (fun x hx => (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).exists.choose) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).exists.choose_spec.1
  · intro x1 hx1 x2 hx2 he
    have s1 := (hRs'.2 (k * x1) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x1 hx1))).exists.choose_spec.2
    have s2 := (hRs'.2 (k * x2) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x2 hx2))).exists.choose_spec.2
    rw [he] at s1
    have h12 : x1⁻¹ * x2 ∈ U := by
      have := U.mul_mem (U.inv_mem s1) s2
      convert this using 1; group
    exact (hRs.2 x2 (hRs.1 x2 hx2)).unique ⟨hx1, h12⟩ ⟨hx2, by simp [U.one_mem]⟩
  · intro y hy
    have hm : ∃ u ∈ U, ∃ u' ∈ U, k⁻¹ * y = u * t * u' := mul_mem_doubleCoset_of_mul_inv_mem htt' hki (hRs'.1 y hy)
    obtain ⟨x, ⟨hx, hxU⟩, -⟩ := hRs.2 (k⁻¹ * y) hm
    refine ⟨x, hx, ?_⟩
    have hspec := (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).exists.choose_spec
    refine (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).unique hspec ⟨hy, ?_⟩
    have := U.inv_mem hxU
    convert this using 1; group
  · intro x hx
    exact h x hx _ (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).exists.choose_spec.1
      (hRs'.2 (k * x) (mul_mem_doubleCoset_of_mul_inv_mem htt hk (hRs.1 x hx))).exists.choose_spec.2

lemma term_eq {U : Subgroup (FiniteAdelicGL₁₁ D)} (ρ : Representation R U M) {x t : FiniteAdelicGL₁₁ D} (h : x * t⁻¹ ∈ U) (v : M) :
    (if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ LinearMap.id else 0) v = ρ ⟨_, h⟩ v := by
  rw [dif_pos h]; rfl

lemma rho_eq {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (N : Subgroup (FiniteAdelicGL₁₁ D))
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) {u v : U} (h : ((v⁻¹ * u : U) : FiniteAdelicGL₁₁ D) ∈ N) : ρ u = ρ v := by
  rw [← mul_inv_cancel_left v u, map_mul, hρ _ h, mul_one]

end ArtinGaloisProofs.DoubleCosetSumOperator

namespace ArtinGaloisProofs.DoubleCosetSumOperator
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma indep {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (N : Subgroup (FiniteAdelicGL₁₁ D)) [N.Normal]
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) {t t' : FiniteAdelicGL₁₁ D} (ht : t ∈ N) (ht' : t' ∈ N) (htt : t' * t⁻¹ ∈ U)
    {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)} (hRs : IsReps D U t Rs) (hU : ∀ x ∈ Rs, x * t⁻¹ ∈ U)
    (hRs' : IsReps D U t' Rs') (hU' : ∀ x ∈ Rs', x * t'⁻¹ ∈ U)
    (f : FiniteAdelicGL₁₁ D → M) (hf : f ∈ Fu D U ρ) (g : FiniteAdelicGL₁₁ D) : doubleCosetRepresentativeSum U ρ t Rs f g = doubleCosetRepresentativeSum U ρ t' Rs' f g := by
  unfold doubleCosetRepresentativeSum
  refine reidx hRs hRs' htt U.one_mem _ _ fun x hx y hy hxy => ?_
  rw [one_mul] at hxy
  rw [term_eq ρ (hU x hx), term_eq ρ (hU' y hy)]
  have e : g * x = g * y * (y⁻¹ * x) := by group
  rw [e, hf ⟨_, hxy⟩ (g * y), ← Module.End.mul_apply, ← map_mul]
  congr 1
  apply rho_eq N hρ
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  have key : t' * ((y⁻¹ * x) * t⁻¹ * (y⁻¹ * x)⁻¹) ∈ N :=
    N.mul_mem ht' (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem ht) _)
  convert key using 1; group

lemma equiv_U {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (N : Subgroup (FiniteAdelicGL₁₁ D)) [N.Normal]
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) {t : FiniteAdelicGL₁₁ D} (ht : t ∈ N)
    {Rs : Finset (FiniteAdelicGL₁₁ D)} (hRs : IsReps D U t Rs) (hU : ∀ x ∈ Rs, x * t⁻¹ ∈ U)
    (f : FiniteAdelicGL₁₁ D → M) (hf : f ∈ Fu D U ρ) (k : U) (g : FiniteAdelicGL₁₁ D) :
    doubleCosetRepresentativeSum U ρ t Rs f (g * k) = ρ k⁻¹ (doubleCosetRepresentativeSum U ρ t Rs f g) := by
  unfold doubleCosetRepresentativeSum
  rw [map_sum]
  refine reidx hRs hRs (by rw [mul_inv_cancel]; exact U.one_mem) k.2 _ _ fun x hx y hy hxy => ?_
  rw [term_eq ρ (hU x hx), term_eq ρ (hU y hy)]
  have e : g * k * x = g * y * (y⁻¹ * (k * x)) := by group
  rw [e, hf ⟨_, hxy⟩ (g * y), ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 1
  apply rho_eq N hρ
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  have key : t * ((y⁻¹ * (k * x)) * t⁻¹ * (y⁻¹ * (k * x))⁻¹) ∈ N :=
    N.mul_mem ht (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem ht) _)
  convert key using 1; group

lemma doubleCosetRepresentativeSum_add (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D))
    (f f' : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : doubleCosetRepresentativeSum U ρ t Rs (f + f') g = doubleCosetRepresentativeSum U ρ t Rs f g + doubleCosetRepresentativeSum U ρ t Rs f' g := by
  unfold doubleCosetRepresentativeSum; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma doubleCosetRepresentativeSum_smul (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D))
    (r : R) (f : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : doubleCosetRepresentativeSum U ρ t Rs (r • f) g = r • doubleCosetRepresentativeSum U ρ t Rs f g := by
  unfold doubleCosetRepresentativeSum; simp only [Pi.smul_apply, map_smul, Finset.smul_sum]

def DoubleCosetRepsExist (U : Subgroup (FiniteAdelicGL₁₁ D)) (Good : FiniteAdelicGL₁₁ D → Prop) : Prop :=
  ∃ p : FiniteAdelicGL₁₁ D × Finset (FiniteAdelicGL₁₁ D), Good p.1 ∧ IsReps D U p.1 p.2 ∧ ∀ x ∈ p.2, x * p.1⁻¹ ∈ U

def Psi (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (Good : FiniteAdelicGL₁₁ D → Prop) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  if h : DoubleCosetRepsExist U Good then doubleCosetRepresentativeSum U ρ h.choose.1 h.choose.2 F g else 0

def psiL {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {Good : FiniteAdelicGL₁₁ D → Prop} (N : Subgroup (FiniteAdelicGL₁₁ D)) [N.Normal]
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) (hG : ∀ t, Good t → t ∈ N) : Fu D U ρ →ₗ[R] Fu D U ρ where
  toFun f := ⟨Psi U ρ Good f.1, fun u g => by
    unfold Psi
    split_ifs with h
    · exact equiv_U N hρ (hG _ h.choose_spec.1) h.choose_spec.2.1 h.choose_spec.2.2 f.1 f.2 u g
    · simp⟩
  map_add' f f' := by
    apply Subtype.ext; funext g
    show Psi U ρ Good (f.1 + f'.1) g = Psi U ρ Good f.1 g + Psi U ρ Good f'.1 g
    unfold Psi; split_ifs
    · exact doubleCosetRepresentativeSum_add _ _ _ _ _ _ _
    · simp
  map_smul' r f := by
    apply Subtype.ext; funext g
    show Psi U ρ Good (r • f.1) g = r • Psi U ρ Good f.1 g
    unfold Psi; split_ifs
    · exact doubleCosetRepresentativeSum_smul _ _ _ _ _ _ _
    · simp

def doubleCosetIntertwiningMap {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {Good : FiniteAdelicGL₁₁ D → Prop} (N : Subgroup (FiniteAdelicGL₁₁ D)) [N.Normal]
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) (hG : ∀ t, Good t → t ∈ N) :
    (EquivariantFunctionsRep D U ρ).IntertwiningMap (EquivariantFunctionsRep D U ρ) :=
  ⟨psiL N hρ hG, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show Psi U ρ Good (fun g' => f.1 ((iK D γ)⁻¹ * g')) g = Psi U ρ Good f.1 ((iK D γ)⁻¹ * g)
    unfold Psi; split_ifs
    · unfold doubleCosetRepresentativeSum; simp only [mul_assoc]
    · rfl)⟩

theorem exists_isDoubleCosetOperatorOnReps {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {Good : FiniteAdelicGL₁₁ D → Prop} (N : Subgroup (FiniteAdelicGL₁₁ D))
    [N.Normal] (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) (hG : ∀ t, Good t → t ∈ N)
    (hGU : ∀ t t', Good t → Good t' → t' * t⁻¹ ∈ U) :
    ∃ ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ), ∀ t, Good t → IsDoubleCosetOperatorOnReps D U ρ t LinearMap.id ψ := by
  refine ⟨Rep.ofHom (doubleCosetIntertwiningMap N hρ hG), fun t ht Rs hRs hU f g => ?_⟩
  have hex : DoubleCosetRepsExist U Good := ⟨(t, Rs), ht, hRs, hU⟩
  show Psi U ρ Good f.1 g = doubleCosetRepresentativeSum U ρ t Rs f.1 g
  unfold Psi; rw [dif_pos hex]
  have hs := hex.choose_spec
  exact indep N hρ (hG _ hs.1) (hG _ ht) (hGU _ _ hs.1 ht) hs.2.1 hs.2.2 hRs hU f.1 f.2 g

end ArtinGaloisProofs.DoubleCosetSumOperator
