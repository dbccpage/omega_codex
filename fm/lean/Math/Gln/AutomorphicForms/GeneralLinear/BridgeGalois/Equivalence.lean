import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.GaloisRepresentations

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.RamanujanBridge.Top ReciprocityAllWeights.RankinSelbergTransfers

def Existence : Prop := ∀ (F : Type) [Field F] [NumberField F], ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F

section
variable {E T C : Type} [Field E] [NumberField E] [CommRing T] [CommRing C] [TopologicalSpace T] [TopologicalSpace C] {ι : E → T} {ε : T} {Φ : T ≃+* Ad E} {Ψ : C ≃+* ℂ}
  (c : Cusps) (H : Frame ι ε Φ) (k : Iso Ψ) (f : Form C ι)

theorem unramified_iff : Unramified ε f ↔ ∀ᶠ v in cofinite, ∃ a, Sat v (toForm c H k f).φ a := by
  constructor
  · rintro ⟨m, s, h⟩
    have fs : (pe Φ ⁻¹' Set.range s).Finite := (Set.finite_range s).preimage fun _ _ _ _ => pe_injective₃
    refine mem_of_superset fs.compl_mem_cofinite fun v hv => ?_
    obtain ⟨α, p⟩ := h _ _ (H.place.2 ⟨v, rfl, rfl⟩) fun i q => hv ⟨i, q.symm⟩
    exact ⟨_, (toForm_sat c H k f v α).1 p⟩
  · intro h
    obtain ⟨l, s, -, hs⟩ := (eventually_cofinite.1 h).fin_param
    refine ⟨l, fun i => pe Φ (s i), fun e q t hv => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := H.place.1 t
    obtain ⟨a, p⟩ : ∃ a, Sat v (toForm c H k f).φ a := by_contra fun q => (hs.superset q).elim fun i z => hv i (congrArg _ z.symm)
    obtain ⟨α, rfl⟩ := exists_eq_ms Ψ p.1
    exact ⟨α, (toForm_sat c H k f v α).2 p⟩

theorem algebraic_iff {i : C} (hi : Ψ i = Complex.I) (x : ℝ) :
    Algebraic ε i f (Ψ.symm x) ↔ ∀ e : E →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter e (toForm c H k f).φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a := by
  have e (l : Fin f.n → C) : (∀ j, ∃ a : ℤ, l j + Ψ.symm x = int a) ↔ ∀ z ∈ ms Ψ l, ∃ a : ℤ, z + x = a := by
    simp [ms, ← Ψ.injective.eq_iff]
  constructor
  · intro h t
    obtain ⟨l, p, q⟩ := h (Ψ.symm.toRingHom.comp t) ⟨map_one _, map_add _, map_mul _⟩
    exact ⟨_, (inf_iff H k hi (fun _ => Ψ.apply_symm_apply _) f.φ l).1 p, (e l).1 q⟩
  · intro h τ hτ
    obtain ⟨l, p, q⟩ := h (Ψ.toRingHom.comp (RingHom.mk' ⟨⟨τ, hτ.1⟩, hτ.3⟩ hτ.2))
    obtain ⟨l, rfl⟩ := exists_eq_ms Ψ (inf_card p)
    exact ⟨l, (inf_iff H k hi (fun _ => rfl) f.φ l).2 p, (e l).2 q⟩
end

theorem ofClaim (c : Cusps) (g : St_galFrom) (h : Claim) : Existence := by
  intro E _ _ f x p q ℓ _ σ
  have H : Frame (algebraMap E (Ad E)) (eps E) (.refl _) := ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩
  have k : Iso (RingEquiv.refl ℂ) := ⟨continuous_id, continuous_id⟩
  obtain ⟨d, b, hb⟩ := (ad_holds E).1
  obtain ⟨f, rfl⟩ := toForm_surj c H k f
  exact g E c H k f ℓ σ fun Ω _ κ A => h ℂ _ cx_holds₃.1 E (Ad E) d b _ _ ((ad_holds E).2 d b hb) f _ ((isReal_iff k).2 ⟨x, rfl⟩)
    ((unramified_iff c H k f).2 p) ((algebraic_iff c H k f rfl x).2 q) Ω κ ℓ A

theorem toRep (c : Cusps) (g : St_galTo) (h : Existence) {E T C Ω : Type} [Field E] [CommRing T] [CommRing C] [CommRing Ω] [TopologicalSpace T] [TopologicalSpace C]
    {d : ℕ} {b : Fin d → E} {ι : E → T} {ε : T} {y : Fin 2 → C} (hC : IsComplex y) (hA : IsAdeles b ι ε) (f : Form C ι) (x : C) (r : IsReal x) (p : Unramified ε f)
    (q : Algebraic ε (y 1) f x) (κ : E → Ω) (ℓ : ℕ) (A : C → Prop) (s : IsClosure κ) (t : IsAdic ℓ A) : HasRep κ ε f ℓ A := by
  obtain ⟨_, Φ, p1, p2, p3⟩ := adU_holds₂ E T d b ι ε hA
  obtain ⟨Ψ, k, hi⟩ : ∃ Ψ : C ≃+* ℂ, Iso Ψ ∧ Ψ (y 1) = Complex.I := by
    obtain ⟨Ψ, k⟩ := cxU_holds C y hC
    have e : Ψ (y 1) * Ψ (y 1) = Complex.I * Complex.I := (map_mul Ψ _ _).symm.trans ((congrArg Ψ hC.sq).trans (by simp))
    rcases mul_self_eq_mul_self_iff.1 e with e | e
    · exact ⟨Ψ, k, e⟩
    · exact ⟨Ψ.trans starRingAut, ⟨continuous_star.comp k.1, k.2.comp continuous_star⟩, (congrArg star e).trans (by simp)⟩
  have H : Frame ι ε Φ := ⟨p1, p2, p3⟩
  obtain ⟨x, rfl⟩ := (isReal_iff k).1 r
  exact g E T C Ω ι ε Φ Ψ c H k f κ ℓ A s t fun σ => h E _ x ((unramified_iff c H k f).1 p) ((algebraic_iff c H k f hi x).1 q) ℓ σ

theorem toClaim (c : Cusps) (g : St_galTo) (h : Existence) : Claim := by
  intro C _ _ y hC E T _ _ _ d b ι ε hA f x r p q Ω _ κ ℓ A s t
  let _ := hA.ring.toCommRing
  let F : Field E := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
  exact @toRep c g h E T C Ω F hA.toIsRing.toCommRing hC.toIsRing.toCommRing s.toIsRing.toCommRing _ _ d b ι ε y hC hA f x r p q κ ℓ A s t

end GeneralLinearForms.InfinitesimalCharacterComparison
