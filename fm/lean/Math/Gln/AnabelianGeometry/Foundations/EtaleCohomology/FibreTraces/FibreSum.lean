import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.FibreTraces.CentredRings
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.TowerOfCover
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FibreSum₂
open SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity PlaceResidueUniqueness PlaceFrobeniusPoints LocalSystemEquidistribution HE LocalSystemEquidistribution.PtsA ProductFormulaTraceTheory
variable {ka kb A B : Type} [Field ka] [Field kb] [Algebra ka kb] [CommRing B] [IsDomain B] [Algebra ka B] [Algebra kb (FractionFieldClosure B)]
  [CommRing A] [Algebra ka A] [Algebra A B] [IsScalarTower ka A B] {l : ℕ} [Fact l.Prime]
def PlacesOffChart (b : B) : ValuationSubringSet (FractionRing B) := {V | ¬ ((∀ y : B, algebraMap B _ y ∈ V) ∧ (algebraMap B _ b)⁻¹ ∈ V)}
theorem below_notMem_Zb_iff {b : B} (hb : b ≠ 0) (s : ValuationSubring (FractionFieldClosure B)) : below s ∉ PlacesOffChart b ↔ IsValuationCenteredAtZeroLocus b s := by
  rw [centred_iff_inv_mem hb]
  simp only [PlacesOffChart, Set.mem_setOf, not_not, below, ValuationSubring.mem_comap, map_inv₀, ← IsScalarTower.algebraMap_apply]
theorem act_mul (g h : FractionFieldGaloisGroup B) (s) : act (g * h) s = act g (act h s) := rfl
theorem sum (hk : ∀ (s : ValuationSubring (FractionFieldClosure B)) c, algebraMap kb (FractionFieldClosure B) c ∈ s) (ht : Algebra.trdeg kb (FractionFieldClosure B) = 1) (hB : Base ka kb l) {b : B} (hN : Nice ka B b)
    (R : LadicGaloisSystem l B) (hR : R.Unr kb ka b) (p : ℕ) (hG : ∀ g : FractionFieldGaloisGroup B, g ∈ GeometricGaloisSubgroup₇ p ⊤ ↔ ∀ c, g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c)
    (hst : ∀ (g : FractionFieldGaloisGroup B) c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c') (u : A →ₐ[ka] kb) (hu : ∀ x, algebraMap kb (FractionFieldClosure B) (u x) = algebraMap B _ (algebraMap A B x))
    (hpr : ∀ τ : kb →+* kb, (∀ x, τ (u x) = u x) → ∃ g : FractionFieldGaloisGroup B, ∀ c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c' ∧ τ c' = c)
    (n : ℕ) (F : FractionFieldGaloisGroup B) (hF : ∀ c, F (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c ^ Nat.card ka ^ n) :
    ∑ᶠ (z : B →ₐ[ka] kb) (_ : z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x), (R.ev n z).sum = fs p ⊤ (PlacesOffChart b) (fun g => (R.ρ g).val) F := by
  have := hB.1
  have := hB.2.1.isAlgClosed
  have hq : ∀ (z : B → kb) s s', (Quot.mk _ s : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (FractionFieldGaloisGroup B)))) = Quot.mk _ s' → IsCentredAtPoint z s → IsCentredAtPoint z s' := fun z s s' e =>
    (congrArg (Quot.lift (IsCentredAtPoint z) (by
      rintro s _ ⟨g, hg, rfl⟩
      refine propext ⟨fun h => isCentredAtPoint_act h fun y => (hG g).1 hg _, fun h => ?_⟩
      have := isCentredAtPoint_act h fun y => (hG _).1 (inv_mem hg) (z y)
      rwa [← act_mul, inv_mul_cancel] at this)) e).mp
  let Φ : (B →ₐ[ka] kb) → PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (FractionFieldGaloisGroup B))) := fun z => Quot.mk _ (epsilon (IsCentredAtPoint z))
  have hΦ : ∀ z : B →ₐ[ka] kb, (∀ x, z (algebraMap A B x) = u x) → IsCentredAtPoint z (Φ z).out := fun z hz => by
    obtain ⟨ph, hp⟩ := RigE.exists_absoluteIntegralClosure_extension hB z
    exact hq z _ _ (Quot.out_eq (Φ z)).symm (epsilon_spec (exists_isCentredAtPoint hk z ph hp fun τ h => hpr τ fun x => (h _ _ (hu x)).trans (hz x)))
  have hf : ∀ (z : B →ₐ[ka] kb) s g, IsCentredAtPoint z s → Kf p ⊤ F s g → Rat n z ∧ Frb z n (g * F) := fun z s g h hg =>
    frb hk ht h (fun c => by rw [AlgEquiv.mul_apply, hF, map_pow, (hG g).1 hg.1]) hg.2
  have hm : ∀ z : B →ₐ[ka] kb, (z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x) → IsPlaceOff (PlacesOffChart b) (Φ z).out ∧ ∃ g, Kf p ⊤ F (Φ z).out g := fun z hz => by
    have h := hΦ z hz.2.2
    obtain ⟨g, a, c⟩ := conjugation₂ hk ht hN hst hz.1 h (isCentredAtPoint_act (g := F) h fun y => by rw [hF, ← map_pow, hz.2.1])
    exact ⟨⟨ne_top_of_isCentredAtPoint ht h, (below_notMem_Zb_iff hN.1 _).2 ((iff_value_ne_zero_of_isCentredAtPoint hk h b).2 hz.1)⟩, g, (hG g).2 a, c⟩
  refine finsum_mem_eq_of_bijOn (s := {z : B →ₐ[ka] kb | z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x})
    (t := {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (FractionFieldGaloisGroup B))) | IsPlaceOff (PlacesOffChart b) o.out ∧ ∃ g, Kf p ⊤ F o.out g}) Φ ⟨hm, fun z hz z' hz' e => ?_, fun o ho => ?_⟩ fun z hz => ?_
  · exact AlgHom.ext fun y => one hk (hΦ z hz.2.2 y) (e ▸ hΦ z' hz'.2.2 y)
  · obtain ⟨⟨a, c⟩, g, hg⟩ := ho
    have c := (below_notMem_Zb_iff hN.1 _).1 c
    obtain ⟨ph, hp⟩ := exp hk ht a c.1
    have h1 : ∀ x, ph (algebraMap B _ (algebraMap A B x)) = u x := fun x => by
      rw [← apply_cs_eq_of_Rp hk hp (u x)]; exact congrArg ph (Subtype.ext (hu x).symm)
    let z : B →ₐ[ka] kb := ⟨ph.comp (algebraMap B _), fun r => by
      rw [IsScalarTower.algebraMap_apply ka A B, ← u.commutes]; exact h1 _⟩
    have h2 : IsCentredAtPoint z o.out := fun y => hp (algebraMap B _ y)
    have h3 := (iff_value_ne_zero_of_isCentredAtPoint hk h2 b).1 c
    refine ⟨z, ⟨h3, (hf z _ g h2 hg).1, h1⟩, ?_⟩
    obtain ⟨g, a, c⟩ := conjugation₂ hk ht hN hst h3 h2 (hΦ z h1)
    rw [← Quot.out_eq o, ← Quot.out_eq (Φ z)]
    exact Quot.sound ⟨g, (hG g).2 a, c⟩
  · rw [PtsA.ev hN hz.1 (hf z _ _ (hΦ z hz.2.2) (epsilon_spec (hm z hz).2)).2 hR, Matrix.trace_eq_sum_roots_charpoly]
end PadicSections.G.FunctionFieldLanglands.FibreSum₂
