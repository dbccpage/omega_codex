import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.ProductOverPlaces
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

theorem eq_finsum_prod_hC_of_degree (S : Finset (P ka K)) (A : Sat ka K Om) (n : ℕ) :
    PartialLSeriesCoeff S A n = ∑ᶠ (E : {x : B.HPlace ka K // x ∉ S} →₀ ℕ) (_ : (E.sum fun x k => k * x.1.deg) = n),
      E.prod (fun x k => FunctionFieldLFunctionRoots.hC (A x.1) k) := by
  have h := FunctionFieldLFunctionRoots.finsum_prod_completeHomogeneous_eq_lSeriesCoeff (R := Om) (fun _ => 1) S (fun E => E.prod fun V n => FunctionFieldLFunctionRoots.hC (A V) n.toNat) 1 A
    (fun _ _ _ => rfl) n
  simp only [MonoidHom.one_apply, Units.val_one, mul_one, Multiset.map_id', FunctionFieldLFunctionRoots.cf] at h
  rw [h]
  unfold PartialLSeriesCoeff Off
  refine finsum_congr fun E => finsum_congr_Prop (propext ?_) fun _ => rfl
  tauto

theorem finsum_deg_mul_powerSum_eq_sn (S : Finset (P ka K)) (A : Sat ka K Om) (m : ℕ) :
    ∑ᶠ (x : {x : B.HPlace ka K // x ∉ S}) (_ : x.1.deg ∣ m), (x.1.deg : Om) *
      ((A x.1).map fun a => a ^ (m / x.1.deg)).sum = A.sn (sS S) m := by
  unfold Sat.sn
  have hS : ∀ V : P ka K, V.1 ∈ sS S ↔ V ∈ S := fun V =>
    ⟨fun ⟨z, hz, e⟩ => (Subtype.ext e : z = V) ▸ hz, fun h => ⟨V, h, rfl⟩⟩
  have hbij : Set.BijOn (Subtype.val : {x : B.HPlace ka K // x ∉ S} → B.HPlace ka K)
      {x | x.1.deg ∣ m} {x | x.1 ∉ sS S ∧ x.deg ∣ m} := by
    refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · intro x hx; exact ⟨mt (hS _).1 x.2, hx⟩
    · rintro v ⟨hv, hd⟩; exact ⟨⟨v, mt (hS _).2 hv⟩, hd, rfl⟩
  exact finsum_mem_eq_of_bijOn Subtype.val hbij (fun _ _ => rfl)

theorem standard_euler_product_holds : FunctionFieldLFunctionRoots.Eul → FunctionFieldLFunctionRoots.FunctionFieldDivisorFiniteness → EulerProductLogDerivative₂ := by
  intro hE hF ka K Om _ _ _ _ gen K0 om ψ k fr S A
  have := fr.1
  have hP := hF ka K fr.2.1
  have hdeg := FunctionFieldLFunctionRoots.one_le_place_deg₂ hP
  obtain ⟨C0, hC0⟩ := hP.2.2
  constructor
  · rw [eq_finsum_prod_hC_of_degree]
    simp only [finsum_eq_if]
    rw [finsum_eq_single _ 0 (fun E hE => if_neg (mt (FunctionFieldLFunctionRoots.sum_zero_iff S hdeg E).1 hE))]
    simp
  · have h := hE Om {x : B.HPlace ka K // x ∉ S} (fun x => x.1.deg) (fun x => hdeg x.1)
      (fun n => (hC0 n).1.preimage Subtype.val_injective.injOn) (fun x => A x.1)
    simp only [← eq_finsum_prod_hC_of_degree, finsum_deg_mul_powerSum_eq_sn] at h
    exact h

end PadicSections.G.FunctionFieldLanglands.B2
