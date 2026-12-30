import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorProductOverCM
open ArtinGalois.Pair ArtinGalois.Aut

theorem closure (k : Type) [Field k] [NumberField k] [IsCMField k] :
    SolubleTowers.SolubleClosure (maximalRealSubfield k) k := by
  have h2 : Nat.card Gal(k/maximalRealSubfield k) = 2 :=
    (IsGalois.card_aut_eq_finrank _ _).trans (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield k) k)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic Gal(k/maximalRealSubfield k) := isCyclic_of_prime_card h2
  exact ⟨k, inferInstance, inferInstance, inferInstance, inferInstance,
    Group.isSolvable_of_comm fun a b => (IsCyclic.isMulCommutative : IsMulCommutative Gal(k/maximalRealSubfield k)).1.comm a b, ⟨AlgHom.id _ _⟩⟩

theorem ps_bind_mul (a b : Multiset ℂ) (m : ℕ) :
    ps (a.bind fun z => b.map fun x => z * x) m = ps a m * ps b m := by
  induction a using Multiset.induction_on with
  | empty => simp [ps]
  | cons z a ih =>
    have e : ∀ s t : Multiset ℂ, ps (s + t) m = ps s m + ps t m := fun s t => by simp [ps]
    rw [Multiset.cons_bind, e, ih]
    simp [ps, mul_pow, Multiset.sum_map_mul_left, add_mul]

variable {F : Type} [Field F] [NumberField F]

theorem ps_shift (v : RamanujanSelberg.Pl F) (b : Multiset ℂ) (x : ℝ) (m : ℕ) :
    ps (b.map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-x) : ℝ)) m = ((RamanujanSelberg.q v ^ (-(x * m)) : ℝ) : ℂ) * ps b m := by
  have e : (RamanujanSelberg.q v ^ (-(x * m)) : ℝ) = (RamanujanSelberg.q v ^ (-x)) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ArtinGaloisProofs.WeakTransferDataEquality.q_pos v).le, neg_mul]
  rw [e]
  simp [ps, Multiset.map_map, mul_pow, Multiset.sum_map_mul_right, mul_comm]

theorem satake_isobaric_data_eq_power_sum {S : RamanujanSelberg.RealIsobaricSum F} {v : RamanujanSelberg.Pl F} {c : Multiset ℂ} (h : S.HasIsobaricSatakeParameters v c) (m : ℕ) :
    isobaricSumDatum S v m = ps c m := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [ArtinGaloisProofs.WeakTransferDataEquality.ps_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ps_shift, cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ (hb i)]

theorem tensor_product_cm_of_tensor_all (hT : SolubleTowers.TensorAll) : WeakTensorProductExistsCM := by
  intro k _ _ _ f g hf hg
  obtain ⟨S, -, hS, hU⟩ := hT (maximalRealSubfield k) k (closure k) f g
  have good : ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, S.HasIsobaricSatakeParameters w ((sat f.φ w).bind fun z => (sat g.φ w).map fun x => z * x) := by
    filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := k) ((ArtinGaloisProofs.WeakTransferDataEquality.good_ae (F := maximalRealSubfield k) f hf).and
      (ArtinGaloisProofs.WeakTransferDataEquality.good_ae (F := maximalRealSubfield k) g hg))] with w hw
    exact hS w _ _ (fun x hx => ⟨(hw.1 x hx).1, (hw.1 x hx).2, (hw.2 x hx).2⟩)
      (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hw.1 w rfl).2) (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hw.2 w rfl).2)
  refine ⟨S, fun i => ?_, ?_, fun h => (hU h).1⟩
  · filter_upwards [good] with w hw
    obtain ⟨b, hb, -⟩ := hw
    exact ⟨b i, hb i⟩
  · show ∀ᶠ w in cofinite, _
    filter_upwards [good] with w hw
    intro m _
    rw [satake_isobaric_data_eq_power_sum hw, ps_bind_mul]
    rfl

end ArtinGaloisProofs.TensorProductOverCM

theorem ArtinGalois.EN.tensorProductCMReduction_holds : ArtinGalois.EN.TensorProductCMReduction := ArtinGaloisProofs.TensorProductOverCM.tensor_product_cm_of_tensor_all
