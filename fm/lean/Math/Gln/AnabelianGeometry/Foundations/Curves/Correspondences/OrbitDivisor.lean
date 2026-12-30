import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.CompositumField
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.NormalClosure
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace DivisorOrbit
open PadicSections.B
variable {Ω F K F' : Type} [Field Ω] [Field F] [Field K] [Field F'] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F']
theorem sum_singles {X : Type} {d : ℕ} (S : Fin d → X) (f : X → ℤ → ℤ) (hf0 : ∀ a, f a 0 = 0)
    (hadd : ∀ a b c, f a (b + c) = f a b + f a c) : (∑ k, Finsupp.single (S k) (1 : ℤ)).sum f = ∑ k, f (S k) 1 := by
  rw [← Finsupp.sum_finsetSum_index hf0 hadd]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (hf0 _)
theorem orb [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed K] [Algebra.IsAlgebraic F K] (hF : IsFunField Ω F) (hF' : IsFunField Ω F')
    (e : F' →ₐ[Ω] K) :
    ∃ O : Finset (F' →ₐ[Ω] K), (∀ τ, τ ∈ O ↔ ∃ σ : K →ₐ[F] K, τ = (σ.restrictScalars Ω).comp e) ∧
      ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ U : ValuationSubring K, U.comap (algebraMap F K) = Q.1 →
        ∀ (D' : HDiv Ω (CompositumField₃ F e)) (D'' : HDiv Ω F'), ZarhinThetaJacobians.IsDivisorPullback₂ (pm e) (Finsupp.single Q 1) D' → ZarhinThetaJacobians.IsDivisorPushforward (qm F e) D' D'' →
          ∀ P : HPlace Ω F', D'' P = ((O.filter fun τ => U.comap τ.toRingHom = P.1).card : ℤ) := by
  classical
  have := fdM (F := F) e hF'
  have hM := isFunField_compositumField (F := F) e hF hF'
  obtain ⟨F'', _, _, q₀, d, ek, hd, hF'', hcomp, hinj, hsurj, hfix⟩ := TC0_holds Ω F (CompositumField₃ F e) (pm e) hF hM
  letI : Algebra F F'' := q₀.toRingHom.toAlgebra
  have : IsScalarTower Ω F F'' := IsScalarTower.of_algebraMap_eq fun c => (q₀.commutes c).symm
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : FiniteDimensional F F'' := PadicSections.G.FunctionFieldMapFinite.fin_of hF hF''
  have : Algebra.IsAlgebraic F F'' := Algebra.IsAlgebraic.of_finite F F''
  let j : F'' →ₐ[F] K := IsAlgClosed.lift
  let eF : Fin d → (CompositumField₃ F e →ₐ[F] F'') := fun k =>
    { (ek k).toRingHom with commutes' := fun x => congrArg (fun g : F →ₐ[Ω] F'' => g x) (hcomp k) }
  have heF : ∀ k x, eF k x = ek k x := fun _ _ => rfl
  let τ : Fin d → (F' →ₐ[Ω] K) := fun k => ((j.comp (eF k)).restrictScalars Ω).comp (qm F e)
  have hτ : ∀ k z, τ k z = j (ek k (qm F e z)) := fun _ _ => rfl
  have hinjF : Function.Injective fun k => j.comp (eF k) := by
    intro k k' h
    apply hinj
    apply AlgHom.ext; intro x
    have := congrArg (fun f : CompositumField₃ F e →ₐ[F] K => f x) h
    exact j.toRingHom.injective this
  have hτinj : Function.Injective τ := by
    intro k k' h
    apply hinjF
    apply ext_q
    intro z; exact congrArg (fun f : F' →ₐ[Ω] K => f z) h
  have hbij : Function.Bijective fun k => j.comp (eF k) := by
    refine hinjF.bijective_of_nat_card_le ?_
    have hdeq : d = Module.finrank F (CompositumField₃ F e) := by
      have hb : Function.Bijective eF := by
        refine ⟨fun i k h => hinj (AlgHom.ext fun x => congrArg (fun f : CompositumField₃ F e →ₐ[F] F'' => f x) h), fun φ => ?_⟩
        obtain ⟨k, hk⟩ := hsurj (φ.restrictScalars Ω) (AlgHom.ext fun x => φ.commutes x)
        exact ⟨k, AlgHom.ext fun x => congrArg (fun f : CompositumField₃ F e →ₐ[Ω] F'' => f x) hk⟩
      exact PadicSections.G.PlaceComapCount.card_eq eF hb hd fun a ha => by
        obtain ⟨b, hb⟩ := hfix a fun g hg => ha (AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
          fun x => congrArg (fun f : F →ₐ[Ω] F'' => f x) hg)
        exact ⟨b, hb⟩
    rw [Nat.card_fin, ← Field.finSepDegree_eq_of_isAlgClosed F (CompositumField₃ F e) K, hdeq]
    exact Field.finSepDegree_le_finrank F (CompositumField₃ F e)
  refine ⟨Finset.univ.image τ, fun τ' => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits (L := CompositumField₃ F e) (K := K)
        (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) (j.comp (eF k))
      refine ⟨σ, AlgHom.ext fun z => ?_⟩
      show (j.comp (eF k)) (qm F e z) = σ (e z)
      rw [← hσ]; rfl
    · rintro ⟨σ, rfl⟩
      obtain ⟨k, hk⟩ := hbij.2 (σ.comp (CompositumField₃ F e).val)
      refine ⟨k, AlgHom.ext fun z => ?_⟩
      have := congrArg (fun f : CompositumField₃ F e →ₐ[F] K => f (qm F e z)) hk
      simp only [AlgHom.comp_apply] at this
      rw [hτ, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      exact this
  · filter_upwards [pushforward_pullback_eq_card_embeddings Ω F (CompositumField₃ F e) F'' (pm e) q₀ d ek hd hF hM hF'' hcomp hinj hsurj hfix] with Q hQ
    intro U hU D' D'' hPu hPh P
    have hΩU : ∀ c : Ω, algebraMap Ω K c ∈ U := ValuationRingExtension.const_mem U Q hU
    have hjq : ∀ x : F, j (q₀ x) = algebraMap F K x := fun x => j.commutes x
    have hRQ' : (U.comap (j.restrictScalars Ω).toRingHom).comap q₀.toRingHom = Q.1 := by
      rw [← hU]; ext x
      simp only [ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.restrictScalars_apply]
      rw [hjq]
    let R : HPlace Ω F'' := ⟨U.comap (j.restrictScalars Ω).toRingHom, fun c => by
        rw [ValuationSubring.mem_comap]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; exact hΩU c,
      fun ht => Q.2.2 (by rw [← hRQ', ht]; rfl)⟩
    obtain ⟨hinjR, hcnt⟩ := hQ R hRQ'
    have hcq : ∀ k, (R.1.comap (ek k).toRingHom).comap (pm e).toRingHom = Q.1 := fun k => by
      rw [ValuationSubring.comap_comap, ← hRQ']
      exact congrArg R.1.comap (congrArg AlgHom.toRingHom (hcomp k))
    let W : Fin d → HPlace Ω (CompositumField₃ F e) := fun k => ⟨R.1.comap (ek k).toRingHom, fun c => by
        rw [ValuationSubring.mem_comap]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact R.2.1 c,
      fun htop => Q.2.2 (by rw [← hcq k, htop]; rfl)⟩
    have hD'eq : D' = ∑ k, Finsupp.single (W k) 1 := by
      ext Q'
      rw [hcnt D' hPu Q', Finset.sum_apply']
      simp only [Finsupp.single_apply]
      rw [Finset.sum_boole]
      congr 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hPh P, hD'eq]
    refine (sum_singles W (fun W n => if W.1.comap (qm F e).toRingHom = P.1 then n else 0) (fun _ => ite_self 0)
      (fun _ _ _ => by split_ifs <;> simp)).trans ?_
    rw [Finset.sum_boole, Finset.filter_image, Finset.card_image_of_injective _ hτinj]
    congr 2
end DivisorOrbit
end PadicSections.G.LocalCurveModels
