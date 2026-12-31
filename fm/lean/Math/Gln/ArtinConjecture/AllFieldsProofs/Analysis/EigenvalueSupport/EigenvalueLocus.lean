import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.EndomorphismLocus
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.JointEigenvectors
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FibreCohomologyMaps
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open CategoryTheory

theorem locus {R ι : Type} [CommRing R] [IsNoetherianRing R] {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q)
    (T : ι → (Q ⟶ Q)) (comm : ∀ a b, ArtinAllFields.OperatorCalculus.Htpy (T a ≫ T b) (T b ≫ T a)) (t : ι → R) :
    ∃ I : Ideal R, ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (g : R →+* K),
      (∃ (n : ℤ) (h : ((ArtinAllFields.OperatorCalculus.tens g).cx.obj Q).homology n), h ≠ 0 ∧ ∀ a,
        (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map (T a)) n).hom h = g (t a) • h) ↔ I ≤ RingHom.ker g := by
  classical
  let φ : (Σ F : Finset ι, F → ℤ) → (Q ⟶ Q) := fun p => ∑ a : p.1, p.2 a • (T a - t a • 𝟙 Q)
  choose J hJ using fun p => endo_locus hQ (φ p)
  refine ⟨⨆ p, J p, fun K _ _ _ g => ?_⟩
  rw [iSup_le_iff]
  simp only [← hJ _ K g]
  obtain ⟨lo, hi, hb⟩ := hQ.bdd
  have hz : ∀ n, n ∉ Finset.Icc lo hi → Subsingleton ((Locus.fib g Q).homology n) := fun n hn =>
    Locus.homology_subsingleton g (hb n (by simp only [Finset.mem_Icc] at hn; omega))
  let V : Finset.Icc lo hi → Type := fun n => (Locus.fib g Q).homology n.1
  have : ∀ n, FiniteDimensional K (V n) := fun n => Locus.homology_finite g hQ n.1
  let A : ∀ n, ι → Module.End K (V n) := fun n a => Locus.act g n.1 (T a)
  have hφ : ∀ (F : Finset ι) (c : F → ℤ) (n : ℤ), Locus.act g n (φ ⟨F, c⟩) =
      ∑ a : F, (c a : K) • (Locus.act g n (T a) - g (t a) • (1 : Module.End K ((Locus.fib g Q).homology n))) := by
    intro F c n
    simp only [φ, map_sum, map_zsmul, map_sub, Locus.act_smul, Locus.act_id, Int.cast_smul_eq_zsmul]
  have hjoint : ∀ F : Finset ι, (∃ (n : Finset.Icc lo hi) (v : V n), v ≠ 0 ∧ ∀ a : F, A n a v = g (t a) • v) ↔
      ∀ c : F → ℤ, ∃ n : ℤ, ¬ Function.Bijective (Locus.act g n (φ ⟨F, c⟩)) := by
    intro F
    rw [joint V (fun n (a : F) => A n a) (fun n a b => Locus.act_commute g n.1 (comm a b)) (fun a => g (t a))]
    refine forall_congr' fun c => ⟨fun ⟨n, hn⟩ => ⟨n.1, ?_⟩, fun ⟨n, hn⟩ => ?_⟩
    · rw [hφ, LinearMap.coe_sum]
      exact hn
    · by_cases hmem : n ∈ Finset.Icc lo hi
      · refine ⟨⟨n, hmem⟩, ?_⟩
        rw [hφ, LinearMap.coe_sum] at hn
        exact hn
      · have := hz n hmem
        exact absurd ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ y⟩⟩ hn
  constructor
  · rintro ⟨n, h, h0, hh⟩ ⟨F, c⟩
    have hmem : n ∈ Finset.Icc lo hi := by
      by_contra hn
      have := hz n hn
      exact h0 (Subsingleton.elim _ _)
    exact (hjoint F).1 ⟨⟨n, hmem⟩, h, h0, fun a => hh a⟩ c
  · intro hp
    let W : ∀ n, ι → Submodule K (V n) := fun n a => LinearMap.ker (A n a - g (t a) • (1 : Module.End K (V n)))
    choose F hF using fun n => Locus.iInf_finset (W n)
    obtain ⟨n, v, v0, hv⟩ := (hjoint (Finset.univ.biUnion F)).2 fun c => hp ⟨_, c⟩
    have hmem : v ∈ (F n).inf (W n) := (Submodule.mem_finsetInf).2 fun a ha => by
      have := hv ⟨a, Finset.mem_biUnion.2 ⟨n, Finset.mem_univ n, ha⟩⟩
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact sub_eq_zero.2 this
    refine ⟨n.1, v, v0, fun a => ?_⟩
    have h2 : v ∈ W n a := (Submodule.mem_iInf _).1 (hF n hmem) a
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h2
    exact h2

end ArtinAllFieldsProofs.InducedTowerSupport
