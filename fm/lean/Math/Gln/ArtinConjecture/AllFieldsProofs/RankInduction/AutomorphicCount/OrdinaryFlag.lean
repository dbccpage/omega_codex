import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.OrdinaryCrystalline.Triangularity
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.OrdinaryCrystalline.Slopes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e2 {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (hk : IsGround C k) (hp : p < C.N) (g : 𝔾 p)
    (hg : g ∈ C.B.LimitFieldOfE) (hs : C.sgn g ≠ 1) (V : PadicHodge.LRep p C.N) (hc : DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) V)
    (hH : ∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) V τ (ArtinGalois.Data.stepWeights C.b C.κ))
    (hb : ∀ i, 0 < i → i < C.N → ArtinGalois.Data.Break (localGaloisGroupAt C k g) V C.κ i) :
    ∃ T : (C.B.fld (.ofField p k) g).fixingSubgroup → Gal.Mat (2 * C.b) (PadicAlgCl p),
      Conj (fun s => (V s.1).val) T ∧ (∀ s i j, j < i → T s i j = 0) ∧
        ∀ s, HasDeg s.1 0 → ∀ i, T s i i = toQ (epsL s.1) ^ C.h i := by
  have hev : 2 ∣ C.κ := (dvd_mul_right 2 _).trans C.dvd_κ
  let v : Fin (2 * C.b + 1) → ℤ := fun i => (C.κ : ℤ) * ((i : ℤ) - C.b)
  have hv : StrictMono v := fun a b h => by
    have h' : ((a : ℕ) : ℤ) < ((b : ℕ) : ℤ) := by exact_mod_cast h
    have hκ : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
    simp only [v]
    gcongr
  have hw : ArtinGalois.Data.stepWeights C.b C.κ = (Finset.univ : Finset (Fin (2 * C.b + 1))).val.map v := by
    have e : (Finset.Icc (-(C.b : ℤ)) C.b) =
        (Finset.univ : Finset (Fin (2 * C.b + 1))).image fun i : Fin (2 * C.b + 1) => ((i : ℕ) : ℤ) - C.b := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨⟨(x + C.b).toNat, by omega⟩, by simp only; omega⟩, ?_⟩
      rintro ⟨i, rfl⟩
      have := i.2
      omega
    unfold ArtinGalois.Data.stepWeights
    rw [e, Finset.image_val_of_injOn fun a _ b _ h => Fin.ext (by simpa using h), Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => mul_comm _ _
  obtain ⟨X, ht, hd⟩ := ArtinAllFieldsProofs.SlopesEqualWeights.tri (2 * C.b + 1) (localGaloisGroupAt C k g) V v hv hc (fun τ => hw ▸ hH τ)
    (fun s hs i hi => ArtinAllFieldsProofs.SlopesEqualWeights.slopes_mem C.b C.κ C.κ_pos hev V hc hH hb hs i hi i.2)
  refine ⟨fun s => (X * V s.1 * X⁻¹).val, ⟨(X⁻¹).val, Units.isUnit _, fun s => ?_⟩,
    fun s i j h => ht s.1 s.2 i j h, fun s hs i => ?_⟩
  · exact congrArg Units.val (show V s.1 * X⁻¹ = X⁻¹ * (X * V s.1 * X⁻¹) by group)
  · have hdeg : PadicHodge.Deg s.1 0 0 := fun x hx => by simpa using hs x hx
    show (X * V s.1 * X⁻¹).val i i = _
    rw [hd s.1 s.2 hdeg i, Units.val_zpow_eq_zpow_val]
    congr 1
    show -((C.κ : ℤ) * ((i : ℤ) - C.b)) = (C.κ : ℤ) * ((C.b : ℤ) - i)
    ring

end ArtinAllFieldsProofs.EligibleFormCount
