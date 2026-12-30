import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.ResidueFieldCardinality
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.ResidueCardinalityInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.unrOne

variable {x : LocalCorrespondence.LF}

def FrobeniusPowerFixedPoints₂ (x : LocalCorrespondence.LF) (n : ℕ) : Set x.Kb := {ζ | ζ ^ (x.q ^ n) = ζ}
def L (x : LocalCorrespondence.LF) (n : ℕ) : IntermediateField x.K x.Kb := IntermediateField.adjoin x.K (FrobeniusPowerFixedPoints₂ x n)

theorem finite_Lset {n : ℕ} (hn : 0 < n) : (FrobeniusPowerFixedPoints₂ x n).Finite := by
  classical
  have hQ : 1 < x.q ^ n := Nat.one_lt_pow hn.ne' (one_lt_q x)
  have hP0 : (X ^ (x.q ^ n) - X : x.Kb[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (K' := x.Kb) hQ
  refine Set.Finite.subset (X ^ (x.q ^ n) - X : x.Kb[X]).roots.toFinset.finite_toSet fun z hz => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X]
  exact sub_eq_zero.2 hz

theorem L_fd {n : ℕ} (hn : 0 < n) : FiniteDimensional x.K (L x n) := by
  have := (finite_Lset (x := x) hn).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z

theorem L_stable {n : ℕ} (σ : x.Kb ≃ₐ[x.K] x.Kb) (u : x.Kb) (hu : u ∈ L x n) : σ u ∈ L x n := by
  have h1 : σ u ∈ (L x n).map (σ : x.Kb →ₐ[x.K] x.Kb) := (IntermediateField.mem_map _).2 ⟨u, hu, rfl⟩
  rw [L, IntermediateField.adjoin_map] at h1
  refine (IntermediateField.adjoin_le_iff.2 ?_) h1
  rintro _ ⟨z, hz, rfl⟩
  refine IntermediateField.subset_adjoin _ _ ?_
  show _ = _
  rw [← map_pow]
  exact congrArg _ hz

theorem exL (x : LocalCorrespondence.LF) (n : ℕ) (hn : 0 < n) :
    ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y), ∀ u, u ∈ L x n ↔ ∃ a : y.K, j.b u = algebraMap _ _ a := by
  have kr : LocalCorrespondence.FiniteExtensionFromPoint := LocalCorrespondence.kr LocalCorrespondence.cof (LocalCorrespondence.up LocalCorrespondence.emb (LocalCorrespondence.dw1 LocalCorrespondence.cof LocalCorrespondence.emb LocalCorrespondence.resInj) LocalCorrespondence.model_extension_aux_holds LocalCorrespondence.dw4)
  obtain ⟨pt, c, tp⟩ := LocalCorrespondence.dw4.2 x
  obtain ⟨ι, hP⟩ := LocalCorrespondence.dw4.1 x pt c tp
  obtain ⟨z, -, e, -, he⟩ := kr x pt c ι (L x n) hP (L_fd hn)
  exact ⟨_, e, he⟩

theorem main (x : LocalCorrespondence.LF) (n : ℕ) (hn : 0 < n) : ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y),
    (∀ (w' : y.W) (w g : x.W), j.Im w' w → ∃ w'' : y.W, j.Im w'' (g * w * g⁻¹)) ∧
    ∀ (y' : LocalCorrespondence.LF) (j' : LocalCorrespondence.Ext x y') (ϖ : x.Kˣ), j'.deg = n → RamanujanSelberg.Unif x.v ϖ →
      (∃ ϖ' : y'.Kˣ, (ϖ' : y'.K) = j'.f ϖ ∧ RamanujanSelberg.Unif y'.v ϖ') → ∀ w' w, j.Im w' w → ∃ w'', j'.Im w'' w := by
  obtain ⟨y, j, hj⟩ := exL x n hn
  refine ⟨y, j, ?_, ?_⟩
  · intro w' w g hw
    let τ : y.Kb ≃+* y.Kb := j.b.symm.trans ((g.1.1 : x.Kb ≃ₐ[x.K] x.Kb).toRingEquiv.trans j.b)
    have hτ : ∀ z, τ z = j.b (g.1.1 (j.b.symm z)) := fun z => rfl
    have hτs : ∀ z, τ.symm z = j.b (g.1.1.symm (j.b.symm z)) := fun z => rfl
    have h1 : ∀ a : y.K, ∃ b : y.K, τ.symm (algebraMap _ _ a) = algebraMap _ _ b := fun a => by
      have hu : j.b.symm (algebraMap _ _ a) ∈ L x n := (hj _).2 ⟨a, RingEquiv.apply_symm_apply _ _⟩
      obtain ⟨b, hb⟩ := (hj _).1 (L_stable g.1.1.symm _ hu)
      exact ⟨b, by rw [hτs]; exact hb⟩
    obtain ⟨w2, hw2⟩ := lift y y τ h1 rfl w'
    refine ⟨w2, fun z => ?_⟩
    have hg : (g * w * g⁻¹ : x.W).1.1 z = g.1.1 (w.1.1 (g.1.1.symm z)) := rfl
    rw [hw2, hg, hτs, RingEquiv.symm_apply_apply, ← hw, hτ, RingEquiv.symm_apply_apply]
  · rintro y' j' ϖ hd - ⟨ϖ', h', hϖ'⟩ w' w hw
    obtain ⟨hq', hspan⟩ := unr j' n hn hd ϖ ϖ' h' hϖ'
    have hcomm : ∀ c : x.K, j'.b.symm (algebraMap _ _ (j'.f c)) = algebraMap _ _ c := fun c => by
      rw [← j'.comm, RingEquiv.symm_apply_apply]
    have I1 : ∀ a : y'.K, j'.b.symm (algebraMap _ _ a) ∈ L x n := by
      let _ : Algebra x.K y'.K := j'.f.toAlgebra
      intro a
      have ha := hspan a
      induction ha using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, rfl⟩ := hz
        refine IntermediateField.subset_adjoin _ _ ?_
        show _ = _
        rw [← map_pow, ← map_pow, ← hq', teichmuller_pow_q]
      | zero => rw [map_zero, map_zero]; exact (L x n).zero_mem
      | add a b _ _ ha hb => rw [map_add, map_add]; exact (L x n).add_mem ha hb
      | smul c a _ ha =>
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, map_mul, hcomm]
        exact (L x n).mul_mem ((L x n).algebraMap_mem c) ha
    have I2 : ∀ u ∈ L x n, ∃ a : y'.K, j'.b u = algebraMap _ _ a := by
      intro u hu
      have hle : L x n ≤ PointAboveExtension.img j' := by
        refine IntermediateField.adjoin_le_iff.2 fun ζ hζ => ?_
        obtain ⟨a, -, ha⟩ := rootsIn (y := y') (j'.b ζ) (by rw [← map_pow, hq']; exact congrArg _ hζ)
        exact (PointAboveExtension.mem_img _ _).2 ⟨a, ha.symm⟩
      exact (PointAboveExtension.mem_img _ _).1 (hle hu)
    have hqq : y.q = y'.q := q_eq j j'
      (fun a => I2 _ ((hj _).2 ⟨a, RingEquiv.apply_symm_apply _ _⟩))
      (fun b => (hj _).1 (I1 b))
    let τ : y.Kb ≃+* y'.Kb := j.b.symm.trans j'.b
    have hτ : ∀ z, τ z = j'.b (j.b.symm z) := fun z => rfl
    have hτs : ∀ z, τ.symm z = j.b (j'.b.symm z) := fun z => rfl
    obtain ⟨w2, hw2⟩ := lift y y' τ (fun b => by rw [hτs]; exact (hj _).1 (I1 b)) hqq w'
    refine ⟨w2, fun z => ?_⟩
    rw [hw2, hτs, RingEquiv.symm_apply_apply, ← hw, hτ, RingEquiv.symm_apply_apply]

end ArtinGaloisProofs.unrOne
