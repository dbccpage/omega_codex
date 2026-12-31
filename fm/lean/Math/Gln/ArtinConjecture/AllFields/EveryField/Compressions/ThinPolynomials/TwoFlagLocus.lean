import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.TwoFlagLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.TwoFlagJets
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem TwoFlagLocus₂.swaps {𝔷} (e : (overK (X.B.Z 0 n b S)).comap (Two.put (OO W) D _ 0) = 𝔷) (q : 𝔷.IsPrime) {a₁ a₂ : X.OperatorForm (n + n + 1) S}
    (n₁ : Two.inc _ D _ (a₁ 1) ∉ 𝔷) (n₂ : Two.zetaTurnAlgHom _ D _ (a₂ 1) ∉ 𝔷) (h : ∀ T ∈ X.Z _ S, Two.inc _ D _ (a₁ T) * Two.zetaTurnAlgHom _ D _ (a₂ 1) - Two.zetaTurnAlgHom _ D _ (a₂ T) * Two.inc _ D _ (a₁ 1) ∈
      sat (turnPairClosureIdeal X.V S m n b ⊔ Two.centralCoordinateIdeal _ D _) 𝔷) : X.Swaps b m a₁ a₂ := by
  obtain ⟨u, nu, den⟩ := FlaggedLoci.exists_denom q (Two.TwoFlagJets.noeth (le_refl (turnPairClosureIdeal X.V S m n b ⊔ _)))
  refine ⟨_, fun h => q.mul_notMem nu (q.mul_notMem n₁ n₂) (e.le (Ideal.mem_comap.2 (Ideal.mem_comap.2 h))), fun E z _ _ ne => ?_⟩
  dsimp only
  rw [← Two.inc, ← Two.zetaTurnAlgHom]
  intro R x pt nil l T hT
  obtain ⟨f, k, e₁, e₂, un⟩ := Two.TwoFlagJets.exists_jet x nil l
  simp only [pt, AlgHom.comp_apply] at un
  have un := un _ ne; have k := k (den _ (h T hT))
  simp only [map_mul, IsUnit.mul_iff] at un
  simp only [RingHom.mem_ker, map_mul, map_sub, un.1.mul_right_eq_zero, sub_eq_zero] at k
  simp only [Ctx.value, Tay.comp_f, AlgHom.comp_apply, e₁, e₂]
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ un.2.1, mul_right_comm, ← k, Ring.mul_inverse_cancel_right _ _ un.2.2]

theorem TwoFlagLocus₂.push {U U' : Type} [CommRing U] [CommRing U'] (x : U →+* U') {C I 𝔭 : Ideal U} {K 𝔷 : Ideal U'} (cut : ∃ f ∉ 𝔭, ∀ r ∈ C, f * r ∈ I) (e : 𝔷.comap x = 𝔭)
    (l : I ≤ K.comap x) : C ≤ (sat K 𝔷).comap x := fun r h =>
  let ⟨f, n, c⟩ := cut; Ideal.subset_span ⟨x f, fun m => n (e.le m), map_mul x f r ▸ l (c r h)⟩

theorem exists_flags (ok : X.Ok) (s : IsSeg D 0 n b) : ∀ᶠ S in high A, ∃ (U : Type) (_ : CommRing U) (x₁ x₂ : _ →+* U) (G : ℕ → Ideal U) (J 𝔷 : Ideal U),
    Flags X n b S x₁ x₂ G J 𝔷 := by
  filter_upwards [ok.two s, ok.smooth s, Two.TwoFlagJets.high_tied X.B s] with S h ⟨_, sm⟩ pa
  obtain ⟨z₁, z₂⟩ := Two.TwoFlagJets.comap_put_inc_and_trn_eq_self pa
  obtain ⟨𝔷, e⟩ : ∃ 𝔷, (overK (X.B.Z 0 n b S)).comap (Two.put (OO W) D _ 0) = 𝔷 := ⟨_, rfl⟩
  obtain ⟨q, J, le, ribbonData, hk⟩ : 𝔷.IsPrime ∧ ∃ J ≤ 𝔷, IsRibbon (uP (OO W) D Unit _).w (fun m => sat (turnPairClosureIdeal X.V S m n b ⊔ Two.centralCoordinateIdeal _ D _) 𝔷) J ∧
      J.comap ((Two.inc _ D _).comp (plainDataHom _ D _)) = RankInduction₂.hecke ((RankInduction₂.split D b n).locus (X.𝔜.pt 0 _) S) := by rw [← e, Two.put, Two.inc]; exact h
  rw [e] at z₁ z₂; rw [← Two.TwoFlagJets.inc_w] at ribbonData
  exact ⟨_, _, (Two.inc _ D _).toRingHom, (Two.zetaTurnAlgHom _ D _).toRingHom, _, J, 𝔷, ribbonData, q, le, z₁, z₂, fun m => TwoFlagLocus₂.push _ ((sm b (by simp)).cut m) z₁ Two.TwoFlagJets.onC_le.1,
    fun m => TwoFlagLocus₂.push _ ((sm (n + 1 + b) (by simp)).cut m) z₂ Two.TwoFlagJets.onC_le.2, hk, Two.TwoFlagJets.turn_dataP,
    fun r f => (Two.TwoFlagJets.exists_free r).imp fun _ h => ⟨h.1, h.2.trans (congrArg _ f)⟩, fun m _ _ n₁ n₂ => TwoFlagLocus₂.swaps e q (fun h => n₁ (z₁.le h)) fun h => n₂ (z₂.le h)⟩

end ArtinAllFields.EF.Rat.ThinPolynomials
