import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PolePatching.FiniteTypeStage
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PolePatching.NullHomotopyLift
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PolePatching.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
open IsLocalRing
variable {p N u : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ]
  {y : Datum N (StageRingProduct (TruncatedStageRing Λ)) S} {V : Tower N D.K (TruncatedStageRing Λ)}

theorem far_null (h : D.IsFin y u V) (ok : y.Ok) (st : Steady V) {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (j : ℤ) : ∃ c : ℕ, ∀ e, ∃ n,
    ∀ T : D.Ops N S (TruncatedStageRing Λ), FarMod n e T → ∀ (A A' : Type) [CommRing A] [CommRing A'] (x : StageRingProduct (TruncatedStageRing Λ) →+* A) (z : A →+* A'), FactorsThroughGerm x →
    (∀ a ∈ maximalIdeal Λ ^ (e + 1), z (x (algebraMap Λ _ a)) = 0) → ArtinAllFields.OperatorCalculus.RankAt z ((u : A) ^ c • (D.op x 𝒜 T).app ((D.sharp y).obj V)) j 0 := by
  classical
  obtain ⟨b, hb⟩ := ArtinAllFieldsProofs.FiniteTypeTowerStage.isFP_stage h ok
  have tw := h.isTower ok
  refine ⟨(2 * b + 1) * 2 ^ Fintype.card (Sh.Tame S × Fin N) * (b + 1 - j).toNat, fun e => ?_⟩
  obtain ⟨A₀, hA₀, rfl⟩ : ∃ A₀ : Set (Pos D.K), (A₀ = ∅ ∨ A₀ = .univ) ∧ 𝒜 = fun _ => A₀ := by
    rcases h𝒜 with rfl | rfl
    exacts [⟨∅, .inl rfl, rfl⟩, ⟨.univ, .inr rfl, rfl⟩]
  haveI : IsSt p (TruncatedStageRing Λ e) := ok.ring e
  obtain ⟨n, hn⟩ := (hb e).null D.X (ι := Sh.Tame S × Fin N) hA₀ j
  refine ⟨n, fun T hT A A' _ _ x z ae hz => ?_⟩
  set K := (2 * b + 1) * 2 ^ Fintype.card (Sh.Tame S × Fin N) * (b + 1 - j).toNat
  have key : (u : A) ^ K • (D.op x (fun _ => A₀) T).app ((D.sharp y).obj V) = (patchingFunctor x).map (X := fun i : StageIndex₂ =>
      (tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A₀)).obj ((D.sharp y).obj V i)) (Y := fun i : StageIndex₂ =>
      (tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A₀)).obj ((D.sharp y).obj V i))
      (fun i => ((u : TruncatedStageRing Λ i.1)) ^ K • (totMap ((T i).nat (idRel N _ (D.lev S i.2)) A₀)).app ((D.sharp y).obj V i)) := by
    rw [patF_map_smul x (fun i : StageIndex₂ => ((u : TruncatedStageRing Λ i.1)) ^ K)]
    congr 1
    rw [show (fun i : StageIndex₂ => ((u : TruncatedStageRing Λ i.1)) ^ K) = ((u : StageRingProduct (TruncatedStageRing Λ)) ^ K) from funext fun i => by simp, map_pow, map_natCast]
  rw [key]
  have hU : ∀ᶠ i : StageIndex₂ in (StageUltrafilter₃ : Filter StageIndex₂), e ≤ i.1 := by
    show {i : StageIndex₂ | e ≤ i.1} ∈ Filter.bind (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => (Ultrafilter.map (fun x => (j, x)) ArtinSoluble.NatHyperfilter : Filter StageIndex₂)
    rw [Filter.mem_bind']
    exact Filter.mem_of_superset (Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop e)) fun j (hj : e ≤ j) => by simp [hj]; exact (ArtinSoluble.NatHyperfilter : Filter ℕ).univ_mem
  refine ae.map_rankAt_mod z (𝔞 := Ideal.map (algebraMap Λ (StageRingProduct (TruncatedStageRing Λ))) (maximalIdeal Λ ^ (e + 1)))
    (Ideal.FG.map (IsNoetherian.noetherian _) _) (Ideal.map_le_iff_le_comap.2 fun a ha => by simpa using hz a ha) ?_
  filter_upwards [hT, hU, Num.isChart D ok] with i hi he hc
  haveI : IsSt p (TruncatedStageRing Λ i.1) := ok.ring i.1
  obtain ⟨_, _, -⟩ := ok.ring i.1
  obtain ⟨_, _, -⟩ := ok.ring e
  let φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e := Ideal.Quotient.factorₐ Λ (Ideal.pow_le_pow_right (by omega : e + 1 ≤ i.1 + 1))
  have surj : Function.Surjective φ := fun x => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal Λ ^ (e + 1)) x
    exact ⟨Ideal.Quotient.mk (maximalIdeal Λ ^ (i.1 + 1)) c, rfl⟩
  obtain ⟨B⟩ := st e i φ
  obtain ⟨M', U', c', s', top, hM, ov⟩ := ArtinAllFieldsProofs.FiniteTypeTowerStage.stage_over ok tw i hc φ.toRingHom B hA₀
  have r := hn (D.lev S i.2) (ArtinAllFieldsProofs.FiniteTypeTowerStage.isLev_lev ok i.2) M' hM U' c' s' ((T i).push φ.toRingHom (D.lev S i.2)) (hi φ)
  have r2 := ArtinAllFieldsProofs.FiniteTypeTowerStage.rankAt_lift (φ := φ.toRingHom) surj (IsNoetherian.noetherian _) ov (T i) ((u : TruncatedStageRing Λ i.1) ^ K) j
    (by simpa [map_pow, map_natCast] using r)
  refine r2.of_ker (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal Λ ^ (i.1 + 1)) a
    have hc : c ∈ maximalIdeal Λ ^ (e + 1) := Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk (maximalIdeal Λ ^ (e + 1)) c = 0 from ha)
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hc
  · by_contra hn'
    have ha' : ¬ IsUnit a := fun u' => hn' (u'.map _)
    have hnil : IsNilpotent a := (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal (R := TruncatedStageRing Λ i.1)).2 ((IsLocalRing.mem_maximalIdeal _).2 ha')
    exact (hnil.map φ.toRingHom).not_isUnit ha

end ArtinAllFields.EF.Op.BlockPoles

