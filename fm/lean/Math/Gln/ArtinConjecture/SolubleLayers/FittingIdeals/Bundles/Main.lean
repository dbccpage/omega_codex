import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ResidualRank
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Main

namespace ArtinSoluble.R.Slice.LagrangianModules
open Bundle Setting Layer

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.LagrangianModules)
variable {L B : D.Layer} {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing} {T : Submonoid (Iwasawa X.Λ D.Γ)}

theorem reduced (hB : B.IsAnticyclotomic₂) (hc : B.Clean X.n ∨ y = ⊥) (h : B.Sufficient y Q) :
    Layers.Reduced C C.relabel B Q y := ⟨hB, h, fun t => C.reduces t hB hc h⟩

theorem charted (hB : B.IsAnticyclotomic₂) (hc : B.Clean X.n ∨ y = ⊥) (h : B.Sufficient y Q) : C.Charted B Q y :=
  (C.reduced hB hc h).charted

theorem _root_.ArtinSoluble.R.Layers.exists_pt (I : Ideal (Iwasawa X.Λ D.Γ)) [I.IsPrime] (hu : algebraMap X.Λ _ X.u ∈ I) :
    ∃ y : D.Pt X.toSliceRing, y.asIdeal.comap (X.reduction D.Γ).π = I := by
  have k : RingHom.ker (X.reduction D.Γ).π ≤ I := fun a ha => I.mem_of_dvd (((X.reduction D.Γ).ker a).1 ha) hu
  exact ⟨⟨_, Ideal.map_isPrime_of_surjective (X.reduction D.Γ).surj k⟩,
    (Ideal.comap_map_of_surjective _ (X.reduction D.Γ).surj I).trans (sup_eq_left.2 k)⟩

theorem splitOn (o) (hL : L.HasBottom X.n B) (hs : L.Splits Q)
    (h : ∀ y : D.Pt X.toSliceRing, (∀ t ∈ T, (X.reduction D.Γ).π t ∉ y.asIdeal) → B.Sufficient y Q) :
    (C.W o).SplitOn B.sub L.sub Q T := .of_local fun I _ hu hT => by
  obtain ⟨y, rfl⟩ := Layers.exists_pt I hu
  exact (C.charted hL.bottom.isAnticyclotomic (.inl hL.bottom.clean) (h y hT)).splitOn o
    ⟨hL.le, hs, fun w hw => hL.unram w fun x => hw (.inl x)⟩

theorem enlargeOn (o) (hL : L.HasBottom X.n B) (hs : L.Splits Q') (hQ : Q ⊆ Q')
    (h0 : ∀ t ∈ T, (X.reduction D.Γ).π t ≠ 0)
    (h : ∀ y : D.Pt X.toSliceRing, (∀ t ∈ T, (X.reduction D.Γ).π t ∉ y.asIdeal) →
      B.Sufficient y Q ∧ ∀ q ∈ Q', D.Simple y q) : (C.W o).EnlargeOn L.sub Q Q' T :=
  .of_local ((⊥ : D.Pt X.toSliceRing).asIdeal.comap (X.reduction D.Γ).π) (X.reduction D.Γ).π_u h0
    fun I _ hu hT => by
      obtain ⟨y, rfl⟩ := Layers.exists_pt I hu
      exact (C.charted hL.bottom.isAnticyclotomic (.inl hL.bottom.clean) (h y hT).1).enlargeOn o hQ (h y hT).2
        ⟨hL.le, hs, fun w hw => hL.unram w fun x => hw (.inl x)⟩

end ArtinSoluble.R.Slice.LagrangianModules
