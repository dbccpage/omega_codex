import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx Topology
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B B' : Blk N M K}

theorem kill (h : Halves p B B') (J J₀ : Subgroup (GA K M)) {𝒱 : Set (Af K)ˣ} (h𝒱 : 𝒱 ∈ 𝓝 1) : ∃ 𝒲 ∈ 𝓝 (1 : (Af K)ˣ), ∀ e k : ℕ, ∃ n : ℕ,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsLocalRing R] [IsArtinianRing R] (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (Δ : R),
      IsChar p (wild p K) δ → IsChar p (wild p K) δ' → IsSwap p B B' δ δ' →
      (∀ v ∈ B.V, ∀ I, NotBig I → ∃ a ∈ 𝒲, gap B δ v I a ∣ Δ) →
      ∀ (π₀ π π' : Rep.{0} R (GA K M)) (𝔟 : Ideal R) (q : π₀ ⟶ π), IsTerm X B.V J J₀ 𝒱 π₀ → Red 𝔟 q.hom.toLinearMap →
      IsSmoothRep π' → (∀ b ∈ 𝔟, ∀ y : π', b • y = 0) → (∀ y : π', (p : R) ^ e • y = 0) →
      ∀ φ : (Sh.par X (wild p K) δ B).obj π ⟶ (std (k + 1)).obj ((Sh.par X (wild p K) δ' B').obj π'), SupportedOffBigCell φ → φ ≫ (dS _).app _ = 0 →
        ∃ ψ, SupportedOffBigCell ψ ∧ Δ ^ n • φ = ψ ≫ (dS k).app _ ∧ (k = 0 → ψ = 0) := by
  refine (RadicalAnnihilation.kill_term X h J J₀ h𝒱).imp fun 𝒲 H => ⟨H.1, fun e k => (H.2 e k).imp fun n H => ?_⟩
  intro R _ _ _ _ δ δ' Δ ch ch' sw dv π₀ π π' 𝔟 q tm red sm tor tp φ bd cl
  have co := BigCellCochains.isCoch_atOne φ
  obtain ⟨β, cβ, nil, van, d⟩ := H R δ δ' Δ ch ch' sw dv π₀ π' tm sm tp (BigCellCochains.atOne φ ∘ₗ (indMap (parRel X (wild p K) δ B) q).toLinearMap)
    ⟨fun _ => co.len _, fun _ => co.lc _, fun b m f => co.eqv b m (indMap _ q f)⟩
    (fun f s => (BigCellCochains.atOne_standardDifferential φ (indMap _ q f) s).symm.trans (congrArg (fun Φ => ((Φ.hom (indMap _ q f)).1 s).1 1) cl))
    fun f z => bd (indMap _ q f) fun a n => (congrArg q.hom (z a n)).trans (map_zero _)
  obtain ⟨su, ψ, bψ, eq⟩ := RadicalAnnihilation.descend X h ch (by cases tm <;> exact Par.isSmoothRep_ind_obj) red tor cβ van
  refine ⟨ψ, bψ, BigCellCochains.atOne_ext (su.forall.2 fun f s => .trans ?_ (BigCellCochains.atOne_standardDifferential ψ _ s).symm), fun z => BigCellCochains.atOne_ext (su.forall.2 fun f s => (congrFun (eq f) s).trans ?_)⟩
  · exact (d f s).trans (congrArg (ArtinSoluble.Z.K.cob · s) (eq f).symm)
  · rcases s with _ | ⟨a, s⟩
    exacts [nil f, cβ.len f _ (by simp [z])]

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
