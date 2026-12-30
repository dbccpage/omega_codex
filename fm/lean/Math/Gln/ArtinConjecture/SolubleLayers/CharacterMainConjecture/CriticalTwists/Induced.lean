import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
noncomputable section
namespace ArtinSoluble.C.Mix.AlgebraicSequences₂
open Z Filter Topology Ultra
open PadicHodge (Qp)
open P (toPadicComplex₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {S T : Set (Place p)} {F : Flip B} {τ : GQ} {χ : Twist L}
  {𝒞 : Coeffs B} {A ν : Type} [CommRing A] [Fintype ν] [DecidableEq ν] {X : Family B L A} {κ : GQ → Finset ℤ}
  (Θ : Flipped X 𝒞 F κ) {y : A →+* 𝒞.C} (hy : 𝒞.emb.comp y ∈ X.pts) {ρ : MatRep L.toSubgroup ν (Qp p)} {α : Z.Form} {ψ₀ : GQ → ℂ_[p]}
  (h : IsInduced F τ (X.π (𝒞.emb.comp y)) ρ χ α ψ₀) (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ α.G) {w l : GQ → ℤ} (hw : ∀ g, α.wt g = {w g})

theorem wt_conj {G} (a : IsAlg B G ψ₀ w) (g h) : w g + w (Qb.conj * g) = w h + w (Qb.conj * h) := by
  obtain ⟨o, ν, c, v, -⟩ := PadicHeckeCharacter.isAlg_iff.1 a
  obtain ⟨E, _, rfl⟩ := Zeta.exists_field o
  obtain ⟨η, a, al, rfl, -⟩ := v.exists_hecke c
  have e := LocalCoefficients.Gal.alg_abs η al (Form.isHecke_ofHecke al).2
  have := Int.cast_injective ((e (Zeta.emb E g)).trans (e (Zeta.emb E h)).symm)
  simp only [PadicHeckeCharacter.emb_conj, Pi.neg_apply, Function.comp_apply] at this ⊢
  omega

include hK in
theorem fixed_of : IsFixedField K.toSubgroup ∧ α.G = fixedGrp K :=
  ⟨fun g e => (hK g).2 (e ▸ one_mem _), Subgroup.ext fun g => by simp [hK]⟩

include Θ hy
theorem field_eq : ∀ᶠ m in NatHyperfilter, (X.π (𝒞.emb.comp y) m).G = fixedGrp L := (MixedFunctionalEquation.fieldSeq Θ.flippable.fixed).unique (X.field _ hy)
omit hy in
theorem le_k : fixedGrp L ≤ F.k := fun g m => by simpa using Θ.flippable.le_k _ m

theorem of_isCrit {S' π'} (seq : IsSetSeq S S') (c : F.IsCrit τ (X.π (𝒞.emb.comp y)) S' χ π') : ∃ l Y, IsAlgSeq B S χ l S' Y ∧
    ∀ᶠ m in NatHyperfilter, (X.π (𝒞.emb.comp y) m).IsTwist B.ι (Y m) (π' m) ∧ (π' m).Critical (F.type τ) := by
  obtain ⟨Y, x, n, n0, lim, c⟩ := c
  have a : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp L) (S' m) (Y m) ∧ (∀ g ∈ fixedGrp L, Y m g ^ n = x g) ∧ ∃ l, IsAlg B (fixedGrp L) (Y m) l := by
    filter_upwards [c, field_eq Θ hy] with m ⟨a, b, t, _⟩ e
    obtain ⟨β, q, av⟩ := t.alg
    exact e ▸ ⟨a, b, (Ind.exists_wt av).imp fun _ w => ⟨β, q, av, w⟩⟩
  obtain ⟨_, -, e, l, b⟩ := a.exists
  refine ⟨l, Y, ⟨seq, lim, a.mono fun m ⟨c, e', l', b'⟩ => ⟨c, ?_⟩, n, n0, x, a.mono fun _ a => a.2.1⟩, c.mono fun _ c => c.2.2⟩
  rwa [smul_right_injective (GQ → ℤ) (Int.natCast_ne_zero.2 n0.ne') ((b.zpow n).unique ((b'.zpow n).congr fun g i => by simp [e g i, e' g i]))]

end ArtinSoluble.C.Mix.AlgebraicSequences₂
