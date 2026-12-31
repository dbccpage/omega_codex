import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LayerComparison
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.KroneckerKernel
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx

theorem SmithTheory.isKerOf_map {N : ℕ} {E K R R' G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] [CommRing R'] [Group G]
    [MulSemiringAction G K] [SMulCommClass G E K] {P χ} {μ : Set (Af E) → R} {e : EqKer N K R G} (h : BrauerQuotient.IsKerOf P χ μ e) (φ : R →+* R') :
    BrauerQuotient.IsKerOf P (φ.toMonoidHom.comp χ) (φ ∘ μ) fun s U => φ (e s U) := by
  obtain ⟨d, b, c, h, ⟨u, pw⟩, rfl⟩ := h
  refine ⟨d, b, fun s U => φ (c s U), ⟨⟨by ext; simp [h.nil], fun s a => (h.dist s a).map φ.toAddMonoidHom, fun s U a t j => by simp [h.supp s U a t j], ?_⟩,
    fun s l => by ext; simp [h.deg s l], fun s U a t => by rw [← ArtinSoluble.Z.K.map_cob φ, h.closed s U a t, map_zero]⟩,
    ⟨u, by simpa [Kron.cube, Kron.kuhn, Units.smul_def] using pw.dist.map φ.toAddMonoidHom,
      fun U t => by simpa [Kron.cube, Kron.kuhn, Units.smul_def] using congrArg φ (pw.pi U t)⟩, funext₂ fun _ _ => ArtinSoluble.Z.K.map_prism φ ..⟩
  rintro _ ⟨γ, rfl⟩ s U a t
  exact (map_mul φ _ _).symm.trans (congrArg φ (h.sym _ ⟨γ, rfl⟩ s U a t))

variable {p N n c₀ i s d : ℕ} [Fact p.Prime] [NeZero N] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] [Algebra ℤ_[p] k]
  [StableData p] [Stable p] {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {E D Q B C α : Type} [Preorder C] [CommGroup D] [CommGroup Q] [Finite Q] [Field E] [NumberField E] [∀ i, Algebra E (K i)] {g : MulAut Q}
  {τ : ∀ k, Torus (K k) N →* D × Q} {la : ∀ i, (Af (K i))ˣ → α → k × D} (T : Stage n X S (fun i => algebraMap E (K i)) g c₀ τ la)

theorem Stage.rung (h : i < n) (U : Levels C g) (V : LatMap p B g n) (deep : IsNeatQuotient p n S τ (⨆ c, U.U c)) (sm₀ sm cl₀ cl) {e₀ : Ker N N (K i) k}
    {e : Ker N N (K (i + 1)) k} (Z₀ : letI := T.act; SphericalZetaLift (T.galLev i h.le) e₀) (Z : letI := T.act; SphericalZetaLift (T.galLev (i + 1) h) e)
    (hs : ∀ i ≤ n, (S i).ncard ≤ s) (hd : ∀ i ≤ n, deg (K i) ≤ d) {P χ} {μ : Set (Af E) → k} (base : BrauerQuotient.IsBase (X (i + 1)) P χ μ)
    (sc : letI := T.act; ∀ i, SMulCommClass (Cyc p i) E (K i)) (ker₀ : letI := T.act; BrauerQuotient.IsKerOf P (χ ^ p) (μ ^ p) Z₀.e)
    (ker : letI := T.act; BrauerQuotient.IsKerOf P χ μ Z.e) :
    Nonempty (Pat.LayerLinkData (T.toLayer h.le U V sm₀ cl₀ Z₀) (T.toLayer (i := i + 1) h U V sm cl Z) ((𝟭 C).prod (GammaSpaceModel.Mid.down B (GammaSpaceModel.step p i)).toFunctor)
      ((𝟭 C).prod (GammaSpaceModel.Mid.up B (GammaSpaceModel.step p i)).toFunctor) (fun c => (𝟙 c.1, GammaSpaceModel.Mid.c B (GammaSpaceModel.step p i))) (SmithTheory.bound N s d)) := by
  let _ := T.act
  let φ := algebraMap k (MonoidAlgebra k D)
  have co {j m} {c : EqKer N (K j) k (Cyc p j)} (h : (eqSite N k (Cyc p j) (X j) (S j)).IsCocycle m c) :
      (eqSite N _ (Cyc p j) (X j) (S j)).IsCocycle m fun s U => φ (c s U) := by
    refine ⟨⟨by ext1; simp [h.nil], fun s a => (h.dist s a).map φ.toAddMonoidHom, fun s U a t j => by simp [h.supp s U a t j], ?_⟩,
      fun s l => by ext1; simp [h.deg s l], fun s U a t => by rw [← ArtinSoluble.Z.K.map_cob φ, h.closed s U a t, map_zero]⟩
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩) s U a t
    · simpa only [one_mul] using congrArg φ (h.sym _ (.inl ⟨γ, rfl⟩) s U a t)
    · simpa only [one_mul] using congrArg φ (h.sym _ (.inr ⟨γ, rfl⟩) s U a t)
  obtain ⟨m, a, un, red⟩ := (T.layer i h).reduces (T.galLev i h.le) (T.ι_emb i h) (P := P) (χ := φ.toMonoidHom.comp χ) (μ := φ ∘ μ)
    ⟨SmithTheory.char_groupRing, base.rank, base.ne, base.side, fun a => (congrArg φ (base.one a)).trans φ.map_one, base.unit.imp fun _ u => ⟨u.1, u.2.map φ⟩⟩
    Z.fund Z₀.fund (co Z.cocycle) (co Z₀.cocycle) (SmithTheory.isKerOf_map ker φ) (by convert SmithTheory.isKerOf_map ker₀ φ using 1 <;> ext1 <;> simp)
  exact T.layer_comparison_of_reduces h U V deep sm₀ sm cl₀ cl Z₀ Z hs hd (un.mul ((Group.isUnit a).map (φ.toMonoidHom.comp χ))).unit red

end ArtinAllFields.SphereSpectrum
