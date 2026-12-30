import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Edge
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Family
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.FaceIntersection
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Site
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

def ZetaOperatorFamily.Reads (u : 𝔷.Units n S) {𝔦} (a : (𝔷.zetaAlphabet true S).Arc 𝔶 b C 𝔦) : Prop :=
  ∃ (M : GeometricPointModule a.R (𝔷.zetaAlphabet false S).L) (ρ₁ : (𝔷.zetaAlphabet false S).L → Module.End M.k M.V) (val₂ : _) (v : M.V) (f : M.V →ₗ[M.k] M.k), Function.Injective M.g ∧
    (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (a.g.comp (C.in₂ _ _).toRingHom) val₂ ∧
    ZetaOperatorFamily.IsProd u (M.g.comp a.g) ρ₁ (fun l => M.g (val₂ ((𝔷.zetaAlphabet false S).op _ l))) M.ρ ∧ ∀ w : FreeMonoid (𝔷.zetaAlphabet false S).L,
      M.g (a.val (FreeMonoid.lift ((𝔷.zetaAlphabet false S).op n) w)) = f (FreeMonoid.lift M.ρ w v) ∧
      M.g (a.val₁ (FreeMonoid.lift ((𝔷.zetaAlphabet false S).op C.k) w)) = f (FreeMonoid.lift ρ₁ w v)

variable (𝔷 C) in
theorem ZetaOperatorFamily.exists_arc (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔦 (u : 𝔷.Units n S),
    MC.Simple (𝔱.fr C.k S) 𝔱.𝔫 (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) → (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦 → ZetaOperatorFamily.IsUnits u C 𝔶 b →
    ∃ a : (𝔷.zetaAlphabet true S).Arc 𝔶 b C 𝔦, ZetaOperatorFamily.Reads u a := by
  filter_upwards [ArcLemmas.exists_site 𝔷 C y y' b, ArcLemmas.ArcCohomologyAlgebra.exists_factor (𝔷 := 𝔷) (C := C) y y' b, ZetaOperatorFamily.atEdge (𝔷 := 𝔷) (C := C) y y' b] with S site fac ed 𝔦 u si E U
  obtain ⟨ν, ⟨σ⟩⟩ := site 𝔦 (Nat.succ_le_succ E.whole.fits) si E
  have key {r t τ} (m : ArcLemmas.ArcCohomologyAlgebra.Meet σ (𝔷.zetaAlphabet r S) t τ) : (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker ((ResidueField.map m.q).comp σ.s)) ∧
      Nonempty (ArcLemmas.ArcCohomologyAlgebra.Factor b 𝔶 C u r t ((ResidueField.map m.q).comp σ.s) m.G (m.q ∘ m.val)) := by
    obtain ⟨e, F, fa, kill⟩ := m.face
    have un := ArcLemmas.ArcCohomologyAlgebra.unit σ E
    rw [← m.ker_s] at E
    exact ⟨E, fac r m.surj m.deforms m.cuts E U fa un m.ov m.ker (ArcLemmas.ArcCohomologyAlgebra.splits_map σ.splits (ResidueField.map m.q)) kill⟩
  obtain ⟨m, w⟩ := ArcLemmas.ArcCohomologyAlgebra.exists_meet σ E (ed 𝔦 si E)
    ⟨fun m => (key m).2.some.not_comp (key m).1 (m.ker (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))⟩ (𝔷.zetaAlphabet false S)
  exact (key m).2.some.arc (key m).1 m.deforms m.cuts w m.ker_s

end ArtinAllFields.EF.RankInduction₂.Purity₃
