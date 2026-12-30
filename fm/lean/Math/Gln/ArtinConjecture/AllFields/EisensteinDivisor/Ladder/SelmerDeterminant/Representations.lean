import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Characters
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.ZetaExpansion
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}
  {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem toCl_inertia' {w : Place p} (hw : w ∉ S) (g : F.G) (h : ↑g ∈ w.I) : S.toCl g = 1 :=
  ((S.has_iff_continuous S.toCl.toMonoidHom).1 fun g m => (QuotientGroup.eq_one_iff g).2 m).2 w hw g h

theorem jacobson_le {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (φ : Γ →ₜ* Δ) :
    Ring.jacobson (Iwasawa O Γ) ≤ (Ring.jacobson (Iwasawa O Δ)).comap (push O φ).toRingHom := by
  rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal]
  exact fun a m u => m (IsUnit.of_map (push O φ) a u)

theorem contOver_pull [IsLocalRing R] (z : Pt O Γ R) {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (φ : Δ →ₜ* Γ) :
    letI := z.toAlgebra
    (z.pull φ).ContOver (Iwasawa O Γ) := by
  let _ := z.toAlgebra
  exact ⟨push O φ, ⟨fun a u => IsUnit.of_map (push O φ) a u⟩, fun μ => by
    show z (push O φ μ) - z (push O φ μ) ∈ maximalIdeal R
    simp⟩

theorem exists_nil [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (n + 1)) R} (h : S.IsSeedPt x.centre) :
    ∃ k : ℕ, S.eis O _ ^ k ≤ RingHom.ker x := by
  obtain ⟨k, e⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at e
  exact ⟨k, (Ideal.pow_right_mono h.eis_le k).trans ((Ideal.le_comap_pow x k).trans (Ideal.comap_mono e.le))⟩

theorem exists_flagged_representation [IsLocalRing R] [IsArtinianRing R] (hC : Th.Carries S n) (h : IsChainPt 𝔰) (z : Pt O Γ R)
    (φ : S.Tor (n + 1) →ₜ* Γ) (x : Pt O (S.Tor (n + 1)) R) (e : x = z.pull φ) (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) :
    letI := z.toAlgebra
    ∃ P : GPt F n R, P.Above x ∧ Th.Matches x P ∧ IsFlagged S (Iwasawa O Γ) P := by
  have : CA.IsCNL R := {}
  have h' := h.of_le hx.near.seed hs
  have ch := h'.chain
  choose a a0 a1 using hx.near.seed.exists_isT h.large
  obtain ⟨P, ab, mt, -, fl⟩ := hC x hx ch (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (ch _ _ rfl)⟩
  obtain ⟨k, nil⟩ := exists_nil hx.near.seed
  let _ := z.toAlgebra
  refine ⟨P, ab, mt, ?_⟩
  let _ := x.toAlgebra
  replace fl : IsFlagged S (S.𝔸 O (n + 1)) P := fl (.id R) k nil
  exact fl.map _ (jacobson_le (O := O) φ) (.id R) fun μ => by subst e; rfl

section
variable {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R}

def flaggedMatrixRep (f : IsFlagged S A P) : MatRep F.G (Fin (n + 1)) R :=
  ⟨⟨P.mat, by rw [GPt.mat, f.one]; exact toMat_one ..⟩, fun g h => by simp only [GPt.mat, f.mul]; exact toMat_orderMul ..⟩

theorem flaggedMatrixRep_apply (f : IsFlagged S A P) (g : F.G) : flaggedMatrixRep f g = P.mat g := rfl

theorem isRep_flaggedMatrixRep [IsLocalRing A] (hp : (p : A) ∈ maximalIdeal A) (f : IsFlagged S A P) : (flaggedMatrixRep f).IsRep A S.set where
  p_mem := hp
  cont := fun i j => (IsCont.const (wt P.t i j)).mul (f.cont_y i j)
  unr := fun g m => by
    show toMat P.t (P.x g).y = 1
    rw [f.unr g m]; exact toMat_one ..

theorem isRep_twist [IsLocalRing A] {ρ : MatRep F.G (Fin (n + 1)) R} (h : ρ.IsRep A S.set) (le : S ≤ V) (χ : V.LevelClassGroup →* Rˣ)
    (hχ : IsCont A fun g : F.G => (χ (V.toCl g) : R)) : (ρ.twist (χ.comp V.toCl.toMonoidHom)).IsRep A V.set where
  p_mem := h.p_mem
  cont := fun i j => hχ.mul (h.cont i j)
  unr := fun g m => by
    obtain ⟨w, hw, hg⟩ := m
    have := h.unr g ⟨w, fun e => hw (le e), hg⟩
    simp [this, toCl_inertia' hw g hg]

theorem charpolyRev_eq [CA.IsCNL A] {ρ ρ' : MatRep F.G (Fin (n + 1)) R} (h : ρ.IsRep A T.set) (h' : ρ'.IsRep A T.set)
    (H : ∀ w ∉ T, ∀ φ : F.G, w.IsFrob F.G φ → (ρ φ).charpolyRev = (ρ' φ).charpolyRev) (g : F.G) :
    (ρ g).charpolyRev = (ρ' g).charpolyRev := by
  obtain ⟨q, o, -, -, nm, e, -⟩ := chebotarev T.isLevel.1 g.2 Set.countable_empty
  let φ : F.G := ⟨q.φ, o.isFrob.mem⟩
  have hk : ((g⁻¹ * φ : F.G) : 𝔾 p) ∈ ramKer F.K T.set := e
  have eq {σ : MatRep F.G (Fin (n + 1)) R} (hσ : σ.IsRep A T.set) : σ φ = σ g := by
    rw [← mul_inv_cancel_left g φ, map_mul, hσ.ramKer T.isLevel.stable hk, mul_one]
  rw [← eq h, ← eq h']
  exact H q.w (by simpa using nm 1) φ o.isFrob

end

theorem isCont_chr (z : Pt O Γ R) (c : V.LevelClassGroup →ₜ* Γ) :
    letI := z.toAlgebra
    IsCont (Iwasawa O Γ) fun g : F.G => ((z.pull c).chr (V.toCl g) : R) := by
  let _ := z.toAlgebra
  refine (((Lo.isCont_of (O := O) (G := Γ)).map (Algebra.linearMap (Iwasawa O Γ) R)).comp
    (c.continuous.comp V.toCl.continuous)).congr fun g => ?_
  simp [Pt.chr_pull, Pt.coe_chr, RingHom.algebraMap_toAlgebra]

end ArtinAllFields.EisensteinLadder.DeterminantLimits
