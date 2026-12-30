import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Representations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.DeterminantLimits
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Topology
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Arithmetic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble ArtinSoluble.Net ArtinSoluble.Model Filter IsLocalRing Iwasawa Fld.Lev
open scoped Topology
attribute [local simp] flaggedMatrixRep_apply

variable {p : ℕ} [Fact p.Prime] {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra A R] [CommRing R'] [Algebra R R'] [Algebra A R']
  [IsScalarTower A R R'] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem isCont_of_sub' {T : Type} [TopologicalSpace T] (hp : (p : R) ∈ maximalIdeal R) (x : Pt O Γ R)
    (hA : x.ContOver A) [Algebra (Iwasawa O Γ) R'] (he : ∀ μ, algebraMap (Iwasawa O Γ) R' μ = algebraMap R R' (x μ))
    {f : T → R'} (hf : IsCont (Iwasawa O Γ) f) : IsCont A f := by
  obtain ⟨x₀, _, h⟩ := hA
  obtain ⟨j, hj⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have fin := FlagFilling.ScalarSelmerTopology.finite_agree (y := (algebraMap A R).comp x₀) hp h j
  refine FlagFilling.ScalarSelmerTopology.isCont_transfer x₀ _ fin (fun c hc => ?_) (pow_pos (Fact.out : p.Prime).pos j)
    (FlagFilling.ScalarSelmerTopology.pow_mem_agree hp h j) hf
  have := FlagFilling.ScalarSelmerTopology.mem_agree.1 hc
  rw [pow_succ, hj, zero_mul] at this
  rw [he, IsScalarTower.algebraMap_apply A R R', sub_eq_zero.1 this]
  rfl

theorem tends_of_sub {α : Type} (hp : (p : R) ∈ maximalIdeal R) (x : Pt O Γ R)
    (hA : x.ContOver A) [Algebra (Iwasawa O Γ) R'] (he : ∀ μ, algebraMap (Iwasawa O Γ) R' μ = algebraMap R R' (x μ))
    {l : Filter α} {f : α → R'} {L : R'} (hf : Tends (Iwasawa O Γ) l f L) : Tends A l f L := by
  classical
  obtain ⟨N, g, m, c⟩ := hf.exists_mem
  let _ : TopologicalSpace (Option α) := nhdsAdjoint none (l.map some)
  let h : Option α → R' := fun o => o.elim L fun a => if f a ∈ N then f a else L
  have ev : ∀ᶠ a in l, f a ∈ N := (c 0).mono fun a h => by
    have := N.add_mem (Submodule.smul_le_right h) m
    simpa using this
  have hh : IsCont (Iwasawa O Γ) h := by
    refine ⟨N, g, fun o => ?_, fun n o => ?_⟩
    · cases o with
      | none => exact m
      | some a => simp only [h, Option.elim]; split_ifs with e <;> assumption
    · cases o with
      | none =>
        rw [nhds_nhdsAdjoint_same]
        refine Filter.eventually_sup.2 ⟨by simp, Filter.eventually_map.2 ?_⟩
        filter_upwards [ev, c n] with a e d
        simpa [h, e] using d
      | some a =>
        rw [nhds_nhdsAdjoint_of_ne _ (by simp)]
        simp
  obtain ⟨M, gM, _, cM⟩ := isCont_of_sub' hp x hA he hh
  refine ⟨M, gM, fun n => ?_⟩
  have := cM n none
  rw [nhds_nhdsAdjoint_same] at this
  filter_upwards [ev, Filter.eventually_map.1 (Filter.eventually_sup.1 this).2] with a e d
  simpa [h, e] using d

omit [CA.IsCNL A] [IsLocalRing R] [IsArtinianRing R] in
theorem natCast_mem [IsLocalRing A] (x : Pt O Γ A) [IsLocalHom x] : (p : A) ∈ maximalIdeal A := by
  have := map_nonunit x (p : Iwasawa O Γ) (PComplete.mem_maximalIdeal p (Iwasawa O Γ))
  rwa [map_natCast] at this

omit [IsArtinianRing R] in
theorem contOver_sub {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] {y : Pt O Γ R} (hA : y.ContOver A)
    (φ : Δ →ₜ* Γ) : (y.pull φ).ContOver A := by
  obtain ⟨x₀, l₀, e₀⟩ := hA
  exact ⟨x₀.pull φ, ⟨fun a u => IsUnit.of_map (push O φ) a (l₀.1 _ u)⟩, fun μ => e₀ _⟩

variable {E : ImagQuad p} {F : Fld E} {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem spec_eq [Module.FaithfullyFlat R R'] (hF : Th.Fills S n) (h : IsChainPt 𝔰) (le : S.DeepLE T)
    (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (P : GPt F n R) (hy : Th.IsPointOfSheet y.fst) (hs : y.fst.centre ≤ 𝔰) (hA : y.ContOver A)
    (fl : IsFlagged S A P) (ab : P.Above y.fst) (ρ : MatRep F.G (Fin (n + 1)) R)
    (hρ : ∀ g, ρ g = (y.snd.chr (T.toCl g) : R) • P.mat g)
    [Algebra (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) R']
    (he : ∀ μ, algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) R' μ = algebraMap R R' (y μ))
    (ρ' : MatRep F.G (Fin (n + 1)) R') (hρ' : ρ'.IsRep (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) T.set)
    (cp : ∀ w ∉ T, ∀ φ : F.G, w.IsFrob F.G φ → (ρ' φ).charpolyRev =
      ((Th.hecke y.fst (F.prime w)).comp (Polynomial.C (y.snd.chr (T.toCl φ) : R) * Polynomial.X)).map (algebraMap R R'))
    {H : Subgroup F.G} (hH : H ≤ MonoidHom.ker ρ') {σ : Type} [Fintype σ] [DecidableEq σ]
    {D : Stage H → Matrix σ σ (MonoidAlgebra ℤ F.G)} {u}
    (hD : (Eqns.symbol (inertiaOff F.G T.set) (T.set \ E.P)).IsModel p D u)
    (ξ : R) (hξ : algebraMap R R' ξ = (ρ'.limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det) :
    Ideal.span {ξ} = ρ.selmerDetIdeal A T.set (T.set \ E.P) := by
  have hp : (p : R) ∈ maximalIdeal R := map_natCast y.fst p ▸ (h.of_le hy.near.seed hs).seed.eis_le p_mem_eis
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := {}
  have hpA : (p : A) ∈ maximalIdeal A := by
    obtain ⟨x₀, l₀, -⟩ := id hA
    exact natCast_mem x₀
  obtain ⟨-, mt⟩ := hF A y.fst P hy.near.seed (h.of_le hy.near.seed hs).chain (contOver_sub hA _) fl ab
  have hχ : IsCont A fun g : F.G => (y.snd.chr (T.toCl g) : R) := by
    obtain ⟨x₀, _, e₀⟩ := id hA
    exact FlagFilling.ScalarSelmerTopology.isCont_of_sub _ hp y x₀ e₀ _ (isCont_chr y (.inr _ _))
  have hr : ρ.IsRep A T.set := by
    have := isRep_twist (isRep_flaggedMatrixRep hpA fl) le.le y.snd.chr hχ
    convert this
    refine DFunLike.ext _ _ fun g => ?_
    simp [hρ]
  have hR : ρ'.IsRep A T.set := ⟨hpA, fun i j => isCont_of_sub' hp y hA he (hρ'.cont i j), hρ'.unr⟩
  have hZ := Selmer.balanced_xi F.le T.isLevel
  have cpe (g : F.G) : ((ρ.base R') g).charpolyRev = (ρ' g).charpolyRev :=
    charpolyRev_eq (hr.base R') hR (fun w hw φ hφ => by
      rw [cp w hw φ hφ, mt w (fun m => hw (le.le m)) φ hφ, ← Amitsur.charpolyRev_smul, ← hρ]
      simp [Amitsur.charpolyRev_map]) g
  have sel : (ρ.base R').selmerDetIdeal A T.set (T.set \ E.P) = ρ'.selmerDetIdeal A T.set (T.set \ E.P) := by
    simpa using Selmer.selIdeal_prodRev hZ (hr.base R') (fun _ : Unit => hR) fun g => by
      simpa using cpe g
  have lim : (ρ'.limMat A (stages H) D).det = algebraMap R R' ξ := by
    rw [hξ]
    exact (hR.cont.tends_det_block hpA (stages H) D).unique
      (tends_of_sub hp y hA he (hρ'.cont.tends_det_block hρ'.p_mem (stages H) D))
  rw [hr.selmerDetIdeal_base R' hZ, hZ.selIdeal_eq_lim hD hR hH, lim] at sel
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := R) (B := R') (ρ.selmerDetIdeal A T.set (T.set \ E.P)), sel,
    ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_eq_self_of_faithfullyFlat]

end ArtinAllFields.EisensteinLadder.DeterminantLimits
