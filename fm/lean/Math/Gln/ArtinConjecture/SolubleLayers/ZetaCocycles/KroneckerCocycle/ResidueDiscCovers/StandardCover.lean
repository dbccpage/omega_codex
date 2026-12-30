import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.ProductType
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MeasureOfForm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MixedPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MultiplicativePlace
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.AdditiveFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FourierTransform
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.ClassicalVectors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {C κ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : P.Boundary p C} {f : ℕ} [Field κ] [Fintype κ] [CharP κ p]

theorem exists_model (T : FlipDat X B f) (L : P.Cover B f κ) :
    ∃ (cs : FlipCst k p C f) (𝔾 : Grp k p) (Y : ∀ r, CoverType 𝔾 (T.cm cs r).ι (T.cm cs r).Φ (T.cm cs r).conn),
      (∀ r, idem (T.cm cs 0).mixedᶜ • (Y r).v = idem (T.cm cs 0).mixedᶜ • (Y 0).v) ∧
      ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n], ∃ sg : ℕ → ℤˣ, ∀ S ⊆ zeroAt (n := n) (T.cm cs 0).conn, ∀ Λ, IsForm S Λ →
        ∀ w ∈ (T.cm cs 0).mult, ∃ ν : (n × Bool → P.Phase.IntAwayPrime p) → AdelicDistribution k p n, (∀ α, IsDist (ν α)) ∧
          ∀ r x m, m ≠ 0 → ∀ s, T.IsDen s x → ∀ e, sg r • T.value L cs ν r s x m e =
            T.c (Λ (frac (T.cm cs r) (Y r) (schwartz (insert w X.conn) x m) e)) := by
  obtain ⟨z, hz⟩ := StandardCover.exists_roots X
  obtain ⟨cs, l₁, t₁, A, pl, side, fit₁, hA, val⟩ := StandardCover.exists_mixed T L z
  choose place hpl uniq using existsUnique_induces (k := k) X.ι
  have : Fintype X.conn := Set.Finite.fintype ((Set.finite_range place).subset fun w ⟨σ, _, h⟩ => ⟨σ, (uniq σ w h).symm⟩)
  choose F hF using fun w : X.conn => StandardCover.exists_fld X w.2.choose_spec.2
  choose l₂ t₂ μ₂ hw surj meas mom using fun w => StandardCover.exists_mult X z (F w)
  simp only [hF] at hw
  let J := Bool ⊕ {w : X.conn // ∀ u, (l₁ u).w ≠ w}
  have : Fintype J := .ofFinite _
  let l : J → StandardCover.Leg k X.ι := Sum.elim l₁ (l₂ ·.1)
  let t (r : ℕ) : ∀ j, (l j).LocalFactorType z := Sum.rec (t₁ r) (t₂ ·.1)
  have inj : Function.Injective fun j => (l j).w := by
    rintro (a | a) (b | b) e <;> simp only [l, Sum.elim_inl, Sum.elim_inr, hw] at e
    · exact congrArg _ (Bool.eq_iff_iff.2 (by rw [← side, ← side, e]))
    exacts [(b.2 a e).elim, (a.2 b e.symm).elim, congrArg _ (Subtype.ext (Subtype.ext e))]
  have m₁ r u : (l₁ u).w ∈ (T.cm cs r).mixed := (pl r).2.ge ⟨u, rfl⟩
  have m₂ r j : (l (.inr j)).w ∉ (T.cm cs r).mixed := fun h => ((pl r).2.le h).elim fun u e => j.2 u (e.trans (hw _))
  have range r : Set.range (fun j => (l j).w) = (T.cm cs r).conn := by
    refine (Set.range_subset_iff.2 ?_).antisymm fun w h => ?_
    · exact Sum.forall.2 ⟨fun u => (m₁ r u).1, fun j => (pl r).1.ge (.inr (by simp [l, hw]))⟩
    by_contra N
    exact N ⟨.inr ⟨⟨w, ((pl r).1.le h).resolve_left fun e => N ⟨.inl false, e.symm⟩⟩, fun u e => N ⟨.inl u, e⟩⟩, hw _⟩
  have fit r : ∀ j, (t r j).Fits (T.cm cs r).Φ := Sum.forall.2 ⟨fit₁ r, fun j τ =>
    iff_of_true (of_not_not fun N => m₂ r j ⟨(range r).le ⟨_, rfl⟩, _, N, StandardCover.ProductGroupLogarithms.ind _ τ⟩) (surj _ τ)⟩
  let 𝔏 : StandardCover.Legs k X.ι J := ⟨l, inj, fun j => (StandardCover.Fld.unr (l j).toFld).2.2.le, (Fintype.equivFinOfCardEq
    ((Fintype.card_congr (StandardCover.exists_equiv (T.cm cs 0) (l := l) (t := t 0) ⟨inj, range 0⟩ (fit 0)).choose).trans ((Fintype.card_coe _).trans (CMTypeData.card_Φ _)))).symm⟩
  have ok r : StandardCover.Legs.Ok (T.cm cs r) 𝔏 (t r) := ⟨range r, fit r, hz⟩
  refine ⟨cs, 𝔏.grp, fun r => (ok r).ty, fun r => 𝔏.ext_factorProj (Sum.forall.2 ⟨fun u => ?_, fun _ => rfl⟩), fun n _ _ _ => ?_⟩
  · rw [𝔏.factorProj_smul, 𝔏.factorProj_smul, StandardCover.ProductGroupLogarithms.j_idem, if_neg (by exact not_not.2 (m₁ 0 u)), zero_smul, zero_smul]
  choose sg hsg using fun r => (ok r).frac_eq n
  refine ⟨sg, fun S hS Λ hΛ w mult => ?_⟩
  choose μ₁ meas₁ dirac using fun u α => (l₁ u).exists_dirac (hA u α)
  let μ (α : n × Bool → P.Phase.IntAwayPrime p) (i : n) : ∀ j, ((l j).K → ℂ_[p]) →ₗ[ℂ_[p]] ArtinSoluble.C.Rec.M p (Fin (l j).d) := Sum.rec (fun u => μ₁ u (α (i, u))) (μ₂ ·.1)
  choose ν dist hν using fun α => StandardCover.exists_dist (T.cm cs 0) (l := l) ⟨inj, range 0⟩ (𝔏.εn n) hS hΛ mult (fun a => μ α a.1 a.2)
    (by rintro ⟨i, u | j⟩; exacts [meas₁ _ _, meas _])
  refine ⟨ν, dist, fun r x m m0 s den e => ?_⟩
  have conn : (T.cm cs r).conn = (T.cm cs 0).conn := (pl r).1.trans (pl 0).1.symm
  obtain ⟨Λ', hΛ'⟩ := StandardCover.form_clm hΛ (StandardCover.etale_cont (ι := X.ι) (T.cm cs 0).conn {w} x m0 e)
  let V (a : n × J) := (t r a.2).vec ((l a.2).localSchwartzFactor z ((l a.2).w ∈ insert w X.conn) (x a.1) m) (e a.1)
  obtain ⟨Θ, hΘ⟩ := StandardCover.exists_restrict (N := fun j : J => ArtinSoluble.C.Rec.M p (Fin (l j).d)) (Λ'.compContinuousMultilinearMap (StandardCover.tens (𝔏.εn n))) V
  rw [val n Θ ν r s x m e m0 den fun α => ?_]
  · rw [Units.smul_def, ← map_zsmul]
    refine congrArg _ ((congrArg _ (hΘ _ V (fun i u => ?_) fun _ _ => rfl)).trans ?_)
    · have : (l₁ u).w ≠ w := fun e => (m₁ 0 u).2.elim fun σ h => mult σ h.1 (e ▸ h.2)
      exact congrArg (fun P => (t₁ r u).vec ((l₁ u).localSchwartzFactor z P (x i) m) (e i)) (propext ((or_iff_right this).trans (side u)))
    refine (congrArg _ (hΛ' _)).trans ((map_zsmul Λ _ _).symm.trans (StandardCover.form_congr hΛ fun y hy => .trans ?_ (hsg r _ x m e m0 y (conn ▸ hS hy)).symm))
    rw [conn, StandardCover.etale_congr (P := insert w X.conn) (P' := {w}) (by rw [(pl 0).1]; ext; simp; tauto)]
    rfl
  rw [show (T.cm cs r).test x m e = (T.cm cs 0).test x m e by unfold CMTypeData.test; rw [(pl r).2, (pl 0).2]; rfl, hν α x m e m0]
  refine (hΛ' _).symm.trans (hΘ _ _ (fun i u => ?_) fun i j => ?_).symm
  · exact (congrArg _ (if_pos (m₁ 0 u))).trans (dirac _ _)
  · exact (congrArg _ (if_neg (m₂ 0 j))).trans ((mom _ _ _ _ m0).trans
      (congrArg (fun P => (t₂ j).vec ((l₂ j).localSchwartzFactor z P (x i) m) (e i)) (eq_true (.inr (by simp [l, hw]))).symm))

end ArtinSoluble.Z.K.ResidueDiscCover
