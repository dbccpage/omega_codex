import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Gluing.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicErrors
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.GramDeterminants
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Spreading
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Descent
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Masses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Katz
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RankOne
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem Hyp.all (H : Hyp Th n) {Q : ∀ {F : Fld E} (S : F.Lev), Ideal (S.𝔸 O (n + 2)) → Prop} (h : Spreads Q)
    (gen : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), IsChainPt σ.Γ.x.centre → Q S σ.Γ.x.centre)
    {𝔰 : Ideal (S.𝔸 O (n + 2))} (h𝔰 : IsChainPt 𝔰) : Q S 𝔰 := by
  refine h.all (fun hF S hS => (EisensteinLadder.exists_larger_level_ready_std hF hS).mono Filter.univ_mem fun T _ _ r => ?_) h𝔰
  obtain ⟨σ⟩ := Site.nonempty H r
  obtain ⟨z, a, c, -, up⟩ := σ.exists_sd H
  refine ⟨z, a, c, fun V l b => ?_⟩
  obtain ⟨τ, le⟩ := up V l b
  have g := b.toIsChainPt.of_le (τ.minimal H).1 le
  exact (h.near b.toIsChainPt g le).2 (gen τ g)

variable (H : Hyp Th n)
include H

theorem Hyp.cyc_two : Cyc Th n 2 := Cyc.succ H (cyc_one H) (.inl rfl)

theorem Hyp.laws : Laws Th n := fun σ =>
  let ⟨a⟩ := σ.nonempty_arc H; (a.law H (H.cyc_two σ) (phi_eq_zero H H.cyc_two a)).1

theorem Hyp.cyc : ∀ m, Cyc Th n m
  | 0 => fun _ => ⟨by simp, by simp⟩
  | 1 => cyc_one H
  | m + 2 => Cyc.succ H (Hyp.cyc (m + 1)) (.inr ⟨m.succ_pos, H.laws⟩)

theorem Hyp.partA_succ : PartA Th (n + 1) := H.all (spreads_galAt H.one H.two _) fun σ _ =>
  have lifts {F : Fld E} {A} {S : F.Lev} {σ : Site Th n A S} (a : σ.Arc) := (a.law H (H.cyc_two σ) (phi_eq_zero H H.cyc_two a)).2
  let ⟨a⟩ := σ.nonempty_arc H
  a.galAt H (fun m => H.cyc m σ) (lifts a) (gram_eq_zero H H.laws H.cyc lifts a)

theorem Hyp.katzAt {𝔰 : Ideal (S.𝔸 O (n + 2))} : IsChainPt 𝔰 → KatzAt Th 𝔰 := by
  refine H.all (spreads_katzAt H.one H.two H.partA_succ) fun σ c => katzAt_of_sheet H.one H.two H.partA_succ σ.Γ.sheet c fun γ j f hγ hf => ?_
  obtain ⟨_, _, -⟩ := σ.domain_X H
  by_contra h
  have nu : ¬ IsUnit σ.t := fun u => (u.map σ.Γ.j).ne_zero ((σ.j_eq_zero H).2 dvd_rfl)
  obtain ⟨m, hm⟩ := FiniteMultiplicity.of_not_isUnit nu h
  exact hm (nuOrd H H.laws H.partA_succ _ σ γ j f hγ hf)

omit H in
theorem _root_.ArtinAllFields.Theory.partIII (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (M : Th.Moves) : Th.EisensteinDivisorTheorem := by
  suffices ∀ n, ∀ {F : Fld E}, F.F1 → ∀ {S : F.Lev}, S.IsDeep → S.Large → Th.IsGalois S n from fun _ a _ b c n => this n a b c
  intro n
  induction n using Nat.strong_induction_on with | _ n ih
  intro F hF S hd hS
  suffices PartA Th n ∧ ∀ T, S.DeepLE T → S.InfOrder S T → Th.KatzXi S n T from
    ⟨PartA.carries P this.1 hF hd hS, fills_of_carries P hF hd hS (PartA.carries P this.1 hF hd hS), this.2⟩
  rcases n with _ | n
  · exact ⟨partA_zero P, fun T le _ => katzXi_zero P hS le⟩
  have H : Hyp Th n := ⟨P, P₂, fun a _ b c k hk => ih k (by omega) a b c, fun {F A S} σ 𝒬 h𝒬 => by
    obtain ⟨Q, hQ, s⟩ := σ.Γ.exists_symbols ⟨P, P₂, M, fun F' h T b c k hk => ih k (by omega)
      (h.elim (· ▸ σ.Γ.ready.base.f1) fun ⟨_, s⟩ => s.f1.2) b c⟩ h𝒬
    refine ⟨Q, fun w hw v hv => hQ ?_, s⟩
    obtain ⟨g, hg, rfl⟩ := hv
    show F.prime ((g : 𝔾 p) • w.place) ∈ Q
    simpa [F.prime_smul hg] using hw⟩
  exact ⟨H.partA_succ, fun T => katzXi_of_katzAt P P₂ H.partA_succ H.katzAt hF hd hS⟩

end ArtinAllFields.EisensteinLadder
