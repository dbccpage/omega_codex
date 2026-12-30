import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.KatzLemmas
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Agreement.Masses
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}
variable (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hA : PartA Th n)
include P P₂ hA

theorem katzAt_of_sheet [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} (hx : Th.IsSheet (.univ O _) x) (h𝔰 : IsChainPt x.centre)
    (h : ∀ γ j f, Axis S γ → IsTestFn S f → nu Th γ j f x = 0) : KatzAt Th x.centre := fun y o l γ j f hγ hf => by
  obtain ⟨g, (rfl : x.map g = y), -⟩ := hx.lift _ y o l
  rw [KatzLemmas.nu_map P P₂ hA h𝔰 hx.on o hγ hf, h γ j f hγ hf, map_zero]

theorem spreads_katzAt [NeZero n] : Spreads (n := n) fun _ 𝔰 => KatzAt Th 𝔰 := by
  refine ⟨fun a b le => ⟨fun H _ _ _ y o l => H y o (l.trans le), KatzLemmas.near P P₂ hA a b le⟩, fun _ => KatzLemmas.level P P₂ hA, ?_⟩
  intro F S z η a hη H
  obtain ⟨X, _, _, x, u, e⟩ := KatzLemmas.exists_univ P a.1
  have c : IsChainPt x.centre := e ▸ a.1
  obtain ⟨θ, Ξ, hθ, hΞ⟩ := KatzLemmas.exists_both P P₂ hA c
  obtain ⟨𝔱, le, gen⟩ := BaseChange₃.exists_general c.seed
  obtain ⟨Y, _, _, y, s, rfl, -⟩ := (c.of_le gen.1 le).exists_sheet P
  obtain ⟨oy, _, -⟩ := s.spec P c.large
  have ox := (u.sheet.spec P c.large).1
  let 𝓝 := BaseChange₃.quots S y.centre ∪ (fun i : Fin (n + 1) × Fin (n + 1) => S.ratios (z.pt S) i.1 i.2) '' {i | i.1 ≠ i.2}
  have q : FiniteSetAgreement.MassesSupportedOnKernelOn θ Ξ x 𝓝 (fun _ => ∅) 0 := fun T γ V γ' cr ad j _ f => KatzLemmas.quiet P P₂ hA a hη H u.sheet e hθ hΞ cr fun w m =>
    (em (w ∈ S)).elim (a.subset ·) fun k => KatzLemmas.regular a fun i j ne => ad.2 _ (.inr ⟨(i, j), ne, rfl⟩) w m k
  have D : FiniteSetAgreement.Data Th y.centre θ Ξ 𝓝 fun _ => ∅ := ⟨P, hA, hθ, hΞ, le, gen, (BaseChange₃.finite_quots _).union ((Set.toFinite _).image _), fun _ m k => by
    obtain ⟨i, ne, rfl⟩ := m.resolve_left k; exact (BaseChange₃.ratios_free c.large.toFull a.seed ne).1, Set.subset_union_left, by simp⟩
  obtain ⟨g, rfl, inj⟩ := u.lift oy le
  intro R _ _ w o l γ j f hγ hf
  obtain ⟨k, rfl, -⟩ := u.lift o (l.trans e.ge)
  have m {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_map (j := j) r (.refl S) (ox.near.over le_rfl) hγ hf g (oy.near.over le)
  have d := AgreeMod.dvd_mass (j := j) hθ.reduces (.refl S) (oy.near.over le) hγ hΞ.reduces
    (FiniteSetAgreement.agree D oy (q.map hθ.reduces hΞ.reduces (ox.near.over le_rfl) (oy.near.over le) g.map_zero)) hf
  rw [zero_dvd_iff, m hθ.reduces, m hΞ.reduces, sub_eq_zero] at d
  rw [KatzLemmas.nu_map P P₂ hA c ox o hγ hf, KatzLemmas.nu_self P P₂ hA hθ hΞ ox le_rfl hγ hf, inj s d, sub_self, map_zero]

theorem katzXi_of_katzAt (h : ∀ {S : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))}, IsChainPt 𝔰 → KatzAt Th 𝔰) (hF : F.F1) (hd : S.IsDeep)
    (hS : S.Large) (le : S.DeepLE T) (hi : S.InfOrder S T) : Th.KatzXi S n T := KatzLemmas.katzXi P P₂ hA h hF hd hS le hi

end ArtinAllFields.EisensteinLadder
