import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements

noncomputable section
namespace DworkFamily.M
open Polynomial IntermediateField KummerLagrangeResolvent

theorem KummerLagrangeResolvent.lift_pi {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (w : Ω) (g : Ω ≃ₐ[k] Ω)
    (hg : g w = w) : ∃ gF : Ω ≃ₐ[k⟮w⟯] Ω, ∀ z, gF z = g z := by
  have hfix : ∀ x ∈ k⟮w⟯, g x = x :=
    (forall_mem_adjoin_smul_eq_self_iff k (S := {w}) g).2 (by simpa using hg)
  exact ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (fun x => hfix x x.2), fun _ => rfl⟩

theorem KummerLagrangeResolvent.fix_aeval {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {w : Ω} (g : Ω ≃ₐ[k] Ω)
    (hg : g w = w) (p : k[X]) : g (aeval w p) = aeval w p := by
  have := Polynomial.aeval_algHom_apply (g : Ω →ₐ[k] Ω) w p
  rw [show (g : Ω →ₐ[k] Ω) w = w from hg] at this
  exact this.symm

theorem kummer_covers_holds : KummerCoversOfLine := by
  intro k _ _ _ Ω _ _ _ w H S Z hw halg hH hcomm hopen hine
  have : Algebra.IsAlgebraic k⟮w⟯ Ω := halg
  have : IsGalois k⟮w⟯ Ω := galois_of
  let ι : (Ω ≃ₐ[k⟮w⟯] Ω) →* (Ω ≃ₐ[k] Ω) :=
    { toFun := fun a => a.restrictScalars k, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hιPi : ∀ a, ι a ∈ GaloisGroupFixing k Ω w := fun a => a.commutes (AdjoinSimple.gen k w)
  let Hs := H.comap ι
  obtain ⟨M, hM, hM'⟩ := eigen_exists k Hs S (fun g hg => hopen _ (hιPi g) (fun y hy => hg y hy))
    (fun g h => by
      show ι _ ∈ H
      simp only [map_mul, map_inv]
      exact hcomm _ (hιPi g) _ (hιPi h))
  have hex : ∀ a : k, ∃ t : Ω, t ^ M = w - algebraMap k Ω a := fun a =>
    IsAlgClosed.exists_pow_nat_eq _ hM
  choose y hy using hex
  refine ⟨M, y, hM, fun a _ => hy a, fun g hg hgy => ?_⟩
  by_contra hgH
  have hιl : ∀ (g : Ω ≃ₐ[k] Ω) (gF : Ω ≃ₐ[k⟮w⟯] Ω), (∀ z, gF z = g z) → ι gF = g :=
    fun g gF h => AlgEquiv.ext h
  obtain ⟨gF, hgF⟩ := lift_pi w g hg
  have hgFH : gF ∉ Hs := fun h => hgH (by
    have : ι gF ∈ H := h
    rwa [hιl g gF hgF] at this)
  obtain ⟨v, hv0, ⟨f, hf⟩, hfix, hne⟩ := hM' gF hgFH
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (f : Ω)).1 f.2
  have hf' : v ^ M = (f : Ω) := hf
  have hvM : v ^ M ≠ 0 := pow_ne_zero _ hv0
  have hq0 : aeval w q ≠ 0 := fun h => hvM (by rw [hf', hpq, h, div_zero])
  have hp0 : aeval w p ≠ 0 := fun h => hvM (by rw [hf', hpq, h, zero_div])
  let R : k[X] := p * q ^ (M - 1)
  let u : Ω := v * aeval w q
  have hu0 : u ≠ 0 := mul_ne_zero hv0 hq0
  have hu : u ^ M = aeval w R := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    simp only [u, R, mul_pow, hf', hpq, map_mul, map_pow, Nat.add_sub_cancel]
    field_simp
    ring
  have hR : R ≠ 0 := fun h => by
    rw [h, map_zero] at hu
    exact pow_ne_zero M hu0 hu
  have hdvd : ∀ a, a ∉ Z → M ∣ R.rootMultiplicity a := fun a ha =>
    kummer_dvd w u a M hM R hR hw hu (fun O hPl g' hg' => by
      have h1 : g' ∈ H := hine a O ha hPl hg'
      have hg'w : g' w = w := hH h1
      obtain ⟨gF', hgF'⟩ := lift_pi w g' hg'w
      have h2 : gF' ∈ Hs := by
        show ι gF' ∈ H
        rwa [hιl g' gF' hgF']
      simp only [u]
      rw [map_mul, fix_aeval g' hg'w, ← hgF', hfix gF' h2])
  have hfin := fix_of_factor w Z M hM y (fun a _ => hy a) R hR hdvd u hu0 hu g hg hgy
  simp only [u] at hfin
  rw [map_mul, fix_aeval g hg] at hfin
  exact hne (by rw [hgF]; exact mul_right_cancel₀ hq0 hfin)

end DworkFamily.M
