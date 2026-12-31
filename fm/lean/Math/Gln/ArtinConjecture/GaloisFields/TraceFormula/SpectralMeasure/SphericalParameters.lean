import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
set_option autoImplicit false
open NumberField Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeRangeMeasurable
variable {k : Type} [Field k] [NumberField k]

def A (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (b : Multiset ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ b

theorem a_iff {f : RamanujanSelberg.Form k} (hf : ArtinGalois.Aut.Sph f.φ) {π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)} (hU : π.Unitary)
    (hL : ∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a) (v : RamanujanSelberg.Pl k) (b : Multiset ℂ) :
    A f v b ↔ (π.loc v).Sph ∧ RamanujanSelberg.satR π v = b := by
  constructor
  · rintro ⟨ψ, hψ, h0, hs⟩
    obtain ⟨ψ', hc, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ h0 hs
    obtain ⟨π', -, hL'⟩ := ArtinGaloisProofs.b1_b91.link (⟨f.n, f.pos, ψ', hc⟩ : RamanujanSelberg.Form k)
    have e : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
      filter_upwards [hf, hu] with u hfu hu'
      obtain ⟨a, ha⟩ := hfu
      rw [(hL' u a (hu' a ha)).2, (hL u a ha).2]
    obtain ⟨-, hsph, hsat⟩ := RamanujanSelberg.strongMultiplicityOneSatake_holds k f.n π' π f.pos e v
    obtain ⟨h1, h2⟩ := hL' v b hv
    exact ⟨hsph.1 h1, hsat.symm.trans h2⟩
  · rintro ⟨hs, rfl⟩
    obtain ⟨g, hn, hg, -⟩ := RamanujanSelberg.up k ⟨⟨f.n, π⟩, f.pos, hU⟩
    obtain ⟨n0, pos0, φ0, c0⟩ := g
    dsimp only at hn hg
    subst hn
    refine ⟨φ0, Submodule.subset_span ⟨hf, c0, Eventually.of_forall fun u a ha => ?_⟩, c0.ne, hg v hs⟩
    obtain ⟨h1, h2⟩ := hL u a ha
    exact h2 ▸ hg u h1

theorem tw_cancel (v : RamanujanSelberg.Pl k) (t : ℝ) (s : Multiset ℂ) :
    (s.map fun z : ℂ => z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))).map
      (fun z : ℂ => z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) = s := by
  have hq : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
    have : (SymplecticTransfer.qv v : ℝ) ≠ 0 := by
      show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0
      exact Nat.cast_ne_zero.2 (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    exact_mod_cast this
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
  simp only [Function.comp_apply, id, mul_assoc, ← Complex.cpow_add _ _ hq, neg_add_cancel, Complex.cpow_zero, mul_one]

theorem unitary_tw {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hU : π.Unitary) (t : ℝ) :
    (π.twAbs ((t : ℂ) * Complex.I)).Unitary := by
  obtain ⟨s, hs, hc⟩ := hU
  refine ⟨_, ?_, π.cen_twAbs _ hc⟩
  simp [hs]

variable (k) in
def CuspidalTwistClassIndex : Type := {p : Σ m : {m : ℕ // 0 < m}, {π : AutomorphicRepresentationsGL.Cusp k (Fin m.1) // SimpleTraceFormula.Triv 1 π} //
  ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, (p.2.1.loc v).Sph}

def CuspidalTwistClassIndex.n (p : CuspidalTwistClassIndex k) : ℕ := p.1.1.1
def CuspidalTwistClassIndex.c (p : CuspidalTwistClassIndex k) : AutomorphicRepresentationsGL.Cusp k (Fin p.n) := p.1.2.1

instance : Countable (CuspidalTwistClassIndex k) := by
  have : ∀ m : {m : ℕ // 0 < m}, Countable {π : AutomorphicRepresentationsGL.Cusp k (Fin m.1) // SimpleTraceFormula.Triv 1 π} := fun m =>
    ArtinGaloisProofs.sm2_count.countable_triv k m.1 m.2 one_pos
  unfold CuspidalTwistClassIndex
  infer_instance

def tw (p : CuspidalTwistClassIndex k) (v : RamanujanSelberg.Pl k) (t : ℝ) : Multiset ℂ :=
  (RamanujanSelberg.satR p.c v).map fun z : ℂ => z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

theorem core_fwd (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) : ∃ (p : CuspidalTwistClassIndex k) (t : ℝ), p.n = f.n ∧
    ∀ v b, A f v b → (p.c.loc v).Sph ∧ b = tw p v t := by
  obtain ⟨π, hU, hL⟩ := ArtinGaloisProofs.b1_b91.link f
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.sm2_count.exists_triv π f.pos hU 1
  have hae : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, (π.loc u).Sph := by
    filter_upwards [hf] with u hu
    obtain ⟨a, ha⟩ := hu
    exact (hL u a ha).1
  let p : CuspidalTwistClassIndex k := ⟨⟨⟨f.n, f.pos⟩, ⟨π.twAbs ((t : ℂ) * Complex.I), ht⟩⟩,
    hae.mono fun u h => ArtinGaloisProofs.sm2_count.sph_tw π _ u h⟩
  refine ⟨p, t, rfl, fun v b hA => ?_⟩
  obtain ⟨h1, h2⟩ := (a_iff hf hU hL v b).1 hA
  exact ⟨ArtinGaloisProofs.sm2_count.sph_tw π _ v h1, h2.symm.trans (ArtinGaloisProofs.sm2_count.satake_eq_map_satake_twistAbs π _ v h1)⟩

theorem exists_spherical_form_of_index (p : CuspidalTwistClassIndex k) (t : ℝ) : ∃ f : RamanujanSelberg.Form k, f.n = p.n ∧ ArtinGalois.Aut.Sph f.φ ∧
    ∀ v, (p.c.loc v).Sph → A f v (tw p v t) := by
  obtain ⟨⟨⟨n, hn⟩, ⟨π0, htr⟩⟩, hae0⟩ := p
  let π := π0.twAbs (-((t : ℂ) * Complex.I))
  have hU : π.Unitary := by
    have := unitary_tw π0 (ArtinGaloisProofs.sm2_count.unitary_of k n one_pos htr) (-t)
    simpa [neg_mul] using this
  have hae : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, (π.loc u).Sph :=
    hae0.mono fun u h => ArtinGaloisProofs.sm2_count.sph_tw π0 _ u h
  have hsat : ∀ v, (π0.loc v).Sph → RamanujanSelberg.satR π v =
      (RamanujanSelberg.satR π0 v).map fun z : ℂ => z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := fun v h => by
    rw [ArtinGaloisProofs.sm2_count.satake_eq_map_satake_twistAbs π0 (-((t : ℂ) * Complex.I)) v h, tw_cancel]
  obtain ⟨g, hgn, hg, -⟩ := RamanujanSelberg.up k ⟨⟨n, π⟩, hn, hU⟩
  obtain ⟨n0, pos0, φ0, c0⟩ := g
  dsimp only at hgn hg
  subst hgn
  let f : RamanujanSelberg.Form k := ⟨n0, pos0, φ0, c0⟩
  have hf : ArtinGalois.Aut.Sph f.φ := hae.mono fun u h => ⟨_, hg u h⟩
  obtain ⟨π', hU', hL'⟩ := ArtinGaloisProofs.b1_b91.link f
  have e : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hae] with u hu
    exact (hL' u _ (hg u hu)).2
  refine ⟨f, rfl, hf, fun v hv => ?_⟩
  obtain ⟨-, hsph, hs⟩ := RamanujanSelberg.strongMultiplicityOneSatake_holds k n0 π' π pos0 e v
  have hv' : (π.loc v).Sph := ArtinGaloisProofs.sm2_count.sph_tw π0 _ v hv
  refine (a_iff hf hU' hL' v _).2 ⟨hsph.2 hv', ?_⟩
  rw [hs, hsat v hv]
  rfl

end ArtinGaloisProofs.SatakeRangeMeasurable
