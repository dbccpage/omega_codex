import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.SphericalParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanPolynomial
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Aut ArtinGalois.Pair
open DworkFamily.St (Fld)
variable {k : Fld} [NumberField k]

theorem ps_sum {ι : Type} (s : Finset ι) (b : ι → Multiset ℂ) (m : ℕ) :
    ps (∑ i ∈ s, b i) m = ∑ i ∈ s, ps (b i) m := by
  induction s using Finset.induction_on with
  | empty => simp [ps]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [ps, Multiset.map_add, Multiset.sum_add]

theorem cast_inf {n n' : ℕ} (h : n' = n) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n')) (τ : k →+* ℂ) : (h ▸ σ).inf τ = σ.inf τ := by
  subst h; rfl

theorem satake_cast {n n' : ℕ} (h : n' = n) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n')) (v : RamanujanSelberg.Pl k) : RamanujanSelberg.satR (h ▸ σ) v = RamanujanSelberg.satR σ v := by
  subst h; rfl


theorem spherical_and_satake_eq_of_link (f : RamanujanSelberg.Form k) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hl : RamanujanSelberg.Link f.φ π) :
    ∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := fun v a ha => by
  obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl).1 a ha
  exact ⟨h1, h2⟩


theorem q_ne (v : RamanujanSelberg.Pl k) : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm v
  unfold SymplecticTransfer.qv
  norm_cast
  positivity

theorem twist_rel {n : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (z : ℂ) (v : RamanujanSelberg.Pl k) (h1 : (ρ.loc v).Sph)
    (h2 : ((ρ.twAbs z).loc v).Sph) :
    RamanujanSelberg.satR ρ v = (RamanujanSelberg.satR (ρ.twAbs z) v).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z) := by
  obtain ⟨β, hβ⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds k n ρ v).2.2.1.1 h1
  obtain ⟨α, hα⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds k n (ρ.twAbs z) v).2.2.1.1 h2
  rw [(RamanujanSelberg.satakeLocalComponentProperties_holds k n ρ v).2.2.2 β hβ, (RamanujanSelberg.satakeLocalComponentProperties_holds k n (ρ.twAbs z) v).2.2.2 α hα, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hβ hα]
  unfold AutomorphicRepresentationsGL.ms
  rw [Multiset.map_map]
  rfl

theorem matching_key (hT : Tree) {Sg : Finset (RamanujanSelberg.Pl k)} {x : Dat k} (S : RamanujanSelberg.RealIsobaricSum k) (hSS : IsSum S)
    (hx : ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m)
    (σ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n)) (hσ : ∀ i, (σ i).Unitary ∧ RamanujanSelberg.Link (S.f i).φ (σ i))
    {m : ℕ} (f : Fin m → RamanujanSelberg.Form k) (hf : ∀ a, IsNormalizedForm (f a)) (t : Fin m → ℝ)
    (ρ : ∀ a, AutomorphicRepresentationsGL.Cusp k (Fin (f a).n)) (hρl : ∀ a, RamanujanSelberg.Link (f a).φ (ρ a))
    (hL : ∀ v ∉ Sg, ∀ j : ℕ, 0 < j →
      x v j = ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ps (ArtinGalois.PW.roots (f a) v) j) :
    ∀ᶠ v in cofinite, (∀ i, ((σ i).loc v).Sph) ∧ (∀ a, (((ρ a).twAbs ((t a : ℂ) * I)).loc v).Sph) ∧
      (∀ a, sat (f a).φ v = (RamanujanSelberg.satR ((ρ a).twAbs ((t a : ℂ) * I)) v).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t a : ℂ) * I))) ∧
      ∑ i, RamanujanSelberg.satR (σ i) v = ∑ a, RamanujanSelberg.satR ((ρ a).twAbs ((t a : ℂ) * I)) v := by
  have ev1 : ∀ᶠ v in cofinite, v ∉ Sg := by
    filter_upwards [Sg.finite_toSet.compl_mem_cofinite] with v hv
    exact hv
  have ev2 : ∀ᶠ v in cofinite, ∀ a, ((ρ a).loc v).Sph ∧ sat (f a).φ v = RamanujanSelberg.satR (ρ a) v :=
    Filter.eventually_all.2 fun a => ArtinGaloisProofs.a12_l1d.sat_down (f a) (hf a).1 (ρ a) (hρl a)
  have ev3 : ∀ᶠ v in cofinite, ∀ a, ∃ b, RamanujanSelberg.Sat v (f a).φ b := Filter.eventually_all.2 fun a => (hf a).1
  have ev4 : ∀ᶠ v in cofinite, ∀ a, (((ρ a).twAbs ((t a : ℂ) * I)).loc v).Sph :=
    Filter.eventually_all.2 fun a => by
      filter_upwards [(LocalHarmonicAnalysis.flathAll k (f a).n ((ρ a).twAbs ((t a : ℂ) * I))).unr] with v hu
      obtain ⟨-, l, -, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k (f a).n ((ρ a).twAbs ((t a : ℂ) * I)) v
      exact hu _ l
  filter_upwards [ev1, ev2, ev3, ev4] with v h1 h2 h3 h4
  have tw : ∀ a, sat (f a).φ v =
      (RamanujanSelberg.satR ((ρ a).twAbs ((t a : ℂ) * I)) v).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t a : ℂ) * I)) := fun a => by
    rw [(h2 a).2]
    exact twist_rel (ρ a) _ v (h2 a).1 (h4 a)
  obtain ⟨a0, ⟨b, hb, rfl⟩, hxa⟩ := hx v h1
  have hσi : ∀ i, ((σ i).loc v).Sph ∧ RamanujanSelberg.satR (σ i) v = b i := fun i =>
    (ArtinGaloisProofs.SatakeRangeMeasurable.a_iff (hSS.2 i) (hσ i).1 (spherical_and_satake_eq_of_link _ _ (hσ i).2) v (b i)).1 (hb i)
  refine ⟨fun i => (hσi i).1, h4, tw, ?_⟩
  apply ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps
  · intro h0
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h0
    exact ArtinGaloisProofs.a12_l1d.zero_not_mem_satake (σ i) v (hσi i).1 hi
  · intro h0
    obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 h0
    exact ArtinGaloisProofs.a12_l1d.zero_not_mem_satake _ v (h4 a) ha
  · intro j hj
    rw [ps_sum, ps_sum]
    have e1 : ∑ i, ps (RamanujanSelberg.satR (σ i) v) j = x v j := by
      rw [hxa j, ps_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hσi i).2, hSS.1 i]
      simp
    rw [e1, hL v h1 j hj]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hr : ArtinGalois.PW.roots (f a) v = sat (f a).φ v := by
      simp only [ArtinGalois.PW.roots, ArtinGalois.Pair.sat, dif_pos (h3 a)]
    rw [hr, tw a, ArtinGaloisProofs.a12_l1d.ps_map_mul, ← Complex.cpow_nat_mul]
    have hone : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((j : ℂ) * ((t a : ℂ) * I)) = 1 := by
      change ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ _ * _ = 1
      rw [← Complex.cpow_add _ _ (q_ne v)]
      ring_nf
      simp
    calc _ = (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((j : ℂ) * ((t a : ℂ) * I))) *
          ps (RamanujanSelberg.satR ((ρ a).twAbs ((t a : ℂ) * I)) v) j := by ring
      _ = _ := by rw [hone, one_mul]

theorem matching (hT : Tree) {Sg : Finset (RamanujanSelberg.Pl k)} {x : Dat k} (S : RamanujanSelberg.RealIsobaricSum k) (hSS : IsSum S)
    (hx : ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m)
    (σ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n)) (hσ : ∀ i, (σ i).Unitary ∧ RamanujanSelberg.Link (S.f i).φ (σ i))
    {m : ℕ} (f : Fin m → RamanujanSelberg.Form k) (hf : ∀ a, IsNormalizedForm (f a)) (hn : ∑ a, (f a).n = S.rank) (t : Fin m → ℝ)
    (hL : ∀ v ∉ Sg, ∀ j : ℕ, 0 < j →
      x v j = ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ps (ArtinGalois.PW.roots (f a) v) j) :
    ∃ e : Fin m → Fin S.r, Function.Injective e ∧ ∀ a, (S.f (e a)).n = (f a).n ∧
      (∀ τ, formInfinitesimalCharacter (S.f (e a)) τ = (formInfinitesimalCharacter (f a) τ).map (· + (t a : ℂ) * I)) ∧
      ∀ᶠ v in cofinite, sat (f a).φ v = (RamanujanSelberg.satR (σ (e a)) v).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t a : ℂ) * I)) := by
  choose ρ hρu hρl using fun a => ArtinGaloisProofs.a12_l1d.down_form (f a)
  have key := matching_key hT S hSS hx σ hσ f hf t ρ hρl hL
  have hE : ∀ᶠ v in cofinite, ∃ (α : ∀ a, Fin (f a).n → ℂ) (β : ∀ i, Fin (S.f i).n → ℂ),
      (∀ a, AutomorphicRepresentationsGL.HeckeM (((ρ a).twAbs ((t a : ℂ) * I)).loc v) (α a)) ∧ (∀ i, AutomorphicRepresentationsGL.HeckeM ((σ i).loc v) (β i)) ∧
      ∑ a, AutomorphicRepresentationsGL.ms (α a) = ∑ i, AutomorphicRepresentationsGL.ms (β i) := by
    filter_upwards [key] with v hv
    obtain ⟨hs, hs', -, hsum⟩ := hv
    choose α hα using fun a => (RamanujanSelberg.satakeLocalComponentProperties_holds k _ ((ρ a).twAbs ((t a : ℂ) * I)) v).2.2.1.1 (hs' a)
    choose β hβ using fun i => (RamanujanSelberg.satakeLocalComponentProperties_holds k _ (σ i) v).2.2.1.1 (hs i)
    refine ⟨α, β, hα, hβ, ?_⟩
    have e1 : ∀ a, AutomorphicRepresentationsGL.ms (α a) = RamanujanSelberg.satR ((ρ a).twAbs ((t a : ℂ) * I)) v := fun a =>
      ((RamanujanSelberg.satakeLocalComponentProperties_holds k _ _ v).2.2.2 _ (hα a)).symm
    have e2 : ∀ i, AutomorphicRepresentationsGL.ms (β i) = RamanujanSelberg.satR (σ i) v := fun i => ((RamanujanSelberg.satakeLocalComponentProperties_holds k _ _ v).2.2.2 _ (hβ i)).symm
    simp only [e1, e2]
    exact hsum.symm
  obtain ⟨e, he⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one k m S.r (fun a => (f a).n) (fun i => (S.f i).n)
    (fun a => (ρ a).twAbs ((t a : ℂ) * I)) σ (fun a => (f a).pos) (fun i => (S.f i).pos) hn hE
  refine ⟨e, e.injective, fun a => ?_⟩
  obtain ⟨h, hu⟩ := he a
  have heq := LocalHarmonicAnalysis.multiplicityOne₄ k _ _ _ hu
  refine ⟨h, fun τ => ?_, ?_⟩
  · rw [ArtinGaloisProofs.a12_l1d.infinitesimalChar_eq_of_link hT _ (hSS.2 _) _ (hσ _).1 (hσ _).2 τ, ← cast_inf h, ← heq,
      RegularReciprocity.BaseChangeMemberGaloisRep.infTw, ArtinGaloisProofs.a12_l1d.infinitesimalChar_eq_of_link hT _ (hf a).1 _ (hρu a) (hρl a) τ]
  · filter_upwards [key] with v hv
    rw [hv.2.2.1 a, heq, satake_cast]

end ArtinGaloisProofs.ArchimedeanPolynomial
