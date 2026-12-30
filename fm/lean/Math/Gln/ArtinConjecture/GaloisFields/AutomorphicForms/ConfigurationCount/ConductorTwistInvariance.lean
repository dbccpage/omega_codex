import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Measurability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistConductorCount
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem q_pos (v : RamanujanSelberg.Pl k) : (0 : ℝ) < RamanujanSelberg.q v := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm v
  unfold RamanujanSelberg.q
  positivity

theorem residueCard_cast_ne_zero₁₀ (v : RamanujanSelberg.Pl k) : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (q_pos v).ne'

theorem sat_ne_zero (f : RamanujanSelberg.Form k) {v : RamanujanSelberg.Pl k} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) : (0 : ℂ) ∉ a := by
  obtain ⟨π, -, hL⟩ := ArtinGaloisProofs.b1_b91.link f
  obtain ⟨h1, h2⟩ := hL v a h
  rw [← h2]
  exact ArtinGaloisProofs.a12_l1d.zero_not_mem_satake π v h1

theorem sat_card (f : RamanujanSelberg.Form k) {v : RamanujanSelberg.Pl k} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) : a.card = f.n := by
  obtain ⟨π, -, hL⟩ := ArtinGaloisProofs.b1_b91.link f
  obtain ⟨h1, h2⟩ := hL v a h
  obtain ⟨-, -, s1, s2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π v
  obtain ⟨α, hα⟩ := s1.1 h1
  rw [← h2, s2 α hα]
  simp [AutomorphicRepresentationsGL.ms]

theorem ps_single (z : ℂ) (m : ℕ) : ps {z} m = z ^ m := by simp [ps]

theorem param_eq (f g : RamanujanSelberg.Form k) {u : RamanujanSelberg.Pl k} {a b : Multiset ℂ} (z : ℂ) (hz : z ≠ 0) (ha : RamanujanSelberg.Sat u f.φ a)
    (hb : RamanujanSelberg.Sat u g.φ b) (h : ∀ m, 0 < m → cuspFormDatum g u m = cuspFormDatum f u m * z ^ m) : b = a.map (fun x => z * x) := by
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (sat_ne_zero g hb) ?_ fun m hm => ?_
  · intro h0
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h0
    rcases mul_eq_zero.1 hy0 with h1 | h1
    · exact hz h1
    · exact sat_ne_zero f ha (h1 ▸ hy)
  · have e := h m hm
    simp only [cuspFormDatum, ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne hb, ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha] at e
    rw [e, ArtinGaloisProofs.e_tw.ps_mul, ps_single]

theorem chi_ex (t : ℝ) : ∃ χ : RamanujanSelberg.G k 1 → ℂ, RamanujanSelberg.IsCuspForm χ ∧
    ∀ v, RamanujanSelberg.Sat v χ {((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))} := by
  let o : RamanujanSelberg.Form k := ⟨1, one_pos, fun _ => 1, ArtinGaloisProofs.e_tw.cusp_one⟩
  obtain ⟨π, hU, hL⟩ := ArtinGaloisProofs.b1_b91.link o
  have hs : ∀ v, (π.loc v).Sph ∧ RamanujanSelberg.satR π v = {1} := fun v => hL v {1} (ArtinGaloisProofs.e_tw.sat_one v)
  have hU' : (π.twAbs ((t : ℂ) * Complex.I)).Unitary := ArtinGaloisProofs.SatakeRangeMeasurable.unitary_tw π hU t
  have hs' : ∀ v, ((π.twAbs ((t : ℂ) * Complex.I)).loc v).Sph := fun v => AutomorphicTensorProduct.Sl.sph_abs _ (hs v).1
  have hsat : ∀ v, RamanujanSelberg.satR (π.twAbs ((t : ℂ) * Complex.I)) v = {((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))} := by
    intro v
    obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k 1 π v
    obtain ⟨α, hα⟩ := h1.1 (hs v).1
    obtain ⟨-, -, h1', h2'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k 1 (π.twAbs ((t : ℂ) * Complex.I)) v
    obtain ⟨β, hβ⟩ := h1'.1 (hs' v)
    have e := RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hα hβ
    rw [← h2 α hα, (hs v).2] at e
    rw [h2' β hβ]
    have hb : β 0 * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) = 1 := by
      simpa [AutomorphicRepresentationsGL.ms] using e.symm
    have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := residueCard_cast_ne_zero₁₀ v
    have hb' : β 0 = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
      rw [Complex.cpow_neg]
      exact eq_inv_of_mul_eq_one_left hb
    simp [AutomorphicRepresentationsGL.ms, hb']
  obtain ⟨g, hn, hg, -⟩ := RamanujanSelberg.up k ⟨⟨1, π.twAbs ((t : ℂ) * Complex.I)⟩, one_pos, hU'⟩
  obtain ⟨n0, pos0, φ0, c0⟩ := g
  dsimp only at hn hg
  subst hn
  exact ⟨φ0, c0, fun v => hsat v ▸ hg v (hs' v)⟩

theorem condLe_tw (f g : RamanujanSelberg.Form k) (hn : f.n = g.n) (hf : Sph f.φ) (hg : Sph g.φ) {χ : RamanujanSelberg.G k 1 → ℂ}
    (hχ : RamanujanSelberg.IsCuspForm χ) (hχs : ∀ v, ∃ z, RamanujanSelberg.Sat v χ {z})
    (H : ∀ᶠ u in cofinite, ∀ a b, RamanujanSelberg.Sat u f.φ a → RamanujanSelberg.Sat u g.φ b → ∃ z, RamanujanSelberg.Sat u χ {z} ∧ b = a.map (fun x => z * x))
    (v : RamanujanSelberg.Pl k) (e : ℕ) : CondLe f v e → CondLe g v e := by
  obtain ⟨n, pos, φ, c⟩ := f
  obtain ⟨n', pos', φ', c'⟩ := g
  dsimp only at hn hf hg H
  subst hn
  rintro ⟨ϖ, ψ, hϖ, hψ, h0, hinv⟩
  refine ⟨ϖ, ArtinGaloisProofs.e_tw.twist hχ ψ, hϖ, ?_, ?_, ?_⟩
  · let L : (RamanujanSelberg.G k n → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ) :=
      { toFun := ArtinGaloisProofs.e_tw.twist hχ
        map_add' := fun a b => by funext x; simp [ArtinGaloisProofs.e_tw.twist, add_mul]
        map_smul' := fun a b => by funext x; simp [ArtinGaloisProofs.e_tw.twist, mul_assoc] }
    have hle : SatakeSpan φ ≤ (SatakeSpan φ').comap L := by
      unfold SatakeSpan
      rw [Submodule.span_le]
      rintro ψ₀ ⟨-, hc0, hsat0⟩
      show L ψ₀ ∈ Submodule.span ℂ _
      apply Submodule.subset_span
      refine ⟨hg, ArtinGaloisProofs.e_tw.cusp_twist hχ hc0, ?_⟩
      filter_upwards [hsat0, H, hf] with u hu Hu hfu b hb
      obtain ⟨a, ha⟩ := hfu
      obtain ⟨z, hz, rfl⟩ := Hu a b ha hb
      exact ArtinGaloisProofs.e_tw.sat_twist hχ (hu a ha) hz
    exact hle hψ
  · intro h
    apply h0
    funext x
    have hx := congrFun h x
    simp only [ArtinGaloisProofs.e_tw.twist, Pi.zero_apply] at hx
    rcases mul_eq_zero.1 hx with h1 | h1
    · exact h1
    · exfalso
      have hn1 := ArtinGaloisProofs.e_tw.chr_norm hχ (Matrix.GeneralLinearGroup.det x)
      rw [h1, norm_zero] at hn1
      exact zero_ne_one hn1
  · intro g' hg' hcond h
    obtain ⟨z, hz⟩ := hχs v
    simp only [ArtinGaloisProofs.e_tw.twist, map_mul, hinv g' hg' hcond h, ArtinGaloisProofs.e_tw.character_det_maximal_compact_eq_one hχ hz.2.1 hg', mul_one]

theorem aExp_of (hT : Tree) (f g : RamanujanSelberg.Form k) (hn : f.n = g.n) (hf : Sph f.φ) (hg : Sph g.φ)
    {χ χ' : RamanujanSelberg.G k 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (hχ' : RamanujanSelberg.IsCuspForm χ') (hχs : ∀ v, ∃ z, RamanujanSelberg.Sat v χ {z})
    (hχs' : ∀ v, ∃ z, RamanujanSelberg.Sat v χ' {z})
    (H : ∀ᶠ u in cofinite, ∀ a b, RamanujanSelberg.Sat u f.φ a → RamanujanSelberg.Sat u g.φ b → ∃ z, RamanujanSelberg.Sat u χ {z} ∧ b = a.map (fun x => z * x))
    (H' : ∀ᶠ u in cofinite, ∀ a b, RamanujanSelberg.Sat u g.φ a → RamanujanSelberg.Sat u f.φ b → ∃ z, RamanujanSelberg.Sat u χ' {z} ∧ b = a.map (fun x => z * x))
    (v : RamanujanSelberg.Pl k) : aExp f v = aExp g v :=
  le_antisymm
    ((hT.newform k f v _ hf).1 (condLe_tw g f hn.symm hg hf hχ' hχs' H' v _ ((hT.newform k g v _ hg).2 le_rfl)))
    ((hT.newform k g v _ hg).1 (condLe_tw f g hn hf hg hχ hχs H v _ ((hT.newform k f v _ hf).2 le_rfl)))

theorem pow_tw (v : RamanujanSelberg.Pl k) (t : ℝ) (m : ℕ) :
    (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ m = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I * m)) := by
  rw [← Complex.cpow_nat_mul]
  ring_nf

theorem residueCard_cpow_ne_zero (u : RamanujanSelberg.Pl k) (s : ℝ) : ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((s : ℂ) * Complex.I)) ≠ 0 := by
  rw [Complex.cpow_neg]; exact inv_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (residueCard_cast_ne_zero₁₀ u)))

theorem tw_n (f g : RamanujanSelberg.Form k) (t : ℝ) (h : Tw f g t) (hf : Sph f.φ) (hg : Sph g.φ) : f.n = g.n := by
  obtain ⟨u, hu, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (h.and (hf.and hg)).exists
  have e := param_eq f g (((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I))) (residueCard_cpow_ne_zero u t) ha hb
    (fun m hm => by rw [hu m hm, pow_tw])
  rw [← sat_card f ha, ← sat_card g hb, e, Multiset.card_map]

theorem aExp_tw (hT : Tree) (f g : RamanujanSelberg.Form k) (t : ℝ) (h : Tw f g t) (hf : Sph f.φ) (hg : Sph g.φ) (v : RamanujanSelberg.Pl k) :
    aExp f v = aExp g v := by
  obtain ⟨χ, hχ, hχv⟩ := chi_ex (k := k) t
  obtain ⟨χ', hχ', hχv'⟩ := chi_ex (k := k) (-t)
  have hne := residueCard_cpow_ne_zero (k := k)
  refine aExp_of hT f g (tw_n f g t h hf hg) hf hg hχ hχ' (fun v => ⟨_, hχv v⟩) (fun v => ⟨_, hχv' v⟩) ?_ ?_ v
  · filter_upwards [h] with u hu a b ha hb
    exact ⟨_, hχv u, param_eq f g _ (hne u t) ha hb fun m hm => by rw [hu m hm, pow_tw]⟩
  · filter_upwards [h] with u hu a b ha hb
    refine ⟨_, hχv' u, param_eq g f _ (hne u (-t)) ha hb fun m hm => ?_⟩
    rw [hu m hm, pow_tw, mul_assoc, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero₁₀ u)]
    have : -((t : ℂ) * Complex.I * m) + -(((-t : ℝ) : ℂ) * Complex.I * m) = 0 := by push_cast; ring
    rw [this, Complex.cpow_zero, mul_one]

theorem finiteConductor_eq_of_twist (hT : Tree) (f g : RamanujanSelberg.Form k) (t : ℝ) (h : Tw f g t) (hf : Sph f.φ) (hg : Sph g.φ) :
    (∏ᶠ v, RamanujanSelberg.q v ^ aExp f v) = ∏ᶠ v, RamanujanSelberg.q v ^ aExp g v := by
  simp only [aExp_tw hT f g t h hf hg]

end ArtinGaloisProofs.TwistConductorCount
