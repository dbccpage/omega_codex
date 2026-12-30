import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.SatakeData
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Ramanujan.TemperedCMFields
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField DworkFamily.St Polynomial Filter
open LocalCorrespondence (lf)
namespace ArtinAllFieldsProofs.PolarisedPurity

theorem norm_satake_eq_one_of_polarised {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (polarization_condition : ArtinGalois.Aut.Polarised f) (hsph : ArtinGalois.Aut.Sph f.φ)
    {v : RamanujanSelberg.Pl k} {ψ : RamanujanSelberg.G k f.n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ) (h0 : ψ ≠ 0) {a : Multiset ℂ}
    (hs : RamanujanSelberg.Sat v ψ a) : ∀ z ∈ a, ‖z‖ = 1 := by
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm f.φ := ⟨f.cusp, hsph⟩
  have hSm : ∀ χ ∈ ArtinGalois.Aut.SatakeSpan f.φ, χ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm χ := fun χ hχ hn =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k f.n f.φ f.pos hcu χ hχ hn).1
  obtain ⟨π, hU, hLk⟩ := RamanujanSelberg.down k f
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos hcu hSm π hLk v a ⟨ψ, hψ, h0, hs⟩
  obtain ⟨g, -, hg, hinf⟩ := RamanujanSelberg.up k ⟨⟨f.n, π⟩, f.pos, hU⟩
  let τ : k →+* ℂ := Classical.arbitrary _
  obtain ⟨l, hl, -, hz⟩ := polarization_condition.2.1 τ
  have hT : g.Tempered := CyclicBaseChange.ramAlg k (Or.inr inferInstance) g
    ⟨τ, l, hLk.2 τ l hl ▸ hinf τ, fun x hx y hy => by
      obtain ⟨i, rfl⟩ := hz x hx
      obtain ⟨j, rfl⟩ := hz y hy
      exact ⟨i - j, by simp⟩⟩
  exact hT.2.2.2.1 v a (h2 ▸ hg v h1)

theorem belongs_pure {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] [IsCMField k] {ι : Ql p ≃+* ℂ} {f : RamanujanSelberg.Form k}
    {ρ : Rep p f.n} (polarization_condition : ArtinGalois.Aut.Polarised f) (hbel : ArtinGalois.Aut.Belongs ι f ρ)
    (hunr : ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ArtinGalois.Aut.Unr v f.φ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {g : AbsGaloisRat} (hg : IsFrob k P g) :
    ∀ a ∈ (ρ g).val.charpoly.roots, ‖ι a‖ = 1 := by
  have hmax : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  let v : RamanujanSelberg.Pl k := ⟨P.under (𝓞 k), hmax.isPrime,
    (Ideal.bot_lt_of_maximal _ (RingOfIntegers.not_isField k)).ne'⟩
  have hpv : (p : 𝓞 k) ∉ v.asIdeal := by
    intro h
    rw [show v.asIdeal = P.under (𝓞 k) from rfl, Ideal.under, Ideal.mem_comap, map_natCast] at h
    exact hp h
  obtain ⟨-, ψ, hψ, h0, b, hb⟩ := hunr v hpv
  obtain ⟨hsph, hrep, -, hloc⟩ := hbel
  have hbd := norm_satake_eq_one_of_polarised f polarization_condition hsph hψ h0 hb
  obtain ⟨φ', hc, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ h0 hb
  have hsph' : ArtinGalois.Aut.Sph φ' := (hu.and hsph).mono fun u ⟨h, c, hc⟩ => ⟨c, h c hc⟩
  have hX := ArtinSoluble.X.d8.X2_holds
  have hLLC : LocalCorrespondence.LLC := hX.1
  have hLE : ArtinGalois.TopN.LocExists := ArtinGalois.TopN3.nLocEx2_holds hX ArtinSoluble.X.d8.Lent2_holds
  have hSR : ArtinGalois.TopN.SatRec := ArtinGalois.TopN3.nSatRec2_holds hX ArtinSoluble.X.d8.Lent2_holds
  obtain ⟨a', ε, r, hL⟩ := hLLC.2.2.1
  obtain ⟨σ, hσ⟩ := hLE k f.n f.φ v f.cusp hsph
  obtain ⟨hVU, hroots⟩ := hSR k f.n φ' v b hc hsph' hv a' ε r hL (r _ _ σ)
    ⟨σ, ArtinGaloisProofs.UnipotentCharpolySatake.loc_transfer hσ hc.ne hsph' hu, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model k v P hP rfl
  have hwd := (hloc a' ε r hL v σ i hσ hov).1 hpv
  have hd : WeilDeligneTheory.IsDeg k P g ((1 : ℕ) : ℤ) := ArtinGaloisProofs.BaseChangeSatake.isDeg_of_frob (le_refl k) hg (pow_one _).symm
  have e := ArtinGaloisProofs.BaseChangeSatake.frob_pow hP θ himg hdeg hVU hroots hwd hd
  intro x hx
  obtain ⟨-, hroot⟩ := Polynomial.mem_roots'.1 hx
  have hs : x ∈ spectrum (Ql p) (ρ g).val := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact spectrum.zero_notMem (R := Ql p) (ρ g).isUnit hs
  have hi : x⁻¹ ∈ spectrum (Ql p) ((ρ g)⁻¹).val := by
    have := (spectrum.inv_mem_iff (r := Units.mk0 x hx0) (a := ρ g)).1 hs
    simpa using this
  have hone : ρ 1 = 1 := by
    have := hrep.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact left_eq_mul.1 this
  have hinv : (ρ g)⁻¹ = ρ g⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← hrep.1 g hg.1 g⁻¹ (inv_mem hg.1), mul_inv_cancel, hone])
  rw [hinv] at hi
  have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hi
  rw [e] at hr
  have hr' : (((b.map fun z => X - C (z ^ 1)).prod).eval (ι x⁻¹)) = 0 := by
    have h' : Polynomial.eval₂ ι.symm.toRingHom x⁻¹ ((b.map fun z => X - C (z ^ 1)).prod) = 0 := by
      rw [← Polynomial.eval_map]; exact hr
    have h'' := congrArg ι h'
    rw [map_zero] at h''
    rw [← h'']
    change _ = ι.toRingHom _
    rw [Polynomial.hom_eval₂]
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ := RingHom.ext fun y => ι.apply_symm_apply y
    rw [hid]
    rfl
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hr'
  simp only [Multiset.mem_map, pow_one] at hr'
  obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hr'
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq
  have := hbd z hz
  rw [← hq, map_inv₀, norm_inv, inv_eq_one] at this
  exact this

theorem charpoly_castRep {p m n : ℕ} [Fact p.Prime] (h : m = n) (r : Rep p n) (g : AbsGaloisRat) :
    (ArtinGalois.BMid.castRepDimension h r g).val.charpoly = (r g).val.charpoly := by
  subst h; rfl

theorem twist_pure {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {c : (Ql p)ˣ} {m : ℕ} (hm : 0 < m) (hc : c ^ m = 1)
    (A : GL (Fin N) (Ql p)) (M : Matrix (Fin N) (Fin N) (Ql p)) (h : ∀ a ∈ M.charpoly.roots, ‖ι a‖ = 1) :
    ∀ a ∈ (A.val * ((c : Ql p) • M) * (A⁻¹).val).charpoly.roots, ‖ι a‖ = 1 := by
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  intro a ha
  obtain ⟨-, hroot⟩ := Polynomial.mem_roots'.1 ha
  have hs : a ∈ spectrum (Ql p) (c • M) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  rw [spectrum.unit_smul_eq_smul] at hs
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hs
  have hxr : x ∈ M.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hx)
  have hn : ‖ι (c : Ql p)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := m) (by rw [← map_pow, ← Units.val_pow_eq_pow_val, hc]; simp) hm.ne'
  rw [Units.smul_def, smul_eq_mul, map_mul, norm_mul, hn, h x hxr, one_mul]

end ArtinAllFieldsProofs.PolarisedPurity
