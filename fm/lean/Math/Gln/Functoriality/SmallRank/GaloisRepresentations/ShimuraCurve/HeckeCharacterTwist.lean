import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.CentralCharacter
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (RationalFiniteAdeles Opp SplitE GLw KOs hk subgroupFixedVectors rt DoubleCosetFunctions EigV qw)
open UnitarySimilitudeShimura.Ex (AdelicCentre₂ WM)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open WeilDeligneTheory.F (atI isLocalIdeleAtFinitePlace_localIdele CompletionUnits mem_completionUnits_iff_valued completion_ord_eq_iff)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {d : CMQuaternionData}

def om2 (χ : AdelicCentre₂ d.C →* ℂˣ) : WeilDeligneTheory.IdeleGroup₄ d.K →* ℂˣ := (χ.comp nz).comp (MonoidHom.snd _ _)

theorem isHeckeCharacter_omega_two {χ : AdelicCentre₂ d.C →* ℂˣ} {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ d.C, z.1 ∈ WM d.K M → χ z = 1)
    (hq : ∀ z ∈ UnitarySimilitudeShimura.Ex.RationalCentre d.C, χ z = 1) : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ (om2 χ) := by
  refine ⟨?_, fun u => ?_⟩
  · have hc : Continuous fun y : WeilDeligneTheory.IdeleGroup₄ d.K => y.2 * (d.C.u y.2)⁻¹ :=
      continuous_snd.mul (UnitarySimilitudeShimura.Ex.continuous_conj_ideles.comp continuous_snd).inv
    have ho := (UnitarySimilitudeShimura.Ex.isOpen_WM (k := d.K) hM).preimage hc
    have h1 : (1 : WeilDeligneTheory.IdeleGroup₄ d.K) ∈ (fun y : WeilDeligneTheory.IdeleGroup₄ d.K => y.2 * (d.C.u y.2)⁻¹) ⁻¹' (WM d.K M : Set (Ad d.K)ˣ) := by
      simpa using one_mem (WM d.K M)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ho.mem_nhds h1) fun y hy => ?_)
    exact hW (nz y.2) hy
  · refine hq _ (UnitarySimilitudeShimura.Ex.mem_rationalCentre.2 ⟨u * (Units.map (IsCMField.complexConj d.K : d.K →* d.K) u)⁻¹, ?_⟩)
    have e1 : (WeilDeligneTheory.principalIdele₄ d.K u).2 = Units.map (algebraMap d.K (Ad d.K)).toMonoidHom u := Units.ext rfl
    have e2 : d.C.u (Units.map (algebraMap d.K (Ad d.K)).toMonoidHom u) = Units.map (algebraMap d.K (Ad d.K)).toMonoidHom
        (Units.map (IsCMField.complexConj d.K : d.K →* d.K) u) := Units.ext (d.C.ext _)
    show _ = (WeilDeligneTheory.principalIdele₄ d.K u).2 * (d.C.u (WeilDeligneTheory.principalIdele₄ d.K u).2)⁻¹
    rw [e1, e2, map_mul, map_inv]

theorem sc_K {w : Pl d.K} {u : (Ew d.K w)ˣ} (hu : Valued.v (u : Ew d.K w) = 1) :
    GeneralLinearGroup.scalar (Fin 2) u ∈ KOs w 2 := by
  have hi : Valued.v ((u⁻¹ : (Ew d.K w)ˣ) : Ew d.K w) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  refine (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).2 ⟨fun a b => ?_, fun a b => ?_⟩
  · by_cases h : a = b <;> simp [h, hu]
  · have e : ((GeneralLinearGroup.scalar (Fin 2) u)⁻¹ : GL (Fin 2) (Ew d.K w)).val =
        Matrix.scalar _ ((u⁻¹ : (Ew d.K w)ˣ) : Ew d.K w) := by rw [← map_inv]; rfl
    rw [e]
    by_cases h : a = b <;> simp only [h, Matrix.scalar_apply, Matrix.diagonal_apply_eq, hi, le_refl] <;> simp [h]

theorem tw (hCr : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) (h5 : X5) : CentralCharacterTwist := by
  intro d l _ ι K' y r₀ kit hKo hKc hm y0 descentField1 hr₀ ss₀
  have hB := d.base
  have fdE : FiniteDimensional ℚ d.E₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  have : NumberField d.E₀ := { to_finiteDimensional := fdE }
  obtain ⟨M, hM, hM'⟩ := ex_M hKo
  set χ := chi y0 descentField1 with hχ
  have hW : ∀ z : AdelicCentre₂ d.C, z.1 ∈ WM d.K M → χ z = 1 := fun z hz => chi_K y0 descentField1 hm (hM' z hz)
  have hq : ∀ z ∈ UnitarySimilitudeShimura.Ex.RationalCentre d.C, χ z = 1 := fun z hz => chi_rat y0 descentField1 hm hz
  obtain ⟨e, e0, he⟩ := (h5 _ (D2 d) K' y (kit.fin K' hKo hKc).1 hm y0).1
  have hfin : ∀ z, χ z ^ e = 1 := fun z =>
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact he _ (jZ_mem_center z) _ (chi_spec y0 descentField1 z))
  set ω : WeilDeligneTheory.IdeleGroup₄ d.K →* ℂˣ := UnitarySimilitudeShimura.Ex.om hB χ * (om2 χ)⁻¹ with hω
  have h1 := UnitarySimilitudeShimura.Ex.Hk_om (C := d.C) hB hM hW hq
  have h2 := isHeckeCharacter_omega_two hM hW hq
  have hk' : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω := by
    refine ⟨?_, fun u => ?_⟩
    · refine Subgroup.isOpen_mono (H₁ := (UnitarySimilitudeShimura.Ex.om hB χ).ker ⊓ (om2 χ).ker) (fun x hx => ?_) (h1.1.inter h2.1)
      have a1 : UnitarySimilitudeShimura.Ex.om hB χ x = 1 := hx.1
      have a2 : om2 χ x = 1 := hx.2
      show ω x = 1
      simp [hω, a1, a2]
    · simp [hω, h1.2 u, h2.2 u]
  have hf : ∃ m, 0 < m ∧ ∀ a, ω a ^ m = 1 := ⟨e, e0, fun a => by
    have a1 := UnitarySimilitudeShimura.Ex.ideleCharacter_pow_eq_one hB hfin a
    have a2 : om2 χ a ^ e = 1 := hfin _
    simp [hω, mul_pow, a1, a2]⟩
  obtain ⟨ψ, art, ⟨m, hm0, hmψ⟩, ⟨L, fdL, hL⟩, ram⟩ := UnitarySimilitudeShimura.eGal d.K ω hk' hf
  set f := UnitarySimilitudeShimura.E.chU ι d.K ψ m hm0 hmψ with hfd
  have hrep : IsRep (Gal d.K) (UnitarySimilitudeShimura.E.tw f r₀) :=
    UnitarySimilitudeShimura.E.isRep_tw f r₀ hr₀ (UnitarySimilitudeShimura.E.isHom_ladicUnitCharacter ι ψ m hm0 hmψ) (UnitarySimilitudeShimura.E.continuousOn_ladicUnitCharacter ι ψ m hm0 hmψ fdL hL)
  refine ⟨UnitarySimilitudeShimura.E.tw f r₀, hrep, UnitarySimilitudeShimura.E.semisimple_twist₂ f r₀ ss₀, fun w v hs hg => ?_⟩
  have hcw : conjPlace d.K w ≠ w := (kit.cz w 1 hs one_ne_zero).1
  have hY : ∀ a ∈ UnitarySimilitudeShimura.Ex.OppositeSimilitudeUnits d.C d.E₀ w, χ a = 1 := fun a ⟨b, hb, hcomp⟩ =>
    chi_K y0 descentField1 hm (hg.2.2 b _ hb fun u => by rw [component_centralInclusion_val, hcomp u])
  have hun : ClassFieldsTheory.UnrAt ω w := fun u hu => by
    obtain ⟨i, hi, -⟩ := kit.inc w hcw
    have a1 := UnitarySimilitudeShimura.Ex.UnrAt_om hB hs hM hW hY u hu
    have a2 : om2 χ (atI w u) = 1 := chi_K y0 descentField1 hm (by
      show scalarSimilitude (nz (atI w u).2) ∈ K'
      rw [i_sc hcw hi]
      exact hg.2.1 i hi _ (sc_K (mem_completionUnits_iff_valued.1 hu)))
    simp [hω, a1, a2]
  have hov : v.P.under (𝓞 d.K) = w.asIdeal := v.ov.symm
  have hram : ∀ g ∈ Ine v.P ⊓ Gal d.K, f g = 1 := fun g hg' => by
    apply Units.ext; apply Subtype.ext
    show UnitarySimilitudeShimura.E.chO ι d.K ψ g = 1
    simp [UnitarySimilitudeShimura.E.chO, ram w v.P v.max hov hun ⟨g, hg'.2⟩ hg'.1]
  refine ⟨fun hl cr => ?_, fun hl i α c z hi hE hc hz hfr => ?_⟩
  · refine (hCr l d.K v.P 2 1 r₀ (UnitarySimilitudeShimura.E.tw f r₀) hr₀ hrep cr).2 (fun g => (f g : Ol l)) m hm0
      (fun g _ => ⟨Subtype.ext ?_, UnitarySimilitudeShimura.E.tw_val f r₀ g⟩) fun g hg' => by rw [hram g hg', Units.val_one]
    show UnitarySimilitudeShimura.E.chO ι d.K ψ g ^ m = 1
    exact UnitarySimilitudeShimura.E.ladicCharacter_pow_eq_one ι hmψ g
  · obtain ⟨hfx, t, ht, hp⟩ := hE
    obtain ⟨-, -, hq2⟩ := HilbertGaloisRepresentation.HeckeMaximumPrinciple.hp_coeff hp
    have e2 := HilbertGaloisRepresentation.HeckeMaximumPrinciple.apply_mul_zs_eq_of_hecke_T_two_eigen (f := y) (i := i) (fun k hk x => congrFun (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hfx k hk) x) (ht 2 le_rfl)
    set b : (Ew d.K w)ˣ := UnitarySimilitudeShimura.CC.pw w with hb
    have hod : WeilDeligneTheory.F.od b = 1 := completion_ord_eq_iff.2 UnitarySimilitudeShimura.CC.valuation_uniformizer₃
    have hzs : UnitarySimilitudeShimura.CC.zs w 2 = GeneralLinearGroup.scalar (Fin 2) b := Units.ext (by
      rw [UnitarySimilitudeShimura.CC.scalarUniformizer_val₂]
      ext a a'
      by_cases h : a = a' <;> simp [h, hb])
    have ht2 : ((om2 χ (atI w b) : ℂˣ) : ℂ) = t 2 := chi_eq y0 descentField1 (by
      show rt _ (scalarSimilitude (nz (atI w b).2)) y = _
      rw [i_sc hcw hi, ← hzs]
      exact funext e2)
    have q0 : ((qw w : ℚ)) ≠ 0 := UnitarySimilitudeShimura.E.residueCard_cast_ne_zero₅ v
    have hv := WeilDeligneTheory.A.liesOver_placeBelow₂ (UnitarySimilitudeShimura.Ex.cI hB) w
    set y₀ := UnitarySimilitudeShimura.Ex.IdeleToCentre d.C hB (atI _ (UnitarySimilitudeShimura.Ex.rU _ ((qw w : ℚ))⁻¹ (inv_ne_zero q0))).2 with hy₀
    have hy₁ := UnitarySimilitudeShimura.Ex.G_rat (C := d.C) hB hs hv (inv_ne_zero q0)
    have hjc : scalarSimilitude y₀ = c := eq_of_p2 fun u => by rw [component_centralInclusion_val, hc u]; exact congrArg _ (hy₁ u)
    have hz' : ((χ y₀ : ℂˣ) : ℂ) = z := chi_eq y0 descentField1 (by rw [hjc]; exact hz)
    have hz₁ := UnitarySimilitudeShimura.Ex.ideleCharacter_uniformizer hB hs hM hW hY (y₀ := y₀) hy₁ hod
    have hωb : ((ω (atI w b) : ℂˣ) : ℂ) = z * (t 2)⁻¹ := by
      rw [hω, MonoidHom.mul_apply, MonoidHom.inv_apply, ← hz₁, Units.val_mul, hz', Units.val_inv_eq_inv_val, ht2]
    have t0 : t 2 ≠ 0 := by rw [← ht2]; exact Units.ne_zero _
    have qc : (qw w : ℂ) ≠ 0 := by exact_mod_cast q0
    have a0 : α 0 ≠ 0 := fun h => mul_ne_zero qc t0 (by rw [hq2, h, zero_mul])
    have a1 : α 1 ≠ 0 := fun h => mul_ne_zero qc t0 (by rw [hq2, h, mul_zero])
    have b0 : z * (t 2)⁻¹ * α 1 = z * (qw w : ℂ) / α 0 := by
      rw [eq_div_iff a0, mul_assoc, mul_assoc, mul_comm (α 1), ← hq2]
      field_simp
    have b1 : z * (t 2)⁻¹ * α 0 = z * (qw w : ℂ) / α 1 := by
      rw [eq_div_iff a1, mul_assoc, mul_assoc, ← hq2]
      field_simp
    have key := UnitarySimilitudeShimura.E.frobeniusCharpoly_twist (k := d.K) (P := v.P) ι f r₀ ![α 1, α 0] (ω (atI w b) : ℂˣ) (by
      convert hfr using 1
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hωb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [b0, b1, mul_comm]) hram fun φ hφ => by
      have hφk : φ ∈ Gal d.K := hφ.1
      have e' := art.2 w v.P v.max hov (fun g hg' => ram w v.P v.max hov hun g hg') ⟨φ, hφk⟩ hφ b
      rw [hod, zpow_one] at e'
      show ι (UnitarySimilitudeShimura.E.chO ι d.K ψ φ⁻¹) * _ = 1
      rw [UnitarySimilitudeShimura.E.chO, dif_pos (inv_mem hφk), RingEquiv.apply_symm_apply, e']
      rw [show (⟨φ⁻¹, inv_mem hφk⟩ : Gal d.K) = (⟨φ, hφk⟩ : Gal d.K)⁻¹ from rfl, map_inv, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
    convert key using 1
    rw [Fin.prod_univ_two, Fin.prod_univ_two, mul_comm]
    simp
end HilbertGaloisRepresentation
