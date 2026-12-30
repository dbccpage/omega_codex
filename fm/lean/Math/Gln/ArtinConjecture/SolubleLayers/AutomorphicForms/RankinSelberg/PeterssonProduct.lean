import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Main
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.Functoriality.SmallRank.LFunctions.Asai.SphericalHeckeEigenfunctions
open NumberField MeasureTheory Filter
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)

section model
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL ms)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem cuspidal_satake_of_mem_space (hn : 0 < n) {f ψ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm f) (hs : ArtinGalois.Aut.Sph f) (m : ψ ∈ ArtinGalois.Aut.SatakeSpan f) :
    (ψ ≠ 0 → RamanujanSelberg.IsCuspForm ψ) ∧ ∀ v a, RamanujanSelberg.Sat v f a → (∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g) → RamanujanSelberg.Sat v ψ a := by
  obtain ⟨π, hU, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin n), π.Unitary ∧ RamanujanSelberg.Link f π := RamanujanSelberg.down K ⟨n, hn, f, hc⟩
  have loc (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n f π v hL).1
  have sub := ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e isAdelicModelComparison_productModelEquiv hn π hU f (Eventually.mono hs fun v ⟨a, h⟩ => (loc v a h).2 ▸ h)
  refine ⟨ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm e isAdelicModelComparison_productModelEquiv π
    ⟨sub, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e isAdelicModelComparison_productModelEquiv hn π hU f hs (.of_forall fun v a h => (loc v a h).2.symm)⟩ m,
    fun v a sat fix => ⟨sat.1, fix, fun ϖ un i hi g => ?_⟩⟩
  obtain ⟨α, hα⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.1.1 (loc v a sat).1
  obtain rfl : ms α = a := ((RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.2 α hα).symm.trans (loc v a sat).2
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨e1, -, -, h⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨ho, hy⟩ := h ϖ un i hi
  have back (y : RankinSelbergTheory.G K n) (k : GLv (Fin n) v) : e.symm (y * finitePlaceEmbeddingGL v k) = e.symm y * RamanujanSelberg.finitePlaceEmbedding v k := by
    rw [map_mul, ← RamanujanSelberg.AdelicModelIsomorphism.e_fin isAdelicModelComparison_productModelEquiv, e.symm_apply_apply]
  have := CyclicBaseChange.A.SphericalHeckeEigenfunctions.eig v D ho.toFinset (fun h : GLv (Fin n) v ⧸ RamanujanSelberg.KO v n => h.out) _
    (fun φ mφ fφ => RamanujanSelberg.FiniteVectorLocalAveraging.heckeFix π v ho.toFinset _ _ (fun y hy' => by
      rw [← finsum_mem_eq_finite_toFinset_sum (fun h : _ ⧸ RamanujanSelberg.KO v n => (π.loc v).π h.out y) ho]
      exact hy _ α y hα fun k hk' => hy' k (e1 ▸ hk')) mφ fφ) (sub ψ m)
    fun k hk => funext fun y => (congrArg ψ (back y k)).trans (fix k (e1 ▸ hk) _)
  rw [RamanujanSelberg.hecke, finsum_mem_eq_finite_toFinset_sum _ ho]
  simpa only [Finset.sum_apply, RamanujanSelberg.FiniteVectorLocalAveraging.localRightTranslate_apply, SymplecticTransfer.rt, back, Pi.smul_apply, smul_eq_mul, e.symm_apply_apply] using congrFun this (e g)

theorem Pure.isCasselmanShalika_of_spherical [NeZero n] {Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n} {φ : RankinSelbergTheory.G K n → ℂ} {w W} (p : Pure (chi Z) φ w W) {v} (ur : SymplecticTransfer.Unram v (Z.ψl v))
    {α : Fin n → ℂ} (h0 : ∀ i, α i ≠ 0) (sph : W v 1 = 1 ∧ ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, W v (g * k) = W v g) {f : RamanujanSelberg.G K n → ℂ}
    (hc : RamanujanSelberg.IsCuspForm f) (hs : ArtinGalois.Aut.Sph f) (sat : RamanujanSelberg.Sat v f (ms α)) (m : (fun y => φ (e y)) ∈ ArtinGalois.Aut.SatakeSpan f) :
    SymplecticTransfer.IsCasselmanShalika (v := v) (Z.ψl v) α (W v) := by
  have s := (cuspidal_satake_of_mem_space (NeZero.pos n) hc hs m).2 v _ sat fun k hk g => by
    rw [map_mul, RamanujanSelberg.AdelicModelIsomorphism.e_fin isAdelicModelComparison_productModelEquiv]
    refine invariant_of_whittaker_invariant p.ps p.cu (fun y => ?_) _
    have := productWhittaker_jF_mul (w := w) p.ae v 1 y k
    rw [map_one, one_mul, one_mul] at this
    rw [p.wk, this, sph.2 k hk, productWhittaker_eq_rest_mul p.ae v]
  refine isCasselmanShalika_of_hecke ur h0 sph.1 sph.2 (fun u hu g => (p.unip v hu g).trans (congrArg (· * _) (character_superdiagonalSum_local Z v u))) fun ϖ un i hi g => ?_
  have fin := ((RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds K n v).2.2.2 ϖ un i hi).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  refine p.rel (fun x => ?_) g
  have := s.2.2 ϖ un i hi (e.symm x)
  rw [RamanujanSelberg.hecke, finsum_mem_eq_finite_toFinset_sum _ fin] at this
  simpa only [map_mul, RamanujanSelberg.AdelicModelIsomorphism.e_fin isAdelicModelComparison_productModelEquiv, e.apply_symm_apply] using this

theorem factor_eq_zero {w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ} {W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ} (S : Finset (RankinSelbergTheory.Pl K)) (one : ∀ v ∉ S, W v 1 = 1)
    (h : ∀ g, RankinSelbergTheory.pW w W g = 0) : w = 0 ∨ ∃ v ∈ S, W v = 0 := by
  by_contra! c
  obtain ⟨y, hy⟩ := Function.ne_iff.1 c.1
  choose! x hx using fun v m => Function.ne_iff.1 (c.2 v m)
  have ex (T : Finset (RankinSelbergTheory.Pl K)) : ∃ g : RankinSelbergTheory.GF K n, ∀ v, cp v g = if v ∈ T then x v else 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert u T hu ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨g * (finitePlaceEmbeddingGL u (x u) : RankinSelbergTheory.G K n).2, fun v => ?_⟩
      rw [map_mul, hg]
      rcases eq_or_ne v u with rfl | ne
      · rw [cp_jF_snd]; simp [hu]
      · rw [localComponent_finiteEmbedding_of_ne₂ ne]; simp [ne]
  obtain ⟨g, hg⟩ := ex S
  refine mul_ne_zero hy (finprod_ne_zero fun v => ?_) (h (y, g))
  rw [hg]
  split_ifs with m
  exacts [hx v m, one v m ▸ one_ne_zero]
end model

open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinGalois.AutomorphicHeckeAnalysis.Mz (ArF IsVectorOfMember WhittakerFactorsOverFinitePlaces localKirillovProductSameMeasure)
variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}

def infFun {n : ℕ} (Wi : ArF k n) (x : RankinSelbergTheory.ArchimedeanGL₃ k n) : ℂ := Wi fun w => (x.2 ⟨w, IsTotallyComplex.isComplex w⟩).val

theorem whittakerCoeff_eq_of_factorizable {n : ℕ} {g : GlobalChoices k} {f : RamanujanSelberg.G k n → ℂ} {Wi Wf} (fac : WhittakerFactorsOverFinitePlaces g f Wi Wf) (x) :
    (g.Z n).WhittakerCoefficientAt f x = RankinSelbergTheory.pW (infFun Wi) Wf (e x) := by rw [fac x]; rfl

theorem pure_of_bounded_factorizable_whittaker {n : ℕ} [NeZero n] {g : GlobalChoices k} {φ : RankinSelbergTheory.G k n → ℂ} {Wi Wf Sg} (h : RamanujanSelberg.Cb φ) (fac : WhittakerFactorsOverFinitePlaces g (fun x => φ (e x)) Wi Wf)
    (sph : SphOff Sg Wf) : Pure (chi (g.Z n)) φ (infFun Wi) Wf := by
  refine ⟨ps_chi _, cuspFunction_of_cb h, h.ne, (above Sg).eventually_cofinite_notMem.mono fun v m => ?_, funext fun y => ?_⟩
  · rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact sph v (notMem_above.1 m)
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← whittakerCoefficient_eq _ h.inv, whittakerCoeff_eq_of_factorizable fac]

theorem factor_eq_zero_of_factorizable_zero {n : ℕ} {g : GlobalChoices k} {Wi : ArF k n} {Wf Sg} (fac : WhittakerFactorsOverFinitePlaces g 0 Wi Wf) (sph : SphOff Sg Wf) :
    infFun Wi = 0 ∨ ∃ v ∈ above Sg, Wf v = 0 :=
  factor_eq_zero _ (fun v m => (sph v (notMem_above.1 m)).1) fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← whittakerCoeff_eq_of_factorizable fac]
    simp only [Fix.WhittakerCoefficientAt, Pi.zero_apply, zero_mul, integral_zero]

theorem localKirillovProduct_eq (g : GlobalChoices k) (n : ℕ) (v : (places k).V) : ∃ c : ℂ, ∀ W W', localKirillovProduct (n := n) g v W W' = c * localKirillovProductSameMeasure g v W W' := by
  by_cases s : (places k).split v
  · obtain ⟨a, -, ha⟩ := kirillovProduct_eq_const_mul (g.Qs v s).D (2 * n)
    obtain ⟨b, b0, hb⟩ := kirillovProduct_eq_const_mul (g.Qs v s).Dm (2 * n)
    refine ⟨b⁻¹ * a, fun W W' => ?_⟩
    rw [localKirillovProduct, localKirillovProductSameMeasure, dif_pos s, dif_pos s, mul_left_comm, mul_assoc]
    exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ b0).2 ((hb _ _).symm.trans (ha _ _)))
  · exact ⟨1, fun W W' => by rw [localKirillovProduct, localKirillovProductSameMeasure, dif_neg s, dif_neg s, one_mul]⟩

set_option maxHeartbeats 1000000 in
theorem petersson_eq_residue_mul_prod_kirillov (H : Hyps) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {n : ℕ} (hn : 1 ≤ n)
    {Sg : Finset (places k).V} (ur : (g.Z (2 * n + 1)).Unr (above Sg)) : ∃ c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ,
    ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf',
      Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → SphOff Sg Wf → SphOff Sg Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) Sg π : ℂ) * ∏ v ∈ Sg, localKirillovProductSameMeasure g v Wf Wf' := by
  obtain ⟨c, hc⟩ := petersson_slab_eq_prod (g.Z (2 * n + 1)) (above Sg)
  obtain ⟨d, hd⟩ := prod_localKirillovProduct g n Sg
  choose d' hd' using localKirillovProduct_eq g n
  simp only [hd', Finset.prod_mul_distrib] at hd
  refine ⟨fun Wi Wi' => (if infFun Wi = 0 ∨ infFun Wi' = 0 then 0 else c (infFun Wi) (infFun Wi')) * (d * ∏ v ∈ Sg, d' v),
    fun Tw hN sub i τ π f f' Wi Wi' Wf Wf' M iso iso' fac fac' sph sph' => ?_⟩
  have alg {P c a b r X Y : ℂ} (h : X = a * (b * Y)) (h' : P = c * r * X) : P = c * (a * b) * r * Y := by rw [h', h]; ring
  refine alg (hd Wf Wf') ?_
  have int0 (v : RamanujanSelberg.Pl k) : AutomorphicRepresentationsGL.intN (v := v) (fun _ : AutomorphicComparison.GLv (Fin (2 * n)) v => 0) = 0 := by simp [unipotentQuotientIntegral_eq_tsum, term]
  rcases eq_or_ne f 0 with rfl | f0
  · rw [show peterssonProduct g 0 f' = 0 by simp only [peterssonProduct, Pi.zero_apply, zero_mul, integral_zero]]
    rcases factor_eq_zero_of_factorizable_zero fac sph with z | ⟨v, m, z⟩
    · rw [if_pos (.inl z), zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero m (by simp only [z, Pi.zero_apply, zero_mul, int0]), mul_zero]
  rcases eq_or_ne f' 0 with rfl | f0'
  · rw [show peterssonProduct g f 0 = 0 by simp only [peterssonProduct, Pi.zero_apply, map_zero, mul_zero, integral_zero]]
    rcases factor_eq_zero_of_factorizable_zero fac' sph' with z | ⟨v, m, z⟩
    · rw [if_pos (.inr z), zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero m (by simp only [z, Pi.zero_apply, map_zero, mul_zero, int0]), mul_zero]
  obtain ⟨α, Λ, sat, eu, ne, lim⟩ := exists_res H hk hn hN sub M
  let U : Unram (2 * n) (above Sg) (chi (g.Z (2 * n + 1))) :=
    ⟨fun v => (g.Z (2 * n + 1)).ψl v, character_superdiagonalSum_local _, α, fun v m i => by simp [(sat v m).1 i, SymplecticTransfer.one_lt_residueCard₇], Λ, eu, _, Complex.ofReal_ne_zero.2 ne, lim⟩
  have key {f : RamanujanSelberg.G k (2 * n + 1) → ℂ} {Wi Wf} (f0 : f ≠ 0) (iso : IsVectorOfMember τ f) (fac : WhittakerFactorsOverFinitePlaces g f Wi Wf) (sph : SphOff Sg Wf) :
      ∃ φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, f = (fun x => φ (e x)) ∧ RamanujanSelberg.Cb φ ∧ Pure (chi (g.Z (2 * n + 1))) φ (infFun Wi) Wf ∧
        infFun Wi ≠ 0 ∧ U.IsCasselmanShalikaOutside Wf := by
    obtain ⟨φ, rfl⟩ : ∃ φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, f = fun x => φ (e x) := ⟨fun y => f (e.symm y), funext fun x => congrArg f (e.symm_apply_apply x).symm⟩
    obtain ⟨f₀, ⟨c₀, mem⟩, sp⟩ := iso
    have hs : ArtinGalois.Aut.Sph f₀ := Tw.S.eventually_cofinite_notMem.mono fun v m => ⟨_, mem.2.2.1 ⟨v, m⟩⟩
    have cb := cb_of_isCuspForm_comp ((cuspidal_satake_of_mem_space (Nat.succ_pos _) c₀ hs sp).1 f0)
    have p := pure_of_bounded_factorizable_whittaker cb fac sph
    obtain ⟨y, hy⟩ := p.exists_ne
    refine ⟨φ, rfl, cb, p, Function.ne_iff.2 ⟨y.1, left_ne_zero_of_mul hy⟩, fun v m => ?_⟩
    obtain ⟨temp, out, eq⟩ := sat v m
    have s := mem.2.2.1 ⟨v, out⟩
    rw [eq] at s
    exact p.isCasselmanShalika_of_spherical (unram_of_unr ur m) (α := α v) (fun j => norm_ne_zero_iff.1 (by simp [temp])) (sph v (notMem_above.1 m)) c₀ hs s sp
  obtain ⟨φ, rfl, cb, p, w0, cs⟩ := key f0 iso fac sph
  obtain ⟨φ', rfl, cb', p', w0', cs'⟩ := key f0' iso' fac' sph'
  have same (v) (m : v ∉ above Sg) : Wf v = Wf' v := isCasselmanShalika_unique (cs v m) (cs' v m)
  obtain ⟨ω, z, z'⟩ := exists_common_central cb cb' p p' ((above Sg).eventually_cofinite_notMem.mono same)
  obtain ⟨B, b⟩ := cb.bdd
  obtain ⟨B', b'⟩ := cb'.bdd
  have := hc ⟨_, above Sg, Wf, ω, max B B'⟩ rfl U cs ⟨φ, _, Wf, p, fun x => le_max_of_le_left (b x), z, fun _ _ => rfl⟩
    ⟨φ', _, Wf', p', fun x => le_max_of_le_right (b' x), z', fun v m => (same v m).symm⟩
  rw [if_neg (not_or.2 ⟨w0, w0'⟩)]
  simp only [peterssonProduct, determinantSlab₂, ab_eq]
  exact this

theorem unr_above {n : ℕ} {Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k n} {Sg : Finset (places k).V} (h : Z.Unr (Sg.image (·.1) ∪ Sg.image fun v => conjOf v.1)) :
    Z.Unr (above Sg) := fun w m => h w fun c => by
  rcases Finset.mem_union.1 c with c | c <;> obtain ⟨v, hv, e⟩ := Finset.mem_image.1 c
  exacts [(notMem_above.1 m v hv).1 e.symm, (notMem_above.1 m v hv).2 e.symm]

theorem Norm2Y_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.Norm2Y := by
  intro H k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S ⟨_, ex⟩
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.E0, dif_pos ex]
  obtain ⟨c, hc⟩ := petersson_eq_residue_mul_prod_kirillov H hk T gc g hn (unr_above (ex.choose_spec.2.2.2.2.2.1 _))
  exact ⟨c, fun i τ π φ φ' Wi Wi' Wf Wf' M a a' _ _ f f' m m' => hc Tw hN ex.choose_spec.1 i τ π φ φ' Wi Wi' Wf Wf' M a a' f f' m.1 m'.1⟩

theorem peterssonProduct_factorizable_vectors : ArtinGalois.AutomorphicHeckeAnalysis.Mz.MassChainNorm := by
  intro H k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S ⟨_, ex⟩
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L9.E0, dif_pos ex]
  obtain ⟨c, hc⟩ := petersson_eq_residue_mul_prod_kirillov H hk T gc g hn (unr_above (ex.choose_spec.2.2.2.2.2.1 _))
  exact ⟨c, fun i τ π φ φ' Wi Wi' Wf Wf' M a a' _ _ f f' m m' => hc Tw hN ex.choose_spec.1 i τ π φ φ' Wi Wi' Wf Wf' M a a' f f' m.1 m'.1⟩

theorem XNormY_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XNormY := fun _ _ _ _ => Norm2Y_holds
theorem XNorm_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.MassChainNormOfWeilFormula := fun _ _ _ _ => peterssonProduct_factorizable_vectors

end ArtinSoluble.X.A12.Norm
