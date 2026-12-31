import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem localHeight_eq_Ht (g : LocalEvenUnitary n v) : hv g = UnitaryLift.LocalSiegelHeight g := rfl
theorem localHeight_iwasawa_eq_abA (hI : UnitaryLift.IwasawaProperties n v) (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) {k : LocalEvenUnitary n v} (hk : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) :
    hv (UnitaryLift.mH a * UnitaryLift.nH b * k) = abA a := hI.2.2.2.1 a b k hk
theorem localHeight_equivariant_pos_invariant (hI : UnitaryLift.IwasawaProperties n v) (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (g : LocalEvenUnitary n v) :
    hv (UnitaryLift.mH a * UnitaryLift.nH b * g) = abA a * hv g ∧ 0 < hv g ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, hv (g * k) = hv g ∧ hv k = 1 := by
  obtain ⟨a', b', k', hk', rfl⟩ := hI.2.1 g
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, ← mul_assoc (UnitaryLift.mH a * UnitaryLift.nH b), mul_assoc (UnitaryLift.mH a * UnitaryLift.nH b), UnitaryLift.evenLevi_mul_evenUnipotent_mul,
      localHeight_iwasawa_eq_abA hI _ _ hk', localHeight_iwasawa_eq_abA hI _ _ hk', absDet_mul₂]
  · rw [localHeight_iwasawa_eq_abA hI _ _ hk']; exact absDet_pos₃ _
  · rw [mul_assoc, localHeight_iwasawa_eq_abA hI _ _ (mul_mem hk' hk), localHeight_iwasawa_eq_abA hI _ _ hk']
  · have := localHeight_iwasawa_eq_abA hI 1 0 hk
    simpa using this
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def fMat (M : Matrix ι ι (AdeleRingProduct E)) : Matrix ι ι (AdeleRingProduct E) := of fun i j => ((1 : Matrix ι ι (ArchimedeanCompletionProduct E)) i j, (M i j).2)
theorem finiteMatrix_map_complex (M : Matrix ι ι (AdeleRingProduct E)) (w : AutomorphicRepresentationsGL.CP E) : (fMat M).map (eC w) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [fMat, eC, one_apply, h]
theorem finiteMatrix_map_finitePlace (M : Matrix ι ι (AdeleRingProduct E)) (v : V E) : (fMat M).map (prA v) = M.map (prA v) := rfl
theorem fMat_mul (M N : Matrix ι ι (AdeleRingProduct E)) : fMat (M * N) = fMat M * fMat N :=
  Pl.mat_ext (fun w => by rw [Matrix.map_mul, finiteMatrix_map_complex, finiteMatrix_map_complex, finiteMatrix_map_complex, one_mul])
    fun v => by rw [Matrix.map_mul, finiteMatrix_map_finitePlace, finiteMatrix_map_finitePlace, finiteMatrix_map_finitePlace, Matrix.map_mul]
theorem fMat_one : fMat (1 : Matrix ι ι (AdeleRingProduct E)) = 1 :=
  Pl.mat_ext (fun w => by rw [finiteMatrix_map_complex, Pl.map_one']) fun v => by rw [finiteMatrix_map_finitePlace]
theorem fMat_star (M : Matrix ι ι (AdeleRingProduct E)) : (fMat M)ᴴ = fMat Mᴴ :=
  Pl.mat_ext (fun w => by rw [conjTranspose_map _ (eC_map_star w), finiteMatrix_map_complex, finiteMatrix_map_complex, conjTranspose_one])
    fun v => by rw [conjTranspose_map _ (adeleProjection_star v), finiteMatrix_map_finitePlace, finiteMatrix_map_finitePlace, conjTranspose_map _ (adeleProjection_star v)]
def fMatMonoidHom : Matrix ι ι (AdeleRingProduct E) →* Matrix ι ι (AdeleRingProduct E) := ⟨⟨fMat, fMat_one⟩, fMat_mul⟩
def pfH : AdelicUnitaryNN E n →* AdelicUnitaryNN E n :=
  ((Units.map (fMatMonoidHom (E := E) (ι := EvenUnitaryIndex n))).comp (UG _).subtype).codRestrict _ fun g => by
    have h : UnitaryLift.mat g * EvenFormMatrix n (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = EvenFormMatrix n (AdeleRingProduct E) := g.2
    show fMat (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (fMat (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
    refine Pl.mat_ext (fun w => ?_) fun v => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), finiteMatrix_map_complex]; simp
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), finiteMatrix_map_finitePlace, ← conjTranspose_map _ (adeleProjection_star v),
        ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem mat_finitePart (g : AdelicUnitaryNN E n) : UnitaryLift.mat (pfH g) = fMat (UnitaryLift.mat g) := rfl
theorem finitePart_map_complex (g : AdelicUnitaryNN E n) (w : AutomorphicRepresentationsGL.CP E) : (UnitaryLift.mat (pfH g)).map (eC w) = 1 := finiteMatrix_map_complex _ w
theorem mat_ext_H {g h : AdelicUnitaryNN E n} (h1 : ∀ w, (UnitaryLift.mat g).map (eC w) = (UnitaryLift.mat h).map (eC w))
    (h2 : ∀ v, (UnitaryLift.mat g).map (prA v) = (UnitaryLift.mat h).map (prA v)) : g = h :=
  Subtype.ext (Units.ext (Pl.mat_ext h1 h2))
theorem eq_one_of_fromBlocks_eq_one {A : Type} [Zero A] [One A] {X : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A}
    (h : fromBlocks X 0 0 (1 : Matrix Unit Unit A) = 1) : X = 1 := by
  rw [← fromBlocks_one] at h; exact (fromBlocks_inj.1 h).1
theorem mat_mul' {S : Matrix ι ι (AdeleRingProduct E)} (x y : UnitaryLift.UG S) : UnitaryLift.mat (x * y) = UnitaryLift.mat x * UnitaryLift.mat y := rfl
theorem map_complex_of_mem_finitePart {x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n) (w : AutomorphicRepresentationsGL.CP E) : (UnitaryLift.mat x).map (eC w) = 1 := by
  have e := congrArg UnitaryLift.mat (Pl.mem_finiteAdelicSubgroup.1 hx w)
  rw [Pl.mat_complexProjection, UnitaryLift.mat_emb, fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Pl.map_one'] at e
  exact eq_one_of_fromBlocks_eq_one e
theorem map_finitePlace_of_mem_archimedeanPart {y : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (v : V E) : (UnitaryLift.mat y).map (prA v) = 1 := by
  have e := congrArg UnitaryLift.mat (Pl.mem_archimedeanSubgroup_iff₂.1 hy v)
  rw [Pl.mat_localProjection, UnitaryLift.mat_emb, fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Pl.map_one'] at e
  exact eq_one_of_fromBlocks_eq_one e
theorem finitePart_of_mem_finitePart {x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n) : pfH x = x :=
  mat_ext_H (fun w => by rw [finitePart_map_complex, map_complex_of_mem_finitePart hx]) fun v => finiteMatrix_map_finitePlace _ v
theorem comm_H {y z : AdelicUnitaryNN E n} (hy : ∀ v, (UnitaryLift.mat y).map (prA v) = 1) (hz : ∀ w, (UnitaryLift.mat z).map (eC w) = 1) :
    y * z = z * y :=
  mat_ext_H (fun w => by simp only [mat_mul', Matrix.map_mul, hz w, one_mul, mul_one])
    fun v => by simp only [mat_mul', Matrix.map_mul, hy v, one_mul, mul_one]
def fA (a : LA E n) : LA E n := (1, a.2)
theorem jG_map_eC_eq_one {g : LA E n} (h : g.1 = 1) (w : AutomorphicRepresentationsGL.CP E) : (jG g).val.map (eC w) = 1 := by
  ext i j
  show ((g.1.2 w).val i j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [h]; rfl
theorem fA_fst_eq_one (a : LA E n) : (fA a).1 = 1 := rfl
theorem fA_inv_fst_eq_one (a : LA E n) : ((fA a)⁻¹).1 = 1 := inv_one
theorem finitePart_adelicLevi (a : LA E n) : pfH (mA a) = mA (fA a) := by
  refine mat_ext_H (fun w => ?_) fun v => ?_
  · rw [finitePart_map_complex]
    show 1 = (fromBlocks (jG (fA a)).val 0 0 ((jG (fA a))⁻¹).valᴴ).map (eC w)
    rw [fromBlocks_map, conjTranspose_map _ (eC_map_star w), ← map_inv, jG_map_eC_eq_one (fA_inv_fst_eq_one a), jG_map_eC_eq_one (fA_fst_eq_one a)]
    simp [fromBlocks_one]
  · rw [mat_finitePart, finiteMatrix_map_finitePlace]
    show (fromBlocks (jG a).val 0 0 ((jG a)⁻¹).valᴴ).map (prA v) = (fromBlocks (jG (fA a)).val 0 0 ((jG (fA a))⁻¹).valᴴ).map (prA v)
    rw [fromBlocks_map, fromBlocks_map, conjTranspose_map _ (adeleProjection_star v), conjTranspose_map _ (adeleProjection_star v), ← map_inv,
      ← map_inv]
    rfl
theorem finitePart_mem_siegelRadical {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : pfH u ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  rw [mem_unipotentRadical_iff] at hu ⊢
  obtain ⟨b, e⟩ := rad_maximalParabolicWeight_iff.1 hu
  refine rad_maximalParabolicWeight_iff.2 ⟨of fun i j => ((0 : ArchimedeanCompletionProduct E), (b i j).2), ?_⟩
  rw [mat_finitePart, e]
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [fMat, one_apply, h] <;> rfl
theorem finitePart_mem_maximalCompact {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) : pfH k ∈ AdelicMaximalCompactH E n := by
  rw [mem_unitaryAdelicMaximalCompact_iff] at hk ⊢
  refine LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (IsEmpty.false w).elim, fun w => ?_⟩, fun v => ?_⟩
  · rw [show GeneralLinearGroup.map (eC w) (pfH k).1 = 1 from Units.ext (finiteMatrix_map_complex _ w)]; exact one_mem _
  · exact (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).2 v
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem finprod_V {M : Type} [CommMonoid M] (F : AdelicSymplecticBasics.Pl E → M) (hF : (Function.mulSupport F).Finite) :
    ∏ᶠ v : V E, ∏ w : Ov v, F w.1 = ∏ᶠ w, F w := by
  classical
  set S := hF.toFinset
  set T : Finset (V E) := S.image orb
  have h1 : Function.mulSupport (fun v : V E => ∏ w : Ov v, F w.1) ⊆ T := by
    intro v hv
    by_contra hT
    refine hv (Finset.prod_eq_one fun w _ => ?_)
    by_contra hw
    exact hT (Finset.mem_image.2 ⟨w.1, hF.mem_toFinset.2 hw, Pl.orb_eq w.2⟩)
  have h2 : Function.mulSupport F ⊆ (T.biUnion fun v => v.1 : Finset _) := fun w hw =>
    Finset.mem_biUnion.2 ⟨orb w, Finset.mem_image.2 ⟨w, hF.mem_toFinset.2 hw, rfl⟩, Pl.mem_orb w⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ h1, finprod_eq_prod_of_mulSupport_subset _ h2, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun v _ => Finset.prod_coe_sort v.1 F
  · intro v _ v' _ hvv'
    refine Finset.disjoint_left.2 fun w h h' => hvv' (Pl.orb_eq' h h')
theorem unit_ae (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : (Function.mulSupport fun w => ‖AutomorphicRepresentationsGL.ev w u.val‖).Finite := by
  refine ((AutomorphicRepresentationsGL.Loc.ev_int u.val).and (AutomorphicRepresentationsGL.Loc.ev_int u⁻¹.val)).mono fun w h => ?_
  have e : ‖AutomorphicRepresentationsGL.ev w u.val‖ * ‖AutomorphicRepresentationsGL.ev w u⁻¹.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  show ‖AutomorphicRepresentationsGL.ev w u.val‖ = 1
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev w u.val), norm_nonneg (AutomorphicRepresentationsGL.ev w u⁻¹.val), h.1, h.2]
theorem absDet_finitePart_eq_finprod_norm (a : LA E n) : adL (fA a) = ∏ᶠ w, ‖AutomorphicRepresentationsGL.ev w (GeneralLinearGroup.det a.2).val‖ := by
  simp [adL, AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, fA]
theorem pVH_mem_KH_of_mem_maximalCompact {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) (v : V E) : evenFinitePlaceProjection v k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v := by
  refine Subgroup.mem_subgroupOf.2 (UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => ?_)
  have := (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 (mem_unitaryAdelicMaximalCompact_iff.1 hk)).2 w.1
  exact this
theorem evenFinitePlaceProjection_levi (v : V E) (c : GL (Fin n) (AdeleRingProduct E)) : evenFinitePlaceProjection v (UnitaryLift.mH c) = UnitaryLift.mH (GeneralLinearGroup.map (prA v) c) :=
  mapEvenUnitary_siegelLevi _ _ c
theorem evenFinitePlaceProjection_siegelUnipotent (v : V E) (b : Skew n (AdeleRingProduct E)) : evenFinitePlaceProjection v (UnitaryLift.nH b) = UnitaryLift.nH (skMap (prA v) (adeleProjection_star v) b) :=
  mapEvenUnitary_siegelUnipotent _ _ b
theorem localHeight_eq_prod_norm_det (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hs : SiegelHeightProperties E n) (a : LA E n) {u k : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E))
    (hk : k ∈ AdelicMaximalCompactH E n) (v : V E) :
    hv (evenFinitePlaceProjection v (mA (fA a) * pfH u * pfH k)) = ∏ w : Ov v, ‖AutomorphicRepresentationsGL.ev w.1 (GeneralLinearGroup.det a.2).val‖ := by
  obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 (finitePart_mem_siegelRadical hu)
  rw [map_mul, map_mul, ← hb, show mA (fA a) = UnitaryLift.mH (jG (fA a)) from rfl, evenFinitePlaceProjection_levi, evenFinitePlaceProjection_siegelUnipotent,
    localHeight_iwasawa_eq_abA (hI v) _ _ (pVH_mem_KH_of_mem_maximalCompact (finitePart_mem_maximalCompact hk) v), absDet_eq_prod_norm_det]
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  exact (RingHom.map_det (AutomorphicRepresentationsGL.ev w.1) a.2.val).symm
theorem hH_mul_eq_mul_finprod_localHeight (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hs : SiegelHeightProperties E n) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) :
    hH (y * x) = hH y * ∏ᶠ v, hv (evenFinitePlaceProjection v x) := by
  obtain ⟨a, u, hu, k, hk, e⟩ := hs.2.2.1 x
  have ex : x = mA (fA a) * pfH u * pfH k := by rw [← finitePart_of_mem_finitePart hx, e, map_mul, map_mul, finitePart_adelicLevi]
  have c1 : y * x = x * y := by rw [← finitePart_of_mem_finitePart hx]; exact comm_H (map_finitePlace_of_mem_archimedeanPart hy) (finitePart_map_complex x)
  have c2 : pfH k * y = y * pfH k := (comm_H (map_finitePlace_of_mem_archimedeanPart hy) (finitePart_map_complex k)).symm
  rw [c1, ex, mul_assoc, hs.2.2.2.1 _ _ (finitePart_mem_siegelRadical hu), c2, hs.2.2.2.2.1 _ _ (finitePart_mem_maximalCompact hk), mul_comm, absDet_finitePart_eq_finprod_norm]
  congr 1
  rw [← finprod_V _ (unit_ae _)]
  exact finprod_congr fun v => (localHeight_eq_prod_norm_det hI hs a hu hk v).symm
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def ρd (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) : Submodule ℂ (LA E n → ℂ) :=
  if du then π.1.map (LinearMap.funLeft ℂ ℂ stA) else π.1
def LeviWhittakerFunction₂ (ψ : UnramifiedTraceCharacter E) (φ : LA E n → ℂ) (g : LA E n) : ℂ := RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ g
structure GeneralLinearWhittakerData (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) : Prop where
  cont : ∀ φ ∈ ρd π du, Continuous φ
  rinv : ∀ φ ∈ ρd π du, ∀ g, rt g φ ∈ ρd π du
  inj : ∀ φ ∈ ρd π du, (∀ g, LeviWhittakerFunction₂ ψ φ g = 0) → φ = 0
  span : ∀ φ ∈ ρd π du, IsFixedByOpenFiniteSubgroup φ → ∀ g : LA E n,
    (fun h => LeviWhittakerFunction₂ ψ φ (g.1, h)) ∈ Submodule.span ℂ {P | ∃ W, IsRestrictedWhittakerFamily ψ π du W ∧ P = PP W}
  change : ∀ φ ∈ ρd π du, IsFixedByOpenFiniteSubgroup φ → ∀ W, IsRestrictedWhittakerFamily ψ π du W → ∃ φ' ∈ ρd π du,
    φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : LA E n) φ) ∧
    ∀ (g : LA E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), LeviWhittakerFunction₂ ψ φ' (g.1, h) = LeviWhittakerFunction₂ ψ φ (g.1, 1) * PP W h
  sph : ∀ᶠ v in cofinite, ∃ W0 ∈ UV ψ π du v, IsNormalizedSphericalFunction W0 ∧
    ∀ W ∈ UV ψ π du v, (∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0
  adm : ∀ v (J : Subgroup (LocalSiegelLevi n v)), IsOpen (J : Set (LocalSiegelLevi n v)) → ∃ X : Submodule ℂ (FnL n v),
    FiniteDimensional ℂ X ∧ ∀ W ∈ UV ψ π du v, (∀ j ∈ J, rt j W = W) → W ∈ X
  rightTranslate_mem : ∀ v, ∀ W ∈ UV ψ π du v, ∀ a, rt a W ∈ UV ψ π du v
def Ψ (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (a : LA E n) : ℂ := ((adL a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * f (mA a * x)
theorem absDet_mul_rpow (a b : LA E n) (s : ℝ) : adL (a * b) ^ s = adL a ^ s * adL b ^ s := by
  rw [Hh.leviAbsDet_mul, Real.mul_rpow (Hh.leviAbsDet_pos a).le (Hh.leviAbsDet_pos b).le]
theorem apply_adelicLevi_mul (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (a : LA E n) :
    f (mA a * x) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Ψ f x a := by
  rw [Ψ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (Hh.leviAbsDet_pos a)]; simp
theorem Ψ_one (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : Ψ f x 1 = f x := by
  simp [Ψ, Hh.leviAbsDet_one]
theorem leviRestriction_adelicLevi_mul (f : AdelicUnitaryNN E n → ℂ) (c : LA E n) (x : AdelicUnitaryNN E n) :
    Ψ f (mA c * x) = (((adL c ^ ((n : ℝ) / 2) : ℝ) : ℂ)) • rt c (Ψ f x) := by
  funext a
  rw [Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul, Ψ, ← mul_assoc, ← map_mul, apply_adelicLevi_mul f x (a * c), absDet_mul_rpow,
    ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add (Hh.leviAbsDet_pos a), neg_add_cancel, Real.rpow_zero,
    one_mul]
theorem leviRestriction_mul_right (f : AdelicUnitaryNN E n → ℂ) (x g : AdelicUnitaryNN E n) : Ψ f (x * g) = Ψ (rt g f) x := by
  funext a; simp [Ψ, rightTranslate_apply₂, mul_assoc]
theorem leviRestriction_radical_mul {f : AdelicUnitaryNN E n → ℂ} (hf : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, f (u * x) = f x) {u : AdelicUnitaryNN E n}
    (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) : Ψ f (u * x) = Ψ f x := by
  funext a
  rw [Ψ, Ψ, show mA a * (u * x) = mA a * u * (mA a)⁻¹ * (mA a * x) by group, hf _ (Hh.mA_conj_mem_UH a hu)]
theorem Ψ_sec {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ} (h : Sec π du f) (x : AdelicUnitaryNN E n) :
    Ψ f x ∈ ρd π du := by
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 x
  have : Ψ f x = fun a => φ (if du then stA a else a) := funext fun a => by
    rw [Ψ, e, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (Hh.leviAbsDet_pos a)]; simp
  rw [this]
  cases du
  · exact hφ
  · exact ⟨φ, hφ, rfl⟩
theorem WK_adL_rpow_mul_translate (χ : AddChar (AdeleRingProduct E) ℂ) (Φ : LA E n → ℂ) (c : LA E n) (s : ℝ) :
    RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (fun a => ((adL (a * c) ^ s : ℝ) : ℂ) * Φ (a * c)) 1 = ((adL c ^ s : ℝ) : ℂ) * RankinSelbergTheory.PartialWhittakerCoefficient χ 1 Φ c := by
  rw [RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.PartialWhittakerCoefficient, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have h1 : adL (u.1.1 * c) = adL c := by
    rw [Hh.leviAbsDet_mul, show adL u.1.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 u.1.2, one_mul]
  simp only [mul_one, mul_assoc]
  rw [h1]
theorem sectionWhittakerValue_adelicLevi_mul (ψ : UnramifiedTraceCharacter E) (f : AdelicUnitaryNN E n → ℂ) (c : LA E n) (x : AdelicUnitaryNN E n) :
    SectionWhittakerValue₂ ψ f (mA c * x) = ((adL c ^ ((n : ℝ) / 2) : ℝ) : ℂ) * LeviWhittakerFunction₂ ψ (Ψ f x) c := by
  rw [SectionWhittakerValue₂, LeviWhittakerFunction₂, ← WK_adL_rpow_mul_translate]
  congr 1
  funext a
  rw [← mul_assoc, ← map_mul, apply_adelicLevi_mul f x (a * c)]
theorem Wh_eq_Wc_apply_one (ψ : UnramifiedTraceCharacter E) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : SectionWhittakerValue₂ ψ f x = LeviWhittakerFunction₂ ψ (Ψ f x) 1 := by
  have := sectionWhittakerValue_adelicLevi_mul ψ f 1 x
  rwa [map_one, one_mul, Hh.leviAbsDet_one, Real.one_rpow, Complex.ofReal_one, one_mul] at this
theorem whittakerCoeff_rightTranslate (ψ : UnramifiedTraceCharacter E) (φ : LA E n → ℂ) (g a : LA E n) : LeviWhittakerFunction₂ ψ (rt g φ) a = LeviWhittakerFunction₂ ψ φ (a * g) :=
  RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂ _ _ _ _ _
theorem integrableOn_whittaker_integrand₄ (ψ : UnramifiedTraceCharacter E) {φ : LA E n → ℂ} (hφ : Continuous φ) (g : LA E n) :
    IntegrableOn (fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 => φ (u.1.1 * g) * conj (ψ.χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n E 1)
      (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n E 1) :=
  (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1).integrableOn ((hφ.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).mul
    (Complex.continuous_conj.comp (ψ.ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))))
theorem whittakerCoeff_add (ψ : UnramifiedTraceCharacter E) {φ φ' : LA E n → ℂ} (h : Continuous φ) (h' : Continuous φ') (g : LA E n) :
    LeviWhittakerFunction₂ ψ (φ + φ') g = LeviWhittakerFunction₂ ψ φ g + LeviWhittakerFunction₂ ψ φ' g := by
  rw [LeviWhittakerFunction₂, LeviWhittakerFunction₂, LeviWhittakerFunction₂, RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.PartialWhittakerCoefficient, ← integral_add (integrableOn_whittaker_integrand₄ ψ h g) (integrableOn_whittaker_integrand₄ ψ h' g)]
  exact integral_congr_ae (.of_forall fun u => by simp [add_mul])
theorem whittakerCoeff_smul (ψ : UnramifiedTraceCharacter E) (c : ℂ) (φ : LA E n → ℂ) (g : LA E n) : LeviWhittakerFunction₂ ψ (c • φ) g = c * LeviWhittakerFunction₂ ψ φ g := by
  rw [LeviWhittakerFunction₂, LeviWhittakerFunction₂, RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.PartialWhittakerCoefficient, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => by simp [mul_assoc])
theorem Wc_map_sub (ψ : UnramifiedTraceCharacter E) {φ φ' : LA E n → ℂ} (h : Continuous φ) (h' : Continuous φ') (g : LA E n) :
    LeviWhittakerFunction₂ ψ (φ - φ') g = LeviWhittakerFunction₂ ψ φ g - LeviWhittakerFunction₂ ψ φ' g := by
  rw [sub_eq_add_neg, whittakerCoeff_add ψ h h'.neg, show -φ' = (-1 : ℂ) • φ' by simp, whittakerCoeff_smul]; ring
theorem Wc_finset_sum₂ (ψ : UnramifiedTraceCharacter E) {ι : Type} (s : Finset ι) {φ : ι → LA E n → ℂ} (h : ∀ i, Continuous (φ i)) (g : LA E n) :
    LeviWhittakerFunction₂ ψ (∑ i ∈ s, φ i) g = ∑ i ∈ s, LeviWhittakerFunction₂ ψ (φ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LeviWhittakerFunction₂, RankinSelbergTheory.PartialWhittakerCoefficient]
  | insert i s hi ih =>
    have hc : Continuous (∑ j ∈ s, φ j) := by
      convert continuous_finsetSum s (fun j _ => h j) using 1; ext a; simp [Finset.sum_apply]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, whittakerCoeff_add ψ (h i) hc, ih]
theorem sec_inj {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) {f : AdelicUnitaryNN E n → ℂ} (h : Sec π du f)
    (z : ∀ x, SectionWhittakerValue₂ ψ f x = 0) : f = 0 := by
  funext x
  have : Ψ f x = 0 := G.inj _ (Ψ_sec h x) fun c => by
    have e := sectionWhittakerValue_adelicLevi_mul ψ f c x
    rw [z] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Hh.leviAbsDet_pos c) _).ne')
  rw [← Ψ_one f x, this]; rfl
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section emb
variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
def bM (M : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A := fromBlocks M 0 0 1
theorem isEmbedding_bM : IsEmbedding (bM (n := n) (A := A)) :=
  Function.LeftInverse.isEmbedding (f := fun N : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A => N.toBlocks₁₁)
    (fun M => by simp [bM]) (continuous_matrix fun i j => continuous_apply_apply _ _)
    (continuous_matrix fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp only [bM, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> first | exact continuous_apply_apply _ _ | exact continuous_const)
theorem emb_inducing : IsInducing (emb : EvenUnitaryGroup n A → GG n A) := by
  have iH : IsInducing fun h : EvenUnitaryGroup n A => Units.embedProduct (Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) h.1 :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  have iG : IsInducing fun g : GG n A => Units.embedProduct (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) g.1 :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  have F : IsInducing (Prod.map (bM (n := n) (A := A)) (MulOpposite.op ∘ bM (n := n) (A := A) ∘ MulOpposite.unop)) :=
    isEmbedding_bM.isInducing.prodMap ((MulOpposite.opHomeomorph.isInducing.comp isEmbedding_bM.isInducing).comp
      MulOpposite.opHomeomorph.symm.isInducing)
  have e : (fun g : GG n A => Units.embedProduct (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) g.1) ∘ emb =
      Prod.map (bM (n := n) (A := A)) (MulOpposite.op ∘ bM (n := n) (A := A) ∘ MulOpposite.unop) ∘ fun h : EvenUnitaryGroup n A => Units.embedProduct (Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) h.1 := by
    funext h
    refine Prod.ext rfl ?_
    show MulOpposite.op ((emb h)⁻¹).1.val = MulOpposite.op (bM ((h⁻¹).1.val))
    rw [← map_inv]; rfl
  exact IsInducing.of_comp (g := fun g : GG n A => Units.embedProduct (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) g.1)
    (iG.continuous_iff.2 (e ▸ (F.comp iH).continuous)) iG.continuous (e ▸ F.comp iH)
end emb
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev UnitaryRestrictedProduct (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)
theorem finiteProjection_emb (v : V E) (k : AdelicUnitaryNN E n) : pV v (emb k) = emb (evenFinitePlaceProjection v k) :=
  Subtype.ext (Units.ext (by
    show (fromBlocks (UnitaryLift.mat k) 0 0 1).map (prA v) = fromBlocks ((UnitaryLift.mat k).map (prA v)) 0 0 1
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Pl.map_one']))
theorem emb_mem_maximalCompact_iff {v : V E} {h : LocalEvenUnitary n v} : emb h ∈ OddUnitaryIntegralPoints n v ↔ h ∈ EvenUnitaryIntegralPoints n v := by
  rw [UnitaryLift.mem_oddUnitaryIntegralPoints_iff, UnitaryLift.mem_evenUnitaryIntegralPoints_iff]
  refine ⟨fun H i j => H (.inl i) (.inl j), fun H i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · exact H i j
  · simp [UnitaryLift.mat_emb]
  · simp [UnitaryLift.mat_emb]
  · simp only [UnitaryLift.mat_emb, fromBlocks_apply₂₂, one_apply]; split_ifs <;> simp
variable (R : UnitaryRestrictedProduct E n)
def Box (m : V E → ℕ) : Set (AdelicUnitaryNN E n) :=
  {k | k ∈ FinitePartUnitaryNN E n ∧ ∀ v, pV v (emb k) ∈ R.Kc v (m v) ∧ evenFinitePlaceProjection v k ∈ EvenUnitaryIntegralPoints n v}
variable {R}
theorem box_one (m : V E → ℕ) : (1 : AdelicUnitaryNN E n) ∈ Box R m :=
  ⟨one_mem _, fun v => by simp only [map_one]; exact ⟨one_mem _, one_mem _⟩⟩
theorem box_mul {m : V E → ℕ} {a b : AdelicUnitaryNN E n} (ha : a ∈ Box R m) (hb : b ∈ Box R m) : a * b ∈ Box R m :=
  ⟨mul_mem ha.1 hb.1, fun v => by
    simp only [map_mul]; exact ⟨mul_mem (ha.2 v).1 (hb.2 v).1, mul_mem (ha.2 v).2 (hb.2 v).2⟩⟩
theorem box_inv {m : V E → ℕ} {a : AdelicUnitaryNN E n} (ha : a ∈ Box R m) : a⁻¹ ∈ Box R m :=
  ⟨inv_mem ha.1, fun v => by simp only [map_inv]; exact ⟨inv_mem (ha.2 v).1, inv_mem (ha.2 v).2⟩⟩
theorem box_pow {m : V E → ℕ} {a : AdelicUnitaryNN E n} (ha : a ∈ Box R m) (i : ℕ) : a ^ i ∈ Box R m := by
  induction i with
  | zero => simpa using box_one m
  | succ i ih => rw [pow_succ]; exact box_mul ih ha
theorem box_adelicMaximalCompactH {m : V E → ℕ} {k : AdelicUnitaryNN E n} (hk : k ∈ Box R m) : k ∈ AdelicMaximalCompactH E n := by
  refine UnitaryWhittaker.mem_unitaryAdelicMaximalCompact_iff.2 (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (IsEmpty.false w).elim, fun w => ?_⟩, fun w => ?_⟩)
  · rw [show GeneralLinearGroup.map (eC w) k.1 = 1 from Units.ext (map_complex_of_mem_finitePart hk.1 w)]; exact one_mem _
  · have := UnitaryLift.mem_semilocalIntegralGL_iff.1 (Subgroup.mem_subgroupOf.1 (hk.2 (orb w)).2) ⟨w, Pl.mem_orb w⟩
    exact this
theorem box_nhds (hR : ∀ v h, R.ev v h = pV v h.1) (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {m : V E → ℕ}
    (hm : ∀ᶠ v in cofinite, m v = 0) : ∃ U ∈ 𝓝 (1 : AdelicUnitaryNN E n), ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → k ∈ Box R m := by
  have o := (R.box_open m hm).inter (R.box_open 0 (.of_forall fun _ => rfl))
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 o
  have h1 : (1 : AdelicOddUnitary E n) ∈ O := by
    have : (1 : FiniteAdelicSubgroup E n) ∈ Subtype.val ⁻¹' O := by
      rw [e]; exact ⟨fun v => by rw [map_one]; exact one_mem _, fun v => by rw [map_one]; exact one_mem _⟩
    exact this
  refine ⟨emb ⁻¹' O, (hO.preimage emb_inducing.continuous).mem_nhds (by simpa using h1), fun k hk hf => ?_⟩
  have hf' : emb k ∈ FiniteAdelicSubgroup E n := Subgroup.mem_comap.1 hf
  have : (⟨emb k, hf'⟩ : FiniteAdelicSubgroup E n) ∈ Subtype.val ⁻¹' O := hk
  rw [e] at this
  refine ⟨hf, fun v => ⟨?_, ?_⟩⟩
  · have := this.1 v; rwa [hR] at this
  · have := this.2 v; rw [hR, Pi.zero_apply, hK, finiteProjection_emb] at this; exact emb_mem_maximalCompact_iff.1 this
theorem box_le (hR : ∀ v h, R.ev v h = pV v h.1) {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1) :
    ∃ m : V E → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ Box R m, k ∈ U := by
  rw [emb_inducing.nhds_eq_comap, map_one] at hU
  obtain ⟨O, hO, hOU⟩ := hU
  have : {h : FiniteAdelicSubgroup E n | h.1 ∈ O} ∈ 𝓝 (1 : FiniteAdelicSubgroup E n) := continuous_subtype_val.continuousAt.preimage_mem_nhds hO
  obtain ⟨m, hm, h⟩ := R.basis _ this
  refine ⟨m, hm, fun k hk => hOU (h ⟨emb k, Subgroup.mem_comap.1 hk.1⟩ fun v => ?_)⟩
  rw [hR]; exact (hk.2 v).1
theorem fin_box (hR : ∀ v h, R.ev v h = pV v h.1) (hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {f : AdelicUnitaryNN E n → ℂ}
    (hc : Continuous f) (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) :
    ∃ m : V E → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ Box R m, rt k f = f := by
  classical
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hKc
  let g : AdelicMaximalCompactH E n → AdelicUnitaryNN E n → ℂ := fun k => rt k.1 f
  have rg : Set.range g = (fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := by
    ext F; exact ⟨fun ⟨k, e⟩ => ⟨k.1, k.2, e⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) := by rw [rg]; exact hf
  obtain ⟨m0, t, c, hcl⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion g
  let S : Finset (AdelicUnitaryNN E n) := Finset.univ.biUnion fun j => (c j).support
  have LF : ∀ x : AdelicUnitaryNN E n, SymplecticTransfer.E5.IsLeftFinite fun k : AdelicMaximalCompactH E n => f (x * k.1⁻¹) := fun x => by
    let L : (AdelicUnitaryNN E n → ℂ) →ₗ[ℂ] (AdelicMaximalCompactH E n → ℂ) :=
      { toFun := fun F k => F (x * k.1⁻¹), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range g)).map L) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k0, rfl⟩
    exact ⟨g k0⁻¹, Submodule.subset_span ⟨k0⁻¹, rfl⟩, funext fun k => by simp [L, g, rightTranslate_apply₂, mul_assoc]⟩
  choose U hU hU' using fun x : AdelicUnitaryNN E n => SymplecticTransfer.E5.nss (α := fun k : AdelicMaximalCompactH E n => f (x * k.1⁻¹))
    (hc.comp ((continuous_const.mul (continuous_subtype_val.inv)))) (LF x)
  have hU0 : (⋂ x ∈ S, U x) ∈ 𝓝 (1 : AdelicMaximalCompactH E n) := (Filter.biInter_finset_mem S).2 fun x _ => hU x
  obtain ⟨t', ht', hsub⟩ := (mem_nhds_subtype (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) 1 _).1 hU0
  obtain ⟨m, hm, hb⟩ := box_le hR ht'
  refine ⟨m, hm, fun k hk => ?_⟩
  have kK := box_adelicMaximalCompactH hk
  have kK' := box_adelicMaximalCompactH (box_inv hk)
  have pw : ∀ i : ℕ, (⟨k⁻¹, kK'⟩ : AdelicMaximalCompactH E n) ^ i ∈ ⋂ x ∈ S, U x := fun i =>
    hsub (show ((⟨k⁻¹, kK'⟩ : AdelicMaximalCompactH E n) ^ i).1 ∈ t' from by
      rw [SubgroupClass.coe_pow]; exact hb _ (box_pow (box_inv hk) i))
  have ev : ∀ x ∈ S, f (x * k) = f x := fun x hx => by
    have := hU' x ⟨k⁻¹, kK'⟩ (fun i => Set.mem_iInter₂.1 (pw i) x hx) 1
    simpa using this
  have e1 := hcl (g ⟨k, kK⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have e2 := hcl (g 1) (Submodule.subset_span ⟨_, rfl⟩)
  have g1 : g 1 = f := funext fun x => by simp [g, rightTranslate_apply₂]
  rw [g1] at e2
  refine e1.trans (e2.trans ?_).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  show c j x * f x = c j x * f (x * k)
  rw [ev x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩)]
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem evenFinitePlaceProjection_finitePart (v : V E) (z : AdelicUnitaryNN E n) : evenFinitePlaceProjection v (pfH z) = evenFinitePlaceProjection v z := Subtype.ext (Units.ext (finiteMatrix_map_finitePlace _ v))
theorem emb_one {v : V E} {h : LocalEvenUnitary n v} (e : emb h = 1) : h = 1 := Subtype.ext (Units.ext (by
  have := congrArg UnitaryLift.mat e
  rw [UnitaryLift.mat_emb] at this
  exact eq_one_of_fromBlocks_eq_one this))
theorem mem_archimedeanPartUnitaryNN_iff {y : AdelicUnitaryNN E n} : y ∈ ArchimedeanPartUnitaryNN E n ↔ ∀ v, evenFinitePlaceProjection v y = 1 := by
  refine (Subgroup.mem_comap.trans Pl.mem_archimedeanSubgroup_iff₂).trans (forall_congr' fun v => ?_)
  rw [finiteProjection_emb]
  exact ⟨fun h => emb_one h, fun h => by rw [h, map_one]⟩
theorem finitePart_mem (z : AdelicUnitaryNN E n) : pfH z ∈ FinitePartUnitaryNN E n := Subgroup.mem_comap.2 (Pl.mem_finiteAdelicSubgroup.2 fun w => Subtype.ext (Units.ext (by
  show (fromBlocks (UnitaryLift.mat (pfH z)) 0 0 1).map (eC w) = 1
  rw [fromBlocks_map, finitePart_map_complex, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Pl.map_one', fromBlocks_one])))
theorem finitePart_of_mem_archimedeanPart {y : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) : pfH y = 1 :=
  mat_ext_H (fun w => by rw [finitePart_map_complex]; exact (Pl.map_one' _).symm) fun v => by
    rw [mat_finitePart, finiteMatrix_map_finitePlace, map_finitePlace_of_mem_archimedeanPart hy]; exact (Pl.map_one' _).symm
def yP (z : AdelicUnitaryNN E n) : AdelicUnitaryNN E n := z * (pfH z)⁻¹
theorem yP_mem_Hinf (z : AdelicUnitaryNN E n) : yP z ∈ ArchimedeanPartUnitaryNN E n :=
  mem_archimedeanPartUnitaryNN_iff.2 fun v => by rw [yP, map_mul, map_inv, evenFinitePlaceProjection_finitePart, mul_inv_cancel]
theorem complementaryPart_mul_component (z : AdelicUnitaryNN E n) : yP z * pfH z = z := inv_mul_cancel_right z _
theorem comm_if {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) : y * x = x * y :=
  comm_H (map_finitePlace_of_mem_archimedeanPart hy) (map_complex_of_mem_finitePart hx)
theorem yP_mul_of_mem_Hfin {y x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n) : yP (y * x) = yP y := by
  rw [yP, yP, map_mul, finitePart_of_mem_finitePart hx]; group
theorem yP_eq_self_of_mem_Hinf {y : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) : yP y = y := by rw [yP, finitePart_of_mem_archimedeanPart hy, inv_one, mul_one]
theorem finitePart_archimedean_mul_finite {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) : pfH (y * x) = x := by
  rw [map_mul, finitePart_of_mem_archimedeanPart hy, finitePart_of_mem_finitePart hx, one_mul]
theorem yP_mul_eq_left {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) : yP (y * x) = y := by
  rw [yP_mul_of_mem_Hfin hx, yP_eq_self_of_mem_Hinf hy]
def iA (a : LA E n) : LA E n := (a.1, 1)
theorem iA_mul_fA_eq_self (a : LA E n) : iA a * fA a = a := Prod.ext (mul_one _) (one_mul _)
theorem mA_fA_mem_Hfin (a : LA E n) : mA (fA a) ∈ FinitePartUnitaryNN E n := by rw [← finitePart_adelicLevi]; exact finitePart_mem _
theorem adelicLevi_mem_archimedeanPart (a : LA E n) : mA (iA a) ∈ ArchimedeanPartUnitaryNN E n := mem_archimedeanPartUnitaryNN_iff.2 fun v => by
  rw [show mA (iA a) = UnitaryLift.mH (jG (iA a)) from rfl, evenFinitePlaceProjection_levi]
  convert map_one UnitaryLift.mH
  exact Units.ext ((show (jG (iA a)).val.map (prA v) = ((1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).val).map (prf v) from rfl).trans
    (Pl.map_one' _))
theorem yP_mA_mul (a : LA E n) (z : AdelicUnitaryNN E n) : yP (mA a * z) = mA (iA a) * yP z := by
  have h1 := comm_if (yP_mem_Hinf z) (inv_mem (mA_fA_mem_Hfin a))
  have hm : mA a = mA (iA a) * mA (fA a) := by rw [← map_mul, iA_mul_fA_eq_self]
  rw [show yP (mA a * z) = mA a * z * (pfH (mA a * z))⁻¹ from rfl, map_mul, finitePart_adelicLevi, _root_.mul_inv_rev, ← mul_assoc,
    mul_assoc (mA a) z, show z * (pfH z)⁻¹ = yP z from rfl, mul_assoc, h1, ← mul_assoc, hm,
    mul_assoc (mA (iA a)) (mA (fA a)), mul_inv_cancel, mul_one]
theorem exists_yP_mul_of_mem_UH {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (z : AdelicUnitaryNN E n) :
    ∃ u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E), yP (u * z) = u' * yP z := by
  refine ⟨u * (pfH u)⁻¹, mul_mem hu (inv_mem (finitePart_mem_siegelRadical hu)), ?_⟩
  have h1 := comm_if (yP_mem_Hinf z) (inv_mem (finitePart_mem u))
  rw [show yP (u * z) = u * z * (pfH (u * z))⁻¹ from rfl, map_mul, _root_.mul_inv_rev, ← mul_assoc,
    mul_assoc u z, show z * (pfH z)⁻¹ = yP z from rfl, mul_assoc, h1, ← mul_assoc]
theorem ae_V {P : AdelicSymplecticBasics.Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v : V E in cofinite, ∀ w : Ov v, P w.1 := by
  refine Filter.eventually_cofinite.2 ((Filter.eventually_cofinite.1 h).image orb |>.subset fun v hv => ?_)
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w.1, hw, Pl.orb_eq w.2⟩
theorem component_semilocalComponent (v : V E) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Ov v) : gw w (pLv v h) = AutomorphicRepresentationsGL.Loc.cp w.1 h := Units.ext rfl
theorem pLv_ae (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∀ᶠ v : V E in cofinite, pLv v h ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v :=
  (ae_V (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ h)).mono fun v hv => UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => by rw [component_semilocalComponent]; exact hv w
theorem eventually_projection_mem_maximalCompact (x : AdelicUnitaryNN E n) : ∀ᶠ v : V E in cofinite, evenFinitePlaceProjection v x ∈ EvenUnitaryIntegralPoints n v := by
  have : ∀ᶠ w in cofinite, GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eV w) x.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (EvenUnitaryIndex n) := by
    have := AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ (GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x.1)
    exact this
  exact (ae_V this).mono fun v hv => Subgroup.mem_subgroupOf.2 (UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => hv w)
theorem localAbsDet_semilocalComponent (v : V E) (a : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    abA (pLv v a) = ∏ w : Ov v, ‖AutomorphicRepresentationsGL.ev w.1 (GeneralLinearGroup.det a).val‖ := by
  rw [absDet_eq_prod_norm_det]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [component_semilocalComponent]
  exact congrArg _ (RingHom.map_det (AutomorphicRepresentationsGL.ev w.1) a.val).symm
theorem absDet_finitePart_eq_finprod_localAbsDet (a : LA E n) : adL (fA a) = ∏ᶠ v : V E, abA (pLv v a.2) := by
  rw [absDet_finitePart_eq_finprod_norm, ← finprod_V _ (unit_ae _)]
  exact finprod_congr fun v => (localAbsDet_semilocalComponent v a.2).symm
theorem finite_mulSupport_localAbsDet (a : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : (Function.mulSupport fun v : V E => abA (pLv v a)).Finite := by
  have := ae_V (P := fun w => ‖AutomorphicRepresentationsGL.ev w (GeneralLinearGroup.det a).val‖ = 1)
    (Filter.eventually_cofinite.2 (unit_ae (GeneralLinearGroup.det a)))
  refine (Filter.eventually_cofinite.1 this).subset fun v hv hall => hv ?_
  show abA (pLv v a) = 1
  rw [localAbsDet_semilocalComponent]
  exact Finset.prod_eq_one fun w _ => hall w
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem spherical_apply_maximalCompact {v : V E} {W : FnL n v} (h : IsNormalizedSphericalFunction W) {k : LocalSiegelLevi n v} (hk : k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  rwa [rightTranslate_apply₂, one_mul, h.1] at this
theorem finite_mulSupport_of_pureL {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {W : ∀ v : V E, FnL n v} (hW : IsRestrictedWhittakerFamily ψ π du W)
    (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : (Function.mulSupport fun v => W v (pLv v h)).Finite :=
  Filter.eventually_cofinite.1 ((hW.2.and (pLv_ae h)).mono fun v hv => spherical_apply_maximalCompact hv.1 hv.2)
theorem map_finitePart_eq_semilocalComponent (v : V E) (a : LA E n) : GeneralLinearGroup.map (prA v) (jG (fA a)) = pLv v a.2 := Units.ext rfl
theorem const_eq (a : LA E n) : (((adL a ^ ((n : ℝ) / 2)) : ℝ) : ℂ) =
    ((adL (iA a) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ∏ᶠ v : V E, ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2)) := by
  classical
  set T := (finite_mulSupport_localAbsDet a.2).toFinset
  have h1 : Function.mulSupport (fun v : V E => ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2))) ⊆ T := fun v hv => by
    refine (finite_mulSupport_localAbsDet a.2).mem_toFinset.2 fun e => hv ?_
    simp only [e, Complex.ofReal_one, Complex.one_cpow]
  rw [finprod_eq_prod_of_mulSupport_subset _ h1]
  have h2 : ∀ v, ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2)) = ((abA (pLv v a.2) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (absDet_pos₃ _).le]; push_cast; ring_nf
  simp only [h2]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Real.finsetProd_rpow _ _ fun v _ => (absDet_pos₃ _).le,
    ← Real.mul_rpow (Hh.leviAbsDet_pos _).le (Finset.prod_nonneg fun v _ => (absDet_pos₃ _).le),
    ← finprod_eq_prod_of_mulSupport_subset _ (fun v hv => (finite_mulSupport_localAbsDet a.2).mem_toFinset.2 hv), ← absDet_finitePart_eq_finprod_localAbsDet, ← Hh.leviAbsDet_mul,
    iA_mul_fA_eq_self]
section build
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
structure GlobalSectionData (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) where
  G : GeneralLinearWhittakerData ψ π du
  f0 : AdelicUnitaryNN E n → ℂ
  h0 : Sec π du f0
  x0 : AdelicUnitaryNN E n
  hx0 : x0 ∈ FinitePartUnitaryNN E n
  fv : LocalSectionFamily₃ E n
  hv : LocSec ψ π du fv
  sm : ∀ z, IsFixedByOpenFiniteSubgroup (Ψ f0 (z * x0))
variable (B : GlobalSectionData ψ π du)
def GlobalSectionData.φz (z : AdelicUnitaryNN E n) : LA E n → ℂ := Ψ B.f0 (yP z * B.x0)
def GlobalSectionData.LocalSectionValues (z : AdelicUnitaryNN E n) : ∀ v : V E, FnL n v := fun v => B.fv v (evenFinitePlaceProjection v (pfH z))
theorem GlobalSectionData.pure (z : AdelicUnitaryNN E n) : IsRestrictedWhittakerFamily ψ π du (B.LocalSectionValues z) :=
  ⟨fun v => (B.hv.1 v).1 _, (B.hv.2.and (eventually_projection_mem_maximalCompact (pfH z))).mono fun v h => by
    show IsNormalizedSphericalFunction (B.fv v (evenFinitePlaceProjection v (pfH z)))
    rw [h.1.2 _ h.2]; exact h.1.1⟩
theorem GlobalSectionData.ex (z : AdelicUnitaryNN E n) : ∃ φ' ∈ ρd π du,
    φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : LA E n) (B.φz z)) ∧
    ∀ (g : LA E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), LeviWhittakerFunction₂ ψ φ' (g.1, h) = LeviWhittakerFunction₂ ψ (B.φz z) (g.1, 1) * PP (B.LocalSectionValues z) h :=
  B.G.change (B.φz z) (Ψ_sec B.h0 _) (B.sm _) (B.LocalSectionValues z) (B.pure z)
def GlobalSectionData.Φ (z : AdelicUnitaryNN E n) : LA E n → ℂ := Classical.choose (B.ex z)
theorem GlobalSectionData.Φ_mem (z : AdelicUnitaryNN E n) : B.Φ z ∈ ρd π du := (Classical.choose_spec (B.ex z)).1
theorem GlobalSectionData.Φ_span (z : AdelicUnitaryNN E n) : B.Φ z ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : LA E n) (B.φz z)) :=
  (Classical.choose_spec (B.ex z)).2.1
theorem GlobalSectionData.whittakerCoeff_globalSection (z : AdelicUnitaryNN E n) (g : LA E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    LeviWhittakerFunction₂ ψ (B.Φ z) (g.1, h) = LeviWhittakerFunction₂ ψ (B.φz z) (g.1, 1) * PP (B.LocalSectionValues z) h := (Classical.choose_spec (B.ex z)).2.2 g h
theorem GlobalSectionData.uniq (z : AdelicUnitaryNN E n) {φ : LA E n → ℂ} (hφ : φ ∈ ρd π du)
    (h : ∀ (g : LA E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), LeviWhittakerFunction₂ ψ φ (g.1, h) = LeviWhittakerFunction₂ ψ (B.φz z) (g.1, 1) * PP (B.LocalSectionValues z) h) :
    φ = B.Φ z := by
  have := B.G.inj _ (sub_mem hφ (B.Φ_mem z)) fun a => by
    rw [Wc_map_sub ψ (B.G.cont _ hφ) (B.G.cont _ (B.Φ_mem z)), show a = (a.1, a.2) from rfl, h, B.whittakerCoeff_globalSection, sub_self]
  exact sub_eq_zero.1 this
theorem GlobalSectionData.Wz_mA_mul_eq_smul_rt (a : LA E n) (z : AdelicUnitaryNN E n) (v : V E) :
    B.LocalSectionValues (mA a * z) v = ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2)) • rt (pLv v a.2) (B.LocalSectionValues z v) := by
  have := (B.hv.1 v).2.1 (pLv v a.2) 0 (evenFinitePlaceProjection v (pfH z))
  rw [UnitaryLift.siegelUnipotent_zero₄, mul_one] at this
  rw [GlobalSectionData.LocalSectionValues, map_mul, finitePart_adelicLevi, map_mul, show mA (fA a) = UnitaryLift.mH (jG (fA a)) from rfl, evenFinitePlaceProjection_levi, map_finitePart_eq_semilocalComponent, this]; rfl
theorem GlobalSectionData.PP_Wz_mA_mul (a : LA E n) (z : AdelicUnitaryNN E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    PP (B.LocalSectionValues (mA a * z)) h = (∏ᶠ v : V E, ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2))) * PP (B.LocalSectionValues z) (h * a.2) := by
  have hc : (Function.mulSupport fun v : V E => ((abA (pLv v a.2) : ℂ) ^ ((0 : ℂ) + n / 2))).Finite :=
    (finite_mulSupport_localAbsDet a.2).subset fun v hv e => hv (by simp only [e, Complex.ofReal_one, Complex.one_cpow])
  rw [PP, PP, ← finprod_mul_distrib hc (finite_mulSupport_of_pureL (B.pure z) (h * a.2))]
  refine finprod_congr fun v => ?_
  rw [B.Wz_mA_mul_eq_smul_rt, Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul, map_mul]
theorem GlobalSectionData.archimedeanSection_adelicLevi_mul (a : LA E n) (z : AdelicUnitaryNN E n) :
    B.φz (mA a * z) = ((adL (iA a) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • rt (iA a) (B.φz z) := by
  rw [GlobalSectionData.φz, yP_mA_mul, mul_assoc, leviRestriction_adelicLevi_mul]; rfl
theorem GlobalSectionData.globalSection_adelicLevi_mul (a : LA E n) (z : AdelicUnitaryNN E n) :
    B.Φ (mA a * z) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) • rt a (B.Φ z) := by
  refine (B.uniq _ (Submodule.smul_mem _ _ (B.G.rinv _ (B.Φ_mem z) a)) fun g h => ?_).symm
  rw [whittakerCoeff_smul, whittakerCoeff_rightTranslate, show ((g.1, h) : LA E n) * a = (((g.1 * a.1, 1) : LA E n).1, h * a.2) from rfl, B.whittakerCoeff_globalSection,
    B.archimedeanSection_adelicLevi_mul, whittakerCoeff_smul, whittakerCoeff_rightTranslate, B.PP_Wz_mA_mul, const_eq]
  rw [show ((g.1, 1) : LA E n) * iA a = (((g.1 * a.1, 1) : LA E n).1, 1) from Prod.ext rfl (mul_one _)]
  ring
theorem GlobalSectionData.globalSection_radical_mul {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (z : AdelicUnitaryNN E n) : B.Φ (u * z) = B.Φ z := by
  refine (B.uniq _ (B.Φ_mem z) fun g h => ?_).symm
  have e1 : B.φz (u * z) = B.φz z := by
    obtain ⟨u', hu', e⟩ := exists_yP_mul_of_mem_UH hu z
    rw [GlobalSectionData.φz, GlobalSectionData.φz, e, mul_assoc, leviRestriction_radical_mul B.h0.2.2.1 hu']
  have e2 : B.LocalSectionValues (u * z) = B.LocalSectionValues z := funext fun v => by
    obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 (finitePart_mem_siegelRadical hu)
    have := (B.hv.1 v).2.1 1 (skMap (prA v) (adeleProjection_star v) b) (evenFinitePlaceProjection v (pfH z))
    rw [map_one, one_mul, absDet_one₃, Complex.ofReal_one, Complex.one_cpow, one_smul, rightTranslate_one₃] at this
    rw [GlobalSectionData.LocalSectionValues, GlobalSectionData.LocalSectionValues, map_mul, map_mul, ← hb, evenFinitePlaceProjection_siegelUnipotent, this]
  rw [B.whittakerCoeff_globalSection, e1, e2]
theorem GlobalSectionData.Φ_fin {k : AdelicUnitaryNN E n} (hk : k ∈ FinitePartUnitaryNN E n) (hs : ∀ v, rt (evenFinitePlaceProjection v k) (B.fv v) = B.fv v) (z : AdelicUnitaryNN E n) :
    B.Φ (z * k) = B.Φ z := by
  refine (B.uniq _ (B.Φ_mem z) fun g h => ?_).symm
  have e1 : B.φz (z * k) = B.φz z := by rw [GlobalSectionData.φz, GlobalSectionData.φz, yP_mul_of_mem_Hfin hk]
  have e2 : B.LocalSectionValues (z * k) = B.LocalSectionValues z := funext fun v => by
    have := congrFun (hs v) (evenFinitePlaceProjection v (pfH z))
    rw [rightTranslate_apply₂] at this
    rw [GlobalSectionData.LocalSectionValues, GlobalSectionData.LocalSectionValues, map_mul, finitePart_of_mem_finitePart hk, map_mul, this]
  rw [B.whittakerCoeff_globalSection, e1, e2]
end build
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem Ψ_add (f g : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : Ψ (f + g) x = Ψ f x + Ψ g x := by
  funext a; simp [Ψ, mul_add]
theorem Ψ_smul (c : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : Ψ (c • f) x = c • Ψ f x := by
  funext a; simp [Ψ]; ring
theorem Ψ_sum {ι : Type} (s : Finset ι) (f : ι → AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : Ψ (∑ i ∈ s, f i) x = ∑ i ∈ s, Ψ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => funext a; simp [Ψ]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Ψ_add, ih]
theorem yP_mul_of_mem_Hinf {t : AdelicUnitaryNN E n} (ht : t ∈ ArchimedeanPartUnitaryNN E n) (z : AdelicUnitaryNN E n) : yP (z * t) = yP z * t := by
  have c := comm_if ht (inv_mem (finitePart_mem z))
  rw [show yP (z * t) = z * t * (pfH (z * t))⁻¹ from rfl, map_mul, finitePart_of_mem_archimedeanPart ht, mul_one, mul_assoc, c, ← mul_assoc]; rfl
theorem continuous_finitePart₂ : Continuous (pfH : AdelicUnitaryNN E n → AdelicUnitaryNN E n) := by
  refine continuous_unitaryGroup_of_continuous_mat SH_mul_self ?_
  show Continuous fun g : AdelicUnitaryNN E n => fMat (UnitaryLift.mat g)
  refine continuous_matrix fun i j => ?_
  show Continuous fun g : AdelicUnitaryNN E n => (((1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (ArchimedeanCompletionProduct E)) i j, (UnitaryLift.mat g i j).2) : AdeleRingProduct E)
  exact continuous_const.prodMk (continuous_snd.comp ((mat_cont.matrix_elem i j)))
theorem continuous_complementaryPart : Continuous (yP : AdelicUnitaryNN E n → AdelicUnitaryNN E n) := continuous_id.mul continuous_finitePart₂.inv
theorem kFinite_translate_expansion {f : AdelicUnitaryNN E n → ℂ} (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) :
    ∃ (m : ℕ) (t : Fin m → AdelicUnitaryNN E n) (c : Fin m → AdelicUnitaryNN E n →₀ ℂ), (∀ j, t j ∈ AdelicMaximalCompactH E n ∧ t j ∈ ArchimedeanPartUnitaryNN E n) ∧
      ∀ k ∈ AdelicMaximalCompactH E n, k ∈ ArchimedeanPartUnitaryNN E n → rt k f = ∑ j, ((c j).sum fun x a => a * f (x * k)) • rt (t j) f := by
  let S := {k : AdelicUnitaryNN E n // k ∈ AdelicMaximalCompactH E n ∧ k ∈ ArchimedeanPartUnitaryNN E n}
  let g : S → AdelicUnitaryNN E n → ℂ := fun k => rt k.1 f
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))) := hf
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))))
      (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, k.2.1, rfl⟩))
  obtain ⟨m, t, c, hc⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion g
  refine ⟨m, fun j => (t j).1, c, fun j => (t j).2, fun k hk hk' => ?_⟩
  have := hc (g ⟨k, hk, hk'⟩) (Submodule.subset_span ⟨_, rfl⟩)
  exact this
section build
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (B : GlobalSectionData ψ π du)
theorem GlobalSectionData.Φ_inf {m : ℕ} {t : Fin m → AdelicUnitaryNN E n} {c : Fin m → ℂ} (ht : ∀ j, t j ∈ ArchimedeanPartUnitaryNN E n) {k : AdelicUnitaryNN E n}
    (hk : k ∈ ArchimedeanPartUnitaryNN E n) (he : rt k B.f0 = ∑ j, c j • rt (t j) B.f0) (z : AdelicUnitaryNN E n) :
    B.Φ (z * k) = ∑ j, c j • B.Φ (z * t j) := by
  have mem : ∀ j, B.Φ (z * t j) ∈ ρd π du := fun j => B.Φ_mem _
  refine (B.uniq _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j)) fun g h => ?_).symm
  have cw : ∀ j, Continuous (c j • B.Φ (z * t j)) := fun j => (B.G.cont _ (mem j)).const_smul _
  have W : ∀ j, B.LocalSectionValues (z * t j) = B.LocalSectionValues z := fun j => funext fun v => by
    rw [GlobalSectionData.LocalSectionValues, GlobalSectionData.LocalSectionValues, map_mul, finitePart_of_mem_archimedeanPart (ht j), mul_one]
  have Wk : B.LocalSectionValues (z * k) = B.LocalSectionValues z := funext fun v => by rw [GlobalSectionData.LocalSectionValues, GlobalSectionData.LocalSectionValues, map_mul, finitePart_of_mem_archimedeanPart hk, mul_one]
  have φk : B.φz (z * k) = ∑ j, c j • B.φz (z * t j) := by
    have c1 : ∀ t : AdelicUnitaryNN E n, t ∈ ArchimedeanPartUnitaryNN E n → B.φz (z * t) = Ψ (rt t B.f0) (yP z * B.x0) := fun t ht => by
      rw [GlobalSectionData.φz, yP_mul_of_mem_Hinf ht, mul_assoc, comm_if ht B.hx0, ← mul_assoc, leviRestriction_mul_right]
    rw [c1 k hk, he, Ψ_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Ψ_smul, c1 _ (ht j)]
  have cφ : ∀ j, Continuous (c j • B.φz (z * t j)) := fun j =>
    (B.G.cont _ (Ψ_sec B.h0 _)).const_smul _
  rw [Wc_finset_sum₂ ψ _ cw, Wk, φk, Wc_finset_sum₂ ψ _ cφ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [whittakerCoeff_smul, whittakerCoeff_smul, B.whittakerCoeff_globalSection, W, mul_assoc]
def GlobalSectionData.f (z : AdelicUnitaryNN E n) : ℂ := B.Φ z 1
theorem GlobalSectionData.Ψ_f (z : AdelicUnitaryNN E n) : Ψ B.f z = B.Φ z := by
  funext a
  rw [Ψ, GlobalSectionData.f, B.globalSection_adelicLevi_mul, Pi.smul_apply, rightTranslate_apply₂, one_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (Hh.leviAbsDet_pos a), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
theorem GlobalSectionData.sectionValue_radical_mul {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (z : AdelicUnitaryNN E n) : B.f (u * z) = B.f z := by
  rw [GlobalSectionData.f, GlobalSectionData.f, B.globalSection_radical_mul hu]
end build
theorem loc_box (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) {R : UnitaryRestrictedProduct E n} (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {ψ : UnramifiedTraceCharacter E}
    {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {fv : LocalSectionFamily₃ E n} (hv : LocSec ψ π du fv) :
    ∃ m : V E → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ Box R m, ∀ v, rt (evenFinitePlaceProjection v k) (fv v) = fv v := by
  classical
  have good : ∀ᶠ v in cofinite, ∀ k ∈ EvenUnitaryIntegralPoints n v, rt k (fv v) = fv v := hv.2.mono fun v hv' k hk => funext fun x => by
    obtain ⟨a, b, k', hk', rfl⟩ := (hI v).2.1 x
    rw [rightTranslate_apply₂, mul_assoc, (hv.1 v).2.1, (hv.1 v).2.1, hv'.2 _ (mul_mem hk' hk), hv'.2 _ hk']
  have st : ∀ v, {h : LocalEvenUnitary n v | rt h (fv v) = fv v} ∈ 𝓝 (1 : LocalEvenUnitary n v) := fun v =>
    (hv.1 v).2.2.mem_nhds (rightTranslate_one₃ _)
  have ex : ∀ v, ∃ m, ∀ g ∈ R.Kc v m, ∀ h : LocalEvenUnitary n v, emb h = g → rt h (fv v) = fv v := fun v => by
    have := st v
    rw [emb_inducing.nhds_eq_comap, map_one] at this
    obtain ⟨O, hO, hOs⟩ := this
    obtain ⟨m, hm⟩ := R.CompactOpenSubgroupBasis v O hO
    exact ⟨m, fun g hg h e => hOs (show emb h ∈ O by rw [e]; exact hm g hg)⟩
  choose m0 hm0 using ex
  refine ⟨fun v => if ∀ k ∈ EvenUnitaryIntegralPoints n v, rt k (fv v) = fv v then 0 else m0 v, good.mono fun v h => if_pos h,
    fun k hk v => ?_⟩
  by_cases h : ∀ k ∈ EvenUnitaryIntegralPoints n v, rt k (fv v) = fv v
  · exact h _ (hk.2 v).2
  · have := (hk.2 v).1
    simp only [h, if_false] at this
    rw [finiteProjection_emb] at this
    exact hm0 v _ this _ rfl
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem continuous_of_continuous_mul_compact₂ {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {P K : Set G} (hP : IsClosed P) (hK : IsCompact K) (hs : ∀ g, ∃ k ∈ K, g * k⁻¹ ∈ P) {f : G → Y}
    (h : Continuous fun q : P × K => f (q.1.1 * q.2.1)) : Continuous f := by
  have := isCompact_iff_compactSpace.1 hK
  let S : Set (G × K) := {q | q.1 * q.2.1⁻¹ ∈ P}
  have hS : IsClosed S := hP.preimage (by fun_prop)
  have q : IsQuotientMap fun q : S => q.1.1 :=
    (isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val).isQuotientMap (by fun_prop)
      fun g => let ⟨k, a, b⟩ := hs g; ⟨⟨(g, ⟨k, a⟩), b⟩, rfl⟩
  rw [q.continuous_iff]
  refine (h.comp (f := fun q : S => (⟨q.1.1 * q.1.2.1⁻¹, q.2⟩, q.1.2)) (by fun_prop)).congr fun q => ?_
  exact congrArg f (inv_mul_cancel_right _ _)
theorem leviComponent_adelicLevi_mul (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : Hh.lQ ⟨mA a * u, Hh.P_mem a hu⟩ = jG a := by
  obtain ⟨B, hB⟩ := Hh.mat_mA_mul_eq_fromBlocks a hu
  exact Units.ext (by show (UnitaryLift.mat (mA a * u)).toBlocks₁₁ = _; rw [hB]; rfl)
theorem siegelParabolic_levi_decomposition (q : Hh.AdelicSiegelParabolic E n) : ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), q.1 = mA (tG (Hh.lQ q)) * u := by
  obtain ⟨a, u, hu, e⟩ := Hh.par q.2
  have : q = ⟨mA a * u, Hh.P_mem a hu⟩ := Subtype.ext e
  refine ⟨u, hu, ?_⟩
  rw [this, leviComponent_adelicLevi_mul a hu, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
theorem isFiniteSmooth_of {f : AdelicUnitaryNN E n → ℂ} {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1) (hf : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → rt k f = f)
    (z : AdelicUnitaryNN E n) : IsFixedByOpenFiniteSubgroup (Ψ f z) := by
  have c : Continuous fun h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => (pfH z)⁻¹ * mA ((1, h) : LA E n) * pfH z :=
    (continuous_const.mul (continuous_adelicSiegelLevi₂.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  have h1 := c.tendsto' 1 1 (by
    rw [show ((1, (1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : LA E n) = 1 from rfl, map_one, mul_one, inv_mul_cancel])
  filter_upwards [h1.eventually hU, LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem (AutomorphicRepresentationsGL.Loc.Kf E (Fin n)))] with h hh hk
  have fin : (1, h) = fA ((1, h) : LA E n) := rfl
  have m1 : mA ((1, h) : LA E n) ∈ FinitePartUnitaryNN E n := by rw [fin]; exact mA_fA_mem_Hfin _
  have hj : (pfH z)⁻¹ * mA ((1, h) : LA E n) * pfH z ∈ FinitePartUnitaryNN E n :=
    mul_mem (mul_mem (inv_mem (finitePart_mem z)) m1) (finitePart_mem z)
  have ad : adL ((1, h) : LA E n) = 1 :=
    AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, hk⟩))
  have ez : mA ((1, h) : LA E n) * z = z * ((pfH z)⁻¹ * mA ((1, h) : LA E n) * pfH z) := by
    symm
    calc z * ((pfH z)⁻¹ * mA ((1, h) : LA E n) * pfH z) = (z * (pfH z)⁻¹) * mA ((1, h) : LA E n) * pfH z := by
          simp only [mul_assoc]
      _ = mA ((1, h) : LA E n) * (yP z * pfH z) := by
          rw [show z * (pfH z)⁻¹ = yP z from rfl, comm_if (yP_mem_Hinf z) m1, mul_assoc]
      _ = mA ((1, h) : LA E n) * z := by rw [complementaryPart_mul_component]
  funext a
  rw [rightTranslate_apply₂, Ψ, Ψ, map_mul, mul_assoc, ez, ← mul_assoc, ← rightTranslate_apply₂ (f := f), hf _ hh hj, Hh.leviAbsDet_mul, ad, mul_one]
section build
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (B : GlobalSectionData ψ π du)
variable {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1) (hUb : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → ∀ v, rt (evenFinitePlaceProjection v k) (B.fv v) = B.fv v)
  {m : ℕ} {t : Fin m → AdelicUnitaryNN E n} {c : Fin m → AdelicUnitaryNN E n →₀ ℂ} (ht : ∀ j, t j ∈ AdelicMaximalCompactH E n ∧ t j ∈ ArchimedeanPartUnitaryNN E n)
  (hc : ∀ k ∈ AdelicMaximalCompactH E n, k ∈ ArchimedeanPartUnitaryNN E n → rt k B.f0 = ∑ j, ((c j).sum fun x a => a * B.f0 (x * k)) • rt (t j) B.f0)
include hUb ht hc
theorem GlobalSectionData.Φ_K (z : AdelicUnitaryNN E n) {r k : AdelicUnitaryNN E n} (hr : r ∈ FinitePartUnitaryNN E n) (hk : k ∈ AdelicMaximalCompactH E n) (hrk : r⁻¹ * pfH k ∈ U) :
    B.Φ (z * k) = ∑ j, ((c j).sum fun x a => a * B.f0 (x * yP k)) • B.Φ (z * r * t j) := by
  have yK : yP k ∈ AdelicMaximalCompactH E n := mul_mem hk (inv_mem (finitePart_mem_maximalCompact hk))
  have j1 : r⁻¹ * pfH k ∈ FinitePartUnitaryNN E n := mul_mem (inv_mem hr) (finitePart_mem k)
  calc B.Φ (z * k) = B.Φ (z * yP k * r * (r⁻¹ * pfH k)) := by
        rw [mul_assoc (z * yP k) r, mul_inv_cancel_left, mul_assoc, complementaryPart_mul_component]
    _ = B.Φ (z * r * yP k) := by rw [B.Φ_fin j1 (hUb _ hrk j1), mul_assoc, comm_if (yP_mem_Hinf k) hr, ← mul_assoc]
    _ = _ := B.Φ_inf (fun j => (ht j).2) (yP_mem_Hinf k) (hc _ yK (yP_mem_Hinf k)) (z * r)
include hU in
theorem GlobalSectionData.f_cont (hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))
    (hIw : ∀ g : AdelicUnitaryNN E n, ∃ a, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k ∈ AdelicMaximalCompactH E n, g = mA a * u * k) (hf0 : Continuous B.f0) :
    Continuous B.f := by
  obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.1 hU
  refine continuous_of_continuous_mul_compact₂ Hh.isClosed_adelicSiegelParabolic hKc (fun g => ?_) ?_
  · obtain ⟨a, u, hu, k, hk, rfl⟩ := hIw g
    exact ⟨k, hk, by rw [mul_inv_cancel_right]; exact Hh.P_mem a hu⟩
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  set r := pfH p0.2.1
  have hr : r ∈ FinitePartUnitaryNN E n := finitePart_mem _
  let Ar : Hh.AdelicSiegelParabolic E n → LA E n := fun q => tG (Hh.lQ q)
  have cA : Continuous Ar := Hh.continuous_toLevi₂.comp Hh.continuous_siegelLeviProjection
  let F : Hh.AdelicSiegelParabolic E n × AdelicMaximalCompactH E n → ℂ := fun p => ((adL (Ar p.1) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
    ∑ j, ((c j).sum fun x a => a * B.f0 (x * yP p.2.1)) * B.Φ (r * t j) (Ar p.1)
  have cF : Continuous F := by
    refine (Complex.continuous_ofReal.comp ((AutomorphicRepresentationsGL.abDet_cont.comp (cA.comp continuous_fst)).rpow_const
      fun _ => .inl (Hh.leviAbsDet_pos _).ne')).mul (continuous_finsetSum _ fun j _ => ?_)
    refine (continuous_finsetSum _ fun x _ => continuous_const.mul
      (hf0.comp (continuous_const.mul (continuous_complementaryPart.comp (continuous_subtype_val.comp continuous_snd))))).mul
      ((B.G.cont _ (B.Φ_mem _)).comp (cA.comp continuous_fst))
  have hOp : {p : Hh.AdelicSiegelParabolic E n × AdelicMaximalCompactH E n | r⁻¹ * pfH p.2.1 ∈ O} ∈ 𝓝 p0 :=
    (hO.preimage ((continuous_const.mul continuous_finitePart₂).comp (continuous_subtype_val.comp continuous_snd))).mem_nhds
      (by simpa [r] using h1)
  refine cF.continuousAt.congr (Filter.eventuallyEq_of_mem hOp fun p hp => ?_)
  obtain ⟨u, hu, e⟩ := siegelParabolic_levi_decomposition p.1
  show F p = B.f (p.1.1 * p.2.1)
  have := B.Φ_K hUb ht hc 1 hr p.2.2 (hOU hp)
  rw [one_mul] at this
  rw [e, mul_assoc, GlobalSectionData.f, B.globalSection_adelicLevi_mul, B.globalSection_radical_mul hu, this]
  simp only [Pi.smul_apply, rightTranslate_apply₂, one_mul, Finset.sum_apply, smul_eq_mul, F]
  rfl
include hU in
theorem GlobalSectionData.f_fin (hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) B.f := by
  classical
  obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.1 hU
  obtain ⟨T, hT, hcov⟩ := (hKc.image continuous_finitePart₂).elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ O}) fun x _ =>
    ((continuous_const.mul continuous_id).tendsto' x 1 (inv_mul_cancel x)).eventually (hO.mem_nhds h1)
  have key : ∀ k ∈ AdelicMaximalCompactH E n, ∃ r ∈ T, rt k B.f = ∑ j, ((c j).sum fun x a => a * B.f0 (x * yP k)) • rt (r * t j) B.f :=
    fun k hk => by
    obtain ⟨r, hrT, hr⟩ := Set.mem_iUnion₂.1 (hcov ⟨k, hk, rfl⟩)
    obtain ⟨k', -, e⟩ := hT r hrT
    have rf : r ∈ FinitePartUnitaryNN E n := e ▸ finitePart_mem k'
    refine ⟨r, hrT, funext fun z => ?_⟩
    rw [rightTranslate_apply₂, GlobalSectionData.f, B.Φ_K hUb ht hc z rf hk (hOU hr), Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, rightTranslate_apply₂, GlobalSectionData.f, mul_assoc]
  have fd := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun p : T × Fin m => rt (p.1.1 * t p.2) B.f)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun p : T × Fin m => rt (p.1.1 * t p.2) B.f))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨r, hrT, e⟩ := key k hk
  show rt k B.f ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨r, hrT⟩, j), rfl⟩)
end build
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem exists_mem_cusp_of_leviRestriction_mem {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ} (h : ∀ x, Ψ f x ∈ ρd π du) (x : AdelicUnitaryNN E n) :
    ∃ φ ∈ π.1, ∀ a, f (mA a * x) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) * φ (if du then stA a else a) := by
  cases du
  · exact ⟨Ψ f x, h x, fun a => by simpa using apply_adelicLevi_mul f x a⟩
  · obtain ⟨φ, hφ, e⟩ := h x
    exact ⟨φ, hφ, fun a => by rw [apply_adelicLevi_mul f x a, ← e]; simp⟩
theorem build {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) (hs : SiegelHeightProperties E n)
    (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {R : UnitaryRestrictedProduct E n}
    (hR : ∀ v h, R.ev v h = pV v h.1) (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {FR : AdelicUnitaryNN E n → ℂ} {fv : LocalSectionFamily₃ E n}
    (hF : ArchimedeanSectionOccurs ψ π du FR) (hv : LocSec ψ π du fv) : ∃ f, Sec π du f ∧ IsPureTensorSection ψ f FR fv := by
  obtain ⟨f0, h0, x0, hx0, hFR⟩ := hF
  obtain ⟨m0, hm0, hb0⟩ := fin_box hR hKc h0.1 h0.2.1
  obtain ⟨U0, hU0, hU0b⟩ := box_nhds hR hK hm0
  have sm : ∀ z, IsFixedByOpenFiniteSubgroup (Ψ f0 (z * x0)) := fun z => isFiniteSmooth_of hU0 (fun k hk hf => hb0 k (hU0b k hk hf)) _
  let B : GlobalSectionData ψ π du := ⟨G, f0, h0, x0, hx0, fv, hv, sm⟩
  obtain ⟨m1, hm1, hb1⟩ := loc_box hI hK hv
  obtain ⟨U1, hU1, hU1b⟩ := box_nhds hR hK hm1
  have hUb : ∀ k ∈ U1, k ∈ FinitePartUnitaryNN E n → ∀ v, rt (evenFinitePlaceProjection v k) (B.fv v) = B.fv v := fun k hk hf => hb1 k (hU1b k hk hf)
  obtain ⟨m, t, c, ht, hc⟩ := kFinite_translate_expansion h0.2.1
  refine ⟨B.f, ⟨B.f_cont hU1 hUb ht hc hKc hs.2.2.1 h0.1, B.f_fin hU1 hUb ht hc hKc, fun u hu x => B.sectionValue_radical_mul hu x,
    exists_mem_cusp_of_leviRestriction_mem fun x => by rw [B.Ψ_f]; exact B.Φ_mem x⟩, fun y hy x hx => ?_⟩
  rw [Wh_eq_Wc_apply_one, B.Ψ_f, show (1 : LA E n) = ((1 : LA E n).1, 1) from rfl, B.whittakerCoeff_globalSection]
  have e1 : B.φz (y * x) = Ψ f0 (y * x0) := by rw [GlobalSectionData.φz, yP_mul_eq_left hy hx]
  rw [e1, show ((((1 : LA E n).1, 1)) : LA E n) = 1 from rfl, ← Wh_eq_Wc_apply_one, hFR y hy, PP]
  congr 1
  refine finprod_congr fun v => ?_
  rw [GlobalSectionData.LocalSectionValues, finitePart_archimedean_mul_finite hy hx, map_one]
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def localToAdelicUnitary (v : V E) : LocalEvenUnitary n v →* AdelicUnitaryNN E n :=
  ((Units.map (Pl.localMatrixEmbeddingHom v)).comp (UG _).subtype).codRestrict _ fun g => by
    show Pl.localMatrixEmbedding v (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (Pl.localMatrixEmbedding v (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
    refine Pl.mat_ext (fun w => ?_) fun v' => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), Pl.localMatrixEmbedding_map_complexEval]; simp [evenFormMatrix_map]
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v'), evenFormMatrix_map]
      by_cases h : v' = v
      · subst h; rw [Pl.jMv_self]; exact g.2
      · rw [Pl.jMv_ne h]; simp
theorem mat_jHh (v : V E) (g : LocalEvenUnitary n v) : UnitaryLift.mat (localToAdelicUnitary v g) = Pl.localMatrixEmbedding v (UnitaryLift.mat g) := rfl
theorem evenFinitePlaceProjection_localToAdelicUnitary (v : V E) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v (localToAdelicUnitary v g) = g := Subtype.ext (Units.ext (Pl.jMv_self v (UnitaryLift.mat g)))
theorem evenFinitePlaceProjection_localToAdelicUnitary_of_ne {v v' : V E} (h : v' ≠ v) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v' (localToAdelicUnitary v g) = 1 :=
  Subtype.ext (Units.ext (Pl.jMv_ne h (UnitaryLift.mat g)))
theorem localToAdelicUnitary_map_complex (v : V E) (g : LocalEvenUnitary n v) (w : AutomorphicRepresentationsGL.CP E) : (UnitaryLift.mat (localToAdelicUnitary v g)).map (eC w) = 1 := Pl.localMatrixEmbedding_map_complexEval v _ w
theorem jHh_fin (v : V E) (g : LocalEvenUnitary n v) : localToAdelicUnitary v g ∈ FinitePartUnitaryNN E n :=
  Subgroup.mem_comap.2 (Pl.mem_finiteAdelicSubgroup.2 fun w => Subtype.ext (Units.ext (by
    show (fromBlocks (UnitaryLift.mat (localToAdelicUnitary v g)) 0 0 1).map (eC w) = 1
    rw [fromBlocks_map, localToAdelicUnitary_map_complex, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Pl.map_one',
      fromBlocks_one])))
theorem jHh_comm (v : V E) (g : LocalEvenUnitary n v) {X : AdelicUnitaryNN E n} (hX : evenFinitePlaceProjection v X = 1) : localToAdelicUnitary v g * X = X * localToAdelicUnitary v g := by
  refine mat_ext_H (fun w => by simp only [mat_mul', Matrix.map_mul, localToAdelicUnitary_map_complex, one_mul, mul_one]) fun v' => ?_
  have hX' : (UnitaryLift.mat X).map (prA v) = 1 := congrArg UnitaryLift.mat hX
  simp only [mat_mul', Matrix.map_mul]
  by_cases h : v' = v
  · subst h; rw [hX', one_mul, mul_one]
  · rw [show (UnitaryLift.mat (localToAdelicUnitary v g)).map (prA v') = 1 from congrArg UnitaryLift.mat (evenFinitePlaceProjection_localToAdelicUnitary_of_ne h g), one_mul, mul_one]
theorem jHh_box {R : UnitaryRestrictedProduct E n} {m : V E → ℕ} {v : V E} {g : LocalEvenUnitary n v} (h1 : emb g ∈ R.Kc v (m v)) (h2 : g ∈ EvenUnitaryIntegralPoints n v) :
    localToAdelicUnitary v g ∈ Box R m := by
  refine ⟨jHh_fin v g, fun v' => ?_⟩
  by_cases h : v' = v
  · subst h; rw [finiteProjection_emb, evenFinitePlaceProjection_localToAdelicUnitary]; exact ⟨h1, h2⟩
  · rw [finiteProjection_emb, evenFinitePlaceProjection_localToAdelicUnitary_of_ne h, map_one]; exact ⟨one_mem _, one_mem _⟩
def localToFiniteAdelicGL (v : V E) : LocalSiegelLevi n v →* GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  (GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).comp (Units.map (Pl.localMatrixEmbeddingHom v))
theorem pLv_eLv (v : V E) (a : LocalSiegelLevi n v) : pLv v (localToFiniteAdelicGL v a) = a := Units.ext (Pl.jMv_self v a.val)
theorem pLv_eLv_ne {v v' : V E} (h : v' ≠ v) (a : LocalSiegelLevi n v) : pLv v' (localToFiniteAdelicGL v a) = 1 := Units.ext (Pl.jMv_ne h a.val)
theorem localToAdelicUnitary_levi (v : V E) (a : LocalSiegelLevi n v) : localToAdelicUnitary v (UnitaryLift.mH a) = mA ((1, localToFiniteAdelicGL v a) : LA E n) := by
  refine mat_ext_H (fun w => ?_) fun v' => ?_
  · rw [localToAdelicUnitary_map_complex, show mA ((1, localToFiniteAdelicGL v a) : LA E n) = pfH (mA ((1, localToFiniteAdelicGL v a) : LA E n)) from (finitePart_of_mem_finitePart (mA_fA_mem_Hfin ((1, localToFiniteAdelicGL v a) : LA E n))).symm,
      finitePart_map_complex]
  · have e1 : (UnitaryLift.mat (localToAdelicUnitary v (UnitaryLift.mH a))).map (prA v') = UnitaryLift.mat (evenFinitePlaceProjection v' (localToAdelicUnitary v (UnitaryLift.mH a))) := rfl
    have e2 : (UnitaryLift.mat (mA ((1, localToFiniteAdelicGL v a) : LA E n))).map (prA v') = UnitaryLift.mat (evenFinitePlaceProjection v' (mA ((1, localToFiniteAdelicGL v a) : LA E n))) := rfl
    rw [e1, e2, show mA ((1, localToFiniteAdelicGL v a) : LA E n) = UnitaryLift.mH (jG ((1, localToFiniteAdelicGL v a) : LA E n)) from rfl, evenFinitePlaceProjection_levi]
    have e3 : GeneralLinearGroup.map (prA v') (jG ((1, localToFiniteAdelicGL v a) : LA E n)) = pLv v' (localToFiniteAdelicGL v a) := Units.ext rfl
    rw [e3]
    by_cases h : v' = v
    · subst h; rw [evenFinitePlaceProjection_localToAdelicUnitary, pLv_eLv]
    · rw [evenFinitePlaceProjection_localToAdelicUnitary_of_ne h, pLv_eLv_ne h, map_one]
theorem mem_UH_of_local_unipotent {X : AdelicUnitaryNN E n} (h1 : ∀ w, (UnitaryLift.mat X).map (eC w) = 1)
    (h2 : ∀ v : V E, ∃ c, (UnitaryLift.mat X).map (prA v) = fromBlocks 1 c 0 1) : X ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  rw [SiegelUnipotentRadical, mem_unipotentRadical_iff, rad_maximalParabolicWeight_iff]
  refine ⟨(UnitaryLift.mat X).toBlocks₁₂, Pl.mat_ext (fun w => ?_) fun v => ?_⟩
  · rw [h1, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
      show (UnitaryLift.mat X).toBlocks₁₂.map (eC w) = ((UnitaryLift.mat X).map (eC w)).toBlocks₁₂ by ext; rfl, h1]
    simp [← fromBlocks_one]
  · obtain ⟨c, hc⟩ := h2 v
    rw [hc, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
      show (UnitaryLift.mat X).toBlocks₁₂.map (prA v) = ((UnitaryLift.mat X).map (prA v)).toBlocks₁₂ by ext; rfl, hc]
    simp
theorem localToAdelicUnitary_siegelUnipotent_mem (v : V E) (b : Skew n (SemilocalCompletion v)) : localToAdelicUnitary v (UnitaryLift.nH b) ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  refine mem_UH_of_local_unipotent (fun w => localToAdelicUnitary_map_complex v _ w) fun v' => ?_
  have e : (UnitaryLift.mat (localToAdelicUnitary v (UnitaryLift.nH b))).map (prA v') = UnitaryLift.mat (evenFinitePlaceProjection v' (localToAdelicUnitary v (UnitaryLift.nH b))) := rfl
  rw [e]
  by_cases h : v' = v
  · subst h; rw [evenFinitePlaceProjection_localToAdelicUnitary, UnitaryLift.mat_siegelUnipotent₃]; exact ⟨_, rfl⟩
  · rw [evenFinitePlaceProjection_localToAdelicUnitary_of_ne h]; exact ⟨0, by simp [← fromBlocks_one]⟩
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem rt_mul_eq_rt_rt {H X : Type} [Group H] (a b : H) (f : H → X) : rt (a * b) f = rt a (rt b f) := by
  funext x; simp [rt, mul_assoc]
theorem rightTranslate_one₁₁ {H X : Type} [Group H] (f : H → X) : rt (1 : H) f = f := by funext x; simp [rt]
def sc (a : LocalSiegelLevi n v) : ℂ := (abA a : ℂ) ^ ((0 : ℂ) + n / 2)
theorem sc_mul (a b : LocalSiegelLevi n v) : sc (a * b) = sc a * sc b := by
  rw [sc, sc, sc, absDet_mul₂, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ _).le (absDet_pos₃ _).le]
theorem sc_one_of {a : LocalSiegelLevi n v} (h : abA a = 1) : sc a = 1 := by simp [sc, h]
theorem sc_ne (a : LocalSiegelLevi n v) : sc a ≠ 0 := by
  rw [sc]; exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (absDet_pos₃ a).ne'))
def FixedLocalSections (P : Submodule ℂ (FnL n v)) (J : Subgroup (LocalEvenUnitary n v)) : Submodule ℂ (LocalEvenUnitary n v → FnL n v) where
  carrier := {f | (∀ x, f x ∈ P) ∧ (∀ a b x, f (UnitaryLift.mH a * UnitaryLift.nH b * x) = sc a • rt a (f x)) ∧ ∀ j ∈ J, rt j f = f}
  zero_mem' := ⟨fun _ => zero_mem _, fun a b x => by simp [rt], fun _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨fun x => add_mem (hf.1 x) (hg.1 x), fun a b x => by
      simp only [Pi.add_apply, hf.2.1, hg.2.1]; rw [← smul_add]; rfl,
    fun j hj => by funext x; simp only [rt, Pi.add_apply]; rw [← rightTranslate_apply₂ (f := f), ← rightTranslate_apply₂ (f := g), hf.2.2 j hj, hg.2.2 j hj]⟩
  smul_mem' := fun c f hf => ⟨fun x => Submodule.smul_mem _ c (hf.1 x), fun a b x => by
      simp only [Pi.smul_apply, hf.2.1]; rw [smul_comm]; rfl,
    fun j hj => by funext x; simp only [rt, Pi.smul_apply]; rw [← rightTranslate_apply₂ (f := f), hf.2.2 j hj]⟩
theorem smooth_of_isOpen_invariant {X : Type} {J : Subgroup (LocalEvenUnitary n v)} (hJ : IsOpen (J : Set (LocalEvenUnitary n v))) {f : LocalEvenUnitary n v → X}
    (h : ∀ j ∈ J, rt j f = f) : FSmooth f := by
  refine isOpen_iff_forall_mem_open.2 fun h0 (e : rt h0 f = f) => ⟨h0 • (J : Set (LocalEvenUnitary n v)), ?_,
    hJ.smul h0, ⟨1, J.one_mem, mul_one h0⟩⟩
  rintro _ ⟨j, hj, rfl⟩
  show rt (h0 * j) f = f
  rw [rt_mul_eq_rt_rt, h j hj, e]
theorem FixedLocalSections.isSec {P : Submodule ℂ (FnL n v)} {J : Subgroup (LocalEvenUnitary n v)} (hJ : IsOpen (J : Set (LocalEvenUnitary n v)))
    {f : LocalEvenUnitary n v → FnL n v} (h : f ∈ FixedLocalSections P J) : IsSec P 0 f := ⟨h.1, h.2.1, smooth_of_isOpen_invariant hJ h.2.2⟩
theorem finiteDimensional_fixedLocalSections (hI : UnitaryLift.IwasawaProperties n v) {P : Submodule ℂ (FnL n v)}
    (hadm : ∀ J : Subgroup (LocalSiegelLevi n v), IsOpen (J : Set (LocalSiegelLevi n v)) → ∃ X : Submodule ℂ (FnL n v),
      FiniteDimensional ℂ X ∧ ∀ W ∈ P, (∀ j ∈ J, rt j W = W) → W ∈ X)
    {J : Subgroup (LocalEvenUnitary n v)} (hJ : IsOpen (J : Set (LocalEvenUnitary n v))) : FiniteDimensional ℂ (FixedLocalSections P J) := by
  obtain ⟨T, -, hT⟩ := (UnitaryLift.isCompact_evenIntegralSubgroup (n := n) (v := v)).elim_nhds_subcover (fun g => g • (J : Set (LocalEvenUnitary n v)))
    fun g _ => (hJ.smul g).mem_nhds ⟨1, J.one_mem, mul_one g⟩
  have : ∀ r : LocalEvenUnitary n v, ∃ X : Submodule ℂ (FnL n v), FiniteDimensional ℂ X ∧ ∀ f ∈ FixedLocalSections P J, f r ∈ X := fun r => by
    let J' : Subgroup (LocalSiegelLevi n v) :=
      { carrier := {a | abA a = 1 ∧ r⁻¹ * UnitaryLift.mH a * r ∈ J}
        one_mem' := ⟨absDet_one₃, by simp⟩
        mul_mem' := fun {a b} ha hb => ⟨by rw [absDet_mul₂, ha.1, hb.1, one_mul], by
          rw [map_mul, show r⁻¹ * (UnitaryLift.mH a * UnitaryLift.mH b) * r = (r⁻¹ * UnitaryLift.mH a * r) * (r⁻¹ * UnitaryLift.mH b * r) by group]
          exact mul_mem ha.2 hb.2⟩
        inv_mem' := fun {a} ha => ⟨by rw [absDet_inv₂, ha.1, inv_one], by
          rw [map_inv, show r⁻¹ * (UnitaryLift.mH a)⁻¹ * r = (r⁻¹ * UnitaryLift.mH a * r)⁻¹ by group]; exact inv_mem ha.2⟩ }
    have o : IsOpen (J' : Set (LocalSiegelLevi n v)) :=
      (isLocallyConstant_absDet.isOpen_fiber 1).inter (hJ.preimage ((continuous_const.mul UnitaryLift.continuous_siegelLevi₄).mul continuous_const))
    obtain ⟨X, hX, hXm⟩ := hadm J' o
    refine ⟨X, hX, fun f hf => hXm _ (hf.1 r) fun a ha => ?_⟩
    have e1 := hf.2.1 a 0 r
    rw [UnitaryLift.siegelUnipotent_zero₄, mul_one, sc_one_of ha.1, one_smul] at e1
    rw [← e1, show UnitaryLift.mH a * r = r * (r⁻¹ * UnitaryLift.mH a * r) by group]
    exact congrFun (hf.2.2 _ ha.2) r
  choose X hX hX' using this
  refine FiniteDimensional.of_injective (LinearMap.pi fun g : T => LinearMap.codRestrict (X g.1)
    ((LinearMap.proj g.1).comp (FixedLocalSections P J).subtype) fun f => hX' _ _ f.2)
    ((injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_))
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  obtain ⟨g, hg, j, hj, rfl⟩ := Set.mem_iUnion₂.1 (hT hk)
  have h0 : f.1 g = 0 := congrArg Subtype.val (congrFun hf ⟨g, hg⟩)
  have := congrFun (f.2.2.2 j hj) g
  rw [rightTranslate_apply₂] at this
  show f.1 (UnitaryLift.mH a * UnitaryLift.nH b * (g * j)) = 0
  rw [f.2.2.1, this, h0]
  funext y; simp [rt]
theorem fixedLocalSections_lagrange_interpolation (hI : UnitaryLift.IwasawaProperties n v) {P : Submodule ℂ (FnL n v)}
    (hadm : ∀ J : Subgroup (LocalSiegelLevi n v), IsOpen (J : Set (LocalSiegelLevi n v)) → ∃ X : Submodule ℂ (FnL n v),
      FiniteDimensional ℂ X ∧ ∀ W ∈ P, (∀ j ∈ J, rt j W = W) → W ∈ X)
    {J : Subgroup (LocalEvenUnitary n v)} (hJ : IsOpen (J : Set (LocalEvenUnitary n v))) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → FixedLocalSections P J) (ξ : ι → LocalEvenUnitary n v), ∀ σ ∈ FixedLocalSections P J, ∀ η,
      σ η 1 = ∑ i, (e i).1 η 1 * σ (ξ i) 1 := by
  classical
  have := finiteDimensional_fixedLocalSections hI hadm hJ
  let L : FixedLocalSections P J →ₗ[ℂ] (LocalEvenUnitary n v → ℂ) := ⟨⟨fun σ η => σ.1 η 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range L)) := by
    rw [← LinearMap.coe_range, Submodule.span_eq]; infer_instance
  obtain ⟨m, t, c, h⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion L
  refine ⟨Σ j, (c j).support, inferInstance, fun i => c i.1 i.2 • t i.1, fun i => i.2, fun σ hσ η => ?_⟩
  refine (congrFun (h _ (Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩)) η).trans ?_
  rw [Finset.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  ring
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem levi_mul_siegelUnipotent_inv (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : ∃ c, (UnitaryLift.mH a * UnitaryLift.nH b)⁻¹ = UnitaryLift.mH a⁻¹ * UnitaryLift.nH c :=
  ⟨skC ((a⁻¹)⁻¹).val (-b), by rw [_root_.mul_inv_rev, ← UnitaryLift.evenUnipotent_neg, ← map_inv, UnitaryLift.evenUnipotent_mul_evenLevi]⟩
theorem iwasawa_levi_unique_mod_maximalCompact {a a' : LocalSiegelLevi n v} {b b' : Skew n (SemilocalCompletion v)} {k k' : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (hk' : k' ∈ EvenUnitaryIntegralPoints n v)
    (e : UnitaryLift.mH a * UnitaryLift.nH b * k = UnitaryLift.mH a' * UnitaryLift.nH b' * k') : a⁻¹ * a' ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v := by
  obtain ⟨c, hc⟩ := levi_mul_siegelUnipotent_inv a b
  have h : (UnitaryLift.mH a * UnitaryLift.nH b)⁻¹ * (UnitaryLift.mH a' * UnitaryLift.nH b') = k * k'⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
  rw [hc, UnitaryLift.evenLevi_mul_evenUnipotent_mul] at h
  exact (UnitaryLift.evenLevi_mul_evenUnipotent_mem_integral_iff.1 (h ▸ mul_mem hk (inv_mem hk'))).1
variable {P : Submodule ℂ (FnL n v)} {W0 : FnL n v}
theorem sph_wd (h0 : IsNormalizedSphericalFunction W0) {a a' : LocalSiegelLevi n v} {b b' : Skew n (SemilocalCompletion v)} {k k' : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v)
    (hk' : k' ∈ EvenUnitaryIntegralPoints n v) (e : UnitaryLift.mH a * UnitaryLift.nH b * k = UnitaryLift.mH a' * UnitaryLift.nH b' * k') : sc a • rt a W0 = sc a' • rt a' W0 := by
  have hκ := iwasawa_levi_unique_mod_maximalCompact hk hk' e
  have e' : a' = a * (a⁻¹ * a') := by group
  rw [e', sc_mul, rt_mul_eq_rt_rt, h0.2 _ hκ, sc_one_of (absDet_eq_one_of_mem_integralGL hκ), mul_one]
def localSphericalSection (hI : UnitaryLift.IwasawaProperties n v) (W0 : FnL n v) (x : LocalEvenUnitary n v) : FnL n v :=
  sc (hI.2.1 x).choose • rt (hI.2.1 x).choose W0
theorem localSphericalSection_apply (hI : UnitaryLift.IwasawaProperties n v) (h0 : IsNormalizedSphericalFunction W0) (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    localSphericalSection hI W0 (UnitaryLift.mH a * UnitaryLift.nH b * k) = sc a • rt a W0 := by
  obtain ⟨b', k', hk', e⟩ := (hI.2.1 (UnitaryLift.mH a * UnitaryLift.nH b * k)).choose_spec
  exact (sph_wd h0 hk hk' e).symm
theorem localSphericalSection_mem (hI : UnitaryLift.IwasawaProperties n v) (h0 : IsNormalizedSphericalFunction W0) (hW0 : W0 ∈ P) (hR : ∀ W ∈ P, ∀ a, rt a W ∈ P) :
    localSphericalSection hI W0 ∈ FixedLocalSections P (EvenUnitaryIntegralPoints n v) := by
  refine ⟨fun x => Submodule.smul_mem _ _ (hR _ hW0 _), fun a' b' x => ?_, fun k hk => funext fun x => ?_⟩
  · obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
    rw [localSphericalSection_apply hI h0 a b hk, ← mul_assoc, ← mul_assoc, mul_assoc (UnitaryLift.mH a' * UnitaryLift.nH b'), UnitaryLift.evenLevi_mul_evenUnipotent_mul,
      localSphericalSection_apply hI h0 _ _ hk, sc_mul, rt_mul_eq_rt_rt, mul_smul]
    rfl
  · obtain ⟨a, b, k', hk', rfl⟩ := hI.2.1 x
    rw [rightTranslate_apply₂, mul_assoc, localSphericalSection_apply hI h0 a b (mul_mem hk' hk), localSphericalSection_apply hI h0 a b hk']
theorem localSphericalSection_maximalCompact (hI : UnitaryLift.IwasawaProperties n v) (h0 : IsNormalizedSphericalFunction W0) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : localSphericalSection hI W0 k = W0 := by
  have := localSphericalSection_apply hI h0 1 0 hk
  rwa [map_one, UnitaryLift.siegelUnipotent_zero₄, one_mul, one_mul, sc_one_of absDet_one₃, one_smul, rightTranslate_one₁₁] at this
theorem sph_uniq (hI : UnitaryLift.IwasawaProperties n v) (h0 : IsNormalizedSphericalFunction W0)
    (hu : ∀ W ∈ P, (∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0) {σ : LocalEvenUnitary n v → FnL n v}
    (hσ : σ ∈ FixedLocalSections P (EvenUnitaryIntegralPoints n v)) : σ = σ 1 1 • localSphericalSection hI W0 := by
  have inv : ∀ κ ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt κ (σ 1) = σ 1 := fun κ hκ => by
    have e1 := hσ.2.1 κ 0 1
    rw [UnitaryLift.siegelUnipotent_zero₄, mul_one, mul_one, sc_one_of (absDet_eq_one_of_mem_integralGL hκ), one_smul] at e1
    rw [← e1, ← one_mul (UnitaryLift.mH κ), ← rightTranslate_apply₂ (f := σ), hσ.2.2 _ (UnitaryLift.evenLevi_mem_evenIntegralSubgroup_iff.2 hκ)]
  have e := hu _ (hσ.1 1) inv
  funext x
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [hσ.2.1, ← one_mul k, ← rightTranslate_apply₂ (f := σ), hσ.2.2 _ hk, Pi.smul_apply, localSphericalSection_apply hI h0 a b (by rwa [one_mul]), e]
  funext y; simp [rt, mul_left_comm, h0.1]
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem absDet_localToFiniteAdelicGL (v : V E) (a : LocalSiegelLevi n v) : adL ((1, localToFiniteAdelicGL v a) : LA E n) = abA a := by
  rw [show ((1, localToFiniteAdelicGL v a) : LA E n) = fA ((1, localToFiniteAdelicGL v a) : LA E n) from rfl, absDet_finitePart_eq_finprod_localAbsDet,
    finprod_eq_single _ v fun v' h => by rw [pLv_eLv_ne h, absDet_one₃], pLv_eLv]
theorem sc_eq (v : V E) (a : LocalSiegelLevi n v) : sc a = ((adL ((1, localToFiniteAdelicGL v a) : LA E n) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rw [absDet_localToFiniteAdelicGL, sc, Complex.ofReal_cpow (absDet_pos₃ _).le]; push_cast; ring_nf
theorem sectionWhittakerValue_mul_right (ψ : UnramifiedTraceCharacter E) (f : AdelicUnitaryNN E n → ℂ) (z g : AdelicUnitaryNN E n) : SectionWhittakerValue₂ ψ f (z * g) = SectionWhittakerValue₂ ψ (rt g f) z := by
  simp only [SectionWhittakerValue₂, rightTranslate_apply₂, mul_assoc]
section split
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f)
  {R : UnitaryRestrictedProduct E n} {m : V E → ℕ} (hb : ∀ k ∈ Box R m, rt k f = f) {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1)
  (hUb : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → k ∈ Box R m)
def localSectionAt (ψ : UnramifiedTraceCharacter E) (f : AdelicUnitaryNN E n → ℂ) (v : V E) (X : AdelicUnitaryNN E n) (ξ : LocalEvenUnitary n v) : FnL n v :=
  fun a => LeviWhittakerFunction₂ ψ (Ψ f (localToAdelicUnitary v ξ * X)) ((1, localToFiniteAdelicGL v a) : LA E n)
theorem localSectionAt_one (v : V E) (X : AdelicUnitaryNN E n) (ξ : LocalEvenUnitary n v) : localSectionAt ψ f v X ξ 1 = SectionWhittakerValue₂ ψ f (localToAdelicUnitary v ξ * X) := by
  rw [localSectionAt, map_one, Wh_eq_Wc_apply_one]; rfl
include G hf hb hU hUb in
theorem localSectionAt_mem (v : V E) {X : AdelicUnitaryNN E n} (hX : evenFinitePlaceProjection v X = 1) {J : Subgroup (LocalEvenUnitary n v)}
    (hJ : ∀ j ∈ J, emb j ∈ R.Kc v (m v) ∧ j ∈ EvenUnitaryIntegralPoints n v) : localSectionAt ψ f v X ∈ FixedLocalSections (UV ψ π du v) J := by
  classical
  refine ⟨fun ξ => ?_, fun a b ξ => ?_, fun j hj => funext fun ξ => ?_⟩
  · have sm : IsFixedByOpenFiniteSubgroup (Ψ f (localToAdelicUnitary v ξ * X)) := isFiniteSmooth_of hU (fun k hk hf' => hb k (hUb k hk hf')) _
    have sp := G.span _ (Ψ_sec hf _) sm 1
    let L : (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) →ₗ[ℂ] FnL n v :=
      { toFun := fun F a => F (localToFiniteAdelicGL v a), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : L (fun h => LeviWhittakerFunction₂ ψ (Ψ f (localToAdelicUnitary v ξ * X)) ((1 : LA E n).1, h)) ∈ (Submodule.span ℂ {P | ∃ W, IsRestrictedWhittakerFamily ψ π du W ∧ P = PP W}).map L :=
      Submodule.mem_map_of_mem sp
    rw [Submodule.map_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    have e : L (PP W) = (∏ᶠ (v') (_ : v' ≠ v), W v' 1) • W v := funext fun a => by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PP, Pi.smul_apply, smul_eq_mul]
      rw [← mul_finprod_cond_ne v (finite_mulSupport_of_pureL hW (localToFiniteAdelicGL v a)), pLv_eLv, mul_comm]
      congr 1
      exact finprod_congr fun v' => finprod_congr fun e => by rw [pLv_eLv_ne e]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (hW.1 v)
  · funext c
    rw [Pi.smul_apply, rightTranslate_apply₂, localSectionAt, localSectionAt, map_mul, map_mul, localToAdelicUnitary_levi, mul_assoc, mul_assoc, leviRestriction_adelicLevi_mul,
      leviRestriction_radical_mul hf.2.2.1 (localToAdelicUnitary_siegelUnipotent_mem v b), whittakerCoeff_smul, whittakerCoeff_rightTranslate, smul_eq_mul, sc_eq]
    congr 2
    exact Prod.ext (mul_one _) (map_mul _ _ _).symm
  · show localSectionAt ψ f v X (ξ * j) = localSectionAt ψ f v X ξ
    funext a
    show LeviWhittakerFunction₂ ψ (Ψ f (localToAdelicUnitary v (ξ * j) * X)) _ = LeviWhittakerFunction₂ ψ (Ψ f (localToAdelicUnitary v ξ * X)) _
    rw [map_mul, mul_assoc, jHh_comm v j hX, ← mul_assoc, leviRestriction_mul_right, hb _ (jHh_box (hJ j hj).1 (hJ j hj).2)]
end split
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def BoxLevelSubgroup (R : UnitaryRestrictedProduct E n) (m : V E → ℕ) (v : V E) : Subgroup (LocalEvenUnitary n v) := (R.Kc v (m v)).comap emb ⊓ EvenUnitaryIntegralPoints n v
theorem isOpen_boxLevelSubgroup (R : UnitaryRestrictedProduct E n) (m : V E → ℕ) (v : V E) : IsOpen (BoxLevelSubgroup R m v : Set (LocalEvenUnitary n v)) :=
  ((R.CompactOpenSubgroupIsOpen v (m v)).preimage emb_inducing.continuous).inter UnitaryLift.isOpen_evenIntegralSubgroup
theorem eq_one_of {A : AdelicUnitaryNN E n} (hA : A ∈ FinitePartUnitaryNN E n) (h : ∀ v, evenFinitePlaceProjection v A = 1) : A = 1 :=
  mat_ext_H (fun w => by rw [map_complex_of_mem_finitePart hA]; exact (Pl.map_one' _).symm) fun v => by
    rw [show (UnitaryLift.mat A).map (prA v) = UnitaryLift.mat (evenFinitePlaceProjection v A) from rfl, h]; exact (Pl.map_one' _).symm
theorem mul_localToAdelicUnitary_left_comm {v : V E} (η : LocalEvenUnitary n v) {y Z : AdelicUnitaryNN E n} (hy : evenFinitePlaceProjection v y = 1) :
    y * (localToAdelicUnitary v η * Z) = localToAdelicUnitary v η * (y * Z) := by
  rw [← mul_assoc, (jHh_comm v η hy).symm, mul_assoc]
theorem evenFinitePlaceProjection_mul (v : V E) (a b : AdelicUnitaryNN E n) : evenFinitePlaceProjection v (a * b) = evenFinitePlaceProjection v a * evenFinitePlaceProjection v b := map_mul _ _ _
theorem move {v : V E} (η : LocalEvenUnitary n v) {y ξ Y : AdelicUnitaryNN E n} (hy : evenFinitePlaceProjection v y = 1) (hξ : evenFinitePlaceProjection v ξ = 1) :
    y * (ξ * (localToAdelicUnitary v η * Y)) = localToAdelicUnitary v η * (y * (ξ * Y)) := by
  rw [← mul_assoc ξ, jHh_comm v η hξ |>.symm, mul_assoc, ← mul_assoc y, jHh_comm v η hy |>.symm, mul_assoc]
section split
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f)
  {R : UnitaryRestrictedProduct E n} {m : V E → ℕ} (hb : ∀ k ∈ Box R m, rt k f = f) {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1)
  (hUb : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → k ∈ Box R m) (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v)
include G hf hb hU hUb hI
theorem split_T (T : Finset (V E)) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ∀ v, LocalEvenUnitary n v → FnL n v) (ξ : ι → AdelicUnitaryNN E n),
    (∀ i, ∀ v ∈ T, e i v ∈ FixedLocalSections (UV ψ π du v) (BoxLevelSubgroup R m v)) ∧ (∀ i, ξ i ∈ FinitePartUnitaryNN E n) ∧ (∀ i, ∀ v ∉ T, evenFinitePlaceProjection v (ξ i) = 1) ∧
    ∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ A Y : AdelicUnitaryNN E n, A ∈ FinitePartUnitaryNN E n → Y ∈ FinitePartUnitaryNN E n → (∀ v ∉ T, evenFinitePlaceProjection v A = 1) → (∀ v ∈ T, evenFinitePlaceProjection v Y = 1) →
      SectionWhittakerValue₂ ψ f (y * (A * Y)) = ∑ i, (∏ v ∈ T, e i v (evenFinitePlaceProjection v A) 1) * SectionWhittakerValue₂ ψ f (y * (ξ i * Y)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, 0, 1, by simp, fun _ => one_mem _, fun _ _ _ => map_one _, fun y hy A Y hA hY h1 _ => ?_⟩
    rw [eq_one_of hA fun v => h1 v (Finset.notMem_empty v)]; simp
  | insert v T hv ih =>
    obtain ⟨ι, _, e, ξ, h1, hξ, h2, h3⟩ := ih
    obtain ⟨κ, _, e', ξ', h4⟩ := fixedLocalSections_lagrange_interpolation (hI v) (G.adm v) (isOpen_boxLevelSubgroup R m v)
    refine ⟨ι × κ, inferInstance, fun p => Function.update (e p.1) v (e' p.2).1,
      fun p => localToAdelicUnitary v (ξ' p.2) * ξ p.1, fun p u hu => ?_, fun p => mul_mem (jHh_fin _ _) (hξ p.1), fun p u hu => ?_,
      fun y hy A Y hA hY hA1 hY1 => ?_⟩
    · by_cases a : u = v
      · subst a; simpa using (e' p.2).2
      · simpa [Function.update_of_ne a] using h1 p.1 u ((Finset.mem_insert.1 hu).resolve_left a)
    · rw [Finset.mem_insert, not_or] at hu
      rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_localToAdelicUnitary_of_ne hu.1, h2 _ _ hu.2, one_mul]
    have ne : ∀ u ∈ T, u ≠ v := fun u a b => hv (b ▸ a)
    have yv := mem_archimedeanPartUnitaryNN_iff.1 hy
    set A' := A * (localToAdelicUnitary v (evenFinitePlaceProjection v A))⁻¹ with hA'
    have A'f : A' ∈ FinitePartUnitaryNN E n := mul_mem hA (inv_mem (jHh_fin _ _))
    have A'v : ∀ u ∉ T, evenFinitePlaceProjection u A' = 1 := fun u hu => by
      rw [hA', evenFinitePlaceProjection_mul, map_inv]
      by_cases a : u = v
      · subst a; rw [evenFinitePlaceProjection_localToAdelicUnitary, mul_inv_cancel]
      · rw [evenFinitePlaceProjection_localToAdelicUnitary_of_ne a, hA1 u (by simp [a, hu]), inv_one, mul_one]
    have A'T : ∀ u ∈ T, evenFinitePlaceProjection u A' = evenFinitePlaceProjection u A := fun u hu => by
      rw [hA', evenFinitePlaceProjection_mul, map_inv, evenFinitePlaceProjection_localToAdelicUnitary_of_ne (ne u hu), inv_one, mul_one]
    have Y'f : localToAdelicUnitary v (evenFinitePlaceProjection v A) * Y ∈ FinitePartUnitaryNN E n := mul_mem (jHh_fin _ _) hY
    have Y'T : ∀ u ∈ T, evenFinitePlaceProjection u (localToAdelicUnitary v (evenFinitePlaceProjection v A) * Y) = 1 := fun u hu => by
      rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_localToAdelicUnitary_of_ne (ne u hu), hY1 u (Finset.mem_insert_of_mem hu), one_mul]
    rw [show A * Y = A' * (localToAdelicUnitary v (evenFinitePlaceProjection v A) * Y) by rw [hA', mul_assoc, inv_mul_cancel_left],
      h3 y hy A' _ A'f Y'f A'v Y'T, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have Xv : evenFinitePlaceProjection v (y * (ξ i * Y)) = 1 := by rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_mul, yv v, h2 i v hv, hY1 v (Finset.mem_insert_self _ _),
      one_mul, one_mul]
    have hm := localSectionAt_mem G hf hb hU hUb v Xv (J := BoxLevelSubgroup R m v) fun j hj => ⟨hj.1, hj.2⟩
    have := h4 _ hm (evenFinitePlaceProjection v A)
    have e5 : SectionWhittakerValue₂ ψ f (y * (ξ i * (localToAdelicUnitary v (evenFinitePlaceProjection v A) * Y))) = localSectionAt ψ f v (y * (ξ i * Y)) (evenFinitePlaceProjection v A) 1 := by
      rw [move _ (yv v) (h2 i v hv), localSectionAt_one]
    rw [e5, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [localSectionAt_one]
    dsimp only
    rw [Finset.prod_insert hv, Function.update_self, mul_assoc (localToAdelicUnitary v (ξ' j)) (ξ i) Y, mul_localToAdelicUnitary_left_comm _ (yv v)]
    have e6 : ∏ u ∈ T, Function.update (e i) v (e' j).1 u (evenFinitePlaceProjection u A) 1 = ∏ u ∈ T, e i u (evenFinitePlaceProjection u A') 1 :=
      Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (ne u hu), A'T u hu]
    rw [e6]; ring
end split
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem exists_part {x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n) (T : Finset (V E)) :
    ∃ A ∈ FinitePartUnitaryNN E n, (∀ v ∈ T, evenFinitePlaceProjection v A = evenFinitePlaceProjection v x) ∧ ∀ v ∉ T, evenFinitePlaceProjection v A = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, fun _ _ => map_one _⟩
  | insert v T hv ih =>
    obtain ⟨A, hA, a, b⟩ := ih
    refine ⟨localToAdelicUnitary v (evenFinitePlaceProjection v x) * A, mul_mem (jHh_fin _ _) hA, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases e : w = v
      · subst e; rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_localToAdelicUnitary, b w hv, mul_one]
      · rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_localToAdelicUnitary_of_ne e, one_mul, a w ((Finset.mem_insert.1 hw).resolve_left e)]
    · rw [Finset.mem_insert, not_or] at hw
      rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_localToAdelicUnitary_of_ne hw.1, b w hw.2, one_mul]
section split
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f)
  {R : UnitaryRestrictedProduct E n} {m : V E → ℕ} (hb : ∀ k ∈ Box R m, rt k f = f) {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1)
  (hUb : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → k ∈ Box R m) (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v)
include G hf hb hU hUb hI hK
theorem split_out {T : Finset (V E)} (hT : ∀ u ∉ T, m u = 0) {fo : ∀ u, LocalEvenUnitary n u → FnL n u}
    (hfo : ∀ u ∉ T, ∀ σ ∈ FixedLocalSections (UV ψ π du u) (EvenUnitaryIntegralPoints n u), σ = σ 1 1 • fo u) {y : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n)
    {ξ : AdelicUnitaryNN E n} (hξ : ∀ u ∉ T, evenFinitePlaceProjection u ξ = 1) (S : Finset (V E)) (hS : ∀ u ∈ S, u ∉ T) :
    ∀ Y ∈ FinitePartUnitaryNN E n, (∀ u ∈ T, evenFinitePlaceProjection u Y = 1) → (∀ u ∉ S, evenFinitePlaceProjection u Y ∈ EvenUnitaryIntegralPoints n u) →
      SectionWhittakerValue₂ ψ f (y * (ξ * Y)) = (∏ u ∈ S, fo u (evenFinitePlaceProjection u Y) 1) * SectionWhittakerValue₂ ψ f (y * ξ) := by
  classical
  have yv := mem_archimedeanPartUnitaryNN_iff.1 hy
  induction S using Finset.induction_on with
  | empty =>
    intro Y hY h1 h2
    have hB : Y ∈ Box R m := ⟨hY, fun u => ⟨?_, h2 u (Finset.notMem_empty u)⟩⟩
    · rw [Finset.prod_empty, one_mul, ← mul_assoc, sectionWhittakerValue_mul_right, hb Y hB]
    · rw [finiteProjection_emb]
      by_cases a : u ∈ T
      · rw [h1 u a, map_one]; exact one_mem _
      · rw [hT u a, hK]; exact emb_mem_maximalCompact_iff.2 (h2 u (Finset.notMem_empty u))
  | insert u S hu ih =>
    intro Y hY h1 h2
    have uT : u ∉ T := hS u (Finset.mem_insert_self _ _)
    set Y' := (localToAdelicUnitary u (evenFinitePlaceProjection u Y))⁻¹ * Y with hY'
    have Y'f : Y' ∈ FinitePartUnitaryNN E n := mul_mem (inv_mem (jHh_fin _ _)) hY
    have Y'w : ∀ w ≠ u, evenFinitePlaceProjection w Y' = evenFinitePlaceProjection w Y := fun w e => by rw [hY', evenFinitePlaceProjection_mul, map_inv, evenFinitePlaceProjection_localToAdelicUnitary_of_ne e, inv_one, one_mul]
    have Y'u : evenFinitePlaceProjection u Y' = 1 := by rw [hY', evenFinitePlaceProjection_mul, map_inv, evenFinitePlaceProjection_localToAdelicUnitary, inv_mul_cancel]
    have Xu : evenFinitePlaceProjection u (y * (ξ * Y')) = 1 := by rw [evenFinitePlaceProjection_mul, evenFinitePlaceProjection_mul, yv u, hξ u uT, Y'u, one_mul, one_mul]
    have hm := localSectionAt_mem G hf hb hU hUb u Xu (J := EvenUnitaryIntegralPoints n u) fun j hj => ⟨by
      show emb j ∈ R.Kc u (m u); rw [hT u uT, hK]; exact emb_mem_maximalCompact_iff.2 hj, hj⟩
    have e1 := congrFun (congrFun (hfo u uT _ hm) (evenFinitePlaceProjection u Y)) 1
    have step : SectionWhittakerValue₂ ψ f (y * (ξ * Y)) = localSectionAt ψ f u (y * (ξ * Y')) (evenFinitePlaceProjection u Y) 1 := by
      conv_lhs => rw [show Y = localToAdelicUnitary u (evenFinitePlaceProjection u Y) * Y' by rw [hY', mul_inv_cancel_left]]
      rw [move _ (yv u) (hξ u uT), localSectionAt_one]
    have this : ∏ w ∈ S, fo w (evenFinitePlaceProjection w Y') 1 = ∏ w ∈ S, fo w (evenFinitePlaceProjection w Y) 1 :=
      Finset.prod_congr rfl fun w hw => by rw [Y'w w fun e => hu (e ▸ hw)]
    have ih' := ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) Y' Y'f (fun w hw => by
        rw [Y'w w (fun e => uT (e ▸ hw)), h1 w hw]) (fun w hw => by
        by_cases e : w = u
        · rw [e, Y'u]; exact one_mem _
        · rw [Y'w w e]; exact h2 w (by simp [e, hw]))
    rw [step, e1]
    show localSectionAt ψ f u (y * (ξ * Y')) 1 1 * fo u (evenFinitePlaceProjection u Y) 1 = _
    rw [localSectionAt_one, map_one, one_mul, ih', Finset.prod_insert hu, this]; ring
end split
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section split
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f)
  {R : UnitaryRestrictedProduct E n} {m : V E → ℕ} (hb : ∀ k ∈ Box R m, rt k f = f) {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1)
  (hUb : ∀ k ∈ U, k ∈ FinitePartUnitaryNN E n → k ∈ Box R m) (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v)
include G hf hb hU hUb hI hK
theorem sectionWhittakerValue_eq_sum_prod (hm : ∀ᶠ v in cofinite, m v = 0) : ∃ (k : ℕ) (fv : Fin k → LocalSectionFamily₃ E n) (ξ : Fin k → AdelicUnitaryNN E n),
    (∀ i, LocSec ψ π du (fv i)) ∧ (∀ i, ξ i ∈ FinitePartUnitaryNN E n) ∧ ∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ x ∈ FinitePartUnitaryNN E n,
      SectionWhittakerValue₂ ψ f (y * x) = ∑ i, SectionWhittakerValue₂ ψ f (y * ξ i) * ∏ᶠ v, fv i v (evenFinitePlaceProjection v x) 1 := by
  classical
  have gd := hm.and G.sph
  set T := (Filter.eventually_cofinite.1 gd).toFinset
  have good : ∀ v ∉ T, m v = 0 ∧ ∃ W0 ∈ UV ψ π du v, IsNormalizedSphericalFunction W0 ∧
      ∀ W ∈ UV ψ π du v, (∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0 := fun v hv => by
    by_contra h
    exact hv ((Filter.eventually_cofinite.1 gd).mem_toFinset.2 h)
  let W0 : ∀ v : V E, FnL n v := fun v => if h : v ∉ T then (good v h).2.choose else 0
  have hW0 : ∀ v ∉ T, W0 v ∈ UV ψ π du v ∧ IsNormalizedSphericalFunction (W0 v) ∧
      ∀ W ∈ UV ψ π du v, (∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0 v := fun v h => by
    simp only [W0, dif_pos h]; exact (good v h).2.choose_spec
  let fo : ∀ u, LocalEvenUnitary n u → FnL n u := fun u => localSphericalSection (hI u) (W0 u)
  have hfo : ∀ u ∉ T, ∀ σ ∈ FixedLocalSections (UV ψ π du u) (EvenUnitaryIntegralPoints n u), σ = σ 1 1 • fo u := fun u hu σ hσ =>
    sph_uniq (hI u) (hW0 u hu).2.1 (hW0 u hu).2.2 hσ
  have foK : ∀ u ∉ T, ∀ k ∈ EvenUnitaryIntegralPoints n u, fo u k = W0 u := fun u hu k hk => localSphericalSection_maximalCompact (hI u) (hW0 u hu).2.1 hk
  obtain ⟨ι, _, e, ξ, h1, hξ, h2, h3⟩ := split_T G hf hb hU hUb hI T
  let eq := Fintype.equivFin ι
  let fv : Fin (Fintype.card ι) → LocalSectionFamily₃ E n := fun i v => if v ∈ T then e (eq.symm i) v else fo v
  refine ⟨Fintype.card ι, fv, fun i => ξ (eq.symm i), fun i => ⟨fun v => ?_, ?_⟩, fun i => hξ _, fun y hy x hx => ?_⟩
  · by_cases h : v ∈ T
    · simp only [fv, if_pos h]; exact FixedLocalSections.isSec (isOpen_boxLevelSubgroup R m v) (h1 _ v h)
    · simp only [fv, if_neg h]
      exact FixedLocalSections.isSec UnitaryLift.isOpen_evenIntegralSubgroup (localSphericalSection_mem (hI v) (hW0 v h).2.1 (hW0 v h).1 (G.rightTranslate_mem v))
  · filter_upwards [T.eventually_cofinite_notMem] with v h
    simp only [fv, if_neg h]
    rw [foK v h 1 (one_mem _)]
    exact ⟨(hW0 v h).2.1, fun k hk => by rw [foK v h k hk]⟩
  obtain ⟨A, hA, a1, a2⟩ := exists_part hx T
  set Y := A⁻¹ * x with hYd
  have hYf : Y ∈ FinitePartUnitaryNN E n := mul_mem (inv_mem hA) hx
  have hY1 : ∀ v ∈ T, evenFinitePlaceProjection v Y = 1 := fun v h => by rw [hYd, evenFinitePlaceProjection_mul, map_inv, a1 v h, inv_mul_cancel]
  have hY2 : ∀ v ∉ T, evenFinitePlaceProjection v Y = evenFinitePlaceProjection v x := fun v h => by rw [hYd, evenFinitePlaceProjection_mul, map_inv, a2 v h, inv_one, one_mul]
  set S := (Filter.eventually_cofinite.1 (eventually_projection_mem_maximalCompact x)).toFinset.filter (· ∉ T) with hSd
  have hS : ∀ u ∈ S, u ∉ T := fun u hu => (Finset.mem_filter.1 hu).2
  have hSK : ∀ u ∉ S, evenFinitePlaceProjection u Y ∈ EvenUnitaryIntegralPoints n u := fun u hu => by
    by_cases h : u ∈ T
    · rw [hY1 u h]; exact one_mem _
    · rw [hY2 u h]
      by_contra c
      exact hu (Finset.mem_filter.2 ⟨(Filter.eventually_cofinite.1 (eventually_projection_mem_maximalCompact x)).mem_toFinset.2 c, h⟩)
  rw [show y * x = y * (A * Y) by rw [hYd, mul_inv_cancel_left], h3 y hy A Y hA hYf a2 hY1,
    ← eq.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_out G hf hb hU hUb hI hK (T := T) (fun u hu => (good u hu).1) hfo hy (h2 _) S hS Y hYf hY1 hSK]
  have sub : Function.mulSupport (fun v => fv (eq i) v (evenFinitePlaceProjection v x) 1) ⊆ (T ∪ S : Finset (V E)) := fun v hv => by
    by_contra c
    rw [Finset.coe_union, Set.mem_union, not_or] at c
    have c1 : v ∉ T := fun h => c.1 h
    have c2 : v ∉ S := fun h => c.2 h
    refine hv ?_
    show (if v ∈ T then e (eq.symm (eq i)) v else fo v) (evenFinitePlaceProjection v x) 1 = 1
    rw [if_neg c1]
    have hk : evenFinitePlaceProjection v x ∈ EvenUnitaryIntegralPoints n v := by rw [← hY2 v c1]; exact hSK v c2
    rw [foK v c1 _ hk]; exact (hW0 v c1).2.1.1
  rw [finprod_eq_prod_of_mulSupport_subset _ sub, Finset.prod_union (Finset.disjoint_left.2 fun u h h' => hS u h' h)]
  have eT : ∏ v ∈ T, fv (eq i) v (evenFinitePlaceProjection v x) 1 = ∏ v ∈ T, e i v (evenFinitePlaceProjection v A) 1 :=
    Finset.prod_congr rfl fun v hv => by simp only [fv, if_pos hv, Equiv.symm_apply_apply, a1 v hv]
  have eS : ∏ v ∈ S, fv (eq i) v (evenFinitePlaceProjection v x) 1 = ∏ v ∈ S, fo v (evenFinitePlaceProjection v Y) 1 :=
    Finset.prod_congr rfl fun v hv => by simp only [fv, if_neg (hS v hv), hY2 v (hS v hv)]
  rw [eT, eS]
  show _ = SectionWhittakerValue₂ ψ f (y * ξ (eq.symm (eq i))) * _
  rw [Equiv.symm_apply_apply]
  ring
end split
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem split {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} (G : GeneralLinearWhittakerData ψ π du) (hs : SiegelHeightProperties E n)
    (hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v) (hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {R : UnitaryRestrictedProduct E n}
    (hR : ∀ v h, R.ev v h = pV v h.1) (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) :
    ∃ (k : ℕ) (g : Fin k → AdelicUnitaryNN E n → ℂ), f = ∑ j, g j ∧ ∀ j, Sec π du (g j) ∧
      ∃ FR fv, ArchimedeanSectionOccurs ψ π du FR ∧ LocSec ψ π du fv ∧ IsPureTensorSection ψ (g j) FR fv := by
  obtain ⟨m, hm, hb⟩ := fin_box hR hKc hf.1 hf.2.1
  obtain ⟨U, hU, hUb⟩ := box_nhds hR hK hm
  obtain ⟨k, fv, ξ, h1, hξ, h2⟩ := sectionWhittakerValue_eq_sum_prod G hf hb hU hUb hI hK hm
  have oc : ∀ i, ArchimedeanSectionOccurs ψ π du (fun y => SectionWhittakerValue₂ ψ f (y * ξ i)) := fun i => ⟨f, hf, ξ i, hξ i, fun y hy => rfl⟩
  choose g hg hp using fun i => build G hs hI hKc hR hK (oc i) (h1 i)
  refine ⟨k, g, ?_, fun j => ⟨hg j, _, _, oc j, h1 j, hp j⟩⟩
  have whz : ∀ z, SectionWhittakerValue₂ ψ f z = ∑ j, SectionWhittakerValue₂ ψ (g j) z := fun z => by
    conv_lhs => rw [← complementaryPart_mul_component z]
    rw [h2 _ (yP_mem_Hinf z) _ (finitePart_mem z)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← complementaryPart_mul_component z, hp j _ (yP_mem_Hinf z) _ (finitePart_mem z)]
    simp only [complementaryPart_mul_component]
  funext x
  have mem : ∑ j, Ψ (g j) x ∈ ρd π du := Submodule.sum_mem _ fun j _ => Ψ_sec (hg j) x
  have key : Ψ f x = ∑ j, Ψ (g j) x := by
    refine sub_eq_zero.1 (G.inj _ (sub_mem (Ψ_sec hf x) mem) fun c => ?_)
    rw [Wc_map_sub ψ (G.cont _ (Ψ_sec hf x)) (G.cont _ mem),
      show (∑ j, Ψ (g j) x) = ∑ j ∈ Finset.univ, Ψ (g j) x from rfl,
      Wc_finset_sum₂ ψ _ (fun j => G.cont _ (Ψ_sec (hg j) x))]
    have hc := (Real.rpow_pos_of_pos (Hh.leviAbsDet_pos c) ((n : ℝ) / 2)).ne'
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc) ?_
    rw [mul_zero, mul_sub, Finset.mul_sum, ← sectionWhittakerValue_adelicLevi_mul, whz]
    simp only [← sectionWhittakerValue_adelicLevi_mul, sub_self]
  rw [← Ψ_one f x, key, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Ψ_one _ _
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.GlobalInducedSections.F
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ EisensteinContinuation.N
open AutomorphicRepresentationsGL (FiniteAdeles₄ GA finitePlaceEmbeddingGL Cusp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.NumberFieldFlath (Dat tp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.NumberFieldFlath (pjH)
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem integrableOn_whittaker_integrand₂ {χ : AddChar (AdeleRingProduct E) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {φ : RankinSelbergTheory.G E n → ℂ} (h : Continuous φ) (k g) :
    IntegrableOn (fun u : AdelicColumnRadical n E k => φ (u.1.1 * g) * conj (χ (sA u.1))) (ColumnRadicalFundamentalDomain n E k) (νV n E k) :=
  (qV (F := E) (n := n) k).integrableOn ((h.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).mul
    (Complex.continuous_conj.comp (hχ.cont.comp (sA_cont.comp continuous_subtype_val))))
theorem WK_map_add {χ : AddChar (AdeleRingProduct E) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {φ φ' : RankinSelbergTheory.G E n → ℂ} (h : Continuous φ) (h' : Continuous φ') (g) :
    RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (φ + φ') g = RankinSelbergTheory.PartialWhittakerCoefficient χ 1 φ g + RankinSelbergTheory.PartialWhittakerCoefficient χ 1 φ' g := by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_whittaker_integrand₂ hχ h 1 g) (integrableOn_whittaker_integrand₂ hχ h' 1 g)
theorem globalWhittaker_smul₂ (χ : AddChar (AdeleRingProduct E) ℂ) (c : ℂ) (φ : RankinSelbergTheory.G E n → ℂ) (g) :
    RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (c • φ) g = c * RankinSelbergTheory.PartialWhittakerCoefficient χ 1 φ g := by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem WK_map_zero (χ : AddChar (AdeleRingProduct E) ℂ) (g) : RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (0 : RankinSelbergTheory.G E n → ℂ) g = 0 := by
  simpa using globalWhittaker_smul₂ χ 0 (0 : RankinSelbergTheory.G E n → ℂ) g
theorem WK_finset_sum {χ : AddChar (AdeleRingProduct E) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {ι : Type} (s : Finset ι) {f : ι → RankinSelbergTheory.G E n → ℂ}
    (h : ∀ a, Continuous (f a)) (g) : RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (∑ a ∈ s, f a) g = ∑ a ∈ s, RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WK_map_zero χ g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WK_map_add hχ (h a) (by
      have : (∑ b ∈ s, f b) = fun x => ∑ b ∈ s, f b x := funext fun x => Finset.sum_apply _ _ _
      rw [this]; exact continuous_finsetSum _ fun b _ => h b), ih]
theorem superdiagonalSum_one₃ (A : Type) [CommRing A] : supA (1 : Matrix (Fin n) (Fin n) A) = 0 := by
  rw [supA]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne h.lt.ne
  · rfl
theorem superdiagonalSum_localUnipotent {v : Pl E} {u : AutomorphicComparison.GLv (Fin n) v} (hu : UniT u) :
    sA (pjH (finitePlaceEmbeddingGL v u)) = (0, AutomorphicRepresentationsGL.upd v 0 (supA u.val)) := by
  have h1 : IsArchimedeanUnitriangular (finitePlaceEmbeddingGL v u).1 := RankinSelbergTheory.WhittakerModels.one_mem_archimedeanUnipotent
  have h2 := (RankinSelbergTheory.WhittakerModels.unitriangular_localEmbedding hu).1
  have u' : UniT (jG (finitePlaceEmbeddingGL v u)) := fun a b l => FlathNumberField.adeleRingProduct_ext (fun w => (h1.1 w a b l).trans (by simp [one_apply, apply_ite (FlathNumberField.eR w)]))
    (fun w => (h1.2 w a b l).trans (by simp [one_apply, apply_ite (FlathNumberField.eC w)]))
    ((h2 a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
  have e : jH (pjH (finitePlaceEmbeddingGL v u)) = jG (finitePlaceEmbeddingGL v u) := by
    have := AutomorphicRepresentationsGL.normOneProj_coe (mk1 _ u'.det)
    rw [show (mk1 _ u'.det).1 = finitePlaceEmbeddingGL v u from FlathNumberField.tG_jG_eq_self _] at this
    exact (congrArg jH this).trans (jH_mk1_eq_self _ _)
  rw [sA, e]
  refine FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
  · refine (superdiagonalSum_map₂ (FlathNumberField.eR w) _).symm.trans ?_
    exact superdiagonalSum_one₃ ℝ
  · refine (superdiagonalSum_map₂ (FlathNumberField.eC w) _).symm.trans ?_
    exact superdiagonalSum_one₃ ℂ
  · refine (superdiagonalSum_map₂ (RingHom.snd (FlathNumberField.ArchimedeanCompletionProduct E) (FiniteAdeles₄ E)) _).symm.trans ?_
    show supA (finitePlaceEmbeddingGL v u).2.val = AutomorphicRepresentationsGL.upd v 0 (supA u.val)
    refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    rw [← superdiagonalSum_map₂, show (finitePlaceEmbeddingGL v u).2.val.map (AutomorphicRepresentationsGL.ev w) = (AutomorphicRepresentationsGL.Loc.cp w (finitePlaceEmbeddingGL v u).2).val from rfl]
    by_cases e : w = v
    · subst e; rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.ev_update_self]
    · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, AutomorphicRepresentationsGL.ev_update_ne e]; exact (superdiagonalSum_one₃ _).trans (map_zero _).symm
theorem globalWhittaker_localUnipotent_mul {χ : AddChar (AdeleRingProduct E) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {π : Cusp E (Fin n)} {φ} (h : φ ∈ π.1) {v : Pl E}
    {u : AutomorphicComparison.GLv (Fin n) v} (hu : UniT u) (x) :
    RankinSelbergTheory.PartialWhittakerCoefficient χ 1 φ (finitePlaceEmbeddingGL v u * x) = χ (0, AutomorphicRepresentationsGL.upd v 0 (supA u.val)) * RankinSelbergTheory.PartialWhittakerCoefficient χ 1 φ x := by
  obtain ⟨a, e⟩ := RankinSelbergTheory.WhittakerModels.unitriangular_localEmbedding hu
  have m := RankinSelbergTheory.WhittakerModels.mem1 (g := finitePlaceEmbeddingGL v u) RankinSelbergTheory.WhittakerModels.one_mem_archimedeanUnipotent a
  have t := uni (g := finitePlaceEmbeddingGL v u) RankinSelbergTheory.WhittakerModels.one_mem_archimedeanUnipotent a
  have s := superdiagonalSum_localUnipotent hu
  rw [show pjH (finitePlaceEmbeddingGL v u) = ⟨_, m⟩ from AutomorphicRepresentationsGL.normOneProj_coe ⟨_, m⟩] at t s
  have w := W_V hχ (RankinSelbergTheory.WhittakerModels.aut (π.rinv x _ h)) t.1 1
  rw [mul_one, s] at w
  have w' : RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (rt x φ) (finitePlaceEmbeddingGL v u) = χ (0, AutomorphicRepresentationsGL.upd v 0 (supA u.val)) * RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (rt x φ) 1 := w
  rwa [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, one_mul] at w'
variable {π : Cusp E (Fin n)}
abbrev Smf (φ : RankinSelbergTheory.G E n → ℂ) : Prop := ∀ᶠ h in 𝓝 (1 : RankinSelbergTheory.GF E n), rt ((1, h) : RankinSelbergTheory.G E n) φ = φ
abbrev Sp (φ : RankinSelbergTheory.G E n → ℂ) : Submodule ℂ (RankinSelbergTheory.G E n → ℂ) :=
  Submodule.span ℂ (Set.range fun h : RankinSelbergTheory.GF E n => rt ((1, h) : RankinSelbergTheory.G E n) φ)
set_option maxHeartbeats 1000000 in
theorem core {Eh : URep (RankinSelbergTheory.G E n)} {i : π.1 →ₗ[ℂ] Eh.E} (inj : Function.Injective i)
    (eqv : ∀ g (φ : π.1), i ⟨rt g φ.1, π.rinv g _ φ.2⟩ = Eh.ρ g (i φ)) {E1 : URep (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n)} {ip}
    (P : FlathSmoothTensorDecomposition StrongMultiplicityOne₂.flI.toGen2 (ur Eh) E1 ip) (φ : π.1) (sm : Smf φ.1) :
    ∃ (m : ℕ) (e : Fin m → RankinSelbergTheory.WhittakerModels.JS' E1 Eh) (ι : Fin m → RankinSelbergTheory.WhittakerModels.JS' E1 Eh →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)),
      ∑ a, ι a (e a) = φ.1 ∧ ∀ a j, ι a j ∈ π.1 ∧ ι a j ∈ Sp φ.1 ∧
        ∀ h, ι a (RankinSelbergTheory.WhittakerModels.IntertwinerRepresentation E1 Eh h j) = rt ((1, h) : RankinSelbergTheory.G E n) (ι a j) := by
  let S : Submodule ℂ (RankinSelbergTheory.G E n → ℂ) := Sp φ.1
  let X : Submodule ℂ Eh.E := (S.comap π.1.subtype).map i
  have hX : ∀ h, ∀ x ∈ X, (ur Eh).ρ (MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) (RankinSelbergTheory.GF E n) h) x ∈ X := by
    rintro h _ ⟨ψ, hψ, rfl⟩
    refine ⟨⟨_, π.rinv ((1, h) : RankinSelbergTheory.G E n) _ ψ.2⟩, ?_, eqv _ ψ⟩
    show rt ((1, h) : RankinSelbergTheory.G E n) ψ.1 ∈ S
    refine Submodule.span_induction (p := fun x _ => rt ((1, h) : RankinSelbergTheory.G E n) x ∈ S) ?_ (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun c _ _ => S.smul_mem c) hψ
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨h * k, funext fun x => by simp [rt, mul_assoc]⟩
  have hx : i φ ∈ X := ⟨φ, Submodule.subset_span ⟨1, funext fun x => congrArg φ.1 (mul_one x)⟩, rfl⟩
  have sm' : i φ ∈ OpenFixedVectors (ur Eh) (MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) (RankinSelbergTheory.GF E n)) :=
    (show ∀ᶠ h in 𝓝 (1 : RankinSelbergTheory.GF E n), Eh.ρ ((1, h) : RankinSelbergTheory.G E n) (i φ) = i φ from
      sm.mono fun k hk => (eqv _ φ).symm.trans (congrArg i (Subtype.ext hk)))
  obtain ⟨m, e, -, h1, h2⟩ := GlobalFlathSymplectic.good (StrongMultiplicityOne₂.flI (K := E) (n := n)).lg P X hX hx sm'
  choose ι k1 k2 using h2
  let L : Fin m → RankinSelbergTheory.WhittakerModels.JS' E1 Eh →ₗ[ℂ] π.1 := fun a =>
    { toFun := ι a
      map_add' := fun x y => inj (by rw [map_add, k2, k2, k2]; rfl)
      map_smul' := fun c x => inj (by rw [RingHom.id_apply, map_smul, k2, k2]; rfl) }
  refine ⟨m, e, fun a => π.1.subtype ∘ₗ L a, ?_, fun a j => ⟨(ι a j).2, k1 a j, fun h => ?_⟩⟩
  · have : ∑ a, ι a (e a) = φ := inj (by rw [map_sum, ← h1]; exact Finset.sum_congr rfl fun a _ => k2 _ _)
    rw [← this, Submodule.coe_sum]; rfl
  · exact congrArg Subtype.val (inj (a₂ := ⟨_, π.rinv ((1, h) : RankinSelbergTheory.G E n) _ (ι a j).2⟩) (by
      rw [eqv, k2]; exact (k2 a _).trans rfl))
theorem dec (hn : 0 < n) (hu : π.Unitary) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (τ : Representation ℂ (RankinSelbergTheory.GF E n) Y), Admis τ ∧ Irred τ ∧ IsUnitarizableSmooth τ ∧ (∃ φ : π.1, φ ≠ 0 ∧ Smf φ.1) ∧
    ∀ φ : π.1, Smf φ.1 → ∃ (m : ℕ) (e : Fin m → Y) (ι : Fin m → Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)),
      ∑ a, ι a (e a) = φ.1 ∧ ∀ a j, ι a j ∈ π.1 ∧ ι a j ∈ Sp φ.1 ∧ ∀ h, ι a (τ h j) = rt ((1, h) : RankinSelbergTheory.G E n) (ι a j) := by
  obtain ⟨D, h, W, M⟩ := RankinSelbergTheory.WhittakerModels.exists_archimedeanWhittakerModel hn hu true (Measure.haar : Measure (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n))
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, hP⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (RankinSelbergTheory.WhittakerModels.tE D h) μ ca
  obtain ⟨ip, P⟩ := hP E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  refine ⟨_, _, _, RankinSelbergTheory.WhittakerModels.IntertwinerRepresentation E1 (RankinSelbergTheory.WhittakerModels.tE D h), P.adm, P.irr, ⟨ip, P.pd.1, P.pd.2, P.inv⟩, ?_,
    fun φ s => core (Eh := RankinSelbergTheory.WhittakerModels.tE D h) (i := D.i) M.inj M.eqv P φ s⟩
  obtain ⟨φ, hf, h0⟩ := D.ex tp
  have k2 : ∀ b ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin n), MonoidHom.inr (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n := fun b hb =>
    LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, hb⟩
  have sm := D.sm (LocalHarmonicAnalysis.NumberFieldFlath.flI tp) (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)) k2 ((D.fin_iff φ).1 hf)
  refine ⟨φ, h0, ?_⟩
  filter_upwards [sm, LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)] with k a b
  refine congrArg Subtype.val (D.inj (a₁ := ⟨_, π.rinv ((1, k) : RankinSelbergTheory.G E n) _ φ.2⟩) ?_)
  exact (D.i_K (k2 k b) φ).trans a
end UnitaryWhittaker.GlobalInducedSections.F
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.GlobalInducedSections.F
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL (FiniteAdeles₄ GA finitePlaceEmbeddingGL Cusp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev NN (n : ℕ) (w : Pl E) : Set (GL (Fin n) (Fv E w)) := {u | UniT u}
abbrev ch (ψ : UnitaryLift.UnramifiedTraceCharacter E) (w : Pl E) (u : GL (Fin n) (Fv E w)) : ℂ := ψ.loc w (supA u.val)
abbrev LocalWhittakerSpan (ψ : UnitaryLift.UnramifiedTraceCharacter E) (π : Cusp E (Fin n)) (w : Pl E) : Submodule ℂ (GL (Fin n) (Fv E w) → ℂ) :=
  Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w))
variable {ψ : UnitaryLift.UnramifiedTraceCharacter E} {π : Cusp E (Fin n)} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {τ : Representation ℂ (RankinSelbergTheory.GF E n) Y}
def WhittakerValueFunctional (hχ : IsNondegenerateAdeleCharacter ψ.χ) (ι : Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)) (hc : ∀ y, Continuous (ι y)) (g : RankinSelbergTheory.G E n) : Y →ₗ[ℂ] ℂ where
  toFun y := RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι y) g
  map_add' x y := by rw [map_add]; exact WK_map_add hχ (hc x) (hc y) g
  map_smul' c x := by rw [map_smul]; exact globalWhittaker_smul₂ ψ.χ c _ g
theorem whittakerLinearForm_apply (hχ : IsNondegenerateAdeleCharacter ψ.χ) (ι : Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)) (hc) (g y) : WhittakerValueFunctional hχ ι hc g y = RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι y) g := rfl
theorem wh_Lf (hχ : IsNondegenerateAdeleCharacter ψ.χ) {ι : Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)} (hc) (hι : ∀ y, ι y ∈ π.1)
    (he : ∀ h y, ι (τ h y) = rt ((1, h) : RankinSelbergTheory.G E n) (ι y)) (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) :
    (rpK E n).IsWhittakerAtEveryPlace (NN n) (ch ψ) τ (WhittakerValueFunctional hχ ι hc (g, 1)) := fun v u hu y => by
  rw [whittakerLinearForm_apply, whittakerLinearForm_apply, he, RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂]
  have e : ((g, 1) : RankinSelbergTheory.G E n) * (1, (rpK E n).emb v u) = finitePlaceEmbeddingGL v u * (g, 1) :=
    Prod.ext (by simp [finitePlaceEmbeddingGL]) (by simp [rpK, finitePlaceEmbeddingGL])
  rw [e, globalWhittaker_localUnipotent_mul hχ (hι y) hu, ψ.loc_eq]
theorem exists_local_intertwiner_comp_ne_zero (ad : Admis τ) (ir : Irred τ) (un : IsUnitarizableSmooth τ) {ι : Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)} (hι : ∀ y, ι y ∈ π.1)
    (he : ∀ h y, ι (τ h y) = rt ((1, h) : RankinSelbergTheory.G E n) (ι y)) {l : Y →ₗ[ℂ] ℂ} (l0 : l ≠ 0) (hl : ∀ y, ι y = 0 → l y = 0)
    (v : Pl E) : ∃ T : (π.loc v).Y →ₗ[ℂ] Y, (∀ g y, T ((π.loc v).π g y) = τ ((rpK E n).emb v g) (T y)) ∧ l ∘ₗ T ≠ 0 := by
  obtain ⟨ρ, T, g, t1, t2⟩ := RankinSelbergTheory.WhittakerModels.restrictedProduct_exists_local_component (rpK E n) ad ir un l0 v
  obtain ⟨i, hi⟩ := (RankinSelbergTheory.WhittakerModels.loc_spec π v).2.2 ρ ⟨g, ι ∘ₗ T, fun z => t2 (LinearMap.ext fun y => hl _ (LinearMap.congr_fun z y)),
    fun y => hι _, fun g y => (congrArg ι (t1 g y)).trans (he _ _)⟩
  refine ⟨T ∘ₗ i.symm.toLinearMap, fun g y => ?_, fun z => t2 (LinearMap.ext fun y => ?_)⟩
  · obtain ⟨y, rfl⟩ := i.surjective y
    simp [← hi, t1]
  · simpa using LinearMap.congr_fun z (i y)
theorem rinv_Uw_place (w : Pl E) : IsRightInvariantSpace (LocalWhittakerSpan ψ π w) := fun g f hf => by
  refine Submodule.span_induction (p := fun f _ => rt g f ∈ LocalWhittakerSpan ψ π w) ?_ (zero_mem (LocalWhittakerSpan ψ π w)) (fun a b _ _ p q => add_mem p q)
    (fun c a _ p => Submodule.smul_mem _ c p) hf
  · rintro _ ⟨Λ, hΛ, y, rfl⟩
    refine Submodule.subset_span ⟨Λ, hΛ, (π.loc w).π g y, funext fun x => ?_⟩
    simp [rt, map_mul]
section
variable (hc : ∀ w, Continuous (ψ.loc w)) (h1 : ∀ w, ψ.loc w ≠ 1) (ad : Admis τ) (ir : Irred τ) (un : IsUnitarizableSmooth τ)
  {l : Y →ₗ[ℂ] ℂ} (hw : (rpK E n).IsWhittakerAtEveryPlace (NN n) (ch ψ) τ l) (l0 : l ≠ 0)
  (hT : ∀ v, ∃ T : (π.loc v).Y →ₗ[ℂ] Y, (∀ g y, T ((π.loc v).π g y) = τ ((rpK E n).emb v g) (T y)) ∧ l ∘ₗ T ≠ 0)
include hc h1 ad ir un hw l0 hT
theorem wl (v) {T : (π.loc v).Y →ₗ[ℂ] Y} (t : ∀ g y, T ((π.loc v).π g y) = τ ((rpK E n).emb v g) (T y)) :
    MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π (ψ.loc v) (l ∘ₗ T) := fun u hu y => (congrArg l (t u y)).trans (hw v u hu _)
theorem gen (v) : AutomorphicRepresentationsGL.Generic (π.loc v) (ψ.loc v) := by
  obtain ⟨T, t1, t2⟩ := hT v
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 t2
  exact ⟨_, ⟨_, wl hc h1 ad ir un hw l0 hT v t1, y, rfl⟩, fun z => hy (by simpa using congrFun z 1)⟩
theorem loc_mem (v) {W} (hW : W ∈ LocalWhittakerSpan ψ π v) : ∃ y, ∀ g, W g = l (τ ((rpK E n).emb v g) y) := by
  obtain ⟨T, t1, t2⟩ := hT v
  refine Submodule.span_induction (p := fun W _ => ∃ y, ∀ g, W g = l (τ ((rpK E n).emb v g) y)) ?_ ⟨0, fun g => by simp⟩
    (fun a b _ _ p q => ?_) (fun c a _ p => ?_) hW
  · rintro _ ⟨L, hL, y, rfl⟩
    obtain ⟨c, rfl⟩ := MirabolicRankinSelberg.whittaker_functional_unique (hc v) (h1 v) (RankinSelbergTheory.WhittakerModels.loc_spec π v).1.1.1 (RankinSelbergTheory.WhittakerModels.loc_spec π v).1.1.2
      (wl hc h1 ad ir un hw l0 hT v t1) hL t2
    exact ⟨c • T y, fun g => by simp [t1]⟩
  · obtain ⟨x, hx⟩ := p
    obtain ⟨y, hy⟩ := q
    exact ⟨x + y, fun g => by simp [hx, hy]⟩
  · obtain ⟨x, hx⟩ := p
    exact ⟨c • x, fun g => by simp [hx]⟩
theorem stR (unr : ∀ᶠ v in cofinite, Unram v (ψ.loc v)) :
    (∀ Λ', (rpK E n).IsWhittakerAtEveryPlace (NN n) (ch ψ) τ Λ' → ∃ c : ℂ, Λ' = c • l) ∧ (∀ᶠ v in cofinite, SphOne (NN (E := E) n v) (ch ψ v) ((rpK E n).Kc v 0)) ∧
    (∀ v, IsWhittakerModel (NN n v) (ch ψ v) (LocalWhittakerSpan ψ π v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ LocalWhittakerSpan ψ π v, Sph ((rpK E n).Kc v 0) W) ∧
    (∀ y, (fun h => l (τ h y)) ∈ (rpK E n).Span (LocalWhittakerSpan ψ π)) ∧
    ∀ Z, (rpK E n).Pure (LocalWhittakerSpan ψ π) Z → ∃ y, ∀ h, l (τ h y) = ∏ᶠ v, Z v ((rpK E n).ev v h) := by
  classical
  have hS : ∀ᶠ v in cofinite, SphOne (NN (E := E) n v) (ch ψ v) ((rpK E n).Kc v 0) := unr.mono fun v hv 𝒲 h W a b c =>
    GelfandKazhdan.sphOneGL v n _ hv 𝒲 h.1 h.2 W a b fun k hk => c k (by rw [← principalCongruenceSubgroupGL_zero] at hk; exact hk)
  obtain ⟨uq, ⟨𝒰, u1, u2, u3⟩, u4⟩ := LocalHarmonicAnalysis.RestrictedProductData.restrictedProductWhittakerUniqueness_holds (rpK E n) (NN n) (ch ψ) (fun v => GelfandKazhdan.whittakerUniqueGL_holds v (Fin n) _ (hc v) (h1 v)) hS Y τ ad ir un l hw l0
  have rs : ∀ v y, (fun g => l (τ ((rpK E n).emb v g) y)) ∈ 𝒰 v := fun v y => by
    refine Submodule.span_induction (p := fun f _ => (fun g => f ((rpK E n).emb v g)) ∈ 𝒰 v) ?_ (zero_mem _)
      (fun _ _ _ _ p q => add_mem p q) (fun c _ _ p => Submodule.smul_mem _ c p) (u3 y)
    rintro _ ⟨W, hW, rfl⟩
    convert Submodule.smul_mem _ (∏ᶠ w, if w ∈ ({v} : Finset (Pl E)) then 1 else W w 1) (hW.1 v) using 1
    funext g
    dsimp only
    rw [LocalHarmonicAnalysis.RestrictedProductData.fp_S ((rpK E n).ae_one hW.2 _) {v}, Finset.prod_singleton, (rpK E n).ev_emb, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 2; funext w
    split_ifs with o
    · rfl
    · rw [(rpK E n).ev_ne _ _ _ (by simpa using o)]
  have eq : ∀ v, 𝒰 v = LocalWhittakerSpan ψ π v := fun v => by
    refine le_antisymm ?_ ?_
    · obtain ⟨T, t1, t2⟩ := hT v
      obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 t2
      rcases (u1 v).1.2.2.2.1 (𝒰 v ⊓ LocalWhittakerSpan ψ π v) inf_le_left
        (fun g f e => ⟨(u1 v).1.1 g f e.1, rinv_Uw_place v g f e.2⟩) with e | e
      · exfalso
        have m : (fun g => l (τ ((rpK E n).emb v g) (T y))) ∈ 𝒰 v ⊓ LocalWhittakerSpan ψ π v := ⟨rs v _, Submodule.subset_span
          ⟨_, wl hc h1 ad ir un hw l0 hT v t1, y, funext fun g => by simp [t1]⟩⟩
        rw [e, Submodule.mem_bot] at m
        exact hy (by simpa using congrFun m 1)
      · exact e ▸ inf_le_right
    · intro W hW
      obtain ⟨y, hy⟩ := loc_mem hc h1 ad ir un hw l0 hT v hW
      rw [funext hy]; exact rs v y
  have eq' : 𝒰 = LocalWhittakerSpan ψ π := funext eq
  subst eq'
  exact ⟨uq, hS, u1, u2, u3, u4 _ (fun v => (u1 v).1)  u3⟩
end
end UnitaryWhittaker.GlobalInducedSections.F
end
end
