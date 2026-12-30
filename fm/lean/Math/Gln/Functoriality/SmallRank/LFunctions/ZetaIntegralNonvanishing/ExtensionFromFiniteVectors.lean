import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.GenuineFunction
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ComplexMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover
theorem integral_eq_zero_of_peterWeyl_averages (hP : PeterWeylDensity) {K X : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] {v : X → ℂ} (hv : Integrable v μ)
    {B : X × K → ℂ} (hB : Continuous B) {c : ℝ} (hc : ∀ p, ‖B p‖ ≤ c)
    (h : ∀ α : K → ℂ, Continuous α → IsLeftFinite α → (∃ U ∈ 𝓝 (1 : K), ∀ j, (∀ i : ℕ, j ^ i ∈ U) → ∀ k, α (j * k) = α k) →
      ∫ x, (∫ k, α k * B (x, k) ∂normalizedHaar K Set.univ) * v x ∂μ = 0) : ∫ x, B (x, 1) * v x ∂μ = 0 := by
  by_contra hne
  have hT : Continuous fun k => ∫ x, B (x, k) * v x ∂μ :=
    continuous_of_dominated (bound := fun x => c * ‖v x‖)
      (fun k => (hB.comp (by fun_prop)).aestronglyMeasurable.mul hv.1)
      (fun k => .of_forall fun x => by rw [norm_mul]; gcongr; exact hc _) (hv.norm.const_mul c)
      (.of_forall fun x => (hB.comp (by fun_prop)).mul continuous_const)
  obtain ⟨α, h1, h2, h3, h4⟩ := exists_leftFinite_peterWeyl_integral_ne_zero hP hT fun e => hne (congrFun e 1)
  refine h4 ?_
  have hi : Integrable (Function.uncurry fun x k => α k * B (x, k) * v x) (μ.prod (normalizedHaar K Set.univ)) :=
    (int_bdd (hv.mul_prod (int_cont h1)) hB.aestronglyMeasurable hc).congr (.of_forall fun p => by
      simp only [Function.uncurry]; ring)
  rw [← h α h1 h2 h3]
  simp only [← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  exact (integral_integral_swap hi).symm
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {m : SymplecticMeasureData F S0 n} {σ : Submodule ℂ (GA F S0 n → ℂ)}
theorem open_of {A B : Type} [Group A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {φ φ' : A × B → ℂ}
    (h : IsOpen {h : B | rt (1, h) φ = φ}) (e : ∀ h : B, rt (1, h) φ = φ → rt (1, h) φ' = φ') :
    IsOpen {h : B | rt (1, h) φ' = φ'} :=
  Subgroup.isOpen_mono (H₁ := (stab φ).comap (MonoidHom.inr A B)) (H₂ := (stab φ').comap (MonoidHom.inr A B)) e h
instance haarFinitenessSemilocal : SFinite (haarAny (SAdicSymplecticGroup F S0 n)) := by
  have : (haarAny (SAdicSymplecticGroup F S0 n)).IsHaarMeasure := haarAny_haar
  have : SigmaCompactSpace (SAdicSymplecticGroup F S0 n) := inferInstance
  have : SigmaFinite (haarAny (SAdicSymplecticGroup F S0 n)) := Measure.IsHaarMeasure.sigmaFinite _
  infer_instance
def jK (S0 : Finset (Pl F)) (n : ℕ) : SemilocalMaximalCompact₂ S0 n →* GA F S0 n := (MonoidHom.inl _ _).comp (SemilocalMaximalCompact₂ S0 n).subtype
theorem continuous_compactEmbedding : Continuous (jK (F := F) S0 n) := continuous_subtype_val.prodMk continuous_const
def Bd (σ : Submodule ℂ (GA F S0 n → ℂ)) (φ : GA F S0 n → ℂ) : Prop :=
  φ ∈ σ ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ}
theorem Bd.rt (hσ : IsCusp m σ) {φ} (h : Bd σ φ) (g : SAdicSymplecticGroup F S0 n) : Bd σ (rt (g, 1) φ) := by
  refine ⟨hσ.1.2.1 _ _ h.1, h.2.1.imp fun _ h _ => h _, open_of h.2.2 fun x hx => ?_⟩
  funext y
  have := congrFun hx (y * (g, 1))
  simp only [SymplecticTransfer.rt] at this ⊢
  rw [← this]; congr 1; ext <;> simp
theorem Bd.cont (hσ : IsCusp m σ) {φ} (h : Bd σ φ) : Continuous φ := (hσ.1.1 h.1).1
theorem ext_W (hP : PeterWeylDensity) (hM : InMeas m) (hσ : IsCusp m σ) {v : SAdicSymplecticGroup F S0 n → ℂ} (hv : Integrable v (haarAny _))
    (h : ∀ W, WhittakerOccursIn ψ m σ W → ∫ g, W g * v g ∂haarAny _ = 0) {φ} (hφ : Bd σ φ) :
    ∫ g, Wφ ψ m φ (g, 1) * v g ∂haarAny _ = 0 := by
  have := m.haar
  have := hM.1
  have hc := hφ.cont hσ
  obtain ⟨c, hb⟩ := hφ.2.1
  have := integral_eq_zero_of_peterWeyl_averages hP hv (B := fun p : SAdicSymplecticGroup F S0 n × SemilocalMaximalCompact₂ S0 n => Wφ ψ m φ ((p.1, 1) * jK S0 n p.2))
    ((WhittakerL2Bounds.W_cont ψ m hc).comp ((continuous_fst.prodMk continuous_const).mul (continuous_compactEmbedding.comp continuous_snd)))
    (c := c) (fun _ => WhittakerL2Bounds.W_le ψ m fun _ _ => hb _) fun α h1 h2 _ => ?_
  · simpa using this
  have lb : WhittakerL2Bounds.LocallyBoundedOnSupport (jK S0 n) α φ := .of_bdd ⟨c, hb⟩
  simp only [← WhittakerL2Bounds.W_conv ψ m continuous_compactEmbedding.measurable (int_cont h1) hc lb]
  refine h _ ⟨_, WhittakerL2Bounds.conv_mem m.fd continuous_compactEmbedding.measurable (int_cont h1) lb hσ.1 hφ.1, ⟨?_, ?_⟩, 1, rfl⟩
  · refine open_of hφ.2.2 fun x hx => ?_
    funext y
    simp only [SymplecticTransfer.rt, WhittakerL2Bounds.conv]
    congr 1; funext k
    have := congrFun hx (y * jK S0 n k)
    simp only [SymplecticTransfer.rt] at this
    rw [← this]; congr 2; ext <;> simp [jK]
  · have e : {k ∈ AdelicMaximalCompactSp S0 n | k.2 = 1} = Set.range (jK (F := F) S0 n) := by
      ext k; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨k.1, mem_semilocalMaximalCompact_iff.2 ⟨h1.1, h1.2.1⟩⟩, Prod.ext rfl h2.symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨k.2, rfl⟩
    rw [e]
    exact finOn_range.2 (avg_fin (jK S0 n) (fun x => hc.comp (continuous_const.mul continuous_compactEmbedding)) h1 h2)
theorem wRs_eq (ΦR : C.S) (FR : C.G → ℂ) (s : ℂ) (g) :
    semilocalThetaSectionProduct ψ C ΦR FR s g = (βR S0 n g : ℝ) * ((AdelicIwasawaHeight (g, 1) : ℂ) ^ s * uR C ΦR FR g) := by
  simp only [semilocalThetaSectionProduct, uR]; ring
theorem ext_c (hP : PeterWeylDensity) {W : SAdicSymplecticGroup F S0 n → ℂ} (Wc : Continuous W) (Wb : ∃ c, ∀ g, ‖W g‖ ≤ c) {ΦR : C.S} {s : ℂ}
    {FR : C.G → ℂ} (hF : SectionOccursIn ψ M C l ρ false FR) (hv : Integrable (semilocalThetaSectionProduct ψ C ΦR FR s) (haarAny _))
    (h : ∀ FR, SectionOccursIn ψ M C l ρ false FR → ∫ g, W g * semilocalThetaSectionProduct ψ C ΦR FR s g ∂haarAny _ = 0)
    {c : SAdicSymplecticGroup F S0 n → ℂ} (cc : Continuous c) (cb : ∃ b, ∀ g, ‖c g‖ ≤ b)
    (cP : ∀ a u g, u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) → c ((mA (a, 1) * u).1 * g) = c g) :
    ∫ g, c g * (semilocalThetaSectionProduct ψ C ΦR FR s g * W g) ∂haarAny _ = 0 := by
  obtain ⟨b, cb⟩ := cb
  obtain ⟨b', Wb⟩ := Wb
  have cB : Continuous fun p : SAdicSymplecticGroup F S0 n × SemilocalMaximalCompact₂ S0 n => c (p.1 * p.2.1) :=
    cc.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have := integral_eq_zero_of_peterWeyl_averages hP (int_bdd hv Wc.aestronglyMeasurable Wb) cB (fun _ => cb _) fun α h1 h2 h3 => ?_
  · simpa using this
  obtain ⟨U, hU, h3⟩ := h3
  have o := sectionOccursIn_mul hF (c := fun x => ∫ k : SemilocalMaximalCompact₂ S0 n, α k * c (x * k.1) ∂normalizedHaar _ Set.univ)
    (cont_int ((h1.comp continuous_snd).mul cB)) (fun a u g hu => by simp only [mul_assoc _ g, cP a u _ hu])
    (avg_fin (SemilocalMaximalCompact₂ S0 n).subtype (fun x => cc.comp (continuous_const.mul continuous_subtype_val)) h1 h2) (by
      obtain ⟨r, hr⟩ := exists_level_of_mem_nhds_KR U hU
      refine ⟨r, fun j hj => ?_⟩
      let k0 : SemilocalMaximalCompact₂ S0 n := ⟨(1, j), mem_semilocalMaximalCompact_iff.2 ⟨fun _ => one_mem _, fun v => Kvc_le r (hj v)⟩⟩
      refine avg_lev (SemilocalMaximalCompact₂ S0 n).subtype (k0 := k0) (h3 _ fun i => hr _ ?_ fun v => ?_)
      · simp [k0]
      · exact pow_mem (inv_mem (hj v)) i)
  rw [← h _ o]
  congr 1; funext g
  simp only [semilocalThetaSectionProduct, semilocalCover_proj_lift]; ring
end SymplecticTransfer.E5
