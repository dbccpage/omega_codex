import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.QuadraticRoots
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem fin_between (h : LF F q ϖ) {D M : Submodule (oF F) V} (hD : Lat (F := F) D) (hM : Lat (F := F) M) :
    {L : Submodule (oF F) V | D ≤ L ∧ L ≤ M}.Finite := by
  haveI : Finite (M ⧸ D.comap M.subtype) := Nat.finite_of_card_ne_zero (latticeIndex_pos₃ h hM hD).ne'
  let f : Submodule (oF F) V → Set (M ⧸ D.comap M.subtype) :=
    fun L => (Submodule.mkQ (D.comap M.subtype)) '' (L.comap M.subtype)
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  have key : ∀ L₁ L₂ : Submodule (oF F) V, D ≤ L₁ → L₂ ≤ M → f L₂ ⊆ f L₁ → L₂ ≤ L₁ := by
    intro L₁ L₂ h1 h2 hf x hx
    have : Submodule.mkQ (D.comap M.subtype) ⟨x, h2 hx⟩ ∈ f L₂ := ⟨⟨x, h2 hx⟩, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := hf this
    have hd := (Submodule.Quotient.eq _).1 e
    have hd' : (y : V) - x ∈ D := hd
    have : x = y - ((y : V) - x) := by abel
    rw [this]
    exact L₁.sub_mem hy (h1 hd')
  intro L₁ h1 L₂ h2 e
  exact le_antisymm (key _ _ h2.1 h1.2 e.le) (key _ _ h1.1 h2.2 e.ge)

variable {E : Type} [CommRing E] [Algebra F E]

abbrev IntegralClosureLattice (F : Type) [NormedField F] (E : Type) [CommRing E] [Algebra F E] : Submodule (oF F) E :=
  (integralClosure (oF F) E).toSubmodule

def sc (u : Eˣ) (M : Submodule (oF F) E) : Submodule (oF F) E where
  carrier := {y | ((u⁻¹ : Eˣ) : E) * y ∈ M}
  add_mem' := by intro x y hx hy; simp only [Set.mem_setOf_eq, mul_add] at *; exact M.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    rw [mul_smul_comm]; exact M.smul_mem c hx

theorem mem_sc {u : Eˣ} {M : Submodule (oF F) E} {y : E} : y ∈ sc u M ↔ ((u⁻¹ : Eˣ) : E) * y ∈ M := Iff.rfl

theorem sc_mul (u v : Eˣ) (M : Submodule (oF F) E) : sc (u * v) M = sc u (sc v M) := by
  ext y
  simp only [mem_sc, mul_inv_rev, Units.val_mul, mul_assoc]

theorem sc_one (M : Submodule (oF F) E) : sc 1 M = M := by
  ext y; simp [mem_sc]

theorem sc_inv_sc (u : Eˣ) (M : Submodule (oF F) E) : sc u⁻¹ (sc u M) = M := by
  rw [← sc_mul]; simp [sc_one]

theorem sc_sc_inv (u : Eˣ) (M : Submodule (oF F) E) : sc u (sc u⁻¹ M) = M := by
  rw [← sc_mul]; simp [sc_one]

theorem sc_le {u : Eˣ} {M N : Submodule (oF F) E} (hMN : M ≤ N) : sc u M ≤ sc u N := fun y hy => hMN hy

theorem lat_sc (h : LF F q ϖ) (u : Eˣ) {M : Submodule (oF F) E} (hM : Lat (F := F) M) : Lat (F := F) (sc u M) := by
  have he : sc u M = M.map (LinearMap.mulLeft (oF F) (u : E)) := by
    ext y
    rw [mem_sc, Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨_, hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  refine ⟨he ▸ hM.1.map _, ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨c, hc⟩ := bdd_pt h hM (((u⁻¹ : Eˣ) : E) * z)
  have h1 : ϖ ^ c • z ∈ sc u M := by
    rw [mem_sc, mul_smul_comm]; exact hc
  have : z = (ϖ ^ c)⁻¹ • ϖ ^ c • z := (inv_smul_smul₀ (pow_ne_zero _ h.ne) z).symm
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

section
variable [FiniteDimensional F E] [IsReduced E]

theorem integralClosure_finite_and_isPrincipalIdealRing (h : LF F q ϖ) : Module.Finite (oF F) (integralClosure (oF F) E) ∧
    IsPrincipalIdealRing (integralClosure (oF F) E) := by
  haveI := integers_isDiscreteValuationRing₄ h
  haveI := frac h
  haveI := h.ch
  exact sem (oF F) F E

theorem isLattice_integralClosureLattice (h : LF F q ϖ) : Lat (F := F) (IntegralClosureLattice F E) := by
  haveI := integers_isDiscreteValuationRing₄ h
  haveI := frac h
  constructor
  · have := (integralClosure_finite_and_isPrincipalIdealRing (E := E) h).1
    exact Module.Finite.iff_fg (N := IntegralClosureLattice F E).1 this
  · rw [eq_top_iff]
    intro z _
    have hz : IsAlgebraic (oF F) z := (IsFractionRing.isAlgebraic_iff (oF F) F E).2 (Algebra.IsAlgebraic.isAlgebraic z)
    obtain ⟨y, hy, hi⟩ := hz.exists_integral_multiple
    have hy' : (y : F) ≠ 0 := by simpa using hy
    have : z = (y : F)⁻¹ • ((y : F) • z) := (inv_smul_smul₀ hy' z).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hi)

def pu (h : LF F q ϖ) (E : Type) [CommRing E] [Algebra F E] (n : ℕ) : Eˣ :=
  Units.map (algebraMap F E).toMonoidHom (Units.mk0 (ϖ ^ n) (pow_ne_zero _ h.ne))

theorem uniformizerPowerUnit_mul (h : LF F q ϖ) (n : ℕ) (y : E) : ((pu h E n : Eˣ) : E) * y = ϖ ^ n • y := by
  simp [pu, Algebra.smul_def]

theorem inv_pu_mul_eq_inv_pow_smul (h : LF F q ϖ) (n : ℕ) (y : E) : (((pu h E n)⁻¹ : Eˣ) : E) * y = (ϖ ^ n)⁻¹ • y := by
  have hn : ϖ ^ n ≠ 0 := pow_ne_zero _ h.ne
  have : y = ((pu h E n : Eˣ) : E) * ((ϖ ^ n)⁻¹ • y) := by rw [uniformizerPowerUnit_mul, smul_inv_smul₀ hn]
  conv_lhs => rw [this]
  simp

theorem fractionalIdeal_principal₂ (h : LF F q ϖ) {M : Submodule (oF F) E} (hM : Lat (F := F) M) :
    ∃ t : Eˣ, IntegralClosureLattice F E * M = sc t (IntegralClosureLattice F E) := by
  obtain ⟨-, hpir⟩ := integralClosure_finite_and_isPrincipalIdealRing (E := E) h
  have hO := isLattice_integralClosureLattice (E := E) h
  obtain ⟨c, hc⟩ := bdd h hO hM.1
  obtain ⟨d, hd⟩ := bdd_pt h hM (1 : E)
  let S := integralClosure (oF F) E
  let J : Ideal S := Ideal.span {z | ∃ m ∈ M, (z : E) = ϖ ^ c • m}
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal J).principal
  have hr' : J = Ideal.span {r} := hr
  have hcn : ϖ ^ c ≠ 0 := pow_ne_zero _ h.ne
  have hgen : ∀ m ∈ M, ∃ w : S, ϖ ^ c • m = (r : E) * w := by
    intro m hm
    have : (⟨ϖ ^ c • m, hc m hm⟩ : S) ∈ J := Ideal.subset_span ⟨m, hm, rfl⟩
    rw [hr', Ideal.mem_span_singleton] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, congrArg Subtype.val hw⟩
  have hJ : ∀ z ∈ J, (ϖ ^ c)⁻¹ • (z : E) ∈ IntegralClosureLattice F E * M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, e⟩ := hx
      rw [e, inv_smul_smul₀ hcn]
      have := Submodule.mul_mem_mul (show (1 : E) ∈ IntegralClosureLattice F E from (integralClosure (oF F) E).one_mem) hm
      simpa using this
    | zero => simp
    | add x y _ _ hx hy =>
      have := Submodule.add_mem _ hx hy
      simpa [smul_add] using this
    | smul a x _ hx =>
      have : (ϖ ^ c)⁻¹ • ((a • x : S) : E) = (a : E) * ((ϖ ^ c)⁻¹ • (x : E)) := by
        simp [mul_smul_comm]
      rw [this]
      have h3 : IntegralClosureLattice F E * (IntegralClosureLattice F E * M) ≤ IntegralClosureLattice F E * M := by
        refine Submodule.mul_le.2 fun x hx y hy => ?_
        refine Submodule.mul_induction_on hy (fun s hs m hm => ?_) (fun u v hu hv => ?_)
        · rw [← mul_assoc]
          exact Submodule.mul_mem_mul ((integralClosure (oF F) E).mul_mem hx hs) hm
        · rw [mul_add]; exact Submodule.add_mem _ hu hv
      exact h3 (Submodule.mul_mem_mul a.2 hx)
  have hz : (⟨ϖ ^ c • ϖ ^ d • (1 : E), hc _ hd⟩ : S) ∈ J := Ideal.subset_span ⟨_, hd, rfl⟩
  rw [hr', Ideal.mem_span_singleton] at hz
  obtain ⟨s, hs⟩ := hz
  have hs' : ϖ ^ c • ϖ ^ d • (1 : E) = (r : E) * s := congrArg Subtype.val hs
  have hu : (r : E) * (((pu h E (c + d))⁻¹ : Eˣ) * (s : E)) = 1 := by
    rw [mul_left_comm, ← hs', ← smul_assoc, smul_eq_mul, ← pow_add, inv_pu_mul_eq_inv_pow_smul, inv_smul_smul₀ (pow_ne_zero _ h.ne)]
  let ru : Eˣ := ⟨r, _, hu, by rw [mul_comm]; exact hu⟩
  refine ⟨ru * (pu h E c)⁻¹, ?_⟩
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx m hm => ?_
    obtain ⟨w, hw⟩ := hgen m hm
    rw [mem_sc]
    have : (((ru * (pu h E c)⁻¹)⁻¹ : Eˣ) : E) * (x * m) = x * w := by
      have e1 : ((ru⁻¹ : Eˣ) : E) * (r : E) = 1 := ru.inv_mul
      simp only [mul_inv_rev, inv_inv, Units.val_mul]
      calc _ = ((ru⁻¹ : Eˣ) : E) * x * (((pu h E c : Eˣ) : E) * m) := by ring
        _ = _ := by
          rw [uniformizerPowerUnit_mul, hw]
          calc _ = (((ru⁻¹ : Eˣ) : E) * (r : E)) * (x * w) := by ring
            _ = _ := by rw [e1, one_mul]
    rw [this]
    exact (integralClosure (oF F) E).mul_mem hx w.2
  · intro y hy
    rw [mem_sc] at hy
    set w : S := ⟨_, hy⟩ with hwdef
    have h1 := hJ (r * w) (by rw [hr']; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self r))
    have h2 : (ϖ ^ c)⁻¹ • (((r * w : S)) : E) = y := by
      rw [← inv_pu_mul_eq_inv_pow_smul h c]
      have e1 : (r : E) * ((ru⁻¹ : Eˣ) : E) = 1 := ru.mul_inv
      have e2 : (((pu h E c)⁻¹ : Eˣ) : E) * ((pu h E c : Eˣ) : E) = 1 := (pu h E c).inv_mul
      simp only [hwdef, mul_inv_rev, inv_inv, Units.val_mul, MulMemClass.coe_mul]
      calc _ = (((pu h E c)⁻¹ : Eˣ) : E) * ((pu h E c : Eˣ) : E) * ((r : E) * ((ru⁻¹ : Eˣ) : E)) * y := by ring
        _ = y := by rw [e1, e2]; ring
    rwa [h2] at h1

theorem mem_integralUnits {t : Eˣ} : t ∈ OAu (F := F) E ↔ IsIntegral (oF F) (t : E) ∧ IsIntegral (oF F) ((t⁻¹ : Eˣ) : E) := by
  constructor
  · intro ht
    induction ht using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => simpa using isIntegral_one
    | mul x y _ _ hx hy =>
      refine ⟨by simpa using hx.1.mul hy.1, ?_⟩
      simpa [mul_comm] using hx.2.mul hy.2
    | inv x _ hx => simpa using hx.symm
  · exact fun ht => Subgroup.subset_closure ht

theorem mem_integralClosureLattice {y : E} : y ∈ IntegralClosureLattice F E ↔ IsIntegral (oF F) y := Iff.rfl

def WW (F : Type) [NormedField F] (E : Type) [CommRing E] [Algebra F E] : Subgroup Eˣ :=
  OAu (F := F) E ⊔ (powMonoidHom 2 : Eˣ →* Eˣ).range

theorem max_fin (h : LF F q ϖ) : {I : Ideal (integralClosure (oF F) E) | I.IsMaximal}.Finite := by
  have hO := isLattice_integralClosureLattice (E := E) h
  let S := integralClosure (oF F) E
  let f : Ideal S → Submodule (oF F) E := fun I => (I.restrictScalars (oF F)).map S.val.toLinearMap
  have hf : Function.Injective f := by
    intro I J e
    have h1 := Submodule.map_injective_of_injective (f := S.val.toLinearMap) Subtype.val_injective e
    exact Submodule.restrictScalars_injective _ _ _ h1
  have hD : Lat (F := F) (sc (pu h E 1) (IntegralClosureLattice F E)) := lat_sc h _ hO
  haveI := integers_isDiscreteValuationRing₄ h
  refine Set.Finite.of_finite_image ((fin_between h hD hO).subset ?_) hf.injOn
  rintro _ ⟨I, hI, rfl⟩
  refine ⟨?_, ?_⟩
  · intro y hy
    haveI : I.IsMaximal := hI
    have hm : (I.comap (algebraMap (oF F) S)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
    have h2 : pi' h ∈ I.comap (algebraMap (oF F) S) := by
      rw [IsLocalRing.eq_maximalIdeal hm]
      exact (IsLocalRing.mem_maximalIdeal _).2 (pi_irr h).not_isUnit
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul] at hy
    have hy' : IsIntegral (oF F) ((ϖ ^ 1)⁻¹ • y) := hy
    refine ⟨algebraMap (oF F) S (pi' h) * ⟨_, hy'⟩, I.mul_mem_right _ h2, ?_⟩
    have e : algebraMap (oF F) E (pi' h) * ((ϖ ^ 1)⁻¹ • y) = y := by
      rw [← Algebra.smul_def]
      show ϖ • ((ϖ ^ 1)⁻¹ • y) = y
      rw [pow_one, smul_inv_smul₀ h.ne]
    exact e
  · rintro _ ⟨x, -, rfl⟩
    exact x.2

theorem fin_sq (h : LF F q ϖ) : Finite (Eˣ ⧸ WW F E) := by
  obtain ⟨hfin, hpir⟩ := integralClosure_finite_and_isPrincipalIdealRing (E := E) h
  have hO := isLattice_integralClosureLattice (E := E) h
  haveI := integers_isDiscreteValuationRing₄ h
  let S := integralClosure (oF F) E
  let Q := Eˣ ⧸ WW F E
  let mk : Eˣ → Q := fun x => (x : Q)
  have hgen : ∀ I : Ideal S, ∃ π : S, I = Ideal.span {π} := fun I => (IsPrincipalIdealRing.principal I).principal
  choose π hπ using hgen
  have hpi : ∀ I : Ideal S, I.IsMaximal → algebraMap (oF F) S (pi' h) ∈ I := by
    intro I hI
    have hm : (I.comap (algebraMap (oF F) S)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
    have h2 : pi' h ∈ I.comap (algebraMap (oF F) S) := by
      rw [IsLocalRing.eq_maximalIdeal hm]
      exact (IsLocalRing.mem_maximalIdeal _).2 (pi_irr h).not_isUnit
    exact h2
  have hunit : ∀ I : Ideal S, I.IsMaximal → IsUnit ((π I : S) : E) := by
    intro I hI
    have := hpi I hI
    rw [hπ I, Ideal.mem_span_singleton] at this
    obtain ⟨w, hw⟩ := this
    have h3 := congrArg (Subtype.val) hw
    have h4 : algebraMap (oF F) E (pi' h) = ((pu h E 1 : Eˣ) : E) := by
      have := uniformizerPowerUnit_mul h 1 (1 : E)
      rw [mul_one] at this
      rw [this, pow_one, Algebra.algebraMap_eq_smul_one]
      rfl
    have h5 : ((π I : S) : E) * (w : E) = ((pu h E 1 : Eˣ) : E) := by rw [← h4]; exact h3.symm
    exact isUnit_of_mul_isUnit_left (h5 ▸ (pu h E 1).isUnit)
  let gens : Set Q := {x | ∃ I : Ideal S, ∃ hI : I.IsMaximal, x = mk (hunit I hI).unit} ∪ {mk (pu h E 1)}
  have hgf : gens.Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton _)
    refine ((max_fin (E := E) h).image (fun I => if hI : I.IsMaximal then mk (hunit I hI).unit else 1)).subset ?_
    rintro x ⟨I, hI, rfl⟩
    exact ⟨I, hI, by simp [hI]⟩
  let Cl := Subgroup.closure gens
  have key : ∀ J : Ideal S, ∀ (z : S) (v : Eˣ), J = Ideal.span {z} → (v : E) = z → mk v ∈ Cl := by
    intro J
    induction J using IsNoetherian.induction with
    | hgt J ih =>
      intro z v hJ hv
      by_cases hz : IsUnit z
      · have : v ∈ WW F E := by
          refine (le_sup_left : OAu (F := F) E ≤ WW F E) (mem_integralUnits.2 ⟨hv ▸ z.2, ?_⟩)
          obtain ⟨w, hw⟩ := hz.exists_right_inv
          have h1 : ((z : S) : E) * w = 1 := congrArg Subtype.val hw
          have : ((v⁻¹ : Eˣ) : E) = w := by
            rw [← hv] at h1
            exact Units.inv_eq_of_mul_eq_one_right h1
          rw [this]; exact w.2
        have h2 : mk v = 1 := (QuotientGroup.eq_one_iff v).2 this
        rw [h2]; exact Subgroup.one_mem _
      · obtain ⟨I, hI, hzI⟩ := exists_max_ideal_of_mem_nonunits hz
        rw [hπ I, Ideal.mem_span_singleton] at hzI
        obtain ⟨z₁, hz₁⟩ := hzI
        let πu := (hunit I hI).unit
        have hπu : (πu : E) = ((π I : S) : E) := rfl
        let v₁ : Eˣ := πu⁻¹ * v
        have hv₁ : (v₁ : E) = z₁ := by
          simp only [v₁, Units.val_mul, hv, hz₁, MulMemClass.coe_mul, ← hπu]
          simp
        have hgt : J < Ideal.span {z₁} := by
          refine lt_of_le_of_ne ?_ ?_
          · rw [hJ, Ideal.span_singleton_le_span_singleton, hz₁]; exact Dvd.intro_left _ rfl
          · intro e
            have h1 : z₁ ∈ J := by rw [e]; exact Ideal.mem_span_singleton_self _
            rw [hJ, Ideal.mem_span_singleton] at h1
            obtain ⟨w, hw⟩ := h1
            have h2 : (v₁ : E) = (πu : E) * (v₁ : E) * (w : E) := by
              have := congrArg Subtype.val hw
              rw [hz₁] at this
              simp only [MulMemClass.coe_mul] at this
              rw [hv₁, hπu]; exact this
            have h3 : (πu : E) * (w : E) = 1 := by
              have : (v₁ : E) * ((πu : E) * (w : E)) = (v₁ : E) * 1 := by
                rw [mul_one]
                calc (v₁ : E) * ((πu : E) * (w : E)) = (πu : E) * (v₁ : E) * (w : E) := by ring
                  _ = v₁ := h2.symm
              exact v₁.isUnit.mul_left_cancel this
            have h4 : π I * w = 1 := Subtype.ext h3
            have h5 : π I ∈ I := by
              have := Ideal.mem_span_singleton_self (π I)
              rwa [← hπ I] at this
            exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (h4 ▸ I.mul_mem_right _ h5))
        have h1 := ih _ hgt z₁ v₁ rfl hv₁
        have h2 : mk v = mk πu * mk v₁ := by
          simp only [mk, v₁]
          rw [← QuotientGroup.mk_mul]
          simp
        rw [h2]
        exact Cl.mul_mem (Subgroup.subset_closure (Or.inl ⟨I, hI, rfl⟩)) h1
  have htop : Cl = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨c, hc⟩ := bdd_pt h hO (x : E)
    have h1 : mk (pu h E c * x) ∈ Cl := key _ ⟨_, hc⟩ _ rfl (by simp [uniformizerPowerUnit_mul])
    have h2 : mk (pu h E c) ∈ Cl := by
      have : pu h E c = pu h E 1 ^ c := by
        ext; simp [pu]
      rw [this]
      show ((pu h E 1 ^ c : Eˣ) : Q) ∈ Cl
      rw [QuotientGroup.mk_pow]
      exact Cl.pow_mem (Subgroup.subset_closure (Or.inr rfl)) c
    have h3 : (x : Q) = (mk (pu h E c))⁻¹ * mk (pu h E c * x) := by
      simp only [mk]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      simp
    rw [h3]
    exact Cl.mul_mem (Cl.inv_mem h2) h1
  haveI : Group.FG Q := (Group.fg_iff).2 ⟨gens, htop, hgf⟩
  refine CommGroup.finite_of_fg_torsion Q (fun x => ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).2 ((le_sup_right : _ ≤ WW F E) ⟨x, rfl⟩)

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem fib_sum {Q X : Type} (S T : Finset X) (a : Q → X → X) (e : Q → X → ℂ) (f : X → ℂ) (C : Q → X → Prop)
    (h1 : ∀ x ∈ S, ∃! τ, a τ x ∈ T)
    (h2 : ∀ τ, ∀ L ∈ T, C τ L → ∃ x ∈ S, a τ x = L)
    (h3 : ∀ τ, ∀ x ∈ S, a τ x ∈ T → C τ (a τ x) ∧ e τ (a τ x) = f x)
    (h4 : ∀ τ, Set.InjOn (a τ) S) :
    ∑ᶠ τ, ∑ L ∈ T, (if C τ L then e τ L else 0) = ∑ x ∈ S, f x := by
  have hex : ∀ x : X, ∃ τ : Option Q, ∀ hx : x ∈ S, ∃ t, τ = some t ∧ a t x ∈ T := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t, ht, -⟩ := h1 x hx
      exact ⟨some t, fun _ => ⟨t, rfl, ht⟩⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose ρ hρ using hex
  have hρ' : ∀ x ∈ S, ∀ t, a t x ∈ T ↔ ρ x = some t := by
    intro x hx t
    obtain ⟨t₀, e₀, h₀⟩ := hρ x hx
    constructor
    · intro ht
      rw [e₀, (h1 x hx).unique ht h₀]
    · intro ht
      rw [e₀] at ht
      rw [← Option.some.inj ht]; exact h₀
  let I : Finset Q := (S.image ρ).eraseNone
  have hg : ∀ t : Q, ∑ L ∈ T, (if C t L then e t L else 0) = ∑ x ∈ S.filter (fun x => ρ x = some t), f x := by
    intro t
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => a t x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hxt⟩ := Finset.mem_filter.1 hx
      have hT := (hρ' x hxS t).2 hxt
      exact Finset.mem_filter.2 ⟨hT, (h3 t x hxS hT).1⟩
    · intro x hx y hy hxy
      exact h4 t (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy
    · intro L hL
      obtain ⟨hLT, hC⟩ := Finset.mem_filter.1 hL
      obtain ⟨x, hx, rfl⟩ := h2 t L hLT hC
      exact ⟨x, Finset.mem_filter.2 ⟨hx, (hρ' x hx t).1 hLT⟩, rfl⟩
    · intro x hx
      obtain ⟨hxS, hxt⟩ := Finset.mem_filter.1 hx
      exact (h3 t x hxS ((hρ' x hxS t).2 hxt)).2.symm
  simp only [hg]
  rw [finsum_eq_sum_of_support_subset (s := I)]
  · simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨t₀, e₀, h₀⟩ := hρ x hx
    have hI : t₀ ∈ I := by
      simp only [I, Finset.mem_eraseNone]
      exact Finset.mem_image.2 ⟨x, hx, e₀⟩
    rw [Finset.sum_eq_single t₀]
    · simp [e₀]
    · intro b _ hb
      have : ¬ (some t₀ = some b) := by simpa using hb.symm
      simp [e₀, this]
    · exact fun hh => absurd hI hh
  · intro t ht
    have : (S.filter (fun x => ρ x = some t)).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      exact ht (by simp [hc])
    obtain ⟨x, hx⟩ := this
    obtain ⟨hxS, hxt⟩ := Finset.mem_filter.1 hx
    simp only [I, Finset.coe_sort_coe, Finset.mem_coe, Finset.mem_eraseNone]
    exact Finset.mem_image.2 ⟨x, hxS, hxt⟩

theorem det_le (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (f : V →ₗ[F] V)
    (hf : ∀ y ∈ box h e 0, f y ∈ box h e 0) : ‖LinearMap.det f‖ ≤ 1 := by
  have he : ∀ i j, ‖LinearMap.toMatrix e e f i j‖ ≤ 1 := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have h1 : e j ∈ box h e 0 := by
      intro k
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simpa using hf _ h1 i
  let N : Matrix ι ι (oF F) := fun i j => ⟨_, (mem_integers_iff_norm_le_one₁₈ h).2 (he i j)⟩
  have hN : (oF F).subtype.mapMatrix N = LinearMap.toMatrix e e f := by ext i j; rfl
  rw [← LinearMap.det_toMatrix e f, ← hN, ← RingHom.map_det]
  exact (mem_integers_iff_norm_le_one₁₈ h).1 (Subtype.mem _)

theorem det_eq_one (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (f : V ≃ₗ[F] V)
    (hf : ∀ y ∈ box h e 0, f y ∈ box h e 0) (hg : ∀ y ∈ box h e 0, f.symm y ∈ box h e 0) :
    ‖LinearMap.det (f : V →ₗ[F] V)‖ = 1 := by
  have h1 := det_le h e (f : V →ₗ[F] V) hf
  have h2 := det_le h e (f.symm : V →ₗ[F] V) hg
  have h3 : LinearMap.det (f : V →ₗ[F] V) * LinearMap.det (f.symm : V →ₗ[F] V) = 1 := by
    rw [← LinearMap.det_comp]; simp
  have h4 : ‖LinearMap.det (f : V →ₗ[F] V)‖ * ‖LinearMap.det (f.symm : V →ₗ[F] V)‖ = 1 := by
    rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg (LinearMap.det (f : V →ₗ[F] V)), norm_nonneg (LinearMap.det (f.symm : V →ₗ[F] V))]

theorem det_box (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (k : ι → ℤ) (g : V ≃ₗ[F] V)
    (hg : ∀ y, g y ∈ box h e k ↔ y ∈ box h e 0) : ‖LinearMap.det (g : V →ₗ[F] V)‖ = ‖ϖ‖ ^ ∑ i, k i := by
  have h0 := npos h
  let w : ι → Fˣ := fun i => Units.mk0 (ϖ ^ k i) (zpow_ne_zero _ h.ne)
  let e₂ := e.unitsSMul w
  let d : V ≃ₗ[F] V := e.equiv e₂ (Equiv.refl ι)
  have hdj : ∀ j, d (e j) = ϖ ^ k j • e j := by
    intro j
    simp only [d, Module.Basis.equiv_apply, Equiv.refl_apply, e₂, Module.Basis.unitsSMul_apply]
    rfl
  have hrep : ∀ y i, e.repr (d y) i = ϖ ^ k i * e.repr y i := by
    intro y i
    have : (e.coord i) ∘ₗ (d : V →ₗ[F] V) = (ϖ ^ k i) • e.coord i := by
      refine e.ext fun j => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hdj, LinearMap.smul_apply, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; rfl
      · simp
    have h2 := LinearMap.congr_fun this y
    simpa [Module.Basis.coord_apply] using h2
  have hd : ∀ y, d y ∈ box h e k ↔ y ∈ box h e 0 := by
    intro y
    simp only [mem_box, hrep, Pi.zero_apply, zpow_zero, norm_mul, norm_zpow]
    refine forall_congr' fun i => ?_
    rw [mul_le_iff_le_one_right (zpow_pos h0 _)]
  have hdet : ‖LinearMap.det (d : V →ₗ[F] V)‖ = ‖ϖ‖ ^ ∑ i, k i := by
    have hm : LinearMap.toMatrix e e (d : V →ₗ[F] V) = Matrix.diagonal (fun i => ϖ ^ k i) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hrep, Module.Basis.repr_self, Matrix.diagonal_apply,
        Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [← LinearMap.det_toMatrix e, hm, Matrix.det_diagonal, norm_prod]
    simp only [norm_zpow]
    refine Finset.induction_on (Finset.univ : Finset ι) (by simp) ?_
    intro i s hi ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ h0.ne']
  let f : V ≃ₗ[F] V := g.trans d.symm
  have hf : ‖LinearMap.det (f : V →ₗ[F] V)‖ = 1 := by
    refine det_eq_one h e f ?_ ?_
    · intro y hy
      rw [← hd]
      simpa [f] using (hg y).2 hy
    · intro y hy
      rw [← hg]
      simpa [f] using (hd y).2 hy
  have hc : (f : V →ₗ[F] V) = (d.symm : V →ₗ[F] V) ∘ₗ (g : V →ₗ[F] V) := rfl
  have h1 : LinearMap.det (g : V →ₗ[F] V) = LinearMap.det (d : V →ₗ[F] V) * LinearMap.det (f : V →ₗ[F] V) := by
    rw [← LinearMap.det_comp, hc, ← LinearMap.comp_assoc]
    simp
  rw [h1, norm_mul, hf, hdet, mul_one]

theorem isNondegenerateSymmetricForm_of_good {β : V → V → F} [FiniteDimensional F V] [IsUltrametricDist F] (hb : LatticeVolumeRatio.Good β) : IsNondegenerateSymmetricForm β :=
  ⟨inferInstance, hb.form, fun x y => rfl, hb.nondeg, fun x y => hb.symm x y⟩

section
variable {E : Type} [CommRing E] [Algebra F E] [FiniteDimensional F E] [IsReduced E]

theorem chi_sc (h : LF F q ϖ) (u : Eˣ) {M : Submodule (oF F) E} (hM : Lat (F := F) M) :
    ‖Algebra.norm F (u : E)‖ = ‖ϖ‖ ^ chi q M (sc u M) := by
  obtain ⟨n, e, k, h1, h2⟩ := nf h hM (lat_sc h u hM)
  let g : E ≃ₗ[F] E := LinearEquiv.ofLinear (LinearMap.mulLeft F (u : E)) (LinearMap.mulLeft F ((u⁻¹ : Eˣ) : E))
    (by ext; simp) (by ext; simp)
  have hg : ∀ y, g y ∈ box h e k ↔ y ∈ box h e 0 := by
    intro y
    rw [← h2, ← h1, mem_sc]
    show ((u⁻¹ : Eˣ) : E) * ((u : E) * y) ∈ M ↔ _
    simp
  have h3 := det_box h e k g hg
  rw [h2]
  rw [h1, chi_box]
  simp only [Pi.zero_apply, sub_zero]
  rw [← h3, Algebra.norm_apply]
  rfl

theorem norm_uniformizer_zpow_injective (h : LF F q ϖ) {m n : ℤ} (hmn : ‖ϖ‖ ^ m = ‖ϖ‖ ^ n) : m = n :=
  le_antisymm ((norm_uniformizer_zpow_le_iff h).1 hmn.ge) ((norm_uniformizer_zpow_le_iff h).1 hmn.le)

theorem normValuation_eq_of_norm_eq₂ (h : LF F q ϖ) {t : Eˣ} {m : ℤ} (hm : ‖Algebra.norm F (t : E)‖ = ‖ϖ‖ ^ m) : algebraNormValuation ϖ t = m := by
  have := Classical.epsilon_spec (p := fun m : ℤ => ‖Algebra.norm F (t : E)‖ = ‖ϖ‖ ^ m) ⟨m, hm⟩
  exact norm_uniformizer_zpow_injective h (this.symm.trans hm)

theorem sc_OS_eq_iff_mem_OAu {u : Eˣ} : sc u (IntegralClosureLattice F E) = IntegralClosureLattice F E ↔ u ∈ OAu (F := F) E := by
  constructor
  · intro e
    refine mem_integralUnits.2 ⟨?_, ?_⟩
    · have : (u : E) ∈ sc u (IntegralClosureLattice F E) := by
        rw [mem_sc]; simpa using (integralClosure (oF F) E).one_mem
      rw [e] at this; exact this
    · have : (1 : E) ∈ sc u (IntegralClosureLattice F E) := by rw [e]; exact (integralClosure (oF F) E).one_mem
      rw [mem_sc, mul_one] at this; exact this
  · intro hu
    obtain ⟨h1, h2⟩ := mem_integralUnits.1 hu
    ext y
    rw [mem_sc]
    constructor
    · intro hy
      have := h1.mul hy
      show IsIntegral (oF F) y
      simpa using this
    · intro hy
      exact h2.mul hy

theorem OS_mul_sc_eq_sc_OS_mul (u : Eˣ) (M : Submodule (oF F) E) : IntegralClosureLattice F E * sc u M = sc u (IntegralClosureLattice F E * M) := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun s hs m hm => ?_
    rw [mem_sc, mul_left_comm]
    exact Submodule.mul_mem_mul hs hm
  · have key : ∀ w ∈ IntegralClosureLattice F E * M, (u : E) * w ∈ IntegralClosureLattice F E * sc u M := by
      intro w hw
      refine Submodule.mul_induction_on hw (fun s hs m hm => ?_) (fun x y hx hy => ?_)
      · rw [mul_left_comm]
        refine Submodule.mul_mem_mul hs ?_
        rw [mem_sc]; simpa using hm
      · rw [mul_add]; exact Submodule.add_mem _ hx hy
    intro y hy
    have := key _ hy
    simpa using this

end

section
variable [IsUltrametricDist F] [FiniteDimensional F V] {β : V → V → F} {ψ : AddChar F ℂ}

theorem schwartzBruhat_indicator_lattice {M : Submodule (oF F) V} (hM : Lat (F := F) M) :
    IsSchwartzBruhat₄ (F := F) (fun x : V => if x ∈ M then (1 : ℂ) else 0) :=
  ⟨M, M, hM, hM, le_rfl, fun x m hm => by simp [M.add_mem_iff_left hm], fun x hx => by simp [hx]⟩

theorem four_lin (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hψ : HasUnitConductor₂ ϖ ψ) {ι : Type} (T : Finset ι) (c : ι → ℂ)
    (M : ι → Submodule (oF F) V) (hM : ∀ i ∈ T, Lat (F := F) (M i)) (hs : ∀ i ∈ T, perp β (M i) = M i) :
    IsSchwartzBruhat₄ (F := F) (fun x => ∑ i ∈ T, c i * (if x ∈ M i then 1 else 0)) ∧
      four β ψ (fun x => ∑ i ∈ T, c i * (if x ∈ M i then 1 else 0)) = fun x => ∑ i ∈ T, c i * (if x ∈ M i then 1 else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    have hl : ∃ M₀ : Submodule (oF F) V, Lat (F := F) M₀ := ⟨_, lat_box h (Module.finBasis F V) 0⟩
    obtain ⟨M₀, hM₀⟩ := hl
    have h0 : IsSchwartzBruhat₄ (F := F) (fun x : V => (0 : ℂ) * (if x ∈ M₀ then (1 : ℂ) else 0)) := LatticeVolumeRatio.isSchwartzBruhat_smul 0 (schwartzBruhat_indicator_lattice hM₀)
    simp only [zero_mul] at h0
    simp only [Finset.sum_empty]
    refine ⟨h0, ?_⟩
    ext y
    have := LatticeVolumeRatio.four_smul (β := β) h hb hψ 0 (schwartzBruhat_indicator_lattice hM₀) y
    simpa using this
  | insert i T hi ih =>
    obtain ⟨i1, i2⟩ := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj)) (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have hMi := hM i (Finset.mem_insert_self _ _)
    have hsi := hs i (Finset.mem_insert_self _ _)
    have s1 := LatticeVolumeRatio.isSchwartzBruhat_smul (c i) (schwartzBruhat_indicator_lattice hMi)
    simp only [Finset.sum_insert hi]
    refine ⟨LatticeVolumeRatio.isSchwartzBruhat_add s1 i1 h, ?_⟩
    ext y
    rw [LatticeVolumeRatio.four_add h hb hψ s1 i1, LatticeVolumeRatio.four_smul h hb hψ _ (schwartzBruhat_indicator_lattice hMi), LatticeVolumeRatio.four_self h hb hψ hMi hsi, i2]

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem pow_mem_monogenicOrder₂ (n : ℕ) : X ^ n ∈ MonogenicOrder (F := F) X := Submodule.subset_span ⟨n, rfl⟩

theorem isLattice_monogenicOrder (h : LF F q ϖ) (hadj : Algebra.adjoin F {X} = ⊤) (hint : IsIntegral (oF F) X) : Lat (F := F) (MonogenicOrder (F := F) X) := by
  have hspan : ∀ (R : Type) [CommRing R] [Algebra R A], Subalgebra.toSubmodule (Algebra.adjoin R {X}) = Submodule.span R (Set.range (X ^ · : ℕ → A)) := by
    intro R _ _
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure]
    congr 1
  constructor
  · have := hint.fg_adjoin_singleton
    rw [hspan] at this
    exact this
  · have h1 := hspan F
    rw [hadj, Algebra.top_toSubmodule] at h1
    rw [eq_top_iff, h1]
    refine Submodule.span_mono ?_
    rintro _ ⟨n, rfl⟩
    exact pow_mem_monogenicOrder₂ n

theorem monogenicOrder_mul_mem {Λ : Submodule (oF F) A} (hΛ : ∀ y ∈ Λ, X * y ∈ Λ) {r y : A} (hr : r ∈ MonogenicOrder (F := F) X) (hy : y ∈ Λ) : r * y ∈ Λ := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have := hΛ _ ih
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using this
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Λ.add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Λ.smul_mem c ha

theorem monogenicOrder_le {Λ : Submodule (oF F) A} (hΛ : ∀ y ∈ Λ, X * y ∈ Λ) (h1 : (1 : A) ∈ Λ) : MonogenicOrder (F := F) X ≤ Λ := by
  intro r hr
  simpa using monogenicOrder_mul_mem hΛ hr h1

def b0 (lam : A →ₗ[F] F) : A → A → F := fun x y => lam (x * y)

theorem nondegenerate_of_isSelfDualOrder₂ (h : LF F q ϖ) (hsd : IsSelfDualOrder lam X) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) :
    ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0 := by
  intro y hy
  by_contra hc
  push_neg at hc
  obtain ⟨n, e, k, h1, -⟩ := nf h hR hR
  have hall : ∀ c : F, c • y ∈ MonogenicOrder (F := F) X := by
    intro c
    refine (hsd _).1 fun x _ => ?_
    rw [mul_smul_comm, map_smul, hc]; simp
  have : ∃ i, e.repr y i ≠ 0 := by
    by_contra hc2
    push_neg at hc2
    apply hy
    apply e.repr.injective
    ext i
    simpa using hc2 i
  obtain ⟨i, hi⟩ := this
  obtain ⟨m, hm⟩ := exists_val h hi
  have h2 := hall (ϖ ^ (-m - 1))
  rw [h1] at h2
  have h3 := h2 i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_zpow, hm, ← zpow_add₀ (npos h).ne'] at h3
  simp only [Pi.zero_apply, zpow_zero] at h3
  have h4 : ‖ϖ‖ ^ (-m - 1 + m) = ‖ϖ‖⁻¹ := by
    rw [show -m - 1 + m = -1 by ring, zpow_neg_one]
  rw [h4] at h3
  have := (one_lt_inv₀ (npos h)).2 h.lt
  linarith

theorem good_b0 (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) : LatticeVolumeRatio.Good (b0 lam) where
  add x x' y := by simp [b0, add_mul]
  smul c x y := by simp [b0]
  symm x y := by simp [b0, mul_comm]
  nd y hy := hnd y hy

def LatticeProdDual (lam : A →ₗ[F] F) (Λ : Submodule (oF F) A) : Submodule (oF F) (A × A) := Λ.prod (perp (b0 lam) Λ)

theorem lat_prod (h : LF F q ϖ) {P Q : Submodule (oF F) A} (hP : Lat (F := F) P) (hQ : Lat (F := F) Q) : Lat (F := F) (P.prod Q) := by
  haveI := h.ultra
  refine LatticeVolumeRatio.lat_of_pow h (hP.1.prod hQ.1) fun x => ?_
  obtain ⟨c, hc⟩ := bdd_pt h hP x.1
  obtain ⟨d, hd⟩ := bdd_pt h hQ x.2
  refine ⟨c + d, ?_, ?_⟩
  · show ϖ ^ (c + d) • x.1 ∈ P
    rw [pow_add, mul_comm, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hc (norm_uniformizer_pow_le_one h d)
  · show ϖ ^ (c + d) • x.2 ∈ Q
    rw [pow_add, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hd (norm_uniformizer_pow_le_one h c)

theorem perp_Mp (h : LF F q ϖ) [FiniteDimensional F A] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    {Λ : Submodule (oF F) A} (hΛ : Lat (F := F) Λ) : perp (splitPairing lam) (LatticeProdDual lam Λ) = LatticeProdDual lam Λ := by
  haveI := h.ultra
  have g0 := good_b0 hnd
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  ext ⟨u, v⟩
  rw [LatticeVolumeRatio.mem_perp g1]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · show u ∈ Λ
      rw [← LatticeVolumeRatio.perp_perp h g0 hΛ, LatticeVolumeRatio.mem_perp g0]
      intro x' hx'
      have := hx (0, x') ⟨Λ.zero_mem, hx'⟩
      simpa [splitPairing, b0, mul_comm] using this
    · show v ∈ perp (b0 lam) Λ
      rw [LatticeVolumeRatio.mem_perp g0]
      intro x hx'
      have := hx (x, 0) ⟨hx', Submodule.zero_mem _⟩
      simpa [splitPairing, b0] using this
  · rintro ⟨hu, hv⟩ ⟨x, x'⟩ ⟨hx, hx'⟩
    have hu' : u ∈ Λ := hu
    have hv' : v ∈ perp (b0 lam) Λ := hv
    have e1 := (LatticeVolumeRatio.mem_perp g0).1 hv' x hx
    have e2 := (LatticeVolumeRatio.mem_perp g0).1 hx' u hu'
    simp only [splitPairing, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 e2)

theorem perp_sc (h : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (u : Aˣ) (Λ : Submodule (oF F) A) :
    perp (b0 lam) (sc u Λ) = sc u⁻¹ (perp (b0 lam) Λ) := by
  haveI := h.ultra
  have g0 := good_b0 hnd
  ext y
  rw [LatticeVolumeRatio.mem_perp g0, mem_sc, LatticeVolumeRatio.mem_perp g0, inv_inv]
  constructor
  · intro hy x hx
    have := hy ((u : A) * x) (by rw [mem_sc]; simpa using hx)
    simpa [b0, mul_comm, mul_left_comm] using this
  · intro hy x hx
    have := hy _ hx
    have e : ((u⁻¹ : Aˣ) : A) * x * ((u : A) * y) = x * y := by
      calc _ = (((u⁻¹ : Aˣ) : A) * u) * (x * y) := by ring
        _ = _ := by simp
    simp only [b0] at this ⊢
    rwa [e] at this

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem chi_neg (M N : Submodule (oF F) A) : chi q M N = - chi q N M := by unfold chi; ring

def LL (F : Type) [NormedField F] {A : Type} [CommRing A] [Algebra F A] (X : A) : Set (Submodule (oF F) A) :=
  {Λ | Lat (F := F) Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ IntegralClosureLattice F A * Λ = IntegralClosureLattice F A}

def IntegralStableOverlattices (X : A) (lam : A →ₗ[F] F) (c : A) : Set (Submodule (oF F) A) :=
  {Λ | MonogenicOrder (F := F) X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1}

theorem sc_X {Λ : Submodule (oF F) A} (hX : ∀ y ∈ Λ, X * y ∈ Λ) (u : Aˣ) : ∀ y ∈ sc u Λ, X * y ∈ sc u Λ := by
  intro y hy
  rw [mem_sc] at hy ⊢
  rw [mul_left_comm]; exact hX _ hy

section
variable [FiniteDimensional F A] [IsReduced A]

theorem finite_auxLattices (h : LF F q ϖ) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) : (LL F X).Finite := by
  have hO := isLattice_integralClosureLattice (E := A) h
  obtain ⟨k, hk⟩ := bdd h hR hO.1
  refine (fin_between h (lat_sc h (pu h A k) hO) hO).subset ?_
  rintro Λ ⟨hL, hX, hS⟩
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul] at hy
    rw [← hS] at hy
    have key : ∀ w ∈ IntegralClosureLattice F A * Λ, ϖ ^ k • w ∈ Λ := by
      intro w hw
      refine Submodule.mul_induction_on hw (fun s hs m hm => ?_) (fun x y hx hy => ?_)
      · rw [← smul_mul_assoc]; exact monogenicOrder_mul_mem hX (hk s hs) hm
      · rw [smul_add]; exact Λ.add_mem hx hy
    have := key _ hy
    rwa [smul_inv_smul₀ (pow_ne_zero _ h.ne)] at this
  · intro m hm
    rw [← hS]
    have := Submodule.mul_mem_mul (show (1 : A) ∈ IntegralClosureLattice F A from (integralClosure (oF F) A).one_mem) hm
    simpa using this

theorem auxLattices_unit_scale {u : Aˣ} (hu : u ∈ OAu (F := F) A) (h : LF F q ϖ) {Λ : Submodule (oF F) A} (hΛ : Λ ∈ LL F X) : sc u Λ ∈ LL F X := by
  obtain ⟨hL, hX, hS⟩ := hΛ
  exact ⟨lat_sc h u hL, sc_X hX u, by rw [OS_mul_sc_eq_sc_OS_mul, hS, sc_OS_eq_iff_mem_OAu.2 hu]⟩

theorem character_integralUnits (h : LF F q ϖ) {u : Aˣ} (hu : u ∈ OAu (F := F) A) {M : Submodule (oF F) A} (hM : Lat (F := F) M) :
    chi q M (sc u M) = 0 := by
  have h1 := chi_sc h u (isLattice_integralClosureLattice (E := A) h)
  rw [sc_OS_eq_iff_mem_OAu.2 hu, chi_self] at h1
  have h2 := chi_sc h u hM
  exact norm_uniformizer_zpow_injective h (h2.symm.trans h1)

theorem le_sc_inv_RX_of_mem_GS (hsd : IsSelfDualOrder lam X) {c : Aˣ} {Λ : Submodule (oF F) A} (hΛ : Λ ∈ IntegralStableOverlattices X lam (c : A)) : Λ ≤ sc c⁻¹ (MonogenicOrder (F := F) X) := by
  obtain ⟨hR, hX, hc⟩ := hΛ
  intro y hy
  rw [mem_sc, inv_inv]
  refine (hsd _).1 fun x hx => ?_
  have := hc _ (monogenicOrder_mul_mem hX hx hy)
  rwa [mul_left_comm]

theorem lat_of_mem_integralStableOverlattices (h : LF F q ϖ) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (hsd : IsSelfDualOrder lam X) {c : Aˣ} {Λ : Submodule (oF F) A}
    (hΛ : Λ ∈ IntegralStableOverlattices X lam (c : A)) : Lat (F := F) Λ := by
  haveI := h.ultra
  exact LatticeVolumeRatio.lat_mono hR hΛ.1 (LatticeVolumeRatio.fg_of_le h (lat_sc h c⁻¹ hR).1 (le_sc_inv_RX_of_mem_GS hsd hΛ))

theorem finite_integralStableOverlattices (h : LF F q ϖ) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (hsd : IsSelfDualOrder lam X) (c : Aˣ) : (IntegralStableOverlattices X lam (c : A)).Finite :=
  (fin_between h hR (lat_sc h c⁻¹ hR)).subset fun Λ hΛ => ⟨hΛ.1, le_sc_inv_RX_of_mem_GS hsd hΛ⟩

theorem gl_part (h : LF F q ϖ) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (hsd : IsSelfDualOrder lam X) {ψ : AddChar F ℂ} (hψ : HasUnitConductor₂ ϖ ψ) :
    ∃ Φ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Φ ∧ IsIntegralUnitInvariant (F := F) Φ ∧ four (splitPairing lam) ψ Φ = Φ ∧ ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = LinearLatticeCount q lam X c := by
  haveI := h.ultra
  have hnd := nondegenerate_of_isSelfDualOrder₂ h hsd hR
  have g0 := good_b0 hnd
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  let T : Finset (Submodule (oF F) A) := (finite_auxLattices h hR).toFinset
  have hT : ∀ Λ, Λ ∈ T ↔ Λ ∈ LL F X := fun Λ => Set.Finite.mem_toFinset _
  let sg : Submodule (oF F) A → ℂ := fun Λ => (-1 : ℂ) ^ (chi q Λ (MonogenicOrder (F := F) X))
  have hlatP : ∀ Λ, Lat (F := F) Λ → Lat (F := F) (LatticeProdDual lam Λ) := fun Λ hΛ => lat_prod h hΛ (LatticeVolumeRatio.lat_perp h g0 hΛ)
  obtain ⟨hS, hF⟩ := four_lin (ψ := ψ) h g1 hψ T sg (LatticeProdDual lam) (fun Λ hΛ => hlatP Λ ((hT Λ).1 hΛ).1)
    (fun Λ hΛ => perp_Mp h hnd ((hT Λ).1 hΛ).1)
  refine ⟨_, hS, ?_, hF, ?_⟩
  · intro t ht x y
    refine Finset.sum_bij' (fun Λ _ => sc t⁻¹ Λ) (fun Λ _ => sc t Λ) ?_ ?_ ?_ ?_ ?_
    · intro Λ hΛ
      exact (hT _).2 (auxLattices_unit_scale (Subgroup.inv_mem _ ht) h ((hT _).1 hΛ))
    · intro Λ hΛ
      exact (hT _).2 (auxLattices_unit_scale ht h ((hT _).1 hΛ))
    · intro Λ _; exact sc_sc_inv t Λ
    · intro Λ _; exact sc_inv_sc t Λ
    · intro Λ hΛ
      have hL := ((hT _).1 hΛ).1
      have e1 : chi q (sc t⁻¹ Λ) (MonogenicOrder (F := F) X) = chi q Λ (MonogenicOrder (F := F) X) := by
        have a1 := chi_add h (lat_sc h t⁻¹ hL) hL hR
        have a2 := character_integralUnits h (Subgroup.inv_mem _ ht) hL
        rw [chi_neg, a2] at a1
        simpa using a1.symm
      have e2 : ((t : A) * x, ((t⁻¹ : Aˣ) : A) * y) ∈ LatticeProdDual lam Λ ↔ (x, y) ∈ LatticeProdDual lam (sc t⁻¹ Λ) := by
        simp only [LatticeProdDual, Submodule.mem_prod, perp_sc h hnd, mem_sc, inv_inv]
      simp only [sg, e1, e2]
  · intro c
    have hGf := finite_integralStableOverlattices h hR hsd c
    let S : Finset (Submodule (oF F) A) := hGf.toFinset
    have hSm : ∀ Λ, Λ ∈ S ↔ Λ ∈ IntegralStableOverlattices X lam (c : A) := fun Λ => Set.Finite.mem_toFinset _
    let ot : Aˣ ⧸ OAu (F := F) A → Aˣ := fun τ => Quotient.out (s := QuotientGroup.leftRel _) τ
    have hot : ∀ τ : Aˣ ⧸ OAu (F := F) A, ((ot τ : Aˣ) : Aˣ ⧸ OAu (F := F) A) = τ := fun τ => QuotientGroup.out_eq' τ
    have hmem : ∀ (t : Aˣ) (L : Submodule (oF F) A), (((t : A), (c : A) * ((t⁻¹ : Aˣ) : A)) ∈ LatticeProdDual lam L) ↔
        ((t : A) ∈ L ∧ (c : A) * ((t⁻¹ : Aˣ) : A) ∈ perp (b0 lam) L) := fun t L => Iff.rfl
    have exists_place_above₆ := fib_sum (Q := Aˣ ⧸ OAu (F := F) A) S T (fun τ Λ => sc (ot τ) Λ)
      (fun τ Λ => (-1 : ℂ) ^ algebraNormValuation ϖ (ot τ) * sg Λ) (fun Λ => (((-1 : ℤ) ^ len q Λ (MonogenicOrder (F := F) X) : ℤ) : ℂ))
      (fun τ Λ => (((ot τ : Aˣ) : A), (c : A) * (((ot τ)⁻¹ : Aˣ) : A)) ∈ LatticeProdDual lam Λ) ?_ ?_ ?_ ?_
    · unfold GeneralLinearOrbitalIntegral LinearLatticeCount
      have e1 : ∀ τ : Aˣ ⧸ OAu (F := F) A, (-1 : ℂ) ^ algebraNormValuation ϖ (Quotient.out (s := QuotientGroup.leftRel _) τ) *
          (∑ Λ ∈ T, sg Λ * (if ((((Quotient.out (s := QuotientGroup.leftRel _) τ : Aˣ) : A),
            (c : A) * (((Quotient.out (s := QuotientGroup.leftRel _) τ)⁻¹ : Aˣ) : A)) ∈ LatticeProdDual lam Λ) then 1 else 0)) =
          ∑ Λ ∈ T, if (((ot τ : Aˣ) : A), (c : A) * (((ot τ)⁻¹ : Aˣ) : A)) ∈ LatticeProdDual lam Λ then (-1 : ℂ) ^ algebraNormValuation ϖ (ot τ) * sg Λ else 0 := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Λ _ => ?_
        simp only [ot]
        split_ifs <;> simp
      simp only [e1]
      have e3 : (∑ᶠ Λ ∈ {Λ : Submodule (oF F) A | MonogenicOrder (F := F) X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam ((c : A) * y)‖ ≤ 1},
          (-1 : ℤ) ^ len q Λ (MonogenicOrder (F := F) X)) = ∑ x ∈ S, (-1 : ℤ) ^ len q x (MonogenicOrder (F := F) X) :=
        finsum_mem_eq_finite_toFinset_sum _ hGf
      rw [exists_place_above₆, e3, Int.cast_sum]
    ·
      intro Λ' hΛ'
      have hG := (hSm _).1 hΛ'
      have hL := lat_of_mem_integralStableOverlattices h hR hsd hG
      obtain ⟨t₀, ht₀⟩ := fractionalIdeal_principal₂ h hL
      have key : ∀ τ, sc (ot τ) Λ' ∈ T ↔ τ = ((t₀⁻¹ : Aˣ) : Aˣ ⧸ OAu (F := F) A) := by
        intro τ
        rw [hT]
        constructor
        · rintro ⟨-, -, e⟩
          rw [OS_mul_sc_eq_sc_OS_mul, ht₀, ← sc_mul, sc_OS_eq_iff_mem_OAu] at e
          rw [← hot τ]
          refine QuotientGroup.eq.2 ?_
          have := Subgroup.inv_mem _ e
          rwa [mul_inv_rev, mul_comm] at this
        · intro e
          refine ⟨lat_sc h _ hL, sc_X hG.2.1 _, ?_⟩
          rw [OS_mul_sc_eq_sc_OS_mul, ht₀, ← sc_mul, sc_OS_eq_iff_mem_OAu]
          rw [← hot τ] at e
          have := Subgroup.inv_mem _ (QuotientGroup.eq.1 e)
          rwa [mul_inv_rev, inv_inv, inv_inv, mul_comm] at this
      exact ⟨_, (key _).2 rfl, fun τ hτ => (key τ).1 hτ⟩
    · intro τ L hL hC
      have hLL := (hT _).1 hL
      obtain ⟨c1, c2⟩ := (hmem _ _).1 hC
      refine ⟨sc (ot τ)⁻¹ L, (hSm _).2 ?_, sc_sc_inv _ _⟩
      have hX := sc_X hLL.2.1 (ot τ)⁻¹
      refine ⟨monogenicOrder_le hX ?_, hX, ?_⟩
      · rw [mem_sc, inv_inv, mul_one]; exact c1
      · intro y hy
        rw [mem_sc, inv_inv] at hy
        have := (LatticeVolumeRatio.mem_perp g0).1 c2 _ hy
        simp only [b0] at this
        have e : ((ot τ : Aˣ) : A) * y * ((c : A) * (((ot τ)⁻¹ : Aˣ) : A)) = (c : A) * y := by
          calc _ = (((ot τ : Aˣ) : A) * (((ot τ)⁻¹ : Aˣ) : A)) * ((c : A) * y) := by ring
            _ = _ := by simp
        rwa [e] at this
    · intro τ x hx hxT
      have hG := (hSm _).1 hx
      have hL := lat_of_mem_integralStableOverlattices h hR hsd hG
      refine ⟨(hmem _ _).2 ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sc]
        simpa using hG.1 (pow_mem_monogenicOrder₂ 0)
      · rw [perp_sc h hnd, mem_sc, inv_inv]
        have e : ((ot τ : Aˣ) : A) * ((c : A) * (((ot τ)⁻¹ : Aˣ) : A)) = (c : A) := by
          calc _ = (((ot τ : Aˣ) : A) * (((ot τ)⁻¹ : Aˣ) : A)) * (c : A) := by ring
            _ = _ := by simp
        rw [e, LatticeVolumeRatio.mem_perp g0]
        intro y hy
        have := hG.2.2 y hy
        simpa [b0, mul_comm] using this
      · have v : algebraNormValuation ϖ (ot τ) = chi q x (sc (ot τ) x) := normValuation_eq_of_norm_eq₂ h (chi_sc h _ hL)
        have a1 := chi_add h (lat_sc h (ot τ) hL) hL hR
        have a2 := chi_neg (q := q) (sc (ot τ) x) x
        have a3 := chi_le h hL hR hG.1
        have a4 : chi q x (sc (ot τ) x) + chi q (sc (ot τ) x) (MonogenicOrder (F := F) X) = (len q x (MonogenicOrder (F := F) X) : ℤ) := by
          have : (len q x (MonogenicOrder (F := F) X) : ℤ) = Nat.log q (ix x (MonogenicOrder (F := F) X)) := rfl
          omega
        simp only [sg]
        rw [v, ← zpow_add₀ (by norm_num), a4, zpow_natCast]
        push_cast
        rfl
    · intro τ x _ y _ hxy
      have := congrArg (sc (ot τ)⁻¹) hxy
      simpa only [sc_inv_sc] using this

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {E : Type} [CommRing E] [Algebra F E]

theorem fin_factor {α β γ : Type} (s : Set α) (f : α → β) (g : α → γ) (hs : (g '' s).Finite)
    (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) : (f '' s).Finite := by
  haveI := hs.to_subtype
  have hex : ∀ c : g '' s, ∃ x ∈ s, g x = c := fun c => c.2
  choose pick hp hp' using hex
  refine (Set.finite_range (fun c => f (pick c))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨g x, x, hx, rfl⟩, hg _ (hp _) _ hx (hp' _)⟩

section
variable [FiniteDimensional F E] [IsReduced E]

abbrev UniformizerPowerIdeal (h : LF F q ϖ) (E : Type) [CommRing E] [Algebra F E] (k : ℕ) : Submodule (oF F) E := sc (pu h E k) (IntegralClosureLattice F E)

theorem mem_uniformizerPowerIdeal (h : LF F q ϖ) {k : ℕ} {y : E} : y ∈ UniformizerPowerIdeal h E k ↔ ∃ w ∈ IntegralClosureLattice F E, y = ϖ ^ k • w := by
  rw [mem_sc, inv_pu_mul_eq_inv_pow_smul]
  constructor
  · intro hy
    exact ⟨_, hy, (smul_inv_smul₀ (pow_ne_zero _ h.ne) y).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [inv_smul_smul₀ (pow_ne_zero _ h.ne)]

theorem mul_mem_II_add (h : LF F q ϖ) {k l : ℕ} {x y : E} (hx : x ∈ UniformizerPowerIdeal h E k) (hy : y ∈ UniformizerPowerIdeal h E l) : x * y ∈ UniformizerPowerIdeal h E (k + l) := by
  obtain ⟨u, hu, rfl⟩ := (mem_uniformizerPowerIdeal h).1 hx
  obtain ⟨v, hv, rfl⟩ := (mem_uniformizerPowerIdeal h).1 hy
  refine (mem_uniformizerPowerIdeal h).2 ⟨u * v, (integralClosure (oF F) E).mul_mem hu hv, ?_⟩
  rw [smul_mul_smul_comm, pow_add]

theorem uniformizerPowerIdeal_anti (h : LF F q ϖ) {k l : ℕ} (hkl : k ≤ l) : UniformizerPowerIdeal h E l ≤ UniformizerPowerIdeal h E k := by
  intro y hy
  obtain ⟨w, hw, rfl⟩ := (mem_uniformizerPowerIdeal h).1 hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  refine (mem_uniformizerPowerIdeal h).2 ⟨ϖ ^ d • w, smul_mem_lattice_of_norm_le_one h hw (norm_uniformizer_pow_le_one h d), ?_⟩
  rw [pow_add, mul_smul]

theorem mul_mem_II_of_mem_OS (h : LF F q ϖ) {k : ℕ} {x y : E} (hx : x ∈ IntegralClosureLattice F E) (hy : y ∈ UniformizerPowerIdeal h E k) : x * y ∈ UniformizerPowerIdeal h E k := by
  obtain ⟨v, hv, rfl⟩ := (mem_uniformizerPowerIdeal h).1 hy
  exact (mem_uniformizerPowerIdeal h).2 ⟨x * v, (integralClosure (oF F) E).mul_mem hx hv, by rw [mul_smul_comm]⟩

theorem mem_II_iff_norm_repr_le (h : LF F q ϖ) {ι : Type} (e : Module.Basis ι F E) (he : IntegralClosureLattice F E = box h e 0) (k : ℕ) (y : E) :
    y ∈ UniformizerPowerIdeal h E k ↔ ∀ i, ‖e.repr y i‖ ≤ ‖ϖ‖ ^ k := by
  rw [mem_sc, inv_pu_mul_eq_inv_pow_smul, he, mem_box]
  refine forall_congr' fun i => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Pi.zero_apply, zpow_zero,
    inv_mul_le_iff₀ (pow_pos (npos h) _), mul_one]

theorem hensel (h : LF F q ϖ) {w : E} (hw : w ∈ IntegralClosureLattice F E) : ∃ y ∈ IntegralClosureLattice F E, y ^ 2 + y = ϖ • w := by
  have hO := isLattice_integralClosureLattice (E := E) h
  haveI : ProperSpace F := h.proper
  obtain ⟨n₀, e, k, he, -⟩ := nf h hO hO
  have h0 := npos h
  let y : ℕ → E := fun n => Nat.rec 0 (fun _ p => ϖ • w - p ^ 2) n
  have hy0 : y 0 = 0 := rfl
  have hys : ∀ n, y (n + 1) = ϖ • w - y n ^ 2 := fun n => rfl
  have hw1 : ϖ • w ∈ UniformizerPowerIdeal h E 1 := (mem_uniformizerPowerIdeal h).2 ⟨w, hw, by simp⟩
  have P1 : ∀ n, y n ∈ UniformizerPowerIdeal h E 1 := by
    intro n
    induction n with
    | zero => rw [hy0]; exact Submodule.zero_mem _
    | succ n ih =>
      rw [hys]
      refine Submodule.sub_mem _ hw1 ?_
      rw [sq]
      exact uniformizerPowerIdeal_anti h (by omega) (mul_mem_II_add h ih ih)
  have P2 : ∀ n, y (n + 1) - y n ∈ UniformizerPowerIdeal h E (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hys 0, hy0] using hw1
    | succ n ih =>
      have : y (n + 1 + 1) - y (n + 1) = (y (n + 1) - y n) * (-(y (n + 1) + y n)) := by
        rw [hys (n + 1), hys n]; ring
      rw [this]
      exact mul_mem_II_add h ih (Submodule.neg_mem _ (Submodule.add_mem _ (P1 (n + 1)) (P1 n)))
  have P3 : ∀ n d, y (n + d) - y n ∈ UniformizerPowerIdeal h E n := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      have : y (n + (d + 1)) - y n = (y (n + d + 1) - y (n + d)) + (y (n + d) - y n) := by
        rw [← add_assoc]; ring
      rw [this]
      exact Submodule.add_mem _ (uniformizerPowerIdeal_anti h (by omega) (P2 _)) ih
  have hc : ∀ i, ∃ l : F, Filter.Tendsto (fun n => e.repr (y n) i) Filter.atTop (nhds l) := by
    intro i
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ‖ϖ‖ 1 h.lt fun n => ?_)
    have := (mem_II_iff_norm_repr_le h e he n _).1 (uniformizerPowerIdeal_anti h (by omega) (P2 n)) i
    rw [dist_eq_norm, one_mul, norm_sub_rev, ← Finsupp.sub_apply, ← map_sub]
    exact this
  choose l hl using hc
  let Y : E := ∑ i, l i • e i
  have hY : ∀ i, e.repr Y i = l i := by
    intro i
    have := e.repr_sum_self l
    simp only [Y]
    exact congrFun this i
  have hlim : ∀ n, Y - y n ∈ UniformizerPowerIdeal h E n := by
    intro n
    refine (mem_II_iff_norm_repr_le h e he n _).2 fun i => ?_
    rw [map_sub, Finsupp.sub_apply, hY]
    have ht : Filter.Tendsto (fun m => ‖e.repr (y m) i - e.repr (y n) i‖) Filter.atTop (nhds ‖l i - e.repr (y n) i‖) :=
      ((hl i).sub_const _).norm
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := (mem_II_iff_norm_repr_le h e he n _).1 (P3 n d) i
    rwa [map_sub, Finsupp.sub_apply] at this
  have hYO : Y ∈ IntegralClosureLattice F E := by
    have := hlim 0
    rw [hy0, sub_zero] at this
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul] at this
    simpa using this
  have hynO : ∀ n, y n ∈ IntegralClosureLattice F E := by
    intro n
    have := uniformizerPowerIdeal_anti h (Nat.zero_le 1) (P1 n)
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul] at this
    simpa using this
  refine ⟨Y, hYO, ?_⟩
  have hd : ∀ n, Y ^ 2 + Y - ϖ • w ∈ UniformizerPowerIdeal h E n := by
    intro n
    have : Y ^ 2 + Y - ϖ • w = (Y + y n) * (Y - y n) + (Y - y (n + 1)) := by rw [hys]; ring
    rw [this]
    exact Submodule.add_mem _ (mul_mem_II_of_mem_OS h ((integralClosure (oF F) E).add_mem hYO (hynO n)) (hlim n))
      (uniformizerPowerIdeal_anti h (Nat.le_succ n) (hlim (n + 1)))
  have hz : Y ^ 2 + Y - ϖ • w = 0 := by
    apply e.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply, ← norm_le_zero_iff]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) h.lt
    exact ge_of_tendsto' ht fun n => (mem_II_iff_norm_repr_le h e he n _).1 (hd n) i
  exact sub_eq_zero.1 hz

theorem one_add_unit (h : LF F q ϖ) {z : E} (hz : z ∈ IntegralClosureLattice F E) : IsUnit (1 + ϖ • z : E) := by
  haveI := integers_isDiscreteValuationRing₄ h
  let S := integralClosure (oF F) E
  have hzS : ϖ • z ∈ S := smul_mem_lattice_of_norm_le_one h hz h.lt.le
  let x : S := 1 + ⟨ϖ • z, hzS⟩
  have hx : IsUnit x := by
    by_contra hc
    obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits hc
    have hm : (I.comap (algebraMap (oF F) S)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
    have h2 : pi' h ∈ I.comap (algebraMap (oF F) S) := by
      rw [IsLocalRing.eq_maximalIdeal hm]
      exact (IsLocalRing.mem_maximalIdeal _).2 (pi_irr h).not_isUnit
    have h3 : (⟨ϖ • z, hzS⟩ : S) ∈ I := by
      have : (⟨ϖ • z, hzS⟩ : S) = algebraMap (oF F) S (pi' h) * ⟨z, hz⟩ := by
        apply Subtype.ext
        show ϖ • z = algebraMap (oF F) E (pi' h) * z
        rw [← Algebra.smul_def]; rfl
      rw [this]
      exact I.mul_mem_right _ h2
    have h4 : (1 : S) ∈ I := by
      have := I.sub_mem hxI h3
      simpa [x] using this
    exact hI.ne_top ((Ideal.eq_top_iff_one I).2 h4)
  exact hx.map S.val

theorem near_sq (h : LF F q ϖ) : ∃ n : ℕ, ∀ z ∈ IntegralClosureLattice F E, ∃ s : Eˣ, (s : E) ^ 2 = 1 + ϖ ^ n • z := by
  haveI := h.ch
  haveI := h.ultra
  have h4 : (4 : F) ≠ 0 := by norm_num
  obtain ⟨m, hm⟩ := exists_val h h4
  have hle : ‖(4 : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ h).1 (by
    have : (4 : F) = ((4 : ℕ) : F) := by norm_num
    rw [this]; exact natCast_mem _ 4)
  have hm0 : 0 ≤ m := by
    have : ‖ϖ‖ ^ m ≤ ‖ϖ‖ ^ (0 : ℤ) := by simpa [hm] using hle
    exact (norm_uniformizer_zpow_le_iff h).1 this
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  refine ⟨M + 1, fun z hz => ?_⟩
  let c : F := ϖ ^ M / 4
  have hc : ‖c‖ ≤ 1 := by
    simp only [c, norm_div, norm_pow]
    rw [hm, zpow_natCast, div_self (pow_pos (npos h) _).ne']
  obtain ⟨y, hy, e⟩ := hensel h (smul_mem_lattice_of_norm_le_one h hz hc)
  have hs : (1 + 2 * y) ^ 2 = 1 + ϖ ^ (M + 1) • z := by
    have : ϖ ^ (M + 1) • z = 4 * (ϖ • c • z) := by
      have e4 : (4 : E) = (4 : F) • (1 : E) := by
        rw [Algebra.smul_def, mul_one, map_ofNat]
      rw [e4, smul_mul_assoc, one_mul, smul_smul, smul_smul]
      congr 1
      simp only [c]; field_simp; ring
    rw [this, ← e]; ring
  have hu : IsUnit ((1 + 2 * y) ^ 2) := by
    rw [hs, pow_succ', mul_smul]
    exact one_add_unit h (smul_mem_lattice_of_norm_le_one h hz (norm_uniformizer_pow_le_one h M))
  have hu' : IsUnit (1 + 2 * y) := by
    rw [sq] at hu
    exact isUnit_of_mul_isUnit_left hu
  exact ⟨hu'.unit, by simpa using hs⟩

abbrev UnitSquares (E : Type) [CommRing E] : Subgroup Eˣ := (powMonoidHom 2 : Eˣ →* Eˣ).range

theorem finite_integralUnits_mod_squares (h : LF F q ϖ) : ((fun u : Eˣ => (u : Eˣ ⧸ UnitSquares E)) '' (OAu (F := F) E : Set Eˣ)).Finite := by
  obtain ⟨n, hn⟩ := near_sq (E := E) h
  have hO := isLattice_integralClosureLattice (E := E) h
  have hI := lat_sc h (pu h E n) hO
  haveI : Finite (IntegralClosureLattice F E ⧸ (UniformizerPowerIdeal h E n).comap (IntegralClosureLattice F E).subtype) := Nat.finite_of_card_ne_zero (latticeIndex_pos₃ h hO hI).ne'
  let g : Eˣ → (IntegralClosureLattice F E ⧸ (UniformizerPowerIdeal h E n).comap (IntegralClosureLattice F E).subtype) :=
    fun u => if hu : (u : E) ∈ IntegralClosureLattice F E then Submodule.Quotient.mk ⟨u, hu⟩ else 0
  refine fin_factor _ _ g (Set.toFinite _) ?_
  intro x hx y hy hxy
  obtain ⟨x1, x2⟩ := mem_integralUnits.1 hx
  obtain ⟨y1, y2⟩ := mem_integralUnits.1 hy
  have hxO : (x : E) ∈ IntegralClosureLattice F E := x1
  have hyO : (y : E) ∈ IntegralClosureLattice F E := y1
  simp only [g, dif_pos hxO, dif_pos hyO] at hxy
  have hd : (x : E) - y ∈ UniformizerPowerIdeal h E n := by
    have := (Submodule.Quotient.eq _).1 hxy
    exact this
  have hd2 : ((y⁻¹ : Eˣ) : E) * ((x : E) - y) ∈ UniformizerPowerIdeal h E n := mul_mem_II_of_mem_OS h y2 hd
  obtain ⟨z, hz, e⟩ := (mem_uniformizerPowerIdeal h).1 hd2
  obtain ⟨s, hs⟩ := hn z hz
  have e2 : ((s ^ 2 : Eˣ) : E) = ((y⁻¹ * x : Eˣ) : E) := by
    rw [Units.val_pow_eq_pow_val, hs, ← e]
    simp [mul_sub]
  have e3 : s ^ 2 = y⁻¹ * x := Units.ext e2
  show (x : Eˣ ⧸ UnitSquares E) = y
  refine (QuotientGroup.eq.2 ⟨s⁻¹, ?_⟩)
  show (s⁻¹) ^ 2 = x⁻¹ * y
  rw [inv_pow, e3]; simp [mul_comm]

theorem fin_Sq (h : LF F q ϖ) : Finite (Eˣ ⧸ UnitSquares E) := by
  haveI := fin_sq (E := E) h
  let r : (Eˣ ⧸ WW F E) → Eˣ := fun κ => Quotient.out (s := QuotientGroup.leftRel _) κ
  have hfin := (Set.finite_univ (α := Eˣ ⧸ WW F E)).image2 (fun κ x => ((r κ : Eˣ) : Eˣ ⧸ UnitSquares E) * x) (finite_integralUnits_mod_squares (E := E) h)
  refine Set.finite_univ_iff.1 (hfin.subset fun v _ => ?_)
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
  have h1 : ((r (v : Eˣ ⧸ WW F E) : Eˣ) : Eˣ ⧸ WW F E) = v := QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.1 h1
  obtain ⟨u, hu, s, ⟨s', rfl⟩, e⟩ := Subgroup.mem_sup.1 h2
  refine ⟨(v : Eˣ ⧸ WW F E), trivial, (u : Eˣ ⧸ UnitSquares E), ⟨u, hu, rfl⟩, ?_⟩
  show ((r (v : Eˣ ⧸ WW F E) : Eˣ) : Eˣ ⧸ UnitSquares E) * (u : Eˣ ⧸ UnitSquares E) = v
  rw [← QuotientGroup.mk_mul]
  refine QuotientGroup.eq.2 ⟨s', ?_⟩
  show s' ^ 2 = (r (v : Eˣ ⧸ WW F E) * u)⁻¹ * v
  have e2 : (powMonoidHom 2 : Eˣ →* Eˣ) s' = s' ^ 2 := rfl
  rw [e2] at e
  rw [mul_inv_rev, mul_assoc, ← e]
  simp

end

section
variable {a b : F} {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A] [IsReduced A]

def QuadraticUnitNorm (a b : F) (A : Type) [CommRing A] [Algebra F A] : (QuadraticBaseChange₂ a b A)ˣ →* Aˣ :=
  Units.map (QuadraticAlgebra.norm : QuadraticBaseChange₂ a b A →* A)

theorem H_part (h : LF F q ϖ) : ∃ H : Finset Aˣ, ∀ c : Aˣ, ∃! u ∈ H, ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (c : A) = u * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
  haveI := fin_Sq (E := A) h
  let G : Subgroup Aˣ := (QuadraticUnitNorm a b A).range
  have hle : UnitSquares A ≤ G := by
    rintro _ ⟨x, rfl⟩
    let ι : Aˣ →* (QuadraticBaseChange₂ a b A)ˣ := Units.map (algebraMap A (QuadraticBaseChange₂ a b A)).toMonoidHom
    refine ⟨ι x, Units.ext ?_⟩
    simp [QuadraticUnitNorm, ι, QuadraticAlgebra.norm_algebraMap]
  haveI : Finite (Aˣ ⧸ G) :=
    Finite.of_surjective (QuotientGroup.map _ _ (MonoidHom.id _) (by simpa using hle)) (by
      intro x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨x, rfl⟩)
  haveI := Fintype.ofFinite (Aˣ ⧸ G)
  let r : (Aˣ ⧸ G) → Aˣ := fun κ => Quotient.out (s := QuotientGroup.leftRel _) κ
  have hr : ∀ κ, ((r κ : Aˣ) : Aˣ ⧸ G) = κ := fun κ => QuotientGroup.out_eq' κ
  refine ⟨Finset.univ.image r, fun c => ⟨r c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩⟩
  · obtain ⟨w, hw⟩ := QuotientGroup.eq.1 (hr (c : Aˣ ⧸ G))
    refine ⟨w, ?_⟩
    have : (c : Aˣ) = r c * QuadraticUnitNorm a b A w := by rw [hw]; simp
    have h2 := congrArg Units.val this
    simpa [QuadraticUnitNorm] using h2
  · rintro u ⟨hu, w, hw⟩
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hu
    have : (c : Aˣ) = r κ * QuadraticUnitNorm a b A w := Units.ext (by simpa [QuadraticUnitNorm] using hw)
    have h2 : (c : Aˣ ⧸ G) = κ := by
      rw [this, QuotientGroup.mk_mul, hr, (QuotientGroup.eq_one_iff _).2 (⟨w, rfl⟩ : QuadraticUnitNorm a b A w ∈ G)]
      exact mul_one κ
    rw [h2]

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}

theorem norm_sub_le_max_norm₈ [IsUltrametricDist F] (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem disc_unit (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) : ‖b ^ 2 + 4 * a‖ = 1 := by
  haveI := h.ultra
  haveI := h.ch
  obtain ⟨ha, hb, hp⟩ := hq
  have h4 : ‖(4 : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ h).1 (by
    have : (4 : F) = ((4 : ℕ) : F) := by norm_num
    rw [this]; exact natCast_mem _ 4)
  have h2 : ‖(2 : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ h).1 (by
    have : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [this]; exact natCast_mem _ 2)
  have hle : ‖b ^ 2 + 4 * a‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ h).1 (add_mem (pow_mem ((mem_integers_iff_norm_le_one₁₈ h).2 hb) 2) (mul_mem ((mem_integers_iff_norm_le_one₁₈ h).2 h4) ((mem_integers_iff_norm_le_one₁₈ h).2 ha)))
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  by_cases c2 : ‖(2 : F)‖ = 1
  · have h2n : (2 : F) ≠ 0 := by norm_num
    have := hp (b / 2) (by rw [norm_div, c2]; simpa using hb)
    have e : (b / 2) ^ 2 - b * (b / 2) - a = -(b ^ 2 + 4 * a) / 4 := by field_simp; ring
    rw [e, norm_div, norm_neg] at this
    have h44 : ‖(4 : F)‖ = 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, norm_mul, c2]; simp
    rw [h44] at this
    simp at this
    linarith
  · have l2 : ‖(2 : F)‖ < 1 := lt_of_le_of_ne h2 c2
    have hbl : ‖b‖ < 1 := by
      by_contra hc
      have hb1 : ‖b‖ = 1 := le_antisymm hb (not_lt.1 hc)
      have : ‖4 * a‖ < 1 := by
        rw [norm_mul, show (4 : F) = 2 * 2 by norm_num, norm_mul]
        nlinarith [norm_nonneg (2 : F), norm_nonneg a]
      have e : b ^ 2 = (b ^ 2 + 4 * a) - 4 * a := by ring
      have : ‖b ^ 2‖ < 1 := by
        rw [e]
        refine lt_of_le_of_lt (norm_sub_le_max_norm₈ _ _) (max_lt hlt this)
      rw [norm_pow, hb1] at this
      simp at this
    obtain ⟨s, hs, hi, hd, hc⟩ := h.card
    have hsq : ∀ x y : F, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x ^ 2 - y ^ 2‖ < 1 → ‖x - y‖ < 1 := by
      intro x y hx hy hlt2
      have e : (x - y) ^ 2 = (x ^ 2 - y ^ 2) - 2 * y * (x - y) := by ring
      have hxy : ‖x - y‖ ≤ 1 := (norm_sub_le_max_norm₈ _ _).trans (max_le hx hy)
      have : ‖(x - y) ^ 2‖ < 1 := by
        rw [e]
        refine lt_of_le_of_lt (norm_sub_le_max_norm₈ _ _) (max_lt hlt2 ?_)
        rw [norm_mul, norm_mul]
        nlinarith [norm_nonneg (2 : F), norm_nonneg y, norm_nonneg (x - y), mul_le_one₀ hy (norm_nonneg _) hxy]
      rw [norm_pow] at this
      by_contra hc
      have h1 : 1 ≤ ‖x - y‖ := not_lt.1 hc
      nlinarith
    choose! f hfs hfl using fun x : F => hc x
    have hmaps : ∀ x ∈ s, ‖x ^ 2‖ ≤ 1 := fun x hx => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hi x hx)
    let g : s → s := fun x => ⟨f (x.1 ^ 2), hfs _ (hmaps x.1 x.2)⟩
    have hg : Function.Injective g := by
      intro x y hxy
      have e1 : f (x.1 ^ 2) = f (y.1 ^ 2) := congrArg Subtype.val hxy
      have e2 := hfl _ (hmaps x.1 x.2)
      have e3 := hfl _ (hmaps y.1 y.2)
      rw [← e1] at e3
      have : ‖x.1 ^ 2 - y.1 ^ 2‖ < 1 := by
        have e : x.1 ^ 2 - y.1 ^ 2 = (x.1 ^ 2 - f (x.1 ^ 2)) - (y.1 ^ 2 - f (x.1 ^ 2)) := by ring
        rw [e]
        exact lt_of_le_of_lt (norm_sub_le_max_norm₈ _ _) (max_lt e2 e3)
      exact Subtype.ext (hd _ x.2 _ y.2 (hsq _ _ (hi _ x.2) (hi _ y.2) this))
    have hsurj := Finite.surjective_of_injective hg
    obtain ⟨x, hx⟩ := hsurj ⟨f a, hfs a ha⟩
    have e1 : f (x.1 ^ 2) = f a := congrArg Subtype.val hx
    have e2 := hfl _ (hmaps x.1 x.2)
    have e3 := hfl a ha
    rw [e1] at e2
    have hxa : ‖x.1 ^ 2 - a‖ < 1 := by
      have e : x.1 ^ 2 - a = (x.1 ^ 2 - f a) - (a - f a) := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_sub_le_max_norm₈ _ _) (max_lt e2 e3)
    have := hp x.1 (hi _ x.2)
    have e : x.1 ^ 2 - b * x.1 - a = (x.1 ^ 2 - a) - b * x.1 := by ring
    rw [e] at this
    have h3 : ‖b * x.1‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg b, norm_nonneg x.1, hi _ x.2]
    have := (norm_sub_le_max_norm₈ _ _).trans_lt (max_lt hxa h3)
    linarith

theorem dual_int (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {r s : F} (h1 : ‖2 * r + b * s‖ ≤ 1) (h2 : ‖b * r - 2 * a * s‖ ≤ 1) :
    ‖r‖ ≤ 1 ∧ ‖s‖ ≤ 1 := by
  have hd := disc_unit h hq
  obtain ⟨ha, hb, -⟩ := hq
  have hΔ : b ^ 2 + 4 * a ≠ 0 := by intro e; simp [e] at hd
  haveI := h.ch
  have m2 : (2 : F) ∈ oF F := by
    have : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [this]; exact natCast_mem _ 2
  have ma := (mem_integers_iff_norm_le_one₁₈ h).2 ha
  have mb := (mem_integers_iff_norm_le_one₁₈ h).2 hb
  have m1 := (mem_integers_iff_norm_le_one₁₈ h).2 h1
  have m3 := (mem_integers_iff_norm_le_one₁₈ h).2 h2
  have er : r = (2 * a * (2 * r + b * s) + b * (b * r - 2 * a * s)) / (b ^ 2 + 4 * a) := by
    rw [eq_div_iff hΔ]; ring
  have es : s = (b * (2 * r + b * s) - 2 * (b * r - 2 * a * s)) / (b ^ 2 + 4 * a) := by
    rw [eq_div_iff hΔ]; ring
  constructor
  · rw [er, norm_div, hd, div_one]
    exact (mem_integers_iff_norm_le_one₁₈ h).1 (add_mem (mul_mem (mul_mem m2 ma) m1) (mul_mem mb m3))
  · rw [es, norm_div, hd, div_one]
    exact (mem_integers_iff_norm_le_one₁₈ h).1 (sub_mem (mul_mem mb m1) (mul_mem m2 m3))

end UnitaryTraceFormula.IntegralClosureIndex
end
end
