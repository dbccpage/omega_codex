import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {L : Type} [Field L]
  (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) {e : AlgebraicClosure L →+* PadicAlgCl p}

theorem localRep_eq {g : LocalGroup p} {σ : GaloisGroup L} (h : ∀ x, e (σ x) = g (e x)) :
    localRep ρ e g = (ρ σ).val := by
  have h' : ∃ σ : GaloisGroup L, ∀ x, e (σ x) = g (e x) := ⟨σ, h⟩
  simp only [localRep, h', ↓reduceDIte]
  rw [show h'.choose = σ from
    AlgEquiv.ext fun x => e.injective ((h'.choose_spec x).trans (h x).symm)]

theorem Restriction.eventually_fixed (x : PadicAlgCl p) : ∀ᶠ g : LocalGroup p in 𝓝 1, g x = x :=
  (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).mem_nhds (one_mem _)

theorem Restriction.exists_of_fixed {g : LocalGroup p}
    (h : ∀ x, g (e (algebraMap L _ x)) = e (algebraMap L _ x)) :
    ∃ σ : GaloisGroup L, ∀ x, e (σ x) = g (e x) := by
  let _ := e.toAlgebra
  let _ := (e.comp (algebraMap L _)).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (PadicAlgCl p) := .of_algebraMap_eq' rfl
  exact ⟨_, (AlgEquiv.ofRingEquiv (R := L) (f := g.toRingEquiv) h).restrictNormal_commutes
    (AlgebraicClosure L)⟩

variable [NumberField L]

theorem Restriction.eventually_forall_fixed (f : L →+* PadicAlgCl p) :
    ∀ᶠ g : LocalGroup p in 𝓝 1, ∀ x, g (f x) = f x := by
  let b := Module.finBasis ℚ L
  filter_upwards [eventually_all.2 fun i => eventually_fixed (f (b i))] with g hg x
  rw [← b.sum_repr x]
  simp only [map_sum, Rat.smul_def, map_mul, map_ratCast, hg]

theorem cyclotomic_eq {g : LocalGroup p} {σ : GaloisGroup L} (h : ∀ x, e (σ x) = g (e x)) :
    cyclotomic g = ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) := by
  refine congrArg Subtype.val (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) (p ^ n)
  have hζ' := hζ.map_of_injective e.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p _ _ hζ'.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one]
  exact (h ζ).symm

variable (e)

theorem exists_decomposition : ∃ (G : OpenSubgroup (LocalGroup p)) (res : G →ₜ* GaloisGroup L),
    (∀ g x, e (res g x) = g.1 (e x)) ∧
    ∀ (g : LocalGroup p) (σ : GaloisGroup L), (∀ x, e (σ x) = g (e x)) → g ∈ G := by
  let H := ⨅ x, MulAction.stabilizer (LocalGroup p) (e (algebraMap L _ x))
  have mem (g) : g ∈ H ↔ ∀ x, g (e (algebraMap L _ x)) = e (algebraMap L _ x) := Subgroup.mem_iInf
  let G : OpenSubgroup (LocalGroup p) := ⟨H, H.isOpen_of_mem_nhds
    ((Restriction.eventually_forall_fixed (e.comp (algebraMap L _))).mono fun g => (mem g).2)⟩
  choose f hf using fun g : H => Restriction.exists_of_fixed ((mem g).1 g.2)
  let res : H →* GaloisGroup L :=
    .mk' f fun g h => AlgEquiv.ext fun x => e.injective (by simp [hf])
  have : Continuous res := continuous_of_continuousAt_one res fun s hs => by
    obtain ⟨M, _, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (map_one res ▸ hs)
    have : NumberField M := .of_module_finite L M
    refine ((continuous_subtype_val.tendsto (1 : H)).eventually
      (Restriction.eventually_forall_fixed (e.comp (algebraMap M _)))).mono fun g hg => ?_
    exact hM fun x => e.injective ((hf g x).trans (hg x))
  exact ⟨G, ⟨res, this⟩, hf, fun g σ h => (mem g).2 fun x => by rw [← h, σ.commutes]⟩

theorem isRep_localRep {G : OpenSubgroup (LocalGroup p)}
    (h : ∀ g ∈ G, ∃ σ : GaloisGroup L, ∀ x, e (σ x) = g (e x)) : IsRep G (localRep ρ e) := by
  obtain ⟨D, res, hres, hD⟩ := exists_decomposition e
  have eq (g : D) : localRep ρ e g = (ρ (res g)).val := localRep_eq ρ (hres g)
  refine IsRep.mono (G := D) ⟨(eq 1).trans (by simp), fun a ha b hb => ?_, ?_⟩
    fun g hg => (h g hg).elim (hD g)
  · rw [eq ⟨a, ha⟩, eq ⟨b, hb⟩, ← Units.val_mul, ← map_mul, ← map_mul]
    exact eq (⟨a, ha⟩ * ⟨b, hb⟩)
  · exact continuousOn_iff_continuous_domRestrict.2
      ((Units.continuous_val.comp (ρ.continuous.comp res.continuous)).congr fun g => (eq g).symm)

theorem exists_place : ∃ v : Place L, (p : 𝓞 L) ∈ v.asIdeal ∧
    ∀ x ∈ v.asIdeal, ‖e (algebraMap L _ (x : L))‖ < 1 := by
  let w := (PadicAlgCl.valued p).v
  let f : 𝓞 L →+* PadicAlgCl p := (e.comp (algebraMap L _)).comp (algebraMap (𝓞 L) L)
  have hf (x) : f x ∈ w.valuationSubring := (Valuation.integer.integers w).mem_of_integral
    (map_isIntegral_int f (RingOfIntegers.isIntegral x)).tower_top
  let I := (IsLocalRing.maximalIdeal w.valuationSubring).comap (f.codRestrict _ hf)
  have mem (x) : x ∈ I ↔ ‖f x‖ < 1 := Valuation.mem_maximalIdeal_iff _ w
  have hp : (p : 𝓞 L) ∈ I := by
    rw [mem, map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact ⟨⟨I, inferInstance, (Submodule.ne_bot_iff _).2 ⟨_, hp, NeZero.natCast_ne _ _⟩⟩, hp,
    fun x => (mem x).1⟩

theorem hodgeTatePart_le (w : ℕ) :
    hodgeTatePart ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e) w ≤ weightPart (localRep ρ e) w := by
  obtain ⟨G, res, hres, -⟩ := exists_decomposition e
  refine Submodule.span_mono fun x hx => eventually_nhds_one_iff.2 ⟨G, fun g hg => ?_⟩
  have h : ∀ x, e (res ⟨g, hg⟩ x) = g (e x) := hres ⟨g, hg⟩
  have := hx (res ⟨g, hg⟩)
    (.ofBijective (act g) ⟨(act g).injective, fun z => ⟨act g⁻¹ z, by simp [← act_mul]⟩⟩)
    (continuous_act g) fun y => (act_coe g (e y)).trans (congrArg _ (h y).symm)
  rw [← cyclotomic_eq h, ← map_pow, algebraMap_smul] at this
  rw [← this]
  ext i
  simp only [action, localRep_eq ρ h, Algebra.smul_def]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
