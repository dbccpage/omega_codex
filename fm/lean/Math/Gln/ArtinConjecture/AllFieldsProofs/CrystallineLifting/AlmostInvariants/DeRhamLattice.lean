import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AlmostInvariants.InvariantLines

set_option autoImplicit false

open PadicHodge PadicHodge.G Filter Topology
open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.BdRAlmostInvariants

variable {p : ℕ} [Fact p.Prime]

theorem dD_mem_Fil_iff_xB_pow_dvd {x : BdRPlus p} {n : ℕ} : W.dD p x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (n : ℤ) ↔ xiBdRPlus p ^ n ∣ x := by
  obtain ⟨u, hu⟩ := Z.associated_tBdRPlus_xi (p := p)
  constructor
  · rintro ⟨Ω, y, e, -⟩
    rw [ArtinSoluble.P.DeRhamPeriods₂.tt_nat, ← map_pow, ← map_mul] at e
    refine ⟨(↑u⁻¹ : BdRPlus p) ^ n * y, ?_⟩
    rw [W.dD_injective e, ← hu, mul_pow, ← mul_assoc, mul_assoc (Z.tD p ^ n), ← mul_pow, Units.mul_inv, one_pow, mul_one]
  · rintro ⟨d, rfl⟩
    refine ⟨_, (↑u : BdRPlus p) ^ n * d, ?_, rfl⟩
    rw [ArtinSoluble.P.DeRhamPeriods₂.tt_nat, ← hu, mul_pow, map_mul (W.dD p), map_mul (W.dD p), map_mul (W.dD p), map_pow (W.dD p) (Z.tD p), mul_assoc]

theorem exists_bdRPlus_eq_of_mem_fil_zero {z : BdR p} (h : z ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0) : ∃ x, W.dD p x = z := by
  obtain ⟨Ω, y, e, -⟩ := h
  exact ⟨y, by simp [e]⟩

theorem dD_mem_Fil_zero (x : BdRPlus p) : W.dD p x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0 := (ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_dD x).mem

theorem exists_ainf_add_fil_of_small {κ m : ℕ} {x : BdRPlus p} (h : SemistableCompatibility.PXiAdicSmallness.MemPowAinfAddFiltration κ m x) :
    ∃ (a : Ainf p) (d : BdR p), d ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (κ : ℤ) ∧
      W.dD p x = (p : BdR p) ^ m * ArtinSoluble.P.DeRhamPeriods₂.ai a + d := by
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨r, W.dD p (xiBdRPlus p ^ κ * d), dD_mem_Fil_iff_xB_pow_dvd.2 (dvd_mul_right _ _), ?_⟩
  rw [map_add, map_mul, map_pow, map_natCast]; rfl

theorem component_mul_eq_galois_component {K : IntermediateField ℚ_[p] (Qp p)} {x : ArtinSoluble.P.BdRScalarExtension p}
    (hx : x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b})
    {u : Γ p} (hu : ∀ a ∈ K, u a = a) (s : Γ p) : ArtinSoluble.P.DeRhamPeriods₂.cp (u * s) x = σD u (ArtinSoluble.P.DeRhamPeriods₂.cp s x) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, ha, rfl⟩ := hy
    simp [W.sD_mul, hu a ha]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy =>
    rw [← algebraMap_smul (Qp p) r y, ArtinSoluble.P.DeRhamPeriods₂.component_smul, ArtinSoluble.P.DeRhamPeriods₂.component_smul, map_mul, hy, ArtinSoluble.P.DeRhamPeriods₂.al_algebraMap_padicInt,
      AlgHom.commutes]

structure Good (K : PadicCoeffField p) (f : Γ p → (Qp p)ˣ) : Prop where
  mul : ∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, f (a * b) = f a * f b
  cont : ContinuousOn (fun g => (f g : Qp p)) K.fixingSubgroup
  mem : ∀ g ∈ K.fixingSubgroup, (f g : Qp p) ∈ K

variable {K : PadicCoeffField p} {f f' : Γ p → (Qp p)ˣ}

theorem Good.times (h : Good K f) (h' : Good K f') : Good K fun g => f g * f' g :=
  ⟨fun a ha b hb => by simp only [h.mul a ha b hb, h'.mul a ha b hb, mul_mul_mul_comm],
    by simpa only [Units.val_mul, Pi.mul_def] using h.cont.mul h'.cont,
    fun g hg => by simpa only [Units.val_mul] using mul_mem (h.mem g hg) (h'.mem g hg)⟩

theorem Good.zpow (h : Good K f) (n : ℤ) : Good K fun g => f g ^ n :=
  ⟨fun a ha b hb => by simp only [h.mul a ha b hb, mul_zpow],
    by simpa only [Units.val_zpow_eq_zpow_val] using h.cont.zpow₀ n fun g _ => Or.inl (f g).ne_zero,
    fun g hg => by simpa only [Units.val_zpow_eq_zpow_val] using zpow_mem (h.mem g hg) n⟩

theorem Good.inv (h : Good K f) : Good K fun g => (f g)⁻¹ := by simpa using h.zpow (-1)

theorem Good.pow (h : Good K f) (n : ℕ) : Good K fun g => f g ^ n := by simpa using h.zpow n

theorem good_one : Good K fun _ => 1 :=
  ⟨fun _ _ _ _ => (one_mul 1).symm, by simpa using continuousOn_const, fun _ _ => by simpa using one_mem K⟩

theorem Good.conj (h : Good K f) (s : Γ p) (hs : ∀ g ∈ K.fixingSubgroup, s⁻¹ * g * s ∈ K.fixingSubgroup) :
    Good K fun g => f (s⁻¹ * g * s) where
  mul a ha b hb := by
    show f (s⁻¹ * (a * b) * s) = _
    rw [← h.mul _ (hs a ha) _ (hs b hb)]; congr 1; group
  cont := h.cont.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn hs
  mem g hg := h.mem _ (hs g hg)

theorem Good.of_isRepL {f : Γ p → (Qp p)ˣ} (h : IsRepL K.fixingSubgroup (dgL fun _ : Fin 1 => f))
    (hK : ∀ g ∈ K.fixingSubgroup, (f g : Qp p) ∈ K) : Good K f where
  mul a ha b hb := by
    have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (h.2.1 a ha b hb)
    simp [dgL] at this
    exact Units.ext (by simpa using this)
  cont := by
    simpa [dgL, Function.comp_def] using (continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h.2.2
  mem := hK

theorem good_eps [FiniteDimensional ℚ_[p] K] : Good K (epsL (p := p)) where
  mul a ha b hb := (ArtinSoluble.P.PadicPeriodWeights.isChar_eps (H := K.fixingSubgroup)).1 a ha b hb
  cont := (ArtinSoluble.P.PadicPeriodWeights.isChar_eps (H := K.fixingSubgroup)).2
  mem g _ := by
    show algebraMap ℤ_[p] (Qp p) _ ∈ K
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
    exact K.algebraMap_mem _

theorem Good.norm_le [FiniteDimensional ℚ_[p] K] (h : Good K f) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    ‖(f g : Qp p)‖ ≤ 1 := by
  have hc : IsCompact (K.fixingSubgroup : Set (Γ p)) :=
    (Subgroup.isClosed_of_isOpen _ K.fixingSubgroup_isOpen).isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn h.cont
  by_contra hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
  have he : f (g ^ (n + 1)) = f g ^ (n + 1) := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ g, h.mul _ (pow_mem hg _) _ hg, ih, ← pow_succ]
  have h2 := hC _ (pow_mem hg (n + 1))
  rw [he, Units.val_pow_eq_pow_val, norm_pow] at h2
  exact absurd (hn.trans_le (pow_le_pow_right₀ (not_le.1 hlt).le n.le_succ)) (not_lt.2 h2)

theorem mem_of_fixed [FiniteDimensional ℚ_[p] K] {a : Qp p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact fun g => h g.1 g.2

end ArtinAllFieldsProofs.BdRAlmostInvariants
