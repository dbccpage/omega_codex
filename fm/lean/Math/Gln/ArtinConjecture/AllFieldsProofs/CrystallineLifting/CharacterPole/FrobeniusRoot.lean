import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
open PadicHodge
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CharacterPoleDescent
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {μ ν : Γ p → (Qp p)ˣ} {f : ℕ} {c d : (Qp p)ˣ}

def uS (g : Γ p) : (EichlerShimuraIwahori.BQ p)ˣ →* (EichlerShimuraIwahori.BQ p)ˣ := Units.map (algClosureTensorMap (σB g)).toMonoidHom
def uF : Monoid.End (EichlerShimuraIwahori.BQ p)ˣ := Units.map (coeffTensorMap (Qp p) (φB (p := p))).toMonoidHom
def uA : (Qp p)ˣ →* (EichlerShimuraIwahori.BQ p)ˣ := Units.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)).toMonoidHom

theorem coe_unitFrobenius_iterate (w : (EichlerShimuraIwahori.BQ p)ˣ) (n : ℕ) : ((uF^[n] w : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) = (coeffTensorMap (Qp p) (φB (p := p)))^[n] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

def HasFrobeniusRootPeriod (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) (f : ℕ) (c : (Qp p)ˣ) : Prop :=
  ∃ w : (EichlerShimuraIwahori.BQ p)ˣ, (∀ g ∈ H, uA (μ g) * uS g w = w) ∧ (uF (p := p))^[f] w = w * uA c

theorem HasFrobeniusRootPeriod.congr (h : HasFrobeniusRootPeriod H μ f c) (e : ∀ g ∈ H, ν g = μ g) : HasFrobeniusRootPeriod H ν f c :=
  let ⟨w, a, b⟩ := h; ⟨w, fun g hg => by rw [e g hg, a g hg], b⟩

theorem HasFrobeniusRootPeriod.mul (h : HasFrobeniusRootPeriod H μ f c) (k : HasFrobeniusRootPeriod H ν f d) : HasFrobeniusRootPeriod H (μ * ν) f (c * d) := by
  obtain ⟨w, a, b⟩ := h
  obtain ⟨v, a', b'⟩ := k
  refine ⟨w * v, fun g hg => ?_, ?_⟩
  · rw [Pi.mul_apply, map_mul, map_mul, mul_mul_mul_comm, a g hg, a' g hg]
  · rw [iterate_map_mul, b, b', map_mul, mul_mul_mul_comm]

theorem HasFrobeniusRootPeriod.inv (h : HasFrobeniusRootPeriod H μ f c) : HasFrobeniusRootPeriod H μ⁻¹ f c⁻¹ := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨w⁻¹, fun g hg => ?_, ?_⟩
  · rw [Pi.inv_apply, map_inv, map_inv, ← mul_inv, a g hg]
  · rw [iterate_map_inv, b, map_inv, mul_inv]

theorem HasFrobeniusRootPeriod.zpow (h : HasFrobeniusRootPeriod H μ f c) (n : ℤ) : HasFrobeniusRootPeriod H (μ ^ n) f (c ^ n) := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨w ^ n, fun g hg => ?_, ?_⟩
  · rw [Pi.pow_apply, map_zpow, map_zpow, ← mul_zpow, a g hg]
  · rw [iterate_map_zpow, b, map_zpow, mul_zpow]

theorem HasFrobeniusRootPeriod.conj (h : HasFrobeniusRootPeriod H μ f c) (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) : HasFrobeniusRootPeriod H (fun g => μ (s⁻¹ * g * s)) f c := by
  obtain ⟨w, a, b⟩ := h
  have mul : ∀ (g t : Γ p) (x : (EichlerShimuraIwahori.BQ p)ˣ), uS g (uS t x) = uS (g * t) x := fun g t x => Units.ext (ArtinSoluble.P.Cris.σ_mul g t x.1)
  have alg : ∀ (g : Γ p) (x : (Qp p)ˣ), uS g (uA x) = uA x := fun g x => Units.ext ((algClosureTensorMap (σB g)).commutes x.1)
  have com : ∀ x : (EichlerShimuraIwahori.BQ p)ˣ, uF (uS s x) = uS s (uF x) := fun x => Units.ext (ArtinSoluble.P.Cris.σ_φ s x.1).symm
  refine ⟨uS s w, fun g hg => ?_, ?_⟩
  · have := congrArg (uS s) (a _ (hs g hg))
    rw [map_mul, alg, mul] at this
    rw [mul, show g * s = s * (s⁻¹ * g * s) by group]
    exact this
  · rw [show (uF (p := p))^[f] (uS s w) = uS s ((uF (p := p))^[f] w) from ((Function.Semiconj.iterate_right (f := uS s) (fun x => (com x).symm) f) w).symm,
      b, map_mul, alg]

theorem rt_of_frobenius_scalar (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => μ) f (Matrix.scalar (Fin 1) (c : Qp p))) : HasFrobeniusRootPeriod H μ f c := by
  obtain ⟨w, a, b⟩ := EichlerShimuraIwahori.CyclotomicPeriodFrobenius.hasFrobeniusMatrix_scalar_iff.1 h
  refine ⟨w, fun g hg => Units.ext ?_, Units.ext ?_⟩
  · have e : (dgL (fun _ : Fin 1 => μ) g).val 0 0 = (μ g : Qp p) := by simp [dgL]
    exact (show algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (μ g : Qp p) * algClosureTensorMap (σB g) w.1 = w.1 from e ▸ a g hg)
  · rw [coe_unitFrobenius_iterate]; exact b

theorem HasFrobeniusRootPeriod.pow_root (h : HasFrobeniusRootPeriod H μ f c) (m : ℕ) : HasFrobeniusRootPeriod H μ (f * m) (c ^ m) := by
  obtain ⟨w, a, b⟩ := h
  refine ⟨w, a, ?_⟩
  have fix : ∀ x : (Qp p)ˣ, (uF (p := p))^[f] (uA x) = uA x := fun x => Units.ext (by
    rw [coe_unitFrobenius_iterate]; exact EichlerShimuraIwahori.CyclotomicPeriodFrobenius.iter_alg f (x : Qp p))
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, iterate_map_mul, b, fix, pow_succ, map_mul]; simp only [mul_comm, mul_left_comm]

theorem hasFrobeniusRootPeriod_cyclotomic (pu : (Qp p)ˣ) (hpu : (pu : Qp p) = (p : Qp p)) (n : ℕ) : HasFrobeniusRootPeriod H epsL n (pu ^ n)⁻¹ := by
  have base : HasFrobeniusRootPeriod H epsL 1 pu⁻¹ := by
    have : HasFrobeniusRootPeriod H epsL⁻¹ 1 pu := by
      refine ⟨EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_unit.unit, fun g _ => Units.ext ?_, Units.ext ?_⟩
      · show algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((epsL g)⁻¹ : (Qp p)ˣ) * algClosureTensorMap (σB g) EichlerShimuraIwahori.CyclotomicPeriodFrobenius.cyclotomicPeriodBcris = EichlerShimuraIwahori.CyclotomicPeriodFrobenius.cyclotomicPeriodBcris
        rw [EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_sig, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      · rw [coe_unitFrobenius_iterate, Function.iterate_one]
        exact EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_phi.trans (by rw [mul_comm, ← hpu]; rfl)
    simpa using this.inv
  simpa using base.pow_root n

theorem hasFrobeniusRootPeriod_unramified (rep : IsRepL H (dgL fun _ : Fin 1 => μ)) (inert : ∀ g ∈ H, Deg g 0 0 → μ g = 1) (rd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {g : Γ p} (hg : g ∈ H) (d : Deg g 0 f) : HasFrobeniusRootPeriod H μ f (μ g) := by
  have h := (EichlerShimuraIwahori.laws_holds p).unr 1 H (dgL fun _ : Fin 1 => μ) f g rd rep (fun x hx dx => Units.ext (by
    simp [dgL, inert x hx dx])) hg d
  exact rt_of_frobenius_scalar (by simpa [dgL, Matrix.scalar_apply] using h)

theorem residueDegreeDvd_of_degree {g : Γ p} (hg : g ∈ H) (f0 : 0 < f) (d : Deg g 0 f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨f0, fun x hx hn => by simpa [hx g hg] using d x hn⟩

theorem HasFrobeniusRootPeriod.eq_one (h : HasFrobeniusRootPeriod H μ (f * 2) c) (ho : IsOpen (H : Set (Γ p))) (rd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (per : ArtinSoluble.P.HasBePeriod H (ArtinSoluble.P.ofChar μ)) : c = 1 := by
  obtain ⟨b, b0, bφ, bσ⟩ := ArtinSoluble.P.Slope.exists_period (LinearEquiv.refl (Qp p) (Qp p))
    (χ := fun g => (μ g : Qp p)) (fun g u => rfl) per
  obtain ⟨w, a, r⟩ := h
  obtain ⟨x, hx⟩ := w.isUnit.dvd (a := b)
  have xφ := (EichlerShimuraIwahori.fixPhi p H f ho rd).1 x fun g hg => w.isUnit.mul_left_cancel (by
    have e : (μ g : Qp p) • algClosureTensorMap (σB g) (w.1 * x) = w.1 * x := hx ▸ bσ g hg
    have ag : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (μ g : Qp p) * algClosureTensorMap (σB g) w.1 = w.1 := congrArg Units.val (a g hg)
    rw [map_mul, Algebra.smul_def] at e
    show w.1 * algClosureTensorMap (σB g) x = w.1 * x
    calc w.1 * algClosureTensorMap (σB g) x = (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (μ g : Qp p) * algClosureTensorMap (σB g) w.1) * algClosureTensorMap (σB g) x := by rw [ag]
      _ = w.1 * x := (mul_assoc _ _ _).trans e)
  have e := congrArg (coeffTensorMap (Qp p) (φB (p := p)))^[f * 2] hx
  rw [EichlerShimuraIwahori.CyclotomicPeriodFrobenius.iter_mul, (Function.IsPeriodicPt.mul_const xφ 2).eq, ← coe_unitFrobenius_iterate, r,
    Function.iterate_fixed (f := coeffTensorMap (Qp p) (φB (p := p))) bφ, Units.val_mul] at e
  refine Units.ext (smul_left_injective (Qp p) (m := b) b0 ?_)
  show (c : Qp p) • b = ((1 : (Qp p)ˣ) : Qp p) • b
  rw [Units.val_one, one_smul, Algebra.smul_def]
  conv_rhs => rw [e]
  rw [hx]
  show algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (c : Qp p) * (w.1 * x) = w.1 * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (c : Qp p) * x
  ring

end ArtinAllFieldsProofs.CharacterPoleDescent
