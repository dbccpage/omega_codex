import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.OrbitDifferences

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {Oo : Type} [Group Oo] [TopologicalSpace Oo] {V : ℕ → Subgroup Oo} {σ : MulAut Oo} {k : ℕ}
structure LaM (Γ : FloorPairingModule p Oo V σ k) (i : ℕ) (π : Y.Q → Γ.M) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (U H : Subgroup Y.Q) (u : MulAut Y.Q) : Prop where
  ad : ∀ y ∈ H, ∀ z ∈ H, π (y * z) = π y + π z
  on : ∀ m, ∃ y ∈ H, π y = m
  pD : ∀ z ∈ H, π z + Γ.D (π z) = π (u z)
  pI : ∀ y ∈ H, ∀ z ∈ H, Γ.I i (π y) (π z) = I U y z
variable {Γ : FloorPairingModule p Oo V σ k} {i : ℕ} {π : Y.Q → Γ.M} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U H : Subgroup Y.Q} {t s u : MulAut Y.Q} {L : ℂ_[p]} {Rp : Set Y.Q} {G : Subgroup (MulAut Y.Q)}
  (S : TowerLevelData₂ I U H t s u L k Rp G) (Mm : LaM Γ i π I U H u)
include Mm in
theorem LaM.inv {y : Y.Q} (hy : y ∈ H) : π y⁻¹ = -π y := by
  have o : π 1 = 0 := by simpa using Mm.ad 1 (one_mem _) 1 (one_mem _)
  have := Mm.ad _ hy _ (inv_mem hy)
  rw [mul_inv_cancel, o] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
include S Mm
theorem exists_lift_D_pow : ∀ (j : ℕ) (y : U), (y : Y.Q) ∈ H → ∃ y' : U, (y' : Y.Q) ∈ H ∧ π y' = (Γ.D ^ j) (π y) ∧ laV S.pa S.o y' = ((formPullback₂ S.cu S.eu.inv - 1) ^ j) (laV S.pa S.o y) := by
  intro j
  induction j with
  | zero => intro y hy; exact ⟨y, hy, by simp, by simp⟩
  | succ j ih =>
    intro y hy
    obtain ⟨y', hy', e1, e2⟩ := ih y hy
    have hu' := (S.uH _ hy').1
    refine ⟨⟨u y', S.HU hu'⟩ * y'⁻¹, mul_mem hu' (inv_mem hy'), ?_, ?_⟩
    · change π (u y' * (y' : Y.Q)⁻¹) = _
      rw [Mm.ad _ hu' _ (inv_mem hy'), Mm.inv hy', ← Mm.pD _ hy', e1, pow_succ', End.mul_apply]
      abel
    · rw [laV_mul, laV_inv, ← formPullback_inv_laV S.pa S.o S.hu S.cu S.eu y' (S.HU hu'), e2, pow_succ', End.mul_apply, LinearMap.sub_apply, End.one_apply]
      exact (sub_eq_add_neg _ _).symm
theorem pairing_D_pow_eq_zero_of_roots (m : Γ.M) (h : ∀ r ∈ Rp, Γ.I i ((Γ.D ^ k) m) (π r) = 0) : Γ.I i ((Γ.D ^ k) m) = 0 := by
  obtain ⟨y, hy, rfl⟩ := Mm.on m
  obtain ⟨y', hy', e, e'⟩ := exists_lift_D_pow S Mm k ⟨y, S.HU hy⟩ hy
  have f0 := eq_zero_of_mem_range_pow_of_orbitDifferences S e' fun r hr => by
    change zC p (I U y' r) = 0
    rw [← Mm.pI _ hy' _ (S.RH hr), e, h r hr, map_zero]
  refine LinearMap.ext fun m' => ?_
  obtain ⟨z, hz, rfl⟩ := Mm.on m'
  rw [LinearMap.zero_apply, ← e, Mm.pI _ hy' _ hz]
  exact zC_injective (by rw [map_zero]; exact congrFun (congrArg Subtype.val f0) z)
theorem pairing_eq_zero_of_orthogonal_submodule (Wm : Submodule ℤ_[p] Γ.M) (wD : ∀ w ∈ Wm, Γ.D w ∈ Wm) {n₀ : ℤ_[p]} (n0 : n₀ ≠ 0) (hon : ∀ r ∈ Rp, ∃ w ∈ Wm, (Γ.D ^ k) (n₀ • π r - w) = 0) (m : Γ.M) (h : ∀ w ∈ Wm, Γ.I i m w = 0) :
    Γ.I i m = 0 := by
  have := finiteDimensional_forms_of_isOpen S.o
  obtain ⟨W, sk, ev, ct⟩ := exists_evaluation_form S.pa S.o
  have D := towerOrthogonality_D sk ev ct S
  obtain ⟨Nu, Lu⟩ := S.lu
  obtain ⟨n, n0', hn⟩ := S.nu
  have ug := unipotent_logarithm_comparison (natural_operator_log S.ad S.tG) S.o S.hu.1 S.cu S.eu Lu n0' hn k
  obtain ⟨Hh, eH⟩ : ∃ Hh : Submodule ℂ_[p] (laF U), Hh = .span _ (formsOfElements S.pa S.o H) := ⟨_, rfl⟩
  let A : Submodule ℂ_[p] (laF U) :=
    { carrier := {x | ∀ w ∈ H, π w ∈ Wm → x.1 w = 0}
      add_mem' := fun {a b} ha hb w hw hW => by rw [Submodule.coe_add, Pi.add_apply, ha w hw hW, hb w hw hW, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c a ha w hw hW => by rw [Submodule.coe_smul, Pi.smul_apply, ha w hw hW, smul_zero] }
  have hQH : ∀ x ∈ Hh, formPullback₂ S.hu.1 S.eu x ∈ Hh := fun x hx => by
    rw [eH] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨z, hz, rfl⟩ := h
      rw [formPullback_laV S.pa S.o S.hu S.eu _ (S.HU (S.uH z hz).2)]
      exact Submodule.subset_span ⟨_, (S.uH z hz).2, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have hQA : ∀ x ∈ A, formPullback₂ S.hu.1 S.eu x ∈ A := fun x hx w hw hW => hx (u w) (S.uH w hw).1 (by rw [← Mm.pD w hw]; exact add_mem hW (wD _ hW))
  have h7 : ∀ l, laE (natural_operator_log S.ad S.tG) S.o l = 0 → (∀ r ∈ formsOfElements S.pa S.o Rp, restrictedBilinForm W U l r = 0) → ∀ r ∈ formsOfElements S.pa S.o {z | IsRootDifference (zpowers t) U z}, restrictedBilinForm W U l r = 0 := fun l hl h r hr => by
    obtain ⟨z, hz, rfl⟩ := hr
    rw [restrictedBilinForm_laV ev]
    exact S.rs _ (mem_laF_iff_Ho.1 l.2) (congrArg Subtype.val hl) (fun r hr => by
      have := h _ ⟨⟨r, S.HU (S.RH hr)⟩, hr, rfl⟩
      rwa [restrictedBilinForm_laV ev] at this) z hz
  have h8 : ∀ l ∈ closedRootOrthogonalSet (restrictedBilinForm W U) (laE (natural_operator_log S.ad S.tG) S.o) (laE (natural_operator_log S.ad S.sG) S.o) (formsOfElements S.pa S.o {z | IsRootDifference (zpowers t) U z}), ∀ y ∈ Hh, restrictedBilinForm W U l y = 0 := fun l hl y hy => by
    rw [eH] at hy
    induction hy using Submodule.span_induction with
    | mem x h =>
      obtain ⟨z, hz, rfl⟩ := h
      rw [restrictedBilinForm_laV ev]
      exact closed_form_eq_zero_on_Xb (mem_laF_iff_Ho.1 l.2) (congrArg Subtype.val hl.1) (fun z hz => by
        have := hl.2.1 _ ⟨⟨z, mem_of_Rd hz⟩, hz, rfl⟩
        rwa [restrictedBilinForm_laV ev] at this) (fun m => by
        obtain ⟨l', e⟩ := hl.2.2 m
        exact ⟨l'.1, mem_laF_iff_Ho.1 l'.2, by rw [e, laE_pow_apply_coe]⟩) _ (S.SubgroupLeWeightZero hz)
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have h10 : ∀ r ∈ formsOfElements S.pa S.o Rp, ∃ (c : ℂ_[p]) (ζ : laF U), c ≠ 0 ∧ ζ ∈ Hh ∧ (laE (natural_operator_log S.ad S.tG) S.o ^ k) ζ = 0 ∧ ∀ x ∈ Hh, x ∈ A → c * restrictedBilinForm W U x r = restrictedBilinForm W U x ζ := fun r hr => by
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨w, hw, e⟩ := hon r' hr'
    obtain ⟨ζ, hζ, eζ⟩ := Mm.on (n₀ • π r' - w)
    obtain ⟨w', hw', ew⟩ := Mm.on w
    obtain ⟨y', hy', e1, e2⟩ := exists_lift_D_pow S Mm k ⟨ζ, S.HU hζ⟩ hζ
    have f0 := eq_zero_of_mem_range_pow_of_orbitDifferences S e2 fun r hr => by
      change zC p (I U y' r) = 0
      rw [← Mm.pI _ hy' _ (S.RH hr), e1, eζ, e, map_zero, LinearMap.zero_apply, map_zero]
    refine ⟨zC p n₀, laV S.pa S.o ⟨ζ, S.HU hζ⟩, fun z => n0 (zC_injective (z.trans (map_zero _).symm)), eH ▸ Submodule.subset_span ⟨_, hζ, rfl⟩, ?_, fun x hx hA => ?_⟩
    · obtain ⟨g, eg⟩ := ug.2.1
      rw [eg, End.mul_apply, ← e2, f0, map_zero]
    · rw [restrictedBilinForm_laV ev, restrictedBilinForm_laV ev]
      have key : ∀ x ∈ Hh, x.1 ζ = zC p n₀ * x.1 r' - x.1 w' := fun x hx => by
        rw [eH] at hx
        induction hx using Submodule.span_induction with
        | mem x h =>
          obtain ⟨z, hz, rfl⟩ := h
          change zC p (I U z ζ) = zC p n₀ * zC p (I U z r') - zC p (I U z w')
          rw [← Mm.pI _ hz _ hζ, ← Mm.pI _ hz _ (S.RH hr'), ← Mm.pI _ hz _ hw', eζ, ew, map_sub, map_smul, smul_eq_mul, map_sub, map_mul]
        | zero => simp
        | add a b _ _ ha hb => rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ha, hb]; ring
        | smul c a _ ha => rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ha]; simp only [smul_eq_mul]; ring
      rw [key x hx, hA w' hw' (ew ▸ hw), sub_zero]
  obtain ⟨y, hy, rfl⟩ := Mm.on m
  have main := orthogonal_all_of_orthogonal_smallPart D h7 (ug.2.2 Hh hQH) (ug.2.2 A hQA) h10 h8 (a := laV S.pa S.o ⟨y, S.HU hy⟩) (eH ▸ Submodule.subset_span ⟨_, hy, rfl⟩) (fun w hw hW => by
    change zC p (I U y w) = 0
    rw [← Mm.pI _ hy _ hw, h _ hW, map_zero])
  refine LinearMap.ext fun m' => ?_
  obtain ⟨z, hz, rfl⟩ := Mm.on m'
  have e := main (laV S.pa S.o ⟨z, S.HU hz⟩) (eH ▸ Submodule.subset_span ⟨_, hz, rfl⟩)
  rw [restrictedBilinForm_laV ev] at e
  rw [LinearMap.zero_apply, Mm.pI _ hy _ hz]
  exact zC_injective (by rw [map_zero]; exact e)
end ProPGrothendieck.SO.A.B
