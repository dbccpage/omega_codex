import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.TowerLevels₃
theorem levelConclusion_of (bj : CofinalLevelsDetermine) (lw1 : HyperbolicCurveOneLevel) : IK := by
  rintro p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := vs_holds₂ p K _ (fg_top _ _) sK
  have ι := (emb p Ω _ sF).1
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  have w := fun l => lw1 p P K hp hP sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 κ l rf hκ kq
  refine ⟨fun s => ⟨bj p Ω Q hp ι _ E j π κ sF ex P 𝓘 hP rf kq sπ fun U => (s U).imp fun l a => ⟨a.1, fun e => a.2.1.2 _ (continuous_action_of_isGaloisExtensionBy ex e), ((w l).1 a.2).2⟩,
    (s ⊤).imp fun l a => ((w l).1 a.2).1⟩, fun ⟨c, l, i⟩ U => ?_⟩
  obtain ⟨-, k, _, _, _, T, h0, ty, rfl⟩ := exists_tower_placeStabilizers_eq curveTower_F0 (R := fun (_ : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) _ => False) hp hP ι
    (let ⟨Ω', _, _, _, M, C, θ, h, _, m, _⟩ := c; ⟨Ω', _, _, inferInstance, M, C, θ, h, m, fun _ _ _ _ => False.elim⟩)
  obtain ⟨N, hN⟩ := (lv_of_f0 curveTower_F0 p k Q hp h0 P T ty).1
  obtain ⟨C, -, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  obtain ⟨n, hn⟩ := c3 (U ⊓ (N.toOpenSubgroup ⊓ l.O.toOpenSubgroup))
  obtain ⟨l', e⟩ := hN (C n) fun x hx => (hn hx).2.1
  rw [← e] at hn
  exact ⟨l', fun x hx => (hn hx).1, (w l').2.1 c ((w l).2.2 l' (fun x hx => (hn hx).2.2) ⟨l'.O.isOpen, e ▸ c2 n⟩ i)⟩
end ProPGrothendieck.IR
