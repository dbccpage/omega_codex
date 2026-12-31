import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.DensePoints
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.PointOfLimit
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Purity₂.Mod
open Fam
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {D : Setting p} [IsIso D.B] {V : Values D.B D.basic}
  {𝔏 : Multivectors.Locals p} {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]

theorem exists_point (hV : V.Laws) (mv : HasMultivector₂ C V 𝔏) (𝒯 : Fam.Tower D Λ) (prim : Prim D V (𝒯.forms (Z.reached_K _)))
    (mu : ∃ ζ : Λ, IsPrimitiveRoot ζ p) (N : D.Layer) {b : Λ} (b0 : b ≠ 0) :
    ∃ (y : Pt p Λ) (P : Point V 𝔏 (toC C y.C)), y.f b ≠ 0 ∧ P.Wide = Wide D ∧ ∀ L (h : Z.Reached D.toR L), N.U ≤ L → P.IsAt 𝒯 h := by
  have : Finite {L // Z.Reached D.toR L ∧ N.U ≤ L} :=
    have := Gen.finite_above N.U.toSubgroup
    .of_injective (fun L => (⟨L.1, L.2.2⟩ : {M // N.U.toSubgroup ≤ M})) fun _ _ e =>
      Subtype.ext (OpenSubgroup.toSubgroup_injective (congrArg Subtype.val e))
  have := @Fintype.ofFinite _ this
  obtain ⟨f, f0, pow⟩ : ∃ f > 0, ∀ g, g ^ f ∈ N.U := ⟨N.U.toSubgroup.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun g => N.U.toSubgroup.normalCore_le (Subgroup.pow_index_mem _ g)⟩
  have pg : ∃ n, N.U.toSubgroup.relIndex D.Kω = p ^ n := by
    have : (N.U.toSubgroup.subgroupOf D.Kω).Normal := ⟨fun x h g => N.conj_mem g (D.setting_le_conjugationFixedField (D.Kω_le_K g.2)) x h⟩
    exact IsPGroup.iff_card.1 (QuotientGroup.forall_mk.2 fun g => (R.Setting.Layer.isGalPExt (le_top (a := N))).pow_mem.imp fun n h =>
      (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 (h g g.2))
  choose d hd bc using fun L : {L // Z.Reached D.toR L ∧ N.U ≤ L} => 𝒯.bc L L.2.1
  choose e he lims using fun L : {L // Z.Reached D.toR L ∧ N.U ≤ L} => 𝒯.lims L L.2.1
  obtain ⟨g, hg, gen⟩ := 𝒯.generic _ (Z.reached_K _) f f0
  obtain ⟨_, hx, ne⟩ := not_forall₂.1 <| mt (𝒯.hasLims (Z.reached_K _) (b * (g * ∏ L, d L * e L))) <|
    mul_ne_zero b0 (nonZeroDivisors.ne_zero (mul_mem hg (prod_mem fun L _ => mul_mem (hd L) (he L))))
  obtain ⟨y, rfl, lim⟩ := hx.2
  rw [𝒯.level] at lim
  simp only [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff, not_or, not_exists, Finset.mem_univ, true_and] at ne
  have at' (L h) (le : N.U ≤ L) : y.x ∈ (𝒯.forms h).pts ∧ LimitFormBaseChange.IsUp ((𝒯.fam _ (Z.reached_K _)).π y.x) L.toSubgroup ((𝒯.fam L h).π y.x) :=
    let ⟨m, k⟩ := bc ⟨L, h, le⟩ _ hx.1 (ne.2.2 _).1
    ⟨⟨m, lims ⟨L, h, le⟩ _ m (ne.2.2 _).2⟩, (𝒯.fam L h).field _ m, k⟩
  have theta {L π} (h : Z.Reached D.toR L) (m : y.x ∈ (𝒯.forms h).pts) (l : IsLim D.B D.basic L π D.pR y.C) (e : π = (𝒯.fam L h).π y.x)
      [D.B.Over L.toSubgroup] (b S) [Fact (IsLevel L.toSubgroup S)] (hS : D.pR ⊆ S) (t) :
      (edge D.B L S).spec y.f (𝒯.Θ h V b S t) = V.Θ l.forms (Ch.res (br D b) h.le) S t := by
    have k := (𝒯.hasΘ h hV b hS).spec (X₁ := l.forms) y.f (by
      rintro _ rfl; subst e
      exact ⟨m, .of_forall fun _ => ⟨fun _ => by simp; rfl, .of_forall fun _ => by rw [one_smul]; rfl⟩⟩)
    exact congrFun (k.unique hV k.hasΘ) t
  have pr : Prim D V lim.forms := fun S 𝓛 a sub c d => by
    obtain ⟨T, _, le, dj, gd, k⟩ := prim S 𝓛 a sub c d
    refine ⟨T, ‹_›, le, dj, gd, fun b t => ?_⟩
    exact (congrArg (Through D _ _) (theta _ hx lim rfl b T (sub.trans le) t)).mp ((through_spec y.f).2 (k b t))
  obtain ⟨ζ, hζ⟩ := mu
  obtain ⟨ϖ, eϖ⟩ : ∃ ϖ : LimitField p → ℕ → Z.Form, ∀ L h, ϖ L = (𝒯.fam L h).π y.x :=
    open Classical in ⟨fun L => if h : Z.Reached D.toR L then (𝒯.fam L h).π y.x else (𝒯.fam _ (Z.reached_K _)).π y.x, fun _ h => dif_pos h⟩
  obtain ⟨P, eP, same⟩ := exists_of_lim lim (gen _ hx.1 ne.2.1) hV mv pr
    ⟨y.f ζ, Polynomial.isRoot_cyclotomic_iff.1 (Polynomial.map_cyclotomic p y.f ▸ (hζ.isRoot_cyclotomic (NeZero.pos p)).map)⟩
    (at' _ _ N.le_K).2 (eϖ _ _)
  refine ⟨y, P, fun z => ne.1 (congrArg Subtype.val z), by rw [eP], fun L h le => ?_⟩
  obtain ⟨m, up⟩ := at' L h le
  have eπ := (same L (eϖ L h ▸ up)).trans (eϖ L h)
  have ok : P.Ok L.toSubgroup := by
    rw [eP]
    refine ⟨L.isOpen, ?_, relIndex_eq_prime_pow_of_le le pg, ⟨_, up⟩, fun _ _ g _ _ => ⟨1, one_mem _, map_one _, mul_mem (one_mem _) (le (pow g))⟩⟩
    exact reach_of_steps h.1
  refine ⟨ok, m, eπ, theta h m _ eπ, fun w hw => ?_⟩
  have := P.isOver ok
  obtain ⟨φ, hφ⟩ := w.exists_isFrob L
  have eu : (P.lim ok).forms.Euler 1 w (((𝒯.fam L h).H w).map y.f) := by
    rintro _ rfl
    have := 𝒯.euler h false (φ := ⟨φ, hφ.1⟩) (fun k => hw (.inl k)) (fun x hx v ⟨g, hg, e⟩ => (𝒯.fam L h).euler x hx v fun k => hw (by
      rw [𝒯.level, ← e] at k; simpa using (P.lim ok).level.1.1 g⁻¹ (inv_mem hg) _ k)) hφ _ m
    simp only [cond_false, Units.val_one, Int.cast_one, map_one, one_mul, Polynomial.comp_X] at this
    rwa [show (P.lim ok).forms.π y.C.WW.subtype = _ from eπ, Polynomial.map_map]
  refine euler_unique _ ((Classical.epsilon_spec (p := fun Q : Polynomial y.C.WW => Q.coeff 0 = 1 ∧ ∀ M : LimitField p, M.toSubgroup = L.toSubgroup →
    ∀ h : P.Ok M.toSubgroup, w ∉ D.pR → (P.lim h).forms.Euler 1 w Q) ⟨_, eu.coeff_zero, fun M e _ _ => ?_⟩).2 L rfl ok hw) eu
  obtain rfl := OpenSubgroup.toSubgroup_injective e
  exact eu

end ArtinSoluble.L.Purity₂.Mod
