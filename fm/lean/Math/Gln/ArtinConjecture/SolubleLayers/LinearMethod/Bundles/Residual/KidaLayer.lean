import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KidaFormula.KatzConditions
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S : Set (Place p)}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {y : D.Pt X}

theorem KidaFormula.exists_local [CommRing A] [Algebra A κ] (inj : Injective (algebraMap A κ)) (y : PrimeSpectrum A) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (_ : Algebra A O) (_ : Algebra O κ) (_ : IsScalarTower A O κ), Injective (algebraMap O κ) ∧
      (∀ a ∉ y.asIdeal, IsUnit (algebraMap A O a)) ∧ (∀ x, (∃ b ∉ y.asIdeal, ∃ a, algebraMap A κ b * x = algebraMap A κ a) ↔ x ∈ (algebraMap O κ).range) ∧
      ∀ x, (∃ b ∉ y.asIdeal, ∃ a ∉ y.asIdeal, algebraMap A κ b * x = algebraMap A κ a) ↔ ∃ u : Oˣ, x = algebraMap O κ u := by
  let O := Localization.AtPrime y.asIdeal
  have n : ∀ b : y.asIdeal.primeCompl, IsUnit (algebraMap A κ b) := fun b => ((map_ne_zero_iff _ inj).2 fun z => b.2 (by simp [z])).isUnit
  let _ : Algebra O κ := (IsLocalization.lift n).toAlgebra
  have e : ∀ a x b, algebraMap O κ (IsLocalization.mk' O a b) = x ↔ _ := IsLocalization.lift_mk'_spec n
  have un := IsLocalization.AtPrime.isUnit_mk'_iff O y.asIdeal
  refine ⟨O, _, inferInstance, inferInstance, ‹_›, .of_algebraMap_eq' (IsLocalization.lift_comp n).symm, (injective_iff_map_eq_zero _).2 fun o z => ?_,
    fun a h => IsLocalization.map_units O (⟨a, h⟩ : y.asIdeal.primeCompl), fun x => ⟨fun ⟨b, h, a, k⟩ => ⟨_, (e a x ⟨b, h⟩).2 k.symm⟩, fun ⟨o, k⟩ => ?_⟩,
    fun x => ⟨fun ⟨b, h, a, m, k⟩ => ⟨((un a ⟨b, h⟩).2 m).unit, ((e a x ⟨b, h⟩).2 k.symm).symm⟩, fun ⟨o, k⟩ => ?_⟩⟩ <;>
    obtain ⟨a, b, h⟩ := IsLocalization.exists_mk'_eq y.asIdeal.primeCompl (o : O)
  · rw [← h, e, mul_zero, map_eq_zero_iff _ inj] at z; rw [← h, z, IsLocalization.mk'_zero]
  · exact ⟨b, b.2, a, ((e a x b).1 (h ▸ k)).symm⟩
  · exact ⟨b, b.2, a, (un a b).1 (h ▸ o.isUnit), ((e a x b).1 (h ▸ k.symm)).symm⟩

theorem prim_layer (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (a : Adm B S) (s : B.Sufficient y Q)
    {w : Pair (B.Places Q) κ} (vec : ∀ t, IsVec (w t)) (fl : ∀ b, flag w b = trueFlag X B Q κ b)
    (stable : ∀ t g, ∀ u ∈ space (w t), LagrangianSigns.tr g u ∈ space (w t))
    {v : Bool → Pair Q κ} (pl : ∀ b t, IsPluckerVector (v b t)) (ne : ∀ t, ∃ x, ∀ b, LagrangianSigns.phi (v b t) x ≠ 0)
    (eig : ∀ b t, space (v b t) = (space (w t)).comap (LagrangianSigns.emb (LagrangianSigns.br κ B b))) (prim : ∀ b, Prim y (rK D) (v b))
    {β : Bool → κ} (hβ : UnitAt y (β true * β false)) {m : ℕ} (hm : Fintype.card B.Gal = 2 * m)
    (eq : ∀ t x, eul (R.Red.up B ((D.VΓ X).base κ)) (S \ pPlaces p) * LagrangianSigns.phi (w t) (x ∘ Prod.fst) =
      β t * (∏ b, eul (rep X (LagrangianSigns.br κ B b)) (S \ pPlaces p) * LagrangianSigns.phi (v b t) x) ^ m) : Prim y B.r w := by
  letI := KidaFormula.comm a
  have := charP_of_injective_algebraMap inj p
  obtain ⟨σ, hσ⟩ : ∃ σ, B.ωGal σ = -1 := ⟨B.toGal D.σK, by simp⟩
  have T : KidaFormula.Two (LagrangianSigns.br κ B) m := KidaFormula.two (p := p) (Ring.two_ne_zero ((ringChar.eq κ p).trans_ne D.p_ne_two))
    ((R.Setting.Layer.isPGroup_ker (le_top : B ≤ ⊤)).to_le fun g h => by
      obtain ⟨g⟩ := g; exact (R.Setting.Layer.toGal_eq_one ⊤).2 (D.mem_Kω.2 ⟨g.2, h⟩)) hσ hm LagrangianSigns.branchCharacter_false LagrangianSigns.branchCharacter_true
  obtain ⟨O, _, _, _, _, _, i, u, reg, unit⟩ := KidaFormula.exists_local inj y
  obtain ⟨L, l, cL, cl, f1, f0, kL⟩ := KidaFormula.katz_kida κ a s u inj T
  choose x ne using ne
  have hv := fun b t => LagrangianSigns.isVec_of_phi (pl b t) (ne t b)
  choose Y fit int un using prim
  obtain ⟨γ, hγ⟩ := (unit _).1 hβ
  have β0 : ∀ t, β t ≠ 0 := Bool.forall_bool.2 (mul_ne_zero_iff.1 (hγ.trans_ne (γ.isUnit.map _).ne_zero)).symm
  rw [show B.r = _ from (mul_comm _ _).trans KidaFormula.r_eq]
  exact (T.pr (v := v) i cL cl vec ((fl _).trans f1) ((fl _).trans_le f0) (fit true)
    (fun b => KidaFormula.IsPrimitiveTensor.perm ⟨fun a => (reg _).1 (int b a), (un b).imp fun _ => (unit _).1⟩ (hv b) (fit b) (fit true)) (KidaFormula.eul_ne inj a) hγ
    (fun t => KidaFormula.of_phi (vec t) (stable t) (hv · t) (eig · t) (fun b => mul_ne_zero (KidaFormula.eul_ne inj a b) (ne t b))
      (by rw [div_mul_eq_mul_div, eq, mul_div_cancel_left₀ _ (β0 t)])) kL).imp
    fun _ h => ⟨h.1, fun a => (reg _).2 (h.2.int a), h.2.unit.imp fun _ => (unit _).2⟩

end ArtinSoluble.L.LagrangianBundles.Tr
