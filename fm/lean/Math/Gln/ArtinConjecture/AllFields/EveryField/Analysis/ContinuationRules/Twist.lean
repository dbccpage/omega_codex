import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Local
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L IsLocalRing
open ArtinSoluble.L.Loc (Curve Model Z2)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont adic)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [NeZero M] {F : Model 𝔈 K}
  {G Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  (s : Bool) (S : Vec.Site K E) {φ : GL (Fin N) K → Λ} {φ' : GL (Fin M) K → Λ} {Φ : GL (Fin (N + M)) K → Λ} {η : G →* Λˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ)

theorem cen_cont : Continuous (Vec.cen N F) :=
  have : Continuous (Vec.ofUnramifiedQuadraticIntegers F) := continuous_subtype_val.subtype_mk _
  Continuous.units_map _ ((continuous_algebraMap K (Matrix (Fin N) (Fin N) K)).comp this)

variable (F φ) in
structure Cen : Prop where
  cont : IsCont (maximalIdeal Λ) φ
  one : φ 1 = 1
  mul : ∀ z g, φ (Vec.cen N F z * g) = φ (Vec.cen N F z) * φ g

variable (φ η) in
def twistByDetCharacter (g : GL (Fin N) K) : Λ := η (S.π g.det)⁻¹ * φ g

theorem twist_const (a : Λ) : E.twist η hη (algebraMap Λ _ a) = algebraMap Λ _ a := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.twist_algebraMap]; simp

include hη in
theorem Cen.twisted (h : Cen F φ) : Cen F (twistByDetCharacter S φ η) := by
  refine ⟨h.cont.mul_left fun e => EF.Op.LocalMeasure.smooth_iff.2 fun x => ?_, by simp [twistByDetCharacter, h.one], fun z g => ?_⟩
  · obtain ⟨U, H⟩ := Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη e
    filter_upwards [(U.isOpen.preimage (by fun_prop : Continuous fun y : GL (Fin N) K => (S.π y.det)⁻¹ * S.π x.det)).mem_nhds (x := x) (by simp)] with y m
    simpa [sub_mul] using Ideal.mul_mem_right (η (S.π x.det)⁻¹).1 _ (H _ m)
  · simp only [twistByDetCharacter, h.mul, map_mul, mul_inv, Units.val_mul]; ring

theorem Cen.cont₂ (h : Cen F φ) (h' : Cen F φ') : IsCont (maximalIdeal Λ) fun z : _ × _ => φ (Vec.cen N F z.1) * φ' (Vec.cen M F z.2) :=
  .mul_left ⟨.of_compactSpace _, fun e => (h'.cont.2 e).comp_continuous (cen_cont.comp continuous_snd)⟩ fun e => (h.cont.2 e).comp_continuous (cen_cont.comp continuous_fst)

theorem Cen.mu_eq (h : Cen F φ) {f} (c : E.𝔸 Λ) (e : ∀ g, f g = c * algebraMap Λ _ (φ g)) (α) : mu F s S Λ f α = c * mu F s S Λ (algebraMap Λ _ ∘ φ) α := by
  rw [funext e]; exact (isInt_mu α).smul (MeasureScalarRules.cont_algebraMap h.cont) c

theorem Cen.exists_twist (h : Cen F φ) : ∃ v, IsUnit v ∧ ∀ α, E.twist η hη (mu F s S Λ (algebraMap Λ _ ∘ φ) α) = v * mu F s S Λ (algebraMap Λ _ ∘ twistByDetCharacter S φ η) α := by
  obtain ⟨v, u, e⟩ := EF.Op.exists_twist F s N S Λ η hη
  have t := h.twisted S hη
  let χ : (Z2 p)ˣ →* E.𝔸 Λ := ⟨⟨fun z => algebraMap Λ _ (twistByDetCharacter S φ η (Vec.cen N F z)), by simp [t.one]⟩, by simp [t.mul]⟩
  have c : IsCont (E.𝕀 Λ) χ := ⟨.of_compactSpace _, fun e => ((MeasureScalarRules.cont_algebraMap (E := E) t.cont).2 e).comp_continuous cen_cont⟩
  refine ⟨_, u.isUnit_adic c, fun α => ?_⟩
  rw [e _ (MeasureScalarRules.cont_algebraMap h.cont), ← EF.Op.adic_mul_const u.dist c]
  refine congrArg _ (funext fun z => t.mu_eq s S _ (fun g => .trans ?_ (map_mul (algebraMap Λ (E.𝔸 Λ)) _ _)) α)
  rw [← t.mul, Function.comp_apply, twist_const, Algebra.smul_def, ← map_mul, twistByDetCharacter, map_inv]

variable (F φ φ' Φ) in
structure Term : Prop where
  fst : Cen F φ
  snd : Cen F φ'
  all : Cen F Φ
  inv : EF.Op.RadInv Φ
  eq : ∀ l, EF.Op.cterm Φ l = φ l.1 * φ' l.2

include hη in
theorem Term.twisted (h : Term F φ φ' Φ) : Term F (twistByDetCharacter S φ η) (twistByDetCharacter S φ' η) (twistByDetCharacter S Φ η) := by
  have d (l) (m : Matrix (Fin N) (Fin M) K) : (EF.Op.tri l m).det = l.1.det * l.2.det := (Matrix.det_reindex_self ..).trans (Matrix.det_fromBlocks_zero₂₁ ..)
  have r (m : Matrix (Fin N) (Fin M) K) : (EF.Op.rad m).det = 1 := Units.ext ((d ..).trans (by simp))
  refine ⟨h.fst.twisted S hη, h.snd.twisted S hη, h.all.twisted S hη, fun m i g => by simp only [twistByDetCharacter, h.inv m i, map_mul, r, one_mul], fun l => ?_⟩
  have e := h.eq l
  have u {X : Type} (u : Λˣ) (f : X → Λ) : ∑ᶠ x, u * f x = u * ∑ᶠ x, f x := ((DistribMulAction.toAddEquiv Λ u).map_finsum f).symm
  simp only [EF.Op.cterm, EF.Op.cosetSum, twistByDetCharacter, map_mul, r, one_mul, u, show (EF.Op.levi l).det = l.1.det * l.2.det from Units.ext (d ..), mul_inv] at e ⊢
  rw [← mul_smul_comm, e, Units.val_mul]; ring

variable [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)

variable (F φ φ') in
def kp : E.𝔸 Λ := adic (E.𝕀 Λ) (EF.Op.kappa F s N M S Λ) fun z => algebraMap Λ _ (φ (Vec.cen N F z.1) * φ' (Vec.cen M F z.2))

omit [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] in
theorem le_comap : maximalIdeal Λ ≤ (E.𝕀 Λ).comap (algebraMap Λ _) := fun a m => by
  rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G)]; exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I m)

include Q root
theorem Term.weakSum_of_term (h : Term F φ φ' Φ) {β D} (r : EF.Op.IsRow (a := N) (b := M) F s β D) : HasAdicSumModPowers (fun α => algebraMap _ Λ (D α) • mu F s S Λ (algebraMap Λ _ ∘ Φ) α)
    (kp F s S φ φ' * (mu F s S Λ (algebraMap Λ _ ∘ φ') β.2 * mu F s S Λ (algebraMap Λ _ ∘ φ) β.1)) := by
  have κ := EF.Op.isKappa F s N M S Λ Q root
  have ct (l) : EF.Op.cterm (algebraMap Λ (E.𝔸 Λ) ∘ Φ) l = algebraMap Λ _ (φ l.1 * φ' l.2) := by
    nontriviality E.𝔸 Λ
    have : Module.FaithfullyFlat Λ (E.𝔸 Λ) := ⟨fun m x => by
      rw [eq_maximalIdeal x, Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
      exact ne_top_of_le_ne_top (mt Ideal.jacobson_eq_top_iff.1 bot_ne_top) ((Ideal.map_le_iff_le_comap.2 le_comap).trans (IsAdicComplete.le_jacobson_bot _))⟩
    rw [← h.eq, EF.Op.cterm, EF.Op.cterm, Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg₂ _ (by rw [IsScalarTower.algebraMap_apply _ (Iwasawa Λ G) (E.𝔸 Λ), IsScalarTower.algebraMap_apply _ Λ (Iwasawa Λ G), ← IsScalarTower.algebraMap_apply])
      ((algebraMap Λ (E.𝔸 Λ)).toAddMonoidHom.map_finsum_of_injective (FaithfulSMul.algebraMap_injective Λ _) _).symm
  convert κ.eq β D r _ (MeasureScalarRules.cont_algebraMap h.all.cont) fun m i g => congrArg (algebraMap Λ _) (h.inv m i g) using 1
  rw [kp, ← EF.Op.adic_mul_const κ.dist ((h.fst.cont₂ h.snd).map _ le_comap)]
  refine congrArg _ (funext fun z => ((h.fst.mu_eq s S _ (fun g => ?_) _).trans (mul_assoc ..)).symm)
  refine (h.snd.mu_eq s S _ (fun g' => ?_) _).trans (mul_right_comm ..)
  simp only [ct, h.fst.mul, h.snd.mul, map_mul]; ring

theorem Term.twist_eq (h : Term F φ φ' Φ) {v} (e : ∀ α, E.twist η hη (mu F s S Λ (algebraMap Λ _ ∘ Φ) α) = v * mu F s S Λ (algebraMap Λ _ ∘ twistByDetCharacter S Φ η) α) (α β) :
    E.twist η hη (kp F s S φ φ' * (mu F s S Λ (algebraMap Λ _ ∘ φ') β * mu F s S Λ (algebraMap Λ _ ∘ φ) α)) =
      v * (kp F s S (twistByDetCharacter S φ η) (twistByDetCharacter S φ' η) * (mu F s S Λ (algebraMap Λ _ ∘ twistByDetCharacter S φ' η) β * mu F s S Λ (algebraMap Λ _ ∘ twistByDetCharacter S φ η) α)) := by
  obtain ⟨γ, r, -⟩ := EF.Op.exists_gamma F s (a := N) (b := M) Q
  refine ((h.weakSum_of_term s S Q root (r (α, β))).map (EF.Op.Weak.continuous_twist (E := E) η hη)).unique ?_
  convert ((h.twisted S hη).weakSum_of_term s S Q root (r (α, β))).mul_left v using 2
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, twist_const, e, mul_left_comm]

end ArtinAllFields.EF.An.ContinuationRules
