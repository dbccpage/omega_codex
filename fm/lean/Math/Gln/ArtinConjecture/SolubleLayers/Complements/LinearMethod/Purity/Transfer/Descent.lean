import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LevelDescent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Theta
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Filter Function Chars
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) [NormedAlgebra ℚ_[p] C]
  {κ G : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] {L : LimitField p} {S T : Set (Place p)}

variable [D.B.Over L.toSubgroup] [lv : Fact (IsLevel L.toSubgroup S)] [lT : Fact (IsLevel L.toSubgroup T)] (ok : P.Ok L.toSubgroup)

theorem exists_eul (sub : D.pR ⊆ S) (le : S ⊆ T) (M : Submonoid (Iwasawa O.WW (Cl L.toSubgroup S)))
    (hM : ∀ w ∈ T \ S, ∀ φ : L.toSubgroup, w.IsFrob L φ → (P.H L.toSubgroup w).aeval (Iwasawa.of O.WW (toCl _ S φ)) ∈ M) :
    ∃ e ∈ M, Fam.down D.B le_rfl le (.id _) (P.Θ ok false T true) = algebraMap _ _ e * P.Θ ok false S true := by
  refine System.prime_induction lT.1.1 (P := fun Z => ∀ U [Fact (IsLevel L.toSubgroup U)] (le : S ⊆ U), S ∪ Z = U →
    ∃ e ∈ M, Fam.down D.B le_rfl le (.id _) (P.Θ ok false U true) = algebraMap _ _ e * P.Θ ok false S true) ?_ ?_ T le (Set.union_eq_right.2 le)
  · intro U _ le e
    obtain rfl : S = U := by simpa using e
    exact ⟨1, one_mem _, by rw [map_one, one_mul]; exact Lead.map_self _ ((toCl_surjective _ _).forall.2 (map_toCl' le)) _⟩
  intro Y _ hY w m n ih U _ le e
  rw [← Set.union_assoc] at e
  by_cases k : w ∈ S
  · exact ih U le ((Set.union_eq_left.2 ((System.prime_subset lv.1.stable k).trans Set.subset_union_left)).symm.trans e)
  have := Fact.mk (lv.1.union hY)
  obtain ⟨a, ma, ih⟩ := ih _ Set.subset_union_left rfl
  obtain ⟨φ, f⟩ := w.exists_isFrob L
  have l := Set.subset_union_left.trans e.le
  have st := (P.isΘ ok false (S := U)).norm P.laws (φ := ⟨φ, f.1⟩) (show w ∉ S ∪ Y from not_or.2 ⟨k, n⟩) e.symm f (P.isΘ ok false)
    ((P.H_spec _ w).2 L rfl ok fun h => k (sub h)) l true
  refine ⟨_, mul_mem (hM w ⟨m, k⟩ ⟨φ, f.1⟩ f) ma, (Lead.map_map (Fam.isHom_map D.B le_rfl l) (Fam.isHom_map D.B le_rfl Set.subset_union_left) _
    ((toCl_surjective _ _).forall.2 fun g => by simp only [map_toCl']) _).symm.trans ((congrArg _ st).trans ?_)⟩
  rw [map_mul, map_mul, mul_assoc, ← ih]
  congr 1
  simp [Fam.eul, ← Polynomial.aeval_algHom_apply, map_toCl']

theorem exists_down (inj : Injective ι) (wide : Multivectors.Wide D.B D.pR (Fam.Ch.res (Fam.br D false) (P.le ok)) S) (le : S ⊆ T)
    (χ₀ : Chars (Cl L.toSubgroup S) C) (π : Cl L.toSubgroup S →ₜ* G) (mv : ∀ w ∈ T \ S, ∀ φ : L.toSubgroup, w.IsFrob L φ → π (toCl _ S φ) ≠ 1) :
    ∃ f : Chars G C → C, Hol f ∧ f ≠ 0 ∧ ∀ χ, f χ ≠ 0 → (∀ v, Multivectors.Good (P.blk ok false (χ₀ * χ.comp π) v)) →
      ∀ y : Finset κ → Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], (∀ J, Tame (y J)) →
      (∃ F : _ → Multivectors.Multi (P.blk ok false ((χ₀ * χ.comp π).comp (Cl.map le_rfl le))),
        LagrangianBundles.PureAt ((P.mv ok false).z T) (fun J => (y J).comp (Cl.map le_rfl le)) ((χ₀ * χ.comp π).comp (Cl.map le_rfl le)) F) →
      ∃ F : _ → Multivectors.Multi (P.blk ok false (χ₀ * χ.comp π)), LagrangianBundles.PureAt ((P.mv ok false).z S) y (χ₀ * χ.comp π) F := by
  have pt := (P.mv ok false).point
  have := isDomain_holAlg G C
  let j : Iwasawa O.WW (Cl L.toSubgroup S) →+* holAlg G C C :=
    (RingHom.pi fun χ : Chars G C => pt.evHom (χ₀ * χ.comp π)).codRestrict (holAlg G C C) fun a => (pt.hol_ev a).affine χ₀ π
  obtain ⟨e, m, n⟩ := exists_eul P ok wide.sub le ((nonZeroDivisors _).comap j) fun w m φ f => mem_nonZeroDivisors_of_ne_zero fun z => by
    obtain ⟨χ, n⟩ := exists_eval_ne pt inj (mv w m φ f) (H := ((P.H L.toSubgroup w).map ι).comp (.C (χ₀ (toCl _ S φ) : C) * .X)) fun z => by
      simpa [Polynomial.eval_map, -Polynomial.eval_zero_map, (P.H_spec _ w).1] using congrArg (Polynomial.eval 0) z
    exact n (by simpa [Polynomial.eval_map] using (Mod.LimitEulerPolynomials.ev_aeval pt _ (χ₀ * χ.comp π)).symm.trans (congrArg (·.1 χ) z))
  refine ⟨_, (j e).2, fun z => nonZeroDivisors.ne_zero m (Subtype.ext z), fun χ (ne : ev ι e (χ₀ * χ.comp π) ≠ 0) => ?_⟩
  generalize χ₀ * χ.comp π = χ at ne ⊢
  have a := ((P.mv ok false).hasΘ _ wide).2 true
  have norm := (P.mv ok false).norm wide le (pt.hol_ev e) (by
    filter_upwards [Edge.val_map (C := C) _ pt (Fam.isHom_map D.B (L := L) le_rfl le) (.id _) (((P.mv ok false).hasΘ _ (wide.mono le)).2 true),
      (Fam.edge D.B L S).val_algebraMap (C := C) pt, (Fam.edge D.B L S).val_mul (C := C) pt (Bdry.isOver_algebraMap e) a] with ψ h1 h2 h3
    rw [← h2, ← h3]; exact h1.symm.trans (congrArg ((Fam.edge D.B L S).val ι · ψ) n))
  rw [blk_map]
  rintro good y tm ⟨F, h⟩
  refine ⟨fun J => (ev ι e χ)⁻¹ • F J, fun J x => ?_, fun s => ?_⟩
  · have l := Crys.Lead.of_approx ((pt.hol_ev (C := C) e).affine χ (y J) _ Crys.Disc.affinoid)
    simp only [Crys.Lead, pow_zero, inv_one, one_smul, show (1 : Crys.Disc p C).comp (y J) = 1 from rfl, mul_one] at l
    refine ((l.inv₀ ne).mul (h.lead J x)).congr' ((l.eventually_ne ne).mono fun θ n => ?_)
    have := congrArg (· x) (norm (χ * θ.comp (y J)) (δ := P.blk ok false χ) (by ext v i u; simp [Multivectors.blk, (tm J).locs D]) fun v => (good v).1)
    exact (mul_div_assoc' ..).trans (congrArg (· / _) ((inv_mul_eq_iff_eq_mul₀ n).2 this))
  · classical
    have : Nonempty (Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP L => v.K) :=
      ((Mod.mem_E₀_iff (B := D.B) (N := D.basic.N) L ⟨1, 0, (Fact.out : p.Prime).pos.trans_eq D.N_eq.symm⟩).1 (one_mem _)).nonempty
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (ev ι e χ)⁻¹ (Fintype.card_pos_iff.2 this)
    rw [← e]; exact (h.gauss s).smul c

end ArtinSoluble.L.Purity₂.Tr
