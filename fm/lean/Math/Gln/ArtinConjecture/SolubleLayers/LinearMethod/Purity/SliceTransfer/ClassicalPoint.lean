import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.BoundaryLeadingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LeadingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.PointDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Descent
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} {σ κ G : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

attribute [local instance 100000] Ring.toIntAlgebra

theorem val_aeval {O : Fam.Coef p} {ι : O.WW →+* C} (hι : IsPoint ι) {d : σ → E.𝔸 O.WW} (o : ∀ s, (d s).IsOver) (F : MvPolynomial σ ℤ) :
    (F.aeval d).IsOver ∧ ∀ᶠ θ in E.near C, E.val ι (F.aeval d) θ = F.aeval fun s => E.val ι (d s) θ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    rw [← map_intCast (algebraMap (Iwasawa O.WW G) (E.𝔸 O.WW))]
    exact ⟨Bdry.isOver_algebraMap _, (E.val_algebraMap hι).mono fun θ e => (e _).trans (map_intCast (hι.evHom θ) a)⟩
  | add _ _ a b =>
    simp only [map_add]
    exact ⟨a.1.add b.1, by filter_upwards [a.2, b.2, E.val_add hι a.1 b.1] with θ a b c; rw [c, a, b]⟩
  | mul_X _ i a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact ⟨a.1.mul (o i), by filter_upwards [a.2, E.val_mul hι a.1 (o i)] with θ a c; rw [c, a]⟩

theorem general [Finite σ] {u : σ → E.𝔸 X.Λ} {R : (σ → C) → Prop} (h : ∀ᶠ v in gen C u, R v) [IsDomain (E.𝔸 X.Λ)] : ∃ b ≠ 0,
    ∀ (y : Fam.Pt p X.Λ) (ι : y.C.WW →+* C), y.f b ≠ 0 → IsPoint ι → (∀ s, (E.spec y.f (u s)).IsOver) →
      ∃ x : E.𝔸 y.C.WW, x.IsOver ∧ x ≠ 0 ∧ ∀ᶠ θ in E.near C, E.val ι x θ ≠ 0 → R fun s => E.val ι (E.spec y.f (u s)) θ := by
  obtain ⟨F, ne, h⟩ := exists_of_gen h
  have := mt (fun k => E.eq_zero_of_spec (fun y : {y : Fam.Pt p X.Λ // E.spec y.f (F.aeval u) = 0} => y.1.f) k (x := F.aeval u) (·.2)) ne
  simp only [not_forall] at this
  obtain ⟨b, z, b₀⟩ := this
  refine ⟨b, b₀, fun y ι n hι o => ⟨_, (val_aeval hι o F).1, fun e => n (z ⟨y, (map_aeval_int₃ ..).trans e⟩), ?_⟩⟩
  obtain ⟨S, e⟩ := IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval (R := ℤ) u))
  filter_upwards [(val_aeval hι o F).2, (eventually_all_finset S).2 fun F _ => (val_aeval hι o F).2, E.val_zero hι] with θ a b z n
  refine h _ (fun F m => Submodule.span_le (p := RingHom.ker (MvPolynomial.aeval (R := ℤ) _)) |>.2 (fun F m => ?_) (e.ge m)) (a ▸ n)
  rw [SetLike.mem_coe, RingHom.mem_ker, ← b F m, ← map_aeval_int₃, RingHom.mem_ker.1 (e.le (Submodule.subset_span m)), map_zero, z]

theorem padic_eq (f : ℤ_[p] →+* C) {M : ℝ} (h : ∀ a, ‖f a‖ ≤ M) (a) : f a = algebraMap ℚ_[p] C a := by
  have lt : ‖(p : C)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap']; exact Padic.norm_p_lt_one
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← zero_mul (M + 1)]
  refine ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const _) fun n => ?_
  obtain ⟨z, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
  rw [show f a - algebraMap ℚ_[p] C a = (p : C) ^ n * (f z - algebraMap ℚ_[p] C z) by rw [sub_eq_iff_eq_add.1 e]; simp; ring, norm_mul, norm_pow]
  gcongr
  exact norm_sub_le_of_le (h z) (by simpa using z.norm_le_one)

def IsHalf {S : Set (Place p)} (χ : Chars (Cl D.K.toSubgroup S) C) : Prop := ∀ g, χ (toCl _ S g) = algebraMap ℚ_[p] C (D.sqrtEps g : ℤ_[p])

variable (C) in
theorem exists_half (T : SliceModulus D) : ∃ χ : Chars (Cl D.K.toSubgroup T.S) C, IsHalf χ := by
  let f : ℤ_[p] →* C := ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom).toMonoidHom
  refine ⟨⟨(Units.map f).comp (Fam.CentralTwist.half D ℤ_[p] le_rfl T.S), ?_⟩, fun g => rfl⟩
  exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    ((Continuous.units_map f ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val)).comp (Continuous.of_coeHom_comp (f := D.sqrtEps) D.sqrtEps_spec.2.2))

variable [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {y : Fam.Pt p X.Λ} {ι : y.C.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] {P : Mod.Point V 𝔏 ι} {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (ArtinSoluble.G.Can.BundledLayer.K D.toR).Splits Q) {𝒯 : Fam.Tower D X.Λ} {χ₁ : Chars (Cl D.K.toSubgroup T.S) C} (half : IsHalf χ₁)

theorem ramifiedPlaces_subset_modulus (T : SliceModulus D) : D.pR ⊆ T.S := Set.union_subset T.lv.level.pPlaces_subset T.R_subset

end ArtinSoluble.L.Purity₂.Tr
