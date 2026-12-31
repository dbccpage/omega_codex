import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.StablePosition
open Blk (Weil weil gal recip H Conj ofChar Near)
open Module Filter
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NontriviallyNormedField C] {c : Cocycle N B K C}
  {F F' : PField p} {g g' : 𝔾 p} {i : Fin N} {δ : Fˣ →ₜ* Cˣ} {δ' : F'ˣ →ₜ* Cˣ} {χ χ' : PadicAbsoluteGaloisGroup₂ p → Cˣ} {S : Set (Place p)}

def IsContinuousCharacterOn₃ {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (χ : G → Cˣ) : Prop := ∃ f : U →ₜ* Cˣ, ∀ u, f u = χ u

theorem cc_iff {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {χ : G → Cˣ} : IsContinuousCharacterOn₃ U χ ↔ IsChar U χ ∧ ContinuousOn χ U :=
  ⟨fun ⟨f, e⟩ => ⟨fun a x b y => by rw [← e ⟨a, x⟩, ← e ⟨b, y⟩, ← map_mul, e]; rfl, continuousOn_iff_continuous_restrict.2 (f.continuous.congr e)⟩,
    fun h => ⟨⟨h.1.hom, h.2.restrict⟩, fun _ => rfl⟩⟩

theorem exists_field {U : Subgroup (PadicAbsoluteGaloisGroup₂ p)} (o : IsOpen (U : Set (PadicAbsoluteGaloisGroup₂ p))) : ∃ F : PField p, FiniteDimensional ℚ_[p] F ∧ F.fixingSubgroup = U :=
  have e : (IntermediateField.fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rwa [e]), e⟩

theorem le_of (h : F'.fixingSubgroup ≤ F.fixingSubgroup) : F ≤ F' :=
  ((IntermediateField.le_iff_le _ _).2 h).trans (InfiniteGalois.fixedField_fixingSubgroup F').le

theorem hasQuad [HasQuad F] (h : F'.fixingSubgroup ≤ F.fixingSubgroup) : HasQuad F' := ⟨fun x e => le_of h (HasQuad.mem x e)⟩

theorem exists_fits [FiniteDimensional ℚ_[p] F'] (h : c.Fits g i δ χ) (le : F'.fixingSubgroup ≤ F.fixingSubgroup) (k : IsContinuousCharacterOn₃ F'.fixingSubgroup χ') :
    ∃ δ' : F'ˣ →ₜ* Cˣ, c.Fits g i δ' χ' := by
  have := h.fin
  have ⟨f', e'⟩ := k
  obtain ⟨f, e⟩ := cc_iff.2 ⟨h.isChar.mono le, h.cont.mono le⟩
  have r := Blk.recip_conj (s := 1) (j := IntermediateField.inclusion (le_of le)) fun _ => rfl
  obtain ⟨n, r⟩ : ∃ n : F'ˣ →ₜ* Fˣ, ∀ w, n (recip w) = recip ⟨w.1, le w.2⟩ :=
    ⟨⟨Blk.normAlong (IntermediateField.inclusion (le_of le)), (Blk.isOpenMap_recip.isQuotientMap (map_continuous _) Blk.recip_surjective).continuous_iff.2
      (.congr (by fun_prop) r)⟩, fun w => (r w).symm.trans (by simp)⟩
  refine ⟨δ.comp n / onUnits f * onUnits f', ‹_›, fun u m => h.le u (le m), (cc_iff.1 k).1, (cc_iff.1 k).2, fun w => ?_⟩
  change δ (n _) / onUnits f _ * onUnits f' _ = _
  rw [r, h.eq, Blk.onUnits_recip, Blk.onUnits_recip, e, e']
  exact congrArg (· * _) (mul_div_cancel_right _ _)

theorem conj (h : c.Fits g i δ χ) (h' : c.Fits g' i δ' χ') {s} (e : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K)
    (k : ∀ u ∈ F'.fixingSubgroup, (gal s)⁻¹ * u * gal s ∈ F.fixingSubgroup ∧ χ ((gal s)⁻¹ * u * gal s) = χ' u) : Conj s (ofChar δ) (ofChar δ') := by
  refine ⟨fun w => (k (gal w.1) w.2).1, fun w => Matrix.ext fun _ _ => congrArg Units.val ?_⟩
  rw [h.eq, h'.eq]
  refine congrArg₂ _ (mul_left_cancel (a := c.c s g i) ?_) (k (gal w.1) w.2).2
  rw [← c.inv w g' i _ e, mul_inv_cancel_left, mul_comm _ (c.c w _ _), ← c.mul, ← c.inv s g i _ (h.le _ (k (gal w.1) w.2).1)]
  simpa [B.dec_apply, mul_assoc] using (c.mul s (s⁻¹ * w * s) g i).symm

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [B.Over L.toSubgroup] [Fact (IsLevel L.toSubgroup S)]
  [IsFiniteZpModule p (Cl L.toSubgroup S)] [FiniteDimensional ℚ_[p] F]

variable (S) in
theorem exists_isLocal (le : ∀ u ∈ F.fixingSubgroup, B.dec g u ∈ L) :
    ∃ φ : Fˣ →ₜ* _, Blk.IsLocal (B.edge (toCl L.toSubgroup S)) φ ∧ ∀ w, φ (recip w) = cl L.toSubgroup S (B.dec g (gal w.1)) := by
  obtain ⟨φ, e⟩ : ∃ φ : Fˣ →ₜ* Cl L.toSubgroup S, ∀ w, φ (recip w) = toCl L.toSubgroup S ⟨B.dec g (gal w.1), le _ w.2⟩ :=
    ⟨_, Blk.onUnits_recip ((toCl L.toSubgroup S).comp ⟨((B.dec g).toMonoidHom.comp F.fixingSubgroup.subtype).codRestrict L.toSubgroup fun u => le u u.2,
      ((B.dec g).continuous.comp continuous_subtype_val).subtype_mk _⟩)⟩
  refine ⟨φ, ⟨B.sign g, Blk.recip_surjective.forall.2 fun w l => ?_⟩, fun w => (e w).trans (cl_of_mem _).symm⟩
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have d := Blk.norm_recip w
  rw [Pow.norm_of_sub_one l, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (by simpa using (Fact.out : p.Prime).ne_one), neg_eq_zero] at d
  have m : B.dec g (gal w.1) ∈ (B.place g).I := B.dec_mem_I.2 ((Blk.exists_weil_iff _ 0).1 ⟨_, rfl, d⟩)
  refine ⟨Subgroup.mem_iSup_of_mem (B.place g) (Subgroup.mem_iSup_of_mem (B.place_mem g) ⟨⟨_, le _ w.2⟩, m, (e w).symm⟩), ?_⟩
  rw [e, B.edge_ℓ, Base.HasEll.ellOn_apply, toAdd_ofAdd, B.ell_inertia m, B.eps_dec, Blk.algNorm_recip, d, zpow_zero, mul_one]; rfl

variable (B F g) in
structure Runs (Y : Chars (Cl L.toSubgroup S) C → PadicAbsoluteGaloisGroup₂ p → Cˣ) : Prop where
  le : ∀ u ∈ F.fixingSubgroup, B.dec g u ∈ L
  eq : ∃ χ : PadicAbsoluteGaloisGroup₂ p → Cˣ, ∀ a u, Y a u = χ u * a (cl L.toSubgroup S (B.dec g u))

variable (c i) in
theorem Runs.near {Y} (h : Runs B F g Y) (n) : ∀ᶠ a in (B.edge (toCl L.toSubgroup S)).near C, ∀ δ : Fˣ →ₜ* Cˣ, c.Fits g i δ (Y a) → Near n δ := by
  by_cases ex : ∃ a, ∃ δ : Fˣ →ₜ* Cˣ, c.Fits g i δ (Y a)
  swap; exact .of_forall fun a δ f => (ex ⟨a, δ, f⟩).elim
  obtain ⟨b, η, k⟩ := ex
  obtain ⟨le, χ, h⟩ := h
  obtain ⟨φ, l, e⟩ := exists_isLocal S le
  refine (l.near (C := C) (η / b.comp φ) n).mono fun a H δ f => H δ (Blk.recip_surjective.forall.2 fun w _ => congrArg Units.val (?_ : _ = a _ * (η _ / b (φ _))))
  rw [f.eq, k.eq, h, h, e, ← mul_assoc, ← mul_assoc, mul_div_cancel_right, mul_comm]

end ArtinSoluble.L.Purity₂.Mod.StablePosition
