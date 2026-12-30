import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {G H : Type} [Group G] [Group H] {R : Type} [Field R] {Γ J : Subgroup G}

theorem bijOn_cosets_translate (ι : H →* G) (K : Subgroup H) (hK : ∀ x, ι x ∈ J ↔ x ∈ K) (p : G) (Y₀ : Set H) (Y : Set G)
    (h0 : ∀ y ∈ Y₀, ∀ h ∈ K, y * h ∈ Y₀) (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ Y₀, (p * ι x)⁻¹ * y ∈ J) :
    Set.BijOn (fun c : H ⧸ K => ((p * ι c.out : G) : G ⧸ J)) {c | c.out ∈ Y₀} {c | c.out ∈ Y} := by
  refine ⟨fun c hc => (hY _).2 ⟨_, hc, QuotientGroup.eq.1 (Quotient.out_eq _).symm⟩, fun c _ c' _ e => ?_, fun c hc => ?_⟩
  · have := QuotientGroup.eq.1 e
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, hK, ← QuotientGroup.eq] at this
    simpa using this
  · obtain ⟨x, hx, e⟩ := (hY _).1 hc
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K x
    refine ⟨x, by show _ ∈ Y₀; rw [eh]; exact h0 _ hx _ h.2, ?_⟩
    show ((p * ι _ : G) : G ⧸ J) = c
    rw [eh, map_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ ((hK _).2 h.2), QuotientGroup.eq.2 e]
    simp

theorem hecke_operator_comap (ι : H →* G) (K : Subgroup H) (hK : ∀ x, ι x ∈ J ↔ x ∈ K) (p : G) (Y₀ : Set H) (Y : Set G)
    (h0 : ∀ y ∈ Y₀, ∀ h ∈ K, y * h ∈ Y₀) (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ Y₀, (p * ι x)⁻¹ * y ∈ J) (f : G → R) (hf : IsBiInvariant₂ Γ J f) (g : G) (x : H) :
    hk J Y f (g * ι x * p⁻¹) = hk K Y₀ (fun x => f (g * ι x)) x := by
  refine (finsum_mem_eq_of_bijOn _ (bijOn_cosets_translate ι K hK p Y₀ Y h0 hY) fun c _ => ?_).symm
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul J (p * ι c.out)
  rw [eh]
  refine (hf _ 1 (one_mem _) h h.2).symm.trans ?_
  rw [map_mul]
  congr 1; group

theorem hecke_operator_eq_sum {Y : Set G} (hY : {c : G ⧸ J | c.out ∈ Y}.Finite) (f : G → R) (g : G) :
    hk J Y f g = ∑ c ∈ hY.toFinset, f (g * c.out) := finsum_mem_eq_finite_toFinset_sum _ hY

omit [Field R] in
theorem eq_of_iv_of_doubleCoset_eq {f : G → R} (hf : IsBiInvariant₂ Γ J f) {g g' : G} (e : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g') : f g = f g' :=
  congrArg (Quot.lift f (by rintro a b ⟨γ, hγ, h, hh, rfl⟩; exact (hf _ _ hγ _ hh).symm)) e

variable (S : Set (DoubleCosetQuotient₃ Γ J))
def ExtendByZeroDoubleCosets : (S → R) →ₗ[R] (G → R) where
  toFun v g := if h : Quot.mk _ g ∈ S then v ⟨_, h⟩ else 0
  map_add' v w := by funext g; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext g; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem extendByZeroDoubleCosets_ap (v : S → R) (g : G) : ExtendByZeroDoubleCosets S v g = if h : Quot.mk _ g ∈ S then v ⟨_, h⟩ else 0 := rfl

theorem extendByZeroDoubleCosets_out (v : S → R) (x : S) : ExtendByZeroDoubleCosets S v (Quot.out x.1) = v x := by
  simp [extendByZeroDoubleCosets_ap]

theorem iv_extendByZeroDoubleCosets (v : S → R) : IsBiInvariant₂ Γ J (ExtendByZeroDoubleCosets S v) := fun g γ hγ h hh => by
  have : (Quot.mk _ (γ * g * h) : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g := (Quot.sound ⟨γ, hγ, h, hh, rfl⟩).symm
  simp only [extendByZeroDoubleCosets_ap, this]

theorem extendByZeroDoubleCosets_res {f : G → R} (hf : IsBiInvariant₂ Γ J f) (hs : ∀ c, f (Quot.out c) ≠ 0 → c ∈ S) : ExtendByZeroDoubleCosets S (fun x => f (Quot.out x.1)) = f := by
  funext g
  have := eq_of_iv_of_doubleCoset_eq hf (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))
  rw [extendByZeroDoubleCosets_ap]
  split_ifs with h
  · exact this
  · by_contra H; exact h (hs _ (by rw [this]; exact Ne.symm H))

variable [Fintype S]
theorem extendByZeroDoubleCosets_fs (hS : ∀ g, Quot.mk _ g ∈ S → Finite (DoubleCosetStabilizer Γ J g)) (v : S → R) : HasFiniteDoubleCosetSupport Γ J (ExtendByZeroDoubleCosets S v) := by
  have : ∀ g, ExtendByZeroDoubleCosets S v g ≠ 0 → Quot.mk _ g ∈ S := fun g h => by by_contra H; exact h (dif_neg H)
  exact ⟨iv_extendByZeroDoubleCosets S v, S.toFinite.subset fun c hc => by simpa using this _ hc, fun g h => hS g (this g h)⟩

def InverseStabilizerOrder (x : S) : ℚ := (Nat.card (DoubleCosetStabilizer Γ J (Quot.out x.1)) : ℚ)⁻¹

theorem ms_extendByZeroDoubleCosets_mul [CharZero R] (v : S → R) (F : G → R) : ms Γ J (ExtendByZeroDoubleCosets S v * F) = ∑ x, (InverseStabilizerOrder S x : R) * v x * F (Quot.out x.1) := by
  rw [ms, finsum_eq_sum_of_support_subset (s := S.toFinset), Finset.sum_subtype S.toFinset (p := (· ∈ S)) (by simp)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, extendByZeroDoubleCosets_out, InverseStabilizerOrder]; push_cast; ring
  · intro c hc
    by_contra H
    apply hc
    simp only [Set.coe_toFinset] at H
    simp [extendByZeroDoubleCosets_ap, H]

def HeckeMatrixOnDoubleCosets {Y : Set G} (hY : {c : G ⧸ J | c.out ∈ Y}.Finite) : Matrix S S ℤ :=
  fun x y => ∑ c ∈ hY.toFinset, if Quot.mk _ (Quot.out x.1 * c.out) = y.1 then 1 else 0

theorem heckeMatrix_mulVec_eq_hk {Y : Set G} (hY : {c : G ⧸ J | c.out ∈ Y}.Finite) (v : S → R) :
    ((HeckeMatrixOnDoubleCosets S hY).map (↑)).mulVec v = fun x => hk J Y (ExtendByZeroDoubleCosets S v) (Quot.out x.1) := by
  funext x
  simp only [hecke_operator_eq_sum hY, Matrix.mulVec, dotProduct, Matrix.map_apply, HeckeMatrixOnDoubleCosets]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [extendByZeroDoubleCosets_ap]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩]
    · simp
    · intro y _ hy; rw [if_neg fun e => hy (Subtype.ext e.symm), zero_mul]
    · simp
  · exact Finset.sum_eq_zero fun y _ => by rw [if_neg fun e => h (by rw [e]; exact y.2), zero_mul]

theorem inverseStabilizerOrder_mul_heckeMatrix_symm (hA : MassHeckeAdjoint) (hS : ∀ g, Quot.mk _ g ∈ S → Finite (DoubleCosetStabilizer Γ J g)) {Y : Set G} (hb : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y)
    (hY : {c : G ⧸ J | c.out ∈ Y}.Finite) (hY' : {c : G ⧸ J | c.out ∈ Y⁻¹}.Finite) (x y : S) :
    InverseStabilizerOrder S x * HeckeMatrixOnDoubleCosets S hY x y = InverseStabilizerOrder S y * HeckeMatrixOnDoubleCosets S hY' y x := by
  have := (hA G ℚ Γ J Y _ _ hb (hY.union hY') (extendByZeroDoubleCosets_fs S hS (Pi.single x 1)) (iv_extendByZeroDoubleCosets S (Pi.single y 1))).2
  rw [mul_comm (hk J Y⁻¹ _), ms_extendByZeroDoubleCosets_mul, ms_extendByZeroDoubleCosets_mul] at this
  simp only [← congrFun (heckeMatrix_mulVec_eq_hk S hY _), ← congrFun (heckeMatrix_mulVec_eq_hk S hY' _)] at this
  simpa [Pi.single_apply] using this

theorem span_rational_eq_comap_extendByZero [CharZero R] (C : Submodule R (G → R)) (hL : ∀ f ∈ C, ∀ L : R →+ R, (fun g => L (f g)) ∈ C) :
    Submodule.span R ((fun (u : S → ℚ) x => (u x : R)) '' {u | ExtendByZeroDoubleCosets S (fun x => (u x : R)) ∈ C}) = C.comap (ExtendByZeroDoubleCosets S) := by
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact hu)) fun v hv => ?_
  let b := Module.Basis.ofVectorSpace ℚ R
  have : v = ∑ i ∈ Finset.univ.biUnion fun x => (b.repr (v x)).support, b i • fun x => ((b.repr (v x) i : ℚ) : R) := by
    funext x
    conv_lhs => rw [← b.linearCombination_repr (v x), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun x => (b.repr (v x)).support) (Finset.mem_univ x)) _ (by simp)]
    simp [Rat.smul_def, mul_comm]
  rw [this]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  have := hL _ hv ((Rat.castHom R).toAddMonoidHom.comp (b.coord i).toAddMonoidHom)
  convert this using 1
  refine iff_of_eq (congrArg (· ∈ C) (funext fun g => ?_))
  simp only [extendByZeroDoubleCosets_ap]
  split_ifs <;> simp
end PadicSections.G.FunctionFieldLanglands.B2
