import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.TwistedCombinations
import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.GeometricSubgroupClosure
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison
variable {ka : Type} [Field ka] [Finite ka] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
variable (ka A) in
def ConstantsFixingSubgroup₃ (m : ℕ) : Subgroup (FractionFieldGaloisGroup A) where
  carrier := {g | ∀ x : FractionFieldClosure A, x ^ Nat.card ka ^ m = x → g x = x}
  mul_mem' := fun {a b} ha hb x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha x hx => by
    conv_lhs => rw [← ha x hx]
    exact a.symm_apply_apply x
instance (m : ℕ) : (ConstantsFixingSubgroup₃ ka A m).Normal := ⟨fun a ha g x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha _ (by rw [← map_pow, hx])]; exact g.apply_symm_apply x⟩
theorem closed_Gm (m : ℕ) : IsClosed (ConstantsFixingSubgroup₃ ka A m : Set (FractionFieldGaloisGroup A)) := by
  have : (ConstantsFixingSubgroup₃ ka A m : Set (FractionFieldGaloisGroup A)) = ⋂ x, ⋂ _ : x ^ Nat.card ka ^ m = x, {g : FractionFieldGaloisGroup A | g x ∈ ({x} : Set _)} := by ext g; simp; rfl
  rw [this]; exact isClosed_iInter fun x => isClosed_iInter fun _ => closed x _
theorem fix_mul {M : Type} [Monoid M] {q m : ℕ} {x : M} (h : x ^ q ^ m = x) (k : ℕ) : x ^ q ^ (m * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
theorem act {m k : ℕ} (hm : 1 ≤ m) {g : FractionFieldGaloisGroup A} (hg : Deg ka g k) {x : FractionFieldClosure A} (hx : x ^ Nat.card ka ^ m = x) : g x = x ^ Nat.card ka ^ k := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, zero_pow (pow_ne_zero k (Nat.card_pos (α := ka)).ne')]
  have : 1 < Nat.card ka ^ m := Nat.one_lt_pow (by omega) Finite.one_lt_card
  refine hg x (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ka ^ m - 1, by omega, mul_right_cancel₀ h0 ?_⟩)
  rw [← pow_succ, Nat.sub_add_cancel this.le, hx, one_mul]
theorem mem_iff {m k : ℕ} (hm : 1 ≤ m) {g : FractionFieldGaloisGroup A} (hg : Deg ka g k) : g ∈ ConstantsFixingSubgroup₃ ka A m ↔ m ∣ k := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨s, rfl⟩ x hx
    rw [act hm hg hx, fix_mul hx]
  by_contra hn
  have hr : 0 < k % m := Nat.pos_of_ne_zero fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have := Fintype.ofFinite ka
  obtain ⟨p, hp, f, hp', hf⟩ := FiniteField.card' ka
  have := charP_of_injective_algebraMap (algebraMap ka (FractionFieldClosure A)).injective p
  have hs := galois_poly_separable (K := FractionFieldClosure A) p (Nat.card ka ^ m)
    (dvd_pow (by rw [Nat.card_eq_fintype_card, hf]; exact dvd_pow_self _ f.2.ne') (by omega))
  have h1 := Nat.one_lt_pow (n := m) (by omega) hq
  have h2 := Nat.one_lt_pow hr.ne' hq
  have h3 : (X ^ Nat.card ka ^ m - X : (FractionFieldClosure A)[X]).roots ≤ (X ^ Nat.card ka ^ (k % m) - X : (FractionFieldClosure A)[X]).roots := by
    rw [Multiset.le_iff_subset (nodup_roots hs)]
    intro x hx
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1)] at hx
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h2)]
    simp only [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] at hx ⊢
    have := act hm hg hx
    rw [h x hx, ← Nat.div_add_mod k m, pow_add, pow_mul, fix_mul hx] at this
    exact this.symm
  have h4 := Multiset.card_le_card h3
  rw [IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq _ h1,
    FiniteField.X_pow_card_sub_X_natDegree_eq _ h2] at h4
  exact absurd h4 (not_le.2 (Nat.pow_lt_pow_right hq (Nat.mod_lt _ hm)))
variable {F : FractionFieldGaloisGroup A} {m : ℕ}
theorem deg_pow_of_deg_one (hF : Deg ka F 1) (k : ℕ) : Deg ka (F ^ k) k := by simpa using deg_pow hF k
theorem dec (hF : Deg ka F 1) (hm : 1 ≤ m) (g : FractionFieldGaloisGroup A) : ∃ r, r < m ∧ ∃ h ∈ ConstantsFixingSubgroup₃ ka A m, h ∈ closure {x | ∃ k, Deg ka x (m * k)} ∧ g = F ^ r * h := by
  obtain ⟨r, hr, w, hw, s, hs, rfl⟩ := dens hm (deg_pow_of_deg_one hF m) g
  have : (F ^ r)⁻¹ * w * s ∈ closure {x | ∃ k, Deg ka x (m * k)} := by
    refine map_mem_closure (f := fun s => (F ^ r)⁻¹ * w * s) (by fun_prop) hs ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simpa using deg_mul (deg_zero.2 (geo_of (deg_pow_of_deg_one hF r) hw)) (deg_pow (deg_pow_of_deg_one hF m) k)⟩
  refine ⟨r, hr, _, (closed_Gm m).closure_subset_iff.2 ?_ this, this, by group⟩
  rintro x ⟨k, hk⟩
  exact (mem_iff hm hk).2 ⟨k, rfl⟩
theorem cl (hF : Deg ka F 1) (hm : 1 ≤ m) {g : FractionFieldGaloisGroup A} (hg : g ∈ ConstantsFixingSubgroup₃ ka A m) : g ∈ closure {x | ∃ k, Deg ka x (m * k)} := by
  obtain ⟨r, hr, h, hh, h1, rfl⟩ := dec hF hm g
  rw [Nat.eq_zero_of_dvd_of_lt ((mem_iff hm (deg_pow_of_deg_one hF r)).1 ((Subgroup.mul_mem_cancel_right _ hh).1 hg)) hr]
  simpa using h1
theorem idx (hF : Deg ka F 1) (hm : 1 ≤ m) : (ConstantsFixingSubgroup₃ ka A m).index ∣ m := by
  rw [Subgroup.index, ← orderOf_eq_card_of_forall_mem_zpowers (g := (F : FractionFieldGaloisGroup A ⧸ ConstantsFixingSubgroup₃ ka A m)), orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff]
  · exact (mem_iff hm (deg_pow_of_deg_one hF m)).2 dvd_rfl
  · rintro ⟨g⟩
    obtain ⟨r, -, h, hh, -, rfl⟩ := dec hF hm g
    refine ⟨r, ?_⟩
    show _ = ((F ^ r * h : FractionFieldGaloisGroup A) : FractionFieldGaloisGroup A ⧸ ConstantsFixingSubgroup₃ ka A m)
    simp [(QuotientGroup.eq_one_iff h).2 hh]
theorem anti {c : ℕ} (hc : c ∣ m) : ConstantsFixingSubgroup₃ ka A m ≤ ConstantsFixingSubgroup₃ ka A c := fun g hg x hx => by
  obtain ⟨k, rfl⟩ := hc; exact hg x (fix_mul hx k)
theorem sup (hF : Deg ka F 1) (hm : 1 ≤ m) {c : ℕ} (hc : c ∣ m) : ConstantsFixingSubgroup₃ ka A m ⊔ Subgroup.zpowers (F ^ c) = ConstantsFixingSubgroup₃ ka A c := by
  have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hc hm
  refine le_antisymm (sup_le (anti hc) (Subgroup.zpowers_le.2 ((mem_iff hc1 (deg_pow_of_deg_one hF c)).2 dvd_rfl))) fun g hg => ?_
  obtain ⟨r, hr, h, hh, -, rfl⟩ := dec hF hm g
  obtain ⟨k, rfl⟩ := (mem_iff hc1 (deg_pow_of_deg_one hF r)).1 ((Subgroup.mul_mem_cancel_right _ (anti hc hh)).1 hg)
  exact mul_mem (Subgroup.mem_sup_right ⟨k, by simp [pow_mul]⟩) (Subgroup.mem_sup_left hh)
theorem top (hF : Deg ka F 1) (hm : 1 ≤ m) : ConstantsFixingSubgroup₃ ka A m ⊔ Subgroup.zpowers F = ⊤ := eq_top_iff.2 fun g _ => by
  obtain ⟨r, hr, h, hh, -, rfl⟩ := dec hF hm g
  exact mul_mem (Subgroup.mem_sup_right ⟨r, by simp⟩) (Subgroup.mem_sup_left hh)
theorem cen (hF : Deg ka F 1) (R : LadicGaloisSystem l A) (hs : R.Simple) (hf : R.HasFiniteDeterminant) : ∃ n, 1 ≤ n ∧ ∃ (la : PadicAlgCl l) (M : ℕ), 1 ≤ M ∧ la ^ M = 1 ∧
    ∀ g ∈ ConstantsFixingSubgroup₃ ka A n, g ∈ closure {x | ∃ k, ∃ w ∈ G0 A, (R.ρ x).val = la ^ k • (R.ρ w).val} := by
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  obtain ⟨n, hn, g, hg, h⟩ := cen_holds l (FractionFieldGaloisGroup A) (G0 A) F 1 (fun _ => R.d) (fun _ => R.ρ) closed_G0 (eq_top_iff.2 fun g _ => by
    refine closure_mono ?_ (dense le_rfl hF g)
    rintro x ⟨k, hk⟩
    have := mul_mem (Subgroup.mem_sup_right (S := G0 A) (T := Subgroup.zpowers F) (x := F ^ k) ⟨k, by simp⟩) (Subgroup.mem_sup_left (geo_of (deg_pow_of_deg_one hF k) hk))
    simpa using this) (fun _ => R.cont) (R.fin.imp fun E h => ⟨h.1, fun _ => h.2⟩) fun _ => hs.2
  obtain ⟨la, hla⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (h 0)
  have hz : Deg ka (F ^ n * g) n := deg_mul (deg_pow_of_deg_one hF n) (deg_zero.2 hg)
  generalize F ^ n * g = z at hla hz
  have h1 : ∀ k, (R.ρ (z ^ k)).val = la ^ k • 1 := fun k => by
    rw [map_pow, Units.val_pow_eq_pow_val, ← hla, ← map_pow, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h2 : IsOfFinOrder (Matrix.GeneralLinearGroup.det (R.ρ z)) := by
    rw [← finite_powers]
    refine Set.Finite.of_finite_image (hf.subset ?_) Units.val_injective.injOn
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨z ^ k, by simp⟩
  obtain ⟨M, hM, h3⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
  refine ⟨n, hn, la, M * R.d, Nat.mul_pos hM hs.1, ?_, fun x hx => closure_mono ?_ (cl hF hn hx)⟩
  · have := congrArg Units.val h3
    rw [← map_pow, ← map_pow, Matrix.GeneralLinearGroup.val_det_apply, h1] at this
    simpa [pow_mul] using this
  · rintro x ⟨k, hk⟩
    refine ⟨k, _, geo_of (deg_pow hz k) hk, ?_⟩
    rw [← one_mul (R.ρ (_ * x)).val, ← smul_mul_assoc, ← h1, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.GeometricSubgroupClosure
