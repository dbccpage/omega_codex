import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.CommonSeries
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists DoubleCosetMass
section
variable {G Om : Type} [Group G] [Field Om]
theorem cosetSum_fubini {J H : Subgroup G} (le : J ≤ H) {F : G → Om} (h : IsRightInvariantFiniteSupport J F) : CosetSum₅ J F = ∑ᶠ q : G ⧸ H, CosetSum₅ J fun y => if y ∈ H then F (q.out * y) else 0 := by
  refine (fib (fun c : G ⧸ J => (c.out : G ⧸ H)) _ h.2).trans (finsum_congr fun q => ?_)
  have := (Sm_comp_mul_left J (F := fun y => if (y : G ⧸ H) = q then F y else 0) (fun g u hu => by simp only [h.1 g u hu, QuotientGroup.mk_mul_of_mem g (le hu)]) q.out).1
  refine Eq.trans (finsum_congr fun c => finsum_eq_if) (this.symm.trans (congrArg (CosetSum₅ J) (funext fun y => if_congr ?_ rfl rfl)))
  conv_lhs => rw [eq_comm]; lhs; rw [← q.out_eq']
  rw [QuotientGroup.eq, inv_mul_cancel_left]
theorem cosetSum_eq_zero_of_nontrivial_multiplier {J H : Subgroup G} (le : J ≤ H) {F : G → Om} (h : IsRightInvariantFiniteSupport J F) (e : ∀ g, ∃ u ∈ H, ∃ c, c ≠ 1 ∧ ∀ y ∈ H, F (g * (u * y)) = c * F (g * y)) : CosetSum₅ J F = 0 := by
  rw [cosetSum_fubini le h]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  obtain ⟨u, hu, c, c1, e⟩ := e q.out
  have := (Sm_comp_mul_left J (F := fun y => if y ∈ H then F (q.out * y) else 0) (fun g v hv => by simp only [← mul_assoc, h.1 _ v hv, mul_mem_cancel_right (le hv)]) u).1
  rw [show (fun y => if u * y ∈ H then F (q.out * (u * y)) else 0) = fun y => c * if y ∈ H then F (q.out * y) else 0 from funext fun y => by
    rw [mul_mem_cancel_left hu]; split_ifs with a; exacts [e y a, (mul_zero _).symm], Sm_const_mul] at this
  exact by_contra fun z => c1 (mul_right_cancel₀ z (this.trans (one_mul _).symm))
theorem cosetSum_subgroup_eq_relIndex_mul [CharZero Om] (lv : MassLevelChange) {J' J : Subgroup G} (hJ : J' ≤ J) (h : J'.relIndex J ≠ 0) {f : G → Om} (h1 : IsRightInvariantFiniteSupport J f) : IsRightInvariantFiniteSupport J' f ∧ CosetSum₅ J' f = J'.relIndex J * CosetSum₅ J f := by
  have h2 : IsRightInvariantUnder₆ J' f := fun g h hh => h1.1 g h (hJ hh)
  rw [← (ms_bot_eq_sm_and_fs_bot_iff J h1.1).1, ← (ms_bot_eq_sm_and_fs_bot_iff J' h2).1, ← (ms_bot_eq_sm_and_fs_bot_iff J' h2).2]
  exact (lv G Om ⊥ J J' hJ h f).1 ((ms_bot_eq_sm_and_fs_bot_iff J h1.1).2.2 h1)
theorem cosetSum_add {J : Subgroup G} {f f' : G → Om} (h : IsRightInvariantFiniteSupport J f) (h' : IsRightInvariantFiniteSupport J f') : CosetSum₅ J (fun g => f g + f' g) = CosetSum₅ J f + CosetSum₅ J f' := finsum_add_distrib h.2 h'.2
def ConjugateSubgroup (u : G) (J : Subgroup G) : Subgroup G := J.comap (MulAut.conj u).toMonoidHom
theorem mem_conjugateSubgroup {u g : G} {J : Subgroup G} : g ∈ ConjugateSubgroup u J ↔ u * g * u⁻¹ ∈ J := Iff.rfl
theorem cosetSum_conjugate (u : G) {J : Subgroup G} {F : G → Om} (h : IsRightInvariantFiniteSupport J F) : IsRightInvariantFiniteSupport (ConjugateSubgroup u J) (fun g => F (u * g * u⁻¹)) ∧ CosetSum₅ (ConjugateSubgroup u J) (fun g => F (u * g * u⁻¹)) = CosetSum₅ J F := by
  let e : G ⧸ ConjugateSubgroup u J ≃ G ⧸ J := Quotient.congr (MulAut.conj u).toEquiv fun a b => by
    simp only [QuotientGroup.leftRel_apply, mem_conjugateSubgroup]; simp [mul_assoc]
  have := tr_eq e (fun c => F (u * c.out * u⁻¹)) (fun c => F c.out) fun c => by
    rw [← out_mk J F h.1 (u * c.out * u⁻¹)]
    congr 2
    conv_lhs => rw [← c.out_eq]
    rfl
  exact ⟨⟨fun g v hv => by beta_reduce; rw [← h.1 (u * g * u⁻¹) _ hv]; simp [mul_assoc], this.2.2 h.2⟩, this.1⟩
theorem relIndex_comap_mulEquiv (e : G ≃* G) (A B : Subgroup G) : (A.comap e.toMonoidHom).relIndex (B.comap e.toMonoidHom) = A.relIndex B := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective e.surjective]
theorem relIndex_conjugateSubgroup_eq (t : G ≃* G) {H J : Subgroup G} (ht : ∀ g, t g ∈ H ↔ g ∈ H) {h h' d : G} (a : h ∈ H) (a' : h' ∈ H) (hd : t d = d⁻¹) (l : J ≤ H) (l' : ConjugateSubgroup (h * d * h') J ≤ H) :
    (ConjugateSubgroup (h * d * h') J).relIndex H = J.relIndex H := by
  have k : ∀ {h h' d : G}, h ∈ H → h' ∈ H → (ConjugateSubgroup (h * d * h') H).relIndex H = (ConjugateSubgroup d H).relIndex H := fun {h h' d} a a' => by
    rw [← relIndex_comap_mulEquiv (MulAut.conj h') (ConjugateSubgroup d H)]
    congr 1 <;> ext g
    · change _ ↔ d * (h' * g * h'⁻¹) * d⁻¹ ∈ H
      rw [mem_conjugateSubgroup, ← mul_mem_cancel_left (inv_mem a), ← mul_mem_cancel_right a]; simp [mul_assoc]
    · change _ ↔ h' * g * h'⁻¹ ∈ H
      rw [mul_mem_cancel_right (inv_mem a'), mul_mem_cancel_left a']
  have k1 : (ConjugateSubgroup (h * d * h') H).relIndex H = (ConjugateSubgroup (h * d * h')⁻¹ H).relIndex H := by
    rw [k a a', _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, k (inv_mem a') (inv_mem a), ← relIndex_comap_mulEquiv t (ConjugateSubgroup d⁻¹ H)]
    congr 1 <;> ext g
    · change _ ↔ d⁻¹ * t g * d⁻¹⁻¹ ∈ H
      rw [← hd, ← map_inv, ← map_mul, ← map_mul, ht, mem_conjugateSubgroup]
    · exact (ht g).symm
  generalize h * d * h' = u at *
  rw [← Subgroup.relIndex_mul_relIndex J (ConjugateSubgroup u⁻¹ H ⊓ H) H (le_inf (fun g hg => l' (by simpa [mem_conjugateSubgroup, mul_assoc] using hg)) l) inf_le_right,
    ← Subgroup.relIndex_mul_relIndex (ConjugateSubgroup u J) (ConjugateSubgroup u H ⊓ H) H (le_inf (fun g hg => l hg) l') inf_le_right, Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right, k1,
    ← relIndex_comap_mulEquiv (MulAut.conj u) J]
  congr 2
  ext g
  change _ ↔ u⁻¹ * (u * g * u⁻¹) * u⁻¹⁻¹ ∈ H ∧ u * g * u⁻¹ ∈ H
  simp [mul_assoc, mem_conjugateSubgroup, and_comm]
end
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
theorem exists_unit_addChar_eq_comp_mul {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring V.1 π) {χ χ' : AddChar K Om} (f : Lo.Fr V.1 π χ) (f' : Lo.Fr V.1 π χ') (n : ℕ) :
    ∃ u : Kˣ, V.1.valuation u = 1 ∧ ∀ y, Lo.IsDivisibleByUniformizerPow V.1 π y (-n) → χ' y = χ (u * y) := by
  have e : ∀ n : ℕ, ∃ u : K, ∀ y, Lo.IsDivisibleByUniformizerPow V.1 π y (-n) → χ' y = χ (u * y) := fun n => by
    induction n with
    | zero => exact ⟨0, fun y hy => by simpa using f'.2.2.2.2.1 y (dv0.1 hy)⟩
    | succ n ih =>
    obtain ⟨u, ih⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ V.1, (χ' * χ.mulShift (-u)).mulShift ((π : K) ^ (n + 1))⁻¹ x = χ.mulShift c (x / π) := by
      by_cases a : ∃ x ∈ V.1, (χ' * χ.mulShift (-u)).mulShift ((π : K) ^ (n + 1))⁻¹ x ≠ 1
      · refine (exists_mulShift_fr_and_eq_on_integers hπ f (fun x hx => ?_) a).imp fun _ h => h.2.2
        rw [AddChar.mulShift_apply, AddChar.mul_apply, AddChar.mulShift_apply, ih _ (by
          have := (hu x).2 hx
          unfold Lo.IsDivisibleByUniformizerPow; convert this using 1; simp [pow_succ]; field_simp), ← χ.map_add_eq_mul]; simp
      · exact ⟨0, by simpa using a⟩
    refine ⟨u + c * π ^ n, fun y hy => ?_⟩
    have := hc _ hy
    simp only [AddChar.mulShift_apply, AddChar.mul_apply, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul] at this
    rw [add_mul, χ.map_add_eq_mul, show c * π ^ n * y = c * (y * π ^ (n + 1) / π) by rw [pow_succ]; field_simp, ← this, mul_comm y, inv_mul_cancel_left₀ (by simp), mul_left_comm,
      ← χ.map_add_eq_mul]; simp
  obtain ⟨u, h⟩ := e (n + 1)
  have h0 : V.1.valuation u = 1 := by
    obtain ⟨x, a, b⟩ := f.2.2.2.2.2
    obtain ⟨x', a', b'⟩ := f'.2.2.2.2.2
    rcases lt_trichotomy (V.1.valuation u) 1 with c | c | c
    · refine (b' ?_).elim
      rw [h _ (uniformizerPowDvd_mono hu (n := -1) (by simpa [Lo.IsDivisibleByUniformizerPow] using a') (by omega)), show u * (x' / π) = u / π * x' by ring]
      exact f.2.2.2.2.1 _ (mul_mem ((hu u).2 c) a')
    · exact c
    · have u0 : u ≠ 0 := fun e => by simp [e] at c
      have m := mul_mem ((hu u⁻¹).2 (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c)) a
      refine (b ?_).elim
      rw [← f'.2.2.2.2.1 _ m, h _ (uniformizerPowDvd_mono hu (dv0.2 m) (by omega))]
      congr 1; field_simp
  exact ⟨Units.mk0 u fun e => by simp [e] at h0, h0, fun y hy => h y (uniformizerPowDvd_mono hu hy (by omega))⟩
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
