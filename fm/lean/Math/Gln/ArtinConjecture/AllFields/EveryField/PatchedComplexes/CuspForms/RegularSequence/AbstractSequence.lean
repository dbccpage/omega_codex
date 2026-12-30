import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.EigenfunctionSpan
noncomputable section
open scoped Classical Pointwise
open Filter Topology
open ArithmeticGroupCohomology (transl transl_single)
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
variable {G A R : Type} [Group G] [CommGroup A] {J : Subgroup G} [CommRing R] [Algebra ℂ R]

theorem exists_basis {ι : Type} [Fintype ι] {H : Subgroup A} {D : Set A} {τ : A} (hτ : τ ∈ D) (cof : ∀ t, ∃ n : ℕ, t * τ ^ n ∈ D)
    (ν : Additive A →+ ι → ℤ) (onto : Function.Surjective ν) (ker : ∀ t ∈ H, ν (.ofMul t) = 0) {o : ι} (one : ν (.ofMul τ) o = 1)
    (fin : ∃ s : Finset A, ∀ t, ν (.ofMul t) = 0 → ∃ b ∈ s, b⁻¹ * t ∈ H) : ∃ t : ι → A, t o = τ ∧ (∀ i, t i ∈ D) ∧ (∀ k : ℤ, τ ^ k ∈ H → k = 0) ∧
    (∀ i ≠ o, ∀ k : ℤ, t i ^ k ∈ H ⊔ .closure (t '' {i}ᶜ) → k = 0) ∧ Finite (A ⧸ H ⊔ .closure (.range t)) := by
  choose e he using fun i => show ∃ e : A, ν (.ofMul e) = Pi.single i 1 from onto _
  choose n hn using cof
  let t i := if i = o then τ else e i * τ ^ n (e i)
  refine ⟨t, if_pos rfl, fun i => by simp only [t]; split_ifs; exacts [hτ, hn _], fun k h => by simpa [one] using congrFun (ker _ h) o, fun i ne k h => ?_, ?_⟩
  · let Z : Subgroup A := {
      carrier := {t | ν (.ofMul t) i = ν (.ofMul t) o * ν (.ofMul τ) i}
      one_mem' := by simp
      mul_mem' := fun (a : _ = _) (b : _ = _) => by simp [a, b, add_mul]
      inv_mem' := by simp }
    have : H ⊔ .closure (t '' {i}ᶜ) ≤ Z := sup_le (fun t h => by simp [Z, ker t h]) ((Subgroup.closure_le _).2 (by
      rintro _ ⟨j, hj : j ≠ i, rfl⟩
      by_cases c : j = o <;> simp [Z, t, c, one, he, hj]))
    have : _ = _ := this h
    simp [t, ne, he, one] at this
    linarith
  · obtain ⟨s, hs⟩ := fin
    refine Finite.of_surjective (fun b : s => (b.1 : A ⧸ _)) (QuotientGroup.mk_surjective.forall.2 fun x => ?_)
    have mτ : τ ∈ Subgroup.closure (.range t) := Subgroup.subset_closure ⟨o, if_pos rfl⟩
    obtain ⟨y, hy, E⟩ : ∃ y ∈ Subgroup.closure (.range t), ν (.ofMul y) = ν (.ofMul x) := by
      refine ⟨τ ^ ν (.ofMul x) o * ∏ i ∈ {o}ᶜ, e i ^ (ν (.ofMul x) i - ν (.ofMul x) o * ν (.ofMul τ) i), mul_mem (zpow_mem mτ _) (prod_mem fun i hi =>
        zpow_mem ((mul_mem_cancel_right (pow_mem mτ (n (e i)))).1 (Subgroup.subset_closure ⟨i, if_neg (by simpa using hi)⟩)) _), funext fun j => ?_⟩
      by_cases c : j = o <;> simp [he, Pi.single_apply, c, one]
    obtain ⟨b, hb, m⟩ := hs (x * y⁻¹) (by simp [E])
    exact ⟨⟨b, hb⟩, QuotientGroup.eq.2 (by simpa [mul_assoc] using Subgroup.mul_mem_sup m hy)⟩

theorem leaves {t : G} (h : ∀ k : ℤ, t ^ k ∈ J → k = 0) (s : G) : ∀ᶠ n : ℕ in atTop, s * t ^ n ∉ J := by
  rw [← Nat.cofinite_eq_atTop]
  refine (Set.Subsingleton.finite (s := {n : ℕ | s * t ^ n ∈ J}) fun n hn m hm => ?_).eventually_cofinite_notMem
  have := h (-n + m) (by simpa [zpow_add, mul_assoc] using J.mul_mem (J.inv_mem hn) hm)
  omega

variable (a : (ArithmeticGroupCohomology.Level.triv ℂ J).Act R)

def rl (s : Set R) : Ideal (MonoidAlgebra ℂ G) := (ArithmeticGroupCohomology.Level.triv ℂ J).ideal ⊔ .span (a.op '' s)

variable {a} {s : Set R} {x : MonoidAlgebra ℂ G} {F : Fn J}

theorem kill (h : x ∈ rl a s) (hF : ∀ p ∈ s, a.toEnd ℂ p F = 0) : transl ℂ x F.1 = 0 := by
  let I : Ideal (MonoidAlgebra ℂ G) := {
    carrier := {x | transl ℂ x F.1 = 0}
    zero_mem' := by simp
    add_mem' := fun (a : _ = _) (b : _ = _) => by simp [a, b]
    smul_mem' := fun c _ (a : _ = _) => by simp [a] }
  exact (sup_le ((ArithmeticGroupCohomology.Level.mem_sub _).1 F.2) (Ideal.span_le.2 (Set.image_subset_iff.2 fun p hp => congrArg Subtype.val (hF p hp))) : rl a s ≤ I) h

theorem mem_relations_of_forall (h : ∀ F : Fn J, (∀ p ∈ s, a.toEnd ℂ p F = 0) → transl ℂ x F.1 1 = 0) : x ∈ rl a s := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ((rl a s).restrictScalars ℂ) x).1 fun ℓ hℓ => ?_
  have e (y : MonoidAlgebra ℂ G) (g) : transl ℂ y (fun g => ℓ (.single g 1)) g = ℓ (.single g 1 * y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | single h c => rw [transl_single, ← map_smul]; simp [-map_smul]
    | add x y hx hy => simp [hx, hy, mul_add]
  have z (y) (hy : y ∈ rl a s) : transl ℂ y (fun g => ℓ (.single g 1)) = 0 :=
    funext fun g => (e y g).trans ((Submodule.mem_dualAnnihilator ℓ).1 hℓ _ ((rl a s).mul_mem_left _ hy))
  have := h ⟨_, (ArithmeticGroupCohomology.Level.mem_sub _).2 fun y hy => z y (Ideal.mem_sup_left hy)⟩ fun p hp => Subtype.ext (z _ (Ideal.mem_sup_right (Ideal.subset_span ⟨p, hp, rfl⟩)))
  rwa [e, ← MonoidAlgebra.one_def, one_mul] at this

theorem eig_iff (p : R) (c : ℂ) : a.toEnd ℂ (p - algebraMap ℂ R c) F = 0 ↔ a.toEnd ℂ p F = c • F := by
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, sub_eq_zero]; rfl

theorem of_escape {p : R} {c : ℂ} (hc : c ≠ 0) (h : x * a.op (p - algebraMap ℂ R c) ∈ rl a s) (hF : ∀ p ∈ s, a.toEnd ℂ p F = 0)
    (esc : ∀ g, ∀ᶠ n : ℕ in atTop, ((a.toEnd ℂ p ^ n) F).1 g = 0) : transl ℂ x F.1 1 = 0 := by
  obtain ⟨σ, hσ⟩ := exists_supp x
  obtain ⟨n, hn⟩ := (σ.eventually_all.2 fun g _ => esc g).exists
  replace hn : transl ℂ x ((a.toEnd ℂ p ^ n) F).1 1 = 0 := (hσ _ 0 hn).trans (by simp)
  clear esc
  induction n generalizing F with
  | zero => exact hn
  | succ n ih =>
    have z := ih (F := a.toEnd ℂ p F) (fun q hq => by rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hF q hq, map_zero]) hn
    have := congrFun (kill h hF) 1
    rw [map_mul] at this
    change transl ℂ x (a.toEnd ℂ (p - algebraMap ℂ R c) F).1 1 = 0 at this
    simpa [z, hc] using this

namespace Cell
variable [TopologicalSpace G] [IsTopologicalGroup G] {C : Cell A J} {ξ : A →* ℂ} {I : Ideal R}

variable (C a ξ I) in
def has : Submonoid A where
  carrier := {t | ∃ p, C.IsCellTranslationOperator (a.toEnd ℂ p) t ∧ p - algebraMap ℂ R (ξ t) ∈ I}
  one_mem' := ⟨1, by rw [map_one]; exact .one, by simp⟩
  mul_mem' := fun ⟨p, h, m⟩ ⟨q, h', m'⟩ => ⟨p * q, by rw [map_mul]; exact h.mul h', by rw [map_mul, map_mul]; exact I.mul_sub_mul_mem m m'⟩

theorem mem_of_cut (hξ : C.Inv ξ) {Y : Set A} (hτ : C.τ ∈ Y) (h : ∀ t ∈ Y, ∃ p, C.IsCellTranslationOperator (a.toEnd ℂ p) t ∧ p - algebraMap ℂ R (ξ t) ∈ s)
    (hx : transl ℂ x (C.fn (C.cut ξ Y)).1 = 0) : x ∈ rl a s := by
  choose! p T m using h
  exact mem_relations_of_forall fun F hF => dense (P := fun t => a.toEnd ℂ (p t)) T hτ hξ hx fun t ht => (eig_iff _ _).1 (hF _ (m t ht))

theorem kills_span (hξ : C.Inv ξ) (h : ∀ q ∈ s, ∃ p t, C.IsCellTranslationOperator (a.toEnd ℂ p) t ∧ q = p - algebraMap ℂ R (ξ t)) (q) (hq : q ∈ Ideal.span s) : a.toEnd ℂ q (C.fn ξ) = 0 := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨p, t, T, rfl⟩ := h q hq
    rw [eig_iff, T.fn _ hξ, ← map_smul]
    exact congrArg _ (funext fun s => (map_mul ξ s t).trans (mul_comm _ _))
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]

theorem IsCellTranslationOperator.first {p : R} {t : A} (T : C.IsCellTranslationOperator (a.toEnd ℂ p) t) (inf : ∀ k : ℤ, C.d t ^ k ∈ J → k = 0) {c : ℂ} (hc : c ≠ 0)
    (h : x * a.op (p - algebraMap ℂ R c) ∈ rl a ∅) : x ∈ rl a ∅ := by
  refine mem_relations_of_forall fun F _ => ?_
  obtain ⟨σ, hσ⟩ := exists_supp x
  let F' : Fn J := ⟨fun g => if ∃ y ∈ σ, y⁻¹ * g ∈ J then F.1 g else 0, mem_fn.2 fun g j h => by
    simp only [← mul_assoc, mul_mem_cancel_right h, mem_fn.1 F.2 g j h]⟩
  refine (hσ _ F'.1 fun g hg => (if_pos ⟨g, hg, by simp⟩).symm).trans (of_escape hc h (by simp) fun g => ?_)
  obtain ⟨s, -, cov⟩ := (((C.cpt.mul (isCompact_singleton (x := g⁻¹))).mul σ.finite_toSet.isCompact).mul C.cpt).elim_nhds_subcover
    (fun y => (y⁻¹ * ·) ⁻¹' J) fun y _ => (C.op.preimage (continuous_const_mul _)).mem_nhds (by simp)
  filter_upwards [s.eventually_all.2 fun y _ => leaves inf y⁻¹] with n hn
  obtain ⟨ι, _, _, l, e⟩ := (T.pow n).sum
  refine (e F' g).trans (Finset.sum_eq_zero fun i _ => if_neg fun ⟨y, hy, m⟩ => ?_)
  obtain ⟨z, hz, m⟩ := Set.mem_iUnion₂.1 (cov (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (J.inv_mem (C.le (l i).2)) (Set.mem_singleton _)) hy) m))
  exact hn z hz (by simpa [mul_assoc] using m)

variable (hξ : C.Inv ξ) (hτ : C.τ ∈ C.has a ξ I) (cof : ∀ t, ∃ n : ℕ, t * C.τ ^ n ∈ C.has a ξ I) (hI : ∀ p ∈ I, a.toEnd ℂ p (C.fn ξ) = 0)
include hξ cof

theorem exists_idem {Y : Set A} (hτ : C.τ ∈ Y) (fin : Finite (A ⧸ C.grp Y)) : ∃ e, 1 - e ∈ I ∧ ∃ c : ℂ, a.toEnd ℂ e (C.fn (C.cut ξ Y)) = c • C.fn ξ := by
  have := Fintype.ofFinite (A ⧸ C.grp Y)
  have (c : A ⧸ C.grp Y) : ∃ t : A, t = c ∧ ∃ p, C.IsCellTranslationOperator (a.toEnd ℂ p) t ∧ p - algebraMap ℂ R (ξ t) ∈ I :=
    (cof c.out).elim fun n h => ⟨_, (QuotientGroup.mk_mul_of_mem _ (pow_mem (mem_grp hτ) n)).trans c.out_eq', h⟩
  choose t ht p T m using this
  refine ⟨(Fintype.card (A ⧸ C.grp Y) : ℂ)⁻¹ • ∑ c, (ξ (t c))⁻¹ • p c, Ideal.Quotient.eq.1 ?_, (Fintype.card (A ⧸ C.grp Y) : ℂ)⁻¹, ?_⟩
  · have this (c) : Ideal.Quotient.mkₐ ℂ I (p c) = ξ (t c) • 1 := (Ideal.Quotient.eq.2 (m c)).trans (Algebra.algebraMap_eq_smul_one (A := R ⧸ I) (ξ (t c)))
    show 1 = Ideal.Quotient.mkₐ ℂ I _
    simp only [map_smul, map_sum, this, inv_smul_smul₀ (chr_ne ξ _), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, Finset.card_univ]
    rw [inv_smul_smul₀ (by simp)]
  · have : ∑ c, (ξ (t c))⁻¹ • (fun s => C.cut ξ Y (s * t c)) = ξ := funext fun s => by
      simp only [Finset.sum_apply, Pi.smul_apply, cut, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ht, mul_eq_one_iff_inv_eq]
      simp [mul_comm (ξ s), chr_ne]
    rw [← congrArg C.fn this]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, (T _).fn _ (hξ.cut Y)]

include hI

include hτ in
theorem ker_eq (x : MonoidAlgebra ℂ G) : transl ℂ x (C.fn ξ).1 = 0 ↔ x ∈ rl a I := by
  refine ⟨fun h => mem_of_cut hξ (Y := C.has a ξ I) hτ (fun _ h => h) ?_, (kill · hI)⟩
  rwa [show C.cut ξ (C.has a ξ I) = ξ from funext fun t => (cof t).elim fun n h => if_pos ((mul_mem_cancel_right (pow_mem (mem_grp hτ) n)).1 (mem_grp h))]

theorem exists_reg {ι : Type} [Fintype ι] {n : ℕ} (card : Fintype.card ι = n) {o : ι} (h : ∃ t : ι → A, t o = C.τ ∧ (∀ i, t i ∈ C.has a ξ I) ∧
      (∀ k : ℤ, C.τ ^ k ∈ J.comap C.d → k = 0) ∧ (∀ i ≠ o, ∀ k : ℤ, t i ^ k ∈ C.grp (t '' {i}ᶜ) → k = 0) ∧ Finite (A ⧸ C.grp (.range t))) :
    ∃ u : Fin n → R, (∀ i, u i ∈ I) ∧ (∀ i x, x * a.op (u i) ∈ rl a (u '' .Iio i) → x ∈ rl a (u '' .Iio i)) ∧
      ∃ e, 1 - e ∈ I ∧ ∀ t ∈ I, a.op (e * t) ∈ rl a (.range u) := by
  obtain ⟨t, t0, mem, inf, ind, fin⟩ := h
  have ε := Fintype.equivFinOfCardEq card
  have : NeZero n := ⟨(ε o).pos.ne'⟩
  obtain ⟨ε, rfl⟩ : ∃ ε : Fin n ≃ ι, ε 0 = o := ⟨(Equiv.swap 0 (ε o)).trans ε.symm, by simp⟩
  choose p T m using mem
  refine ⟨fun i => p (ε i) - algebraMap ℂ R (ξ (t (ε i))), fun i => m _, fun i x h => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne i 0
    · rw [show Set.Iio (0 : Fin n) = ∅ by ext; simp, Set.image_empty] at h ⊢
      exact (T _).first (fun k h => inf k (by simpa [t0] using h)) (chr_ne _ _) h
    refine mem_of_cut hξ (Y := t ∘ ε '' .Iio i) ⟨0, Fin.pos_iff_ne_zero.2 ne, t0⟩ (Set.forall_mem_image.2 fun j hj => ⟨_, T _, j, hj, rfl⟩) (funext fun y => ?_)
    rw [← transl_left]
    refine of_escape (chr_ne _ _) h (Set.forall_mem_image.2 fun j hj => (eig_iff _ _).2 ((T _).cut hξ (Set.mem_image_of_mem (t ∘ ε) hj) y)) fun g => ?_
    simp only [((T _).pow _).left, ((T _).pow _).fn _ (hξ.cut _)]
    simp only [left]
    by_cases H : ∃ s, C.MemCellAt (y * g) s
    · obtain ⟨s, H⟩ := H
      refine (leaves (ind _ (ε.injective.ne ne)) s).mono fun k hk => (H.fn ((hξ.cut _).shift _)).trans (if_neg fun h => hk ?_)
      refine (sup_le_sup_left (Subgroup.closure_mono ?_) _ : C.grp _ ≤ C.grp _) h
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨_, ε.injective.ne (ne_of_lt hj), rfl⟩
    · exact .of_forall fun _ => fn_off H
  · obtain ⟨e, he, c, E⟩ := exists_idem hξ cof (Y := .range t) ⟨_, t0⟩ fin
    refine ⟨e, he, fun q hq => mem_of_cut hξ (Y := .range t) ⟨_, t0⟩ (Set.forall_mem_range.2 fun j => ⟨_, T j, ε.symm j, by simp⟩) ?_⟩
    refine congrArg Subtype.val (?_ : a.toEnd ℂ (e * q) (C.fn _) = 0)
    rw [mul_comm, map_mul, Module.End.mul_apply, E, map_smul, hI q hq, smul_zero]

end Cell
end ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
