import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.MarkedCarriers
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Extension
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.MarkingPieces
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre Carrier

section
variable {S : System} (h : S.Exact) {R A R' A' : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup R'] [Finite R']
  [AddCommGroup A'] [Finite A']

theorem untwist (S : System) (c : Cond A) (π : A →+ A') {a d} (ha hd) :
    (WeightedNestedPair.flag S ⟨c.subgroups π 0, a, d, ha, hd⟩ + S.whole A' d) =
      (((a : ℝ) • (S.quot (c.fixed.map π) + S.whole A' (-1))) + ((d : ℝ) • S.quot (c.cong.map π))) := by
  obtain ⟨ι, _, q, k, -, m⟩ := S.exists_chart_quot (.singleton (a := c.fixed.map π)) (.singleton (a := c.cong.map π))
  obtain ⟨x, hx⟩ := m _ (.inl rfl)
  obtain ⟨y, hy⟩ := m _ (.inr rfl)
  change ((((a : ℝ) • (S.quot (c.fixed.map π) + _ : GaussianFoundations.Flag _) : GaussianFoundations.Flag _) + ((d : ℝ) • (S.quot (c.cong.map π) + _ : GaussianFoundations.Flag _) : GaussianFoundations.Flag _) : GaussianFoundations.Flag _) + _ : GaussianFoundations.Flag _) = _
  simp only [← hx, ← hy, S.whole_eq_chart k, S.chart_add_chart k, S.dil_chart k _ ha, S.dil_chart k _ hd]
  congr 1; ext; simp; ring

include h

theorem flag_extend {π : R →+ R'} {π' : A →+ A'} (onto : Function.Surjective π) {c : Cond A} {c' : Cond (R × A)} {s : R →+ A}
    {f : R' →+ A'} (hf : ∀ r, f (π r) = π' (s r)) (pole : ∀ x, c'.pole x = (0, c.pole x.2))
    (form : ∀ x, c'.form x = (0, c.form (x.2 - s x.1))) (modulus : c'.modulus = c.modulus) {a d} (ha hd) :
    WeightedNestedPair.flag S ⟨c'.subgroups (π.prodMap π') 0, a, d, ha, hd⟩ =
      S.move (gate f) (S.oplus (S.whole R' (-d)) (WeightedNestedPair.flag S ⟨c.subgroups π' 0, a, d, ha, hd⟩)) := by
  have cong (x) : x ∈ c'.cong ↔ x.2 - s x.1 ∈ c.cong := by
    simp only [Cond.mem_cong, form, modulus]
    exact ⟨fun ⟨b, e⟩ => ⟨b.2, congrArg Prod.snd e⟩, fun ⟨b, e⟩ => ⟨(0, b), by simp only [e, Prod.smul_mk, smul_zero]⟩⟩
  have key {K : AddSubgroup (R × A)} (H : AddSubgroup R) (H' : AddSubgroup A) (e : ∀ x, x ∈ K ↔ x.1 ∈ H ∧ x.2 - s x.1 ∈ H') :
      S.cellFlag (QuotientAddGroup.leftRel (K.map (π.prodMap π'))) =
        S.move (gate f) (S.oplus (S.quot (H.map π) + S.whole _ (-1)) (S.quot (H'.map π') + S.whole _ (-1))) := by
    rw [← S.oplus_add_oplus₂ _ _ _ _ h, S.oplus_quot, S.oplus_whole, S.move_add₂, S.move_whole]
    refine congrArg (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd · _) (.trans (congrArg S.quot (le_antisymm ?_ ?_)) (S.move_quot _ (addGate f)).symm)
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨(π x.1, π' (x.2 - s x.1)), ⟨⟨_, ((e x).1 m).1, rfl⟩, _, ((e x).1 m).2, rfl⟩, by ext <;> simp [hf]⟩
    · rintro _ ⟨⟨_, _⟩, ⟨⟨r, m, rfl⟩, y, m', rfl⟩, rfl⟩
      exact ⟨(r, y + s r), (e _).2 ⟨m, by simpa⟩, by simp [hf]⟩
  simp only [WeightedNestedPair.flag, Cond.subgroups_pole, Cond.subgroups_cong]
  rw [key ⊥ c.fixed, key ⊤ c.cong (by simp [cong]), ← S.move_dil, ← S.move_dil, ← S.move_add₂, S.dil_oplus, S.dil_oplus,
    S.oplus_add_oplus₂ _ _ _ _ h, AddSubgroup.map_top_of_surjective _ onto]
  · congr 2; simp [S.whole_add_whole, S.dil_whole _ hd]
  · rintro ⟨r, y⟩
    change c'.pole _ = (r, y) ∧ _ ∈ c'.cong ↔ r = 0 ∧ c.pole _ = y - s r ∧ _ ∈ c.cong
    by_cases e : r = 0 <;> simp [pole, cong, e, eq_comm (b := r)]

theorem sheared_subgroup_flag_add_whole_eq_zero {c c' : Cond A} (e : c' = c) (π : A →+ A') {s a a' d d'} (ha hd ha' hd') (hs : 0 ≤ s)
    (up : s * a' ≤ a) (down : d ≤ s * d') :
    S.sheared (fun x => x) ((s : ℝ) • (WeightedNestedPair.flag S ⟨c'.subgroups π 0, a', d', ha', hd'⟩ + S.whole A' d'))
      (WeightedNestedPair.flag S ⟨c.subgroups π 0, a, d, ha, hd⟩ + S.whole A' d) = 0 := by
  have add {x y z w : S.Flag A'} (k : S.sheared (fun x => x) x y = 0) (k' : S.sheared (fun x => x) z w = 0) :
      S.sheared (fun x => x) (x + z : GaussianFoundations.Flag _) (y + w) = 0 :=
    ((S.sheared_add_add_le _ _ _ _ _ h).trans (by simp [k, k'])).antisymm (S.sheared_nonneg ..)
  have mul {x y : S.Flag A'} (t) (k : S.sheared (fun x => x) x y = 0) : S.sheared (fun x => x) ((t : ℝ) • x : GaussianFoundations.Flag _) ((t : ℝ) • y) = 0 := by
    simp [S.sheared_dil, k]
  have quot {H H' : AddSubgroup A'} (le : H ≤ H') : S.sheared (fun x => x) (S.quot H) (S.quot H') = 0 := S.sheared_quot (g := .id _) le
  have one := S.sheared_whole (fun x : A' => x) (le_refl (-1))
  have := add (add (mul (s * a') (add (quot (le_refl (c.fixed.map π))) one)) (mul (a - s * a') (add (quot (bot_le (a := c.fixed.map π))) one)))
    (add (mul d (quot (le_refl (c.cong.map π)))) (mul (s * d' - d) (quot (le_top (a := c.cong.map π)))))
  rw [← GaussianFoundations.Flag.add_smul _ (mul_nonneg hs ha') (sub_nonneg.2 up), ← GaussianFoundations.Flag.add_smul _ hd (sub_nonneg.2 down)] at this
  rw [untwist, untwist, e, flag_smul_add, GaussianFoundations.Flag.smul_smul _ hs ha', GaussianFoundations.Flag.smul_smul _ hs hd']
  simpa [S.whole_add_whole] using this

theorem sheared_zero_subgroup_flag_nonpos (c : Cond A) (π : A →+ A') {a d} (ha hd) :
    S.sheared (fun x => x) 0 (WeightedNestedPair.flag S ⟨c.subgroups π 0, a, d, ha, hd⟩) ≤ 0 := by
  have k (H : AddSubgroup A') (t) : S.sheared (fun x => x) 0 ((t : ℝ) • (S.quot H + S.whole _ (-1))) ≤ 0 := by
    have := S.sheared_add_add_le (AddMonoidHom.id A') (S.quot ⊥) (S.whole _ (-1)) (S.quot H) (S.whole _ (-1)) h
    rw [S.sheared_quot (by simp), S.sheared_whole _ le_rfl] at this
    rw [← GaussianFoundations.Flag.smul_zero t, S.sheared_dil]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (by simpa [S.whole_add_whole] using! this)
  simpa using! (S.sheared_add_add_le _ _ _ _ _ h).trans (add_nonpos (k (c.fixed.map π) a) (k (c.cong.map π) d))

end

variable {I : Index} {X : Primes} {W : Ground X.G} (L : X.Laws W) {ι : Type} [Fintype ι] {R A : Carrier I} {B : FinAb I}
  (M : Marking X ι A) (π : A.To B)

theorem eventually_primes {Q : I → ℕ × X.G → Prop} (zero : ∀ᶠ i in I.𝒰, ∀ v : ℕ × X.G, (∀ b, v.1 ∉ (M.primes b).set i) → Q i v)
    (h : ∀ b γ, ∀ p ∈ M.primes b, ∀ᶠ i in I.𝒰, Q i (p.out i, γ)) : ∀ᶠ i in I.𝒰, ∀ v, Q i v := by
  have : ∀ᶠ i in I.𝒰, ∀ b γ, ∀ k ∈ (M.primes b).set i, Q i (k, γ) :=
    eventually_all.2 fun b => eventually_all.2 fun γ => (PrimeSet.eventually_forall _).2 (h b γ)
  filter_upwards [zero, this] with i zero h v
  by_contra k
  exact k (zero v fun b m => k (h b v.2 v.1 m))

theorem localValue_eq_zero_of_notMem_primes {i} {v : ℕ × X.G} (h : ∀ b, v.1 ∉ (M.primes b).set i) : (M.subgroups L.split π).pile i v = 0 :=
  Table.pile_eq_zero_of_forall_notMem _ _ _ h

theorem eventually_localValue_eq {b p} (m : p ∈ M.primes b) (γ) : ∀ᶠ i in I.𝒰, (M.subgroups L.split π).pile i (p.out i, γ) =
    ⟨((M.mark b γ).cond p ((M.mark b γ).modulus p) i).subgroups (π i) 0, |(M.mark b γ).up.out i| / ((M.primes b).set i).card,
      |(M.mark b γ).down.out i| / ((M.primes b).set i).card, by positivity, by positivity⟩ := by
  filter_upwards [M.frames_table.eventually_pile_eq_entry L.split (B := B) (r := fun _ => 0) fun i c => c.subgroups (π i) 0, m,
    eventually_all.2 (M.table_cond m)] with i h m c
  obtain ⟨γ', e, h⟩ := h b _ m γ
  rw [← e, ← c]
  exact h

theorem is_down : I.IsTameRepresentative (fun i => mass fun v => ((M.subgroups L.split π).pile i v).down) M.down := by
  refine (Index.is_sum _ fun b _ => (Index.is_sum _ fun γ _ => (M.mark b γ).down.is_out).div (I.is_natCast _) (by simp)).congr ?_
  filter_upwards [M.mass_eq, M.frames_table.depths L.split (B := B) (r := fun _ => 0) fun i c => c.subgroups (π i) 0] with i e d
  rw [e _ fun v k => congrArg WeightedNestedPair.down (localValue_eq_zero_of_notMem_primes L M π k)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : (((M.primes b).set i).card : ℝ) ≠ 0 := mod_cast ((M.primes b).nonempty i).card_ne_zero
  simp +contextual only [d b, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp

def congruenceDepths : Weights W I := ⟨fun i v => ((M.subgroups L.split π).pile i v).down, fun _ _ => WeightedNestedPair.down_nonneg _,
  fun i => ((M.subgroups L.split π).isMarking i).map WeightedNestedPair.down, (is_down L M π).tame⟩

theorem congruenceDepths_val (i v) : (congruenceDepths L M π).val i v = ((M.subgroups L.split π).pile i v).down := rfl

@[simp] theorem total_congruenceDepths : (congruenceDepths L M π).total = M.down := (is_down L M π).eq

structure IsShear (E : Extension X ι R A) (N : Modulus I) (f : ∀ i, ℕ → R.quot N i →+ A.quot N i) : Prop where
  zero : ∀ᶠ i in I.𝒰, ∀ k, (∀ b, k ∉ (E.sub.primes b).set i) → f i k = 0
  eq {b p} : p ∈ E.sub.primes b → ∀ᶠ i in I.𝒰, ∀ r, f i (p.out i) (R.toQuot N i r) = A.toQuot N i ((E.shear b p).out i r)

theorem exists_quot (N : Modulus I) (s : ∀ i, R i →+ A i) :
    ∃ g : (R.quot N).Hom (A.quot N), ∀ᶠ i in I.𝒰, ∀ r, g i (R.toQuot N i r) = A.toQuot N i (s i r) :=
  exists_factor (π' := fun i => (A.toQuot N i).comp (s i)) (.of_forall (R.toQuot_surjective N)) <| by
    filter_upwards [R.toQuot_eq_zero N, A.toQuot_eq_zero N] with i h k r e
    obtain ⟨b, rfl⟩ := (h r).1 e
    exact (k _).2 ⟨s i b, map_zsmul ..⟩

theorem exists_isShear (E : Extension X ι R A) (N : Modulus I) : ∃ f, IsShear E N f := by
  have lift : ∀ᶠ i in I.𝒰, ∀ s : R i →+ A i, ∃ g : R.quot N i →+ A.quot N i, ∀ r, g (R.toQuot N i r) = A.toQuot N i (s r) :=
    I.eventually_forall.2 fun s => I.eventually_exists.2 (exists_quot N s)
  have : ∀ᶠ i in I.𝒰, ∀ k, ∃ g : R.quot N i →+ A.quot N i, ((∀ b, k ∉ (E.sub.primes b).set i) → g = 0) ∧
      ∀ b, k ∈ (E.sub.primes b).set i → ∀ r,
        g (R.toQuot N i r) = A.toQuot N i ((E.sub.primes b).table (fun p => (E.shear b p).out) i k r) := by
    filter_upwards [lift, E.sub.out_disjoint] with i lift d k
    by_cases! h : ∀ b, k ∉ (E.sub.primes b).set i
    · exact ⟨0, fun _ => rfl, fun b m => (h b m).elim⟩
    obtain ⟨b, m⟩ := h
    exact (lift ((E.sub.primes b).table (fun p => (E.shear b p).out) i k)).imp fun g e =>
      ⟨fun h => (h b m).elim, fun b' m' => d b b' k m m' ▸ e⟩
  obtain ⟨f, h⟩ := I.eventually_exists.1 (this.mono fun _ => Classical.skolem.1)
  refine ⟨f, h.mono fun _ h k => (h k).1, fun {b p} m => ?_⟩
  filter_upwards [h, m, PrimeSet.table_eq (f := fun p => (E.shear b p).out) ⟨(E.internal b).plot⟩ m] with i h m e
  exact e ▸ (h _).2 b m

abbrev toProd (R A : Carrier I) (N : Modulus I) : (R.prod A).To ((R.quot N).prod (A.quot N)) :=
  fun i => (R.toQuot N i).prodMap (A.toQuot N i)

theorem toProd_eq_zero (N : Modulus I) : ∀ᶠ i in I.𝒰, ∀ a, toProd R A N i a = 0 ↔ ∃ b, a = N.int.out i • b := by
  filter_upwards [R.toQuot_eq_zero N, A.toQuot_eq_zero N] with i h k a
  simp [Prod.ext_iff, h, k]

theorem IsShear.flag_eq {E : Extension X ι R A} {N f} (h : IsShear E N f) (w) : ∀ᶠ i in I.𝒰, ∀ v,
    (((E.total w).subgroups L.split (toProd R A N)).pile i v).flag W.toSystem = W.move (gate (f i v.1))
      (W.oplus (W.whole _ (-((E.sub.subgroups L.split (A.toQuot N)).pile i v).down))
        (((E.sub.subgroups L.split (A.toQuot N)).pile i v).flag W.toSystem)) := by
  refine eventually_primes E.sub (.of_forall fun i v k => ?_) fun b γ p m => ?_
  · rw [localValue_eq_zero_of_notMem_primes L _ _ k, localValue_eq_zero_of_notMem_primes L (E.total w) _ k]; simp
  filter_upwards [eventually_localValue_eq L _ (A.toQuot N) m γ, eventually_localValue_eq L (E.total w) (toProd R A N) m γ, h.eq m, Index.Z.out_intCast I (-1)]
    with i e e' h o
  rw [e, e']
  refine flag_extend W.exact (R.toQuot_surjective N i) h (fun _ => rfl) (fun x => ?_) rfl _ _
  change (0, ((E.sub.mark b γ).form p).out i (x.2 + (-1 : I.Z).out i • (E.shear b p).out i x.1)) = _
  rw [show (-1 : I.Z).out i = -1 by simpa using o, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
