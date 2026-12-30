import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PointsLattices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.VectorIntegral
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K M M' : Type} [Field K] [NumberField K] [AddCommGroup M] [AddCommGroup M'] (X : Side p K) {S T 𝔲 : Set (Pl K)}
  {U : Subgroup (GA K N)} {y : Mat K N N} {a b g u o : GA K N} {F F' : (Af K)ˣ → GA K N → M}

variable (p S 𝔲 F) in
structure IsFn : Prop where
  lev : IsLev p S
  le : 𝔲 ⊆ S
  smooth : IsLocallyConstant F
  unram : ∀ x u, IsSUnit S u → F (x * part Sᶜ u) = F x
  left : ∀ᶠ g in 𝓝 1, ∀ x a, F x (part 𝔲ᶜ g * a) = F x a
  right : ∀ u ∈ cong p K N, ∀ x a, F x (a * part Sᶜ u) = F x a
  supp : ∃ C, IsCompact C ∧ ∀ x a, part Sᶜ a ∉ C → F x a = 0

def IsCarriedByLattices (Q : Finset (GA K N ⧸ off S (cong p K N))) (F : (Af K)ˣ → GA K N → M) : Prop := ∀ q ∉ Q, ∀ x b, F x (mix S (b, q.out)) = 0

theorem term_eq : term X S F a g y o = st S o y a • F (X.cls a / X.cls (mix S (g * a, o))) (mix S (g * a, o)) := rfl

theorem corr_eq_zero_of_not_mem_invOn {z : Pt N N K} (n : z.2 ∉ invOn N S) : corr X S 𝔲 F z = 0 := if_neg (n ·.1)

variable {X} in
theorem mem_invOn_of_corr_ne_zero {z : Pt N N K} (n : corr X S 𝔲 F z ≠ 0) : z.2 ∈ invOn N S := not_not.1 (mt (corr_eq_zero_of_not_mem_invOn X) n)

theorem IsCarriedByLattices.corr {Q} (h : IsCarriedByLattices (p := p) (S := S) Q F) (z) : corr X S 𝔲 F z = if z.2 ∈ invOn N S ∧ gOf 𝔲 z.2 ∈ cong 1 K N then
    ∑ q ∈ Q, term X S F z.1 (X.nat (gOf (S \ 𝔲) z.2)) z.2 q.out else 0 :=
  if_congr .rfl (finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun q n => by rw [term, h q n, smul_zero])) rfl

theorem mix_right (hb : part Sᶜ b = 1) : mix S (a, o) * b = mix S (a * b, o) := by rw [Tr.eq_iff S]; simp [hb]

theorem corr_mul_right (hb : part Sᶜ b = 1) : corr X S 𝔲 F (a * b, y) = corr X S 𝔲 (fun x a => F x (a * b)) (a, y) :=
  if_congr .rfl (finsum_congr fun q => by
    simp only [term_eq]
    rw [st_congr (a := a) rfl (by simp [hb]), ← mul_assoc, ← mix_right hb, map_mul, map_mul, mul_div_mul_right_eq_div]) rfl

namespace IsFn
variable (h : IsFn p S 𝔲 F)
include h

theorem car : ∃ Q, IsCarriedByLattices (p := p) (S := S) Q F := by
  obtain ⟨C, c, z⟩ := h.supp
  have := QuotientGroup.discreteTopology (Tr.isOpen_off (S := S) (isLv_congruence_group (p := p) (N := N)))
  refine ⟨(c.image (QuotientGroup.continuous_mk (N := off S (cong p K N)))).finite_of_discrete.toFinset, fun q n x b => z _ _ fun m => n ?_⟩
  exact (Set.Finite.mem_toFinset _).2 ⟨_, m, .trans (QuotientGroup.eq.2 (by simp [mem_off, part_part])) q.out_eq'⟩

theorem comp (L : M → M') (z : L 0 = 0) : IsFn p S 𝔲 fun x a => L (F x a) :=
  ⟨h.lev, h.le, h.smooth.comp (L ∘ ·), fun x u k => by simp only [h.unram x u k], h.left.mono fun _ e _ _ => by simp only [e],
    fun u m _ _ => by simp only [h.right u m], h.supp.imp fun _ => .imp_right fun e x a n => by simp only [e x a n, z]⟩

theorem testCorrespondence_map (L : M →+ M') (z) : corr X S 𝔲 (fun x a => L (F x a)) z = L (corr X S 𝔲 F z) := by
  obtain ⟨Q, c⟩ := h.car
  rw [c.corr, IsCarriedByLattices.corr (Q := Q) X fun q n _ _ => by simp [c q n]]
  split_ifs <;> simp [term_eq]

theorem corr_add_of_isFn (h' : IsFn p S 𝔲 F') (z) : corr X S 𝔲 (fun x => F x + F' x) z = corr X S 𝔲 F z + corr X S 𝔲 F' z := by
  obtain ⟨Q, c⟩ := h.car
  obtain ⟨Q', c'⟩ := h'.car
  replace c : IsCarriedByLattices (Q ∪ Q') F := fun q n => c q (by simp_all)
  replace c' : IsCarriedByLattices (Q ∪ Q') F' := fun q n => c' q (by simp_all)
  rw [c.corr, c'.corr, IsCarriedByLattices.corr (Q := Q ∪ Q') X fun q n _ _ => by simp [c q n, c' q n]]
  split_ifs <;> simp [term_eq, Finset.sum_add_distrib]

theorem term_mul {v} (hu : u ∈ off S (cong p K N)) (hv : v ∈ off S (cong p K N)) :
    term X S F (a * u) g y (o * v) = st S o y a • F (X.cls a / X.cls (mix S (g * a, o))) (mix S (g * a, o) * u) := by
  have m := mem_off.1 (mul_mem (inv_mem hu) hv)
  have e : mix S (g * (a * u), o * v) = mix S (g * a, o) * u * part Sᶜ (part Sᶜ (u⁻¹ * v)) := by rw [Tr.eq_iff S]; simp [part_part, mul_assoc]
  generalize part Sᶜ (u⁻¹ * v) = w at m e
  rw [term_eq, st_mul hu hv, e, h.right _ m, ← h.unram _ _ (isSUnit_cls X S m)]
  simp only [map_mul, cls_part]
  rw [← div_div, div_mul_cancel, mul_div_mul_right_eq_div]

theorem corr_mv_eq_corr (γ : GeneralLinearOver K N × GeneralLinearOver K N) (e : ∀ x a, F (x * part 𝔲ᶜ (princ (γ.1.det / γ.2.det))) (mix 𝔲 (X.emb γ.1, X.emb γ.2) * a) = F' x a) (z) :
    corr X S 𝔲 F (mv X 𝔲 γ z) = corr X S 𝔲 F' z := by
  obtain n | m := em' (z.2 ∈ invOn N S)
  · rw [corr_eq_zero_of_not_mem_invOn X n, corr_eq_zero_of_not_mem_invOn X (mt (move_invOn γ).1 n)]
  obtain ⟨g, r⟩ := exists_rel h.lev.finite m
  refine if_congr (and_congr (move_invOn γ) ?_) ((finsum_comp_equiv (MulAction.toPerm (X.emb γ.2))).symm.trans (finsum_congr fun q => ?_)) rfl
  · simp [mv, gOf_eq (rel_move r _ γ) h.le, gOf_eq r h.le, part_part]
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (off S (cong p K N)) (X.emb γ.2 * q.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out _ _ q, smul_eq_mul, hv, ← mul_one (mv X 𝔲 γ z).1, h.term_mul X (one_mem _) v.2]
  simp only [mv, mul_one]
  rw [st_move X h.lev h.le, nat_move X r subset_rfl, term_eq, gOf_eq r Set.diff_subset, X.nat_part, ← e, map_div princ, ← X.cls_emb, ← X.cls_emb]
  generalize X.emb γ.1 = c, X.emb γ.2 = d, X.nat g = g, q.out = o, z.1 = a
  have : mix S (part (S \ 𝔲) (d * g * c⁻¹) * (c * a), d * o) = mix 𝔲 (c, d) * mix S (part (S \ 𝔲) g * a, o) := ga_ext fun v => by
    by_cases hu : v ∈ 𝔲
    · simp [hu, h.le hu]
    · by_cases hS : v ∈ S <;> simp [hu, hS, mul_assoc]
  rw [this]
  generalize mix S (part (S \ 𝔲) g * a, o) = x
  have : c / mix 𝔲 (c, d) = part 𝔲ᶜ (c / d) := by rw [Tr.eq_iff 𝔲]; simp [part_part]
  rw [map_mul, map_mul, mul_div_mul_comm, ← map_div X.cls c, this, cls_part, map_div X.cls, mul_comm (part 𝔲ᶜ _)]

end IsFn

variable (S 𝔲 U F) in
def carried (b x a : GA K N) : M := cutAt (S \ 𝔲) U x (F (X.cls b / X.cls x)) (x * b⁻¹ * a)

variable (S 𝔲 U F) in
def piece (Q : Finset (GA K N ⧸ off S (cong p K N))) (b : GA K N) (j : SubspaceFlagVertex K N) (z : GA K N × Mat K N N) : GA K N → M :=
  if z.1 ∈ back X (S \ 𝔲) U b j ∧ part 𝔲 z.1 ∈ cong 1 K N then
    ∑ q : Q, st S q.1.out z.2 b • carried X S 𝔲 U F b (part (S \ 𝔲) (X.nat z.1) * mix S (b, q.1.out)) else 0

theorem mix_left (le : T ⊆ S) : mix S (part T g * b, o) = part T g * mix S (b, o) := ga_ext fun v => by
  by_cases h : v ∈ T
  · simp [h, le h]
  · simp [h]

namespace IsFn
variable {X} (h : IsFn p S 𝔲 F) (lv : IsLvl X S 𝔲 U) {Q : Finset (GA K N ⧸ off S (cong p K N))}
include h

theorem carried_smooth (b o) : IsLocallyConstant fun g => carried X S 𝔲 U F b (part (S \ 𝔲) g * o) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  have c : Continuous fun g : GA K N => X.cls b / X.cls (part (S \ 𝔲) g * o) := continuous_const.div' ((continuous_cls X).comp ((continuous_part _).mul_const o))
  filter_upwards [(h.smooth.comp_continuous c).eventually_eq g,
    (((continuous_part (S \ 𝔲)).comp (continuous_mul_const g⁻¹)).tendsto' g 1 (by simp)).eventually h.left] with x e k
  simp only [Function.comp_apply, part_part, Set.inter_eq_right.2 (show S \ 𝔲 ⊆ 𝔲ᶜ from fun _ m => m.2)] at e k
  refine funext fun a => if_congr (by simp [mul_assoc]) ?_ rfl
  rw [e, ← k _ (part (S \ 𝔲) g * o * b⁻¹ * a)]
  simp [mul_assoc]

include lv

theorem cut_eq (c : IsCarriedByLattices Q F) (r : Tr.Rel S y g) (b j) :
    (fun a => {z | lat X (S \ 𝔲) U j z = b • (U : Set (GA K N))}.indicator (corr X S 𝔲 F) (a, y)) = piece X S 𝔲 U F Q b j (g, y) := by
  ext a
  obtain ⟨u, rfl⟩ := mul_left_surjective b a
  rw [Set.indicator_apply, c.corr X]
  simp only [Set.mem_setOf_eq, lv.lat_eq, r.invOn, true_and, gOf_eq r h.le, gOf_eq r Set.diff_subset, part_mem_back, piece,
    ite_apply, Finset.sum_apply, Pi.smul_apply, carried, cutAt, Pi.zero_apply, X.nat_part, ← mix_left Set.diff_subset, mul_assoc, inv_mul_cancel_left]
  by_cases hu : u ∈ off (S \ 𝔲) U
  · simp only [hu, and_true, if_true, ite_and]
    refine if_congr .rfl (if_congr .rfl ((Finset.sum_coe_sort _ _).symm.trans (Finset.sum_congr rfl fun q _ => ?_)) rfl) rfl
    rw [← h.term_mul X (lv.off_le hu) (one_mem _), mul_one]
  · simp [hu]

theorem isSch_indicator_corr (b j) : IsSch (invOn N S) fun y a => {z | lat X (S \ 𝔲) U j z = (b : GA K N) • (U : Set (GA K N))}.indicator (corr X S 𝔲 F) (a, y) := by
  obtain ⟨Q, c⟩ := h.car
  choose C cC hC using fun q : Q => st_compact S q.1.out b
  refine Tr.isSch_of h.lev.finite (F := piece X S 𝔲 U F Q b j) ?_ (fun y g r => h.cut_eq lv c r b j)
    (((isCompact_cong (p := 1)).prod (lv.compact.image ((continuous_nat X).comp ((continuous_inv.const_mul (X.emb j.g)).mul_const b⁻¹)))).image (continuous_mix 𝔲))
    (isCompact_iUnion cC) fun y n => ?_
  · unfold piece
    refine Tr.smooth_ite ?_ fun q => ?_
    · exact (((clopen_back (T := S \ 𝔲) X lv.isOpen b j).inter
        (IsClopen.preimage ⟨(cong 1 K N).isClosed_of_isOpen isOpen_cong, isOpen_cong⟩ (continuous_part 𝔲))).preimage (continuous_fst (Y := Mat K N N)) :)
    · simpa only [Function.comp] using ((st_smooth (S := S) q.1.out b).comp_continuous continuous_snd).comp₂
        ((h.carried_smooth (X := X) (U := U) b (mix S (b, q.1.out))).comp_continuous ((continuous_nat X).comp continuous_fst)) (· • ·)
  obtain ⟨a, k⟩ := ne_iff.1 n
  obtain ⟨g, r⟩ := exists_rel (y := y) h.lev.finite (mem_invOn_of_corr_ne_zero (Set.indicator_apply_ne_zero.1 k).2)
  rw [h.cut_eq lv c r, piece, ite_ne_right_iff] at n
  obtain ⟨q, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n.2
  refine ⟨_, Set.mem_image_of_mem _ (Set.mk_mem_prod n.1.2 (Set.mem_image_of_mem _ (show part (S \ 𝔲) (b⁻¹ * (X.nat g)⁻¹ * X.emb j.g) ∈ U from n.1.1))),
    r.congr ?_, Set.mem_iUnion.2 ⟨q, hC q y (left_ne_zero_of_smul z)⟩⟩
  simp only [Function.comp_apply, map_mul, map_inv, X.nat_part, X.nat_nat]
  generalize X.nat (X.emb j.g) = e, X.nat b = b
  exact ga_ext fun v => by by_cases hS : v ∈ S <;> by_cases hu : v ∈ 𝔲 <;> simp [hS, hu, mul_assoc]

end ArtinAllFields.EF.Op.TestVectors₂.IsFn
