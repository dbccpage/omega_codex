import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperator
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K G M A 𝒟 W : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
  [AddCommGroup A] [AddCommGroup 𝒟] [AddCommGroup W] (X : Side p K) {S 𝔲 : Set (Pl K)} {y : Mat K N N} {k : GA K N}

namespace At
variable (L : At N G 𝔲) {g g' : G} {U : Set G}

def cylinderSet (U : Set G) : Set (Mat K N N) := {y | ∃ g ∈ U, L.put g y = y}

@[simp] theorem put_put : L.put g (L.put g' y) = L.put g y := by simp [put, smul_smul, idem_mul]

theorem put_eq_self_iff : L.put g y = y ↔ Tr.Rel 𝔲 y (L.inc g) :=
  ⟨fun e => by rw [← e]; simp [Tr.Rel, put, smul_smul, idem_mul], fun e => by rw [put, ← e, ← add_smul, idem_add_compl, one_smul]⟩

theorem rel_put_mix (r : Tr.Rel S y k) (g) : Tr.Rel S (L.put g y) (mix 𝔲 (L.inc g, k)) := by
  rw [Tr.Rel, val_mix, put, smul_add, smul_add, smul_comm _ _ y, r, smul_comm _ _ k.val]

theorem gOf_sdiff_put : gOf (S \ 𝔲) (L.put g y) = gOf (S \ 𝔲) y := by
  have : idem (S \ 𝔲) • L.put g y = idem (S \ 𝔲) • y := by simp [put, smul_smul, idem_mul, Set.diff_eq, Set.inter_assoc]
  unfold gOf Tr.Rel; rw [this]

theorem mem_cyl_iff_loc_mem (r : Tr.Rel 𝔲 y k) : y ∈ L.cylinderSet U ↔ L.loc k ∈ U := by
  refine ⟨fun ⟨g, m, e⟩ => ?_, fun m => ⟨_, m, L.put_eq_self_iff.2 (r.congr (by rw [L.part_inc, L.inc_loc]))⟩⟩
  rwa [L.loc_eq (part_eq_iff.2 (r.symm.trans (L.put_eq_self_iff.1 e))), L.loc_inc]

@[simp] theorem put_mem_cylinder_iff : L.put g y ∈ L.cylinderSet U ↔ g ∈ U := by rw [L.mem_cyl_iff_loc_mem (L.put_eq_self_iff.1 L.put_put), L.loc_inc]

theorem continuous_insertComponent : Continuous fun z : G × Mat K N N => L.put z.1 z.2 :=
  ((Units.continuous_val.comp L.cont_inc).fst'.const_smul (idem 𝔲)).add (continuous_snd.const_smul (idem 𝔲ᶜ))

theorem isClopen_cyl (fin : 𝔲.Finite) (t : Kron.IsTest .univ U) : IsClopen (L.cylinderSet U) := by
  refine ⟨?_, isOpen_iff_mem_nhds.2 fun y ⟨g, m, e⟩ => ?_⟩
  · convert (t.1.image ((Units.continuous_val.comp L.cont_inc).const_smul (idem 𝔲))).isClosed.preimage (continuous_const_smul (idem 𝔲)) using 1
    exact Set.ext fun y => exists_congr fun g => and_congr_right' (L.put_eq_self_iff.trans eq_comm)
  have r := L.put_eq_self_iff.1 e
  filter_upwards [(Tr.isOpen_invOn fin).mem_nhds r.invOn, (L.cont_loc.continuousAt.comp (continuousAt_gOf fin subset_rfl r.invOn)).eventually_mem
    (t.2.mem_nhds (by simpa [gOf_eq r subset_rfl]))] with z i m
  obtain ⟨k, r⟩ := exists_rel fin i
  rwa [Function.comp_apply, gOf_eq r subset_rfl, L.loc_part subset_rfl, ← L.mem_cyl_iff_loc_mem r] at m

theorem invOn_of (fin : S.Finite) (m : y ∈ L.cylinderSet U) (h : L.put g y ∈ invOn N S) : y ∈ invOn N S := by
  obtain ⟨k, r⟩ := exists_rel fin h
  obtain ⟨g', -, e⟩ := m
  simpa only [put_put, e] using (L.rel_put_mix r g').invOn

theorem isSch_indicator_cyl (fin : S.Finite) (le : 𝔲 ⊆ S) {H : Mat K N N → M} (h : IsSch (invOn N S) H) (t : Kron.IsTest .univ U) (g) :
    IsSch (invOn N S) ((L.cylinderSet U).indicator fun y => H (L.put g y)) := by
  have c : Continuous (L.put g) := continuous_const.add (continuous_const_smul (idem 𝔲ᶜ))
  refine ⟨(LocallyConstant.indicator ⟨_, h.1.comp_continuous c⟩ (L.isClopen_cyl (fin.subset le) t)).2,
    .of_support_subset_isCompact ((t.1.prod h.2).image L.continuous_insertComponent) fun y n => ?_, fun y n => ?_⟩ <;> replace n := Set.indicator_apply_ne_zero.1 n
  · obtain ⟨⟨g', m, e⟩, n⟩ := n
    exact ⟨(g', L.put g y), ⟨m, subset_tsupport _ n⟩, L.put_put.trans e⟩
  · exact L.invOn_of fin n.1 (h.3 n.2)

theorem fubini (fin : S.Finite) (le : 𝔲 ⊆ S) {μ₀ : Set (Mat K N N) → A} {μ : _ → 𝒟} {m : Set G → 𝒟 →+ A} (d₀ : Kron.IsDist (invOn N S) μ₀)
    (d : Kron.IsDist (invOn N S) μ) (box : ∀ Y U, Kron.IsTest (invOn N S) Y → Kron.IsTest .univ U → μ₀ (L.box Y U) = m U (μ Y))
    {H : _ → A →+ W} (sH : IsSch (invOn N S) H) {Ξ : G → M} (s : IsSch .univ Ξ) (t : Kron.IsTest .univ U) (one : 1 ∈ U) (h : M → Mat K N N → A →+ W) (h0 : h 0 = 0)
    (e : ∀ g, h (Ξ g) = (L.cylinderSet U).indicator fun y => H (L.put g y)) :
    vectorValuedIntegral₂ μ₀ H = vectorValuedIntegral₂ μ fun y => ∑ ξ ∈ s.finite.toFinset.erase 0, (h ξ y).comp (m (Ξ ⁻¹' {ξ})) := by
  have sh (ξ) (k : ξ ∈ s.finite.toFinset.erase 0) : IsSch (invOn N S) (h ξ) := by
    obtain ⟨g, rfl⟩ := s.finite.mem_toFinset.1 (Finset.mem_of_mem_erase k)
    exact e g ▸ L.isSch_indicator_cyl fin le sH t g
  have : H = fun y => ∑ ξ ∈ s.finite.toFinset.erase 0, (L.cylinderSet (Ξ ⁻¹' {ξ})).indicator (fun y => h ξ (L.put 1 y)) y := funext fun y => by
    rw [Finset.sum_erase _ (by simp [h0])]
    by_cases k : y ∈ L.cylinderSet .univ
    · obtain ⟨g, -, k⟩ := k
      rw [← k]; simp [Set.indicator_apply, e, one]
    rw [Finset.sum_eq_zero fun ξ _ => Set.indicator_of_notMem (s := L.cylinderSet _) (fun ⟨g, _, e⟩ => k ⟨g, trivial, e⟩) _]
    by_contra n
    obtain ⟨g, r⟩ := exists_rel fin (sH.3 n)
    exact k ((L.mem_cyl_iff_loc_mem (rel_mono r le)).2 trivial)
  rw [this, vint_finset_sum d₀ fun ξ k => L.isSch_indicator_cyl fin le (sh ξ k) (s.fibre (Finset.ne_of_mem_erase k)) 1, vint_finset_sum d fun ξ k => (sh ξ k).comp (·.comp (m _)) rfl]
  refine Finset.sum_congr rfl fun ξ k => .trans (finsum_congr fun w => ?_) (vint_comp_eq_vint_map_measure d (sh ξ k) _).symm
  obtain rfl | n := eq_or_ne w 0
  · rfl
  dsimp only
  rw [← box _ _ ((sh ξ k).fibre n) (s.fibre (Finset.ne_of_mem_erase k))]
  congr 2; ext y
  change _ ↔ _ ∧ y ∈ L.cylinderSet (Ξ ⁻¹' {ξ})
  by_cases q : y ∈ L.cylinderSet (Ξ ⁻¹' {ξ}) <;> simp [q, n.symm]

def freeze (δ : G → (Af K)ˣ) (F : (Af K)ˣ → GA K N → M) (a : GA K N) (g : G) (x : (Af K)ˣ) (b : GA K N) : M := F (x / δ g) (L.inc g * mix 𝔲 (a, b))

theorem isSch_freeze {F : (Af K)ˣ → GA K N → M} (h : IsFn p S ∅ F) (su : ∃ C, IsCompact C ∧ ∀ x a, part 𝔲 a ∉ C → F x a = 0) {δ : G → (Af K)ˣ}
    (sm : IsLocallyConstant fun g x => F (x / δ g)) (a) : IsSch .univ (L.freeze δ F a) := by
  obtain ⟨C, c, z⟩ := su
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, .intro (c.image (L.cont_loc.mul_const (L.loc a)⁻¹)) fun g n =>
    funext₂ fun x b => z _ _ fun m => n ⟨_, m, by simp [L.loc_part subset_rfl]⟩, Set.subset_univ _⟩
  filter_upwards [((L.cont_inc.mul_const (L.inc g)⁻¹).tendsto' g 1 (by simp)).eventually h.left, sm.eventually_eq g] with g' e k
  exact funext₂ fun x b => .trans (by simp [freeze, mul_assoc, funext_iff.1 k]) (e _ _)

theorem mix_pt (le : 𝔲 ⊆ S) (a o : GA K N) : mix 𝔲 (a, mix S (X.nat (gOf (S \ 𝔲) y) * a, o)) = mix S (X.nat (gOf (S \ 𝔲) y) * a, o) := by
  rw [gOf, X.nat_part]
  generalize X.nat (Classical.epsilon (Tr.Rel (S \ 𝔲) y)) = g
  refine ga_ext fun v => ?_
  by_cases h : v ∈ 𝔲
  · simp [h, le h]
  · simp [h]

theorem corr_freeze_eq_ite_mem_cyl (fin : S.Finite) (le : 𝔲 ⊆ S) {F : (Af K)ˣ → GA K N → M} (a g) :
    corr X S 𝔲 ((L.nat X).freeze (fun g => (L.inc g).det) F a g) (a, y) = if y ∈ L.cylinderSet (L.inc ⁻¹' cong 1 K N) then corr X S ∅ F (a, L.put g y) else 0 := by
  obtain n | m := em' (y ∈ invOn N S)
  · rw [corr_eq_zero_of_not_mem_invOn X n]
    exact (ite_eq_right_iff.2 fun m => corr_eq_zero_of_not_mem_invOn X (n ∘ L.invOn_of fin m)).symm
  obtain ⟨k, r⟩ := exists_rel fin m
  have r' := L.rel_put_mix r g
  refine if_congr (by simp [m, L.mem_cyl_iff_loc_mem (rel_mono r le), L.inc_loc, gOf_eq r le]) (.trans (finsum_congr fun q => ?_) (if_pos ⟨r'.invOn, by simp [gOf]⟩).symm) rfl
  have : mix S (X.nat (gOf (S \ ∅) (L.put g y)) * a, q.out) = part 𝔲 ((L.nat X).inc g) * mix S (X.nat (gOf (S \ 𝔲) y) * a, q.out) := by
    have : part (S \ ∅) (mix 𝔲 (L.inc g, k)) = part 𝔲 (L.inc g) * part (S \ 𝔲) k := ga_ext fun v => by
      generalize L.inc g = g
      by_cases h : v ∈ 𝔲
      · simp [h, le h]
      · simp [h]
    rw [← mix_left le, gOf_eq r Set.diff_subset, gOf_eq r' Set.diff_subset, this, map_mul X.nat, X.nat_part, mul_assoc]; rfl
  simp only [term_eq, freeze]
  rw [this, mix_pt X le, part_inc, map_mul X.cls, div_mul_eq_div_div_swap, show X.cls ((L.nat X).inc g) = (L.inc g).det by simp [Side.cls, nat, X.nat_nat]]
  have : idem Sᶜ • L.put g y = idem Sᶜ • y := by
    simp [put, smul_smul, idem_mul, Set.inter_eq_left.2 (Set.compl_subset_compl.2 le), (disjoint_compl_left.mono_right le).inter_eq]
  have e (b y : Mat K N N) : idem Sᶜ • (b * y * a.val) = b * (idem Sᶜ • y) * a.val := by simp
  simp only [st, e, this]

theorem vint_smul_corr_empty_eq_vint_smul_corr (le : 𝔲 ⊆ S) {μ₀ : Set (Mat K N N) → A} {μ : _ → 𝒟} {m : Set G → 𝒟 →+ A} (d₀ : Kron.IsDist (invOn N S) μ₀)
    (d : Kron.IsDist (invOn N S) μ) (dm : ∀ D, Kron.IsDist .univ (m · D)) (box : ∀ Y U, Kron.IsTest (invOn N S) Y → Kron.IsTest .univ U → μ₀ (L.box Y U) = m U (μ Y))
    {F₀ : (Af K)ˣ → GA K N → A →+ W} {F : (Af K)ˣ → GA K N → 𝒟 →+ W} (h : IsFn p S ∅ F₀) (h' : IsFn p S 𝔲 F) (su : ∃ C, IsCompact C ∧ ∀ x a, part 𝔲 a ∉ C → F₀ x a = 0)
    (sm : IsLocallyConstant fun g x => F₀ (x / (L.inc g).det))
    (hF : ∀ x, part 𝔲 x = 1 → ∀ b D, F x b D = vectorValuedIntegral₂ (m · D) fun g => F₀ (x / (L.inc g).det) ((L.nat X).inc g * b)) (a) (n : Mat K N N → ℤ)
    (hn : ∀ g y, n (L.put g y) = n y) (sH : IsSch (invOn N S) fun y => n y • corr X S ∅ F₀ (a, y)) :
    (vectorValuedIntegral₂ μ₀ fun y => n y • corr X S ∅ F₀ (a, y)) = vectorValuedIntegral₂ μ fun y => n y • corr X S 𝔲 F (a, y) := by
  have s := (L.nat X).isSch_freeze h su sm a
  rw [L.fubini h.lev.finite le d₀ d box sH s (U := L.inc ⁻¹' cong 1 K N) ⟨L.closed.isCompact_preimage isCompact_cong, isOpen_cong.preimage L.cont_inc, by simp⟩
    (by simp) (fun ξ y => n y • corr X S 𝔲 ξ (a, y)) (by ext1; simp [corr, term])
    fun g => funext fun y => by simp only [L.corr_freeze_eq_ite_mem_cyl X h.lev.finite le, hn, Set.indicator_apply, smul_ite, smul_zero]]
  obtain ⟨Q, c, cF⟩ : ∃ Q, IsCarriedByLattices (p := p) (S := S) Q F₀ ∧ IsCarriedByLattices Q F :=
    let ⟨Q, c⟩ := h.car; let ⟨Q', c'⟩ := h'.car; ⟨Q ∪ Q', fun q n => c q (n ∘ Finset.mem_union_left _), fun q n => c' q (n ∘ Finset.mem_union_right _)⟩
  have z {q} (k : q ∉ Q) (g x b) (e : part Sᶜ b = part Sᶜ q.out) : F₀ x ((L.nat X).inc g * b) = 0 := by
    convert c q k x ((L.nat X).inc g * b) using 2
    rw [Tr.eq_iff S]; simp [part_off _ _ le, e]
  have cξ (ξ) (k : ξ ∈ s.finite.toFinset) : IsCarriedByLattices Q ξ := by
    obtain ⟨g, rfl⟩ := s.finite.mem_toFinset.1 k
    refine fun q k x b => z k _ _ _ (ga_ext fun v => ?_)
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, mt (@le v) h]
  congr 1; ext y D
  rw [@Finset.sum_erase _ _ _ (_) _ _ _ (by simp [corr, term]), Finset.sum_congr rfl fun ξ k => by rw [(cξ ξ k).corr X], cF.corr X]
  split_ifs
  swap; simp
  simp only [AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, ← Finset.smul_sum, term_eq]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [← Finset.smul_sum, hF _ (by rw [← mix_pt X le, map_div, ← cls_part, ← cls_part, Tr.part_mix, div_self']), ← vint_comp_eq_sum_fiber (dm D) s (fun ξ => ξ _ _) rfl]
  simp only [freeze, mix_pt X le]

end At

variable {X} [NeZero N] {R V Q : Type} [CommRing R] [AddCommGroup V] [Module R V] [Module R W] [Fintype Q] {U U' : Subgroup (GA K N)}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) A} {𝒮₂ : Submodule R (GA K N → V)} {𝒮₁ : Submodule R (GA K N → W)} {t : Test N K A V W} {w : Q → Module.End R W} {e : Q → GA K N}

theorem IsTest.relat {𝔳} (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁) (cv : IsConv X S 𝔲 𝒮₂ 𝒮₁ t w e 𝔳 U' 𝒮₁) :
    (fib K N N).IsPull X.latAct X.good (X.sys 𝒮₂ ∅) (sys X S 𝔲 ρ 𝒮₁ ∅) (mv X 𝔲) (fun f => corr X S 𝔲 (t · f)) (lat X (S \ 𝔳) U') := by
  have P := h.isPull (.inl rfl)
  refine Cv.relat P (X.isFund N N).1 (fun j _ z n => (h.data (.inl rfl) cv).lat j z (mem_invOn_of_corr_ne_zero n))
    (fun j f m l => by simpa only [mul_one] using h.conv_fin cv m j l 1) fun s f m l l' r n ok le => ?_
  have a := P.sub s f m l r n ok le
  have b := P.null s f m l r n ok le
  rw [Set.setOf_and, Set.inter_comm, ← Set.indicator_indicator]
  generalize {y | s.map (lat X (S \ 𝔲) U · y) = l}.indicator (corr X S 𝔲 (t · f)) = x at a b ⊢
  refine ⟨?_, fun z => mem_vanish.2 fun y k => Set.indicator_apply_eq_zero.2 fun _ => b z y k⟩
  clear b le m
  induction s generalizing l' with
  | nil => cases l' <;> simp [a, -Set.indicator_empty, Set.indicator_empty']
  | cons j s ih =>
    rcases l' with _ | ⟨a, t⟩; simp [-Set.indicator_empty, Set.indicator_empty']
    have := cv.lvl.cut_mem cv.cut (ih t) j a
    rw [Set.indicator_indicator] at this; simp only [List.map_cons, List.cons.injEq]; exact this

theorem IsTest.split (h : IsTest X S ∅ U t ρ 𝒮₂ 𝒮₁) (cv : IsConv X S ∅ 𝒮₂ 𝒮₁ t w e 𝔲 U' 𝒮₁) (L : At N G 𝔲) {c₀ : Ker N N K A} {c : Ker N N K 𝒟} {m : Set G → 𝒟 →+ A}
    (d₀ : ∀ r, Kron.IsDist (invOn N S) (c₀ r)) (d : ∀ r, Kron.IsDist (invOn N S) (c r)) (dm : ∀ D, Kron.IsDist .univ (m · D))
    (box : ∀ r Y U, Kron.IsTest (invOn N S) Y → Kron.IsTest .univ U → c₀ r (L.box Y U) = m U (c r Y)) {f} (mf : f ∈ 𝒮₂)
    (sm : IsLocallyConstant fun g x => t (x / (L.inc g).det) f) {F : (Af K)ˣ → GA K N → 𝒟 →+ W} (h' : IsFn p S 𝔲 F)
    (hF : ∀ x, part 𝔲 x = 1 → ∀ b D, F x b D = vectorValuedIntegral₂ (m · D) fun g => t (x / (L.inc g).det) f ((L.nat X).inc g * b)) (g) (η : _ → _ → M) (s) :
    trans X c₀ g (lat X (S \ 𝔲) U') η s (corr X S ∅ (t · f)) = trans X c g (lat X (S \ 𝔲) U') η s (corr X S 𝔲 F) := by
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun u hu b r o => ?_
  simp only [Prod.map_id, List.map_id]
  exact congrArg (η _) <| funext fun a => L.vint_smul_corr_empty_eq_vint_smul_corr X cv.lvl.le (d₀ _) (d _) dm (box _) (h.isFn mf) h' (by simpa using cv.supp f mf) sm hF a
    (fun y => X.fund N N (u.map (lat X (S \ 𝔲) U' · (a, y))) b) (fun _ _ => by simp only [lat, L.gOf_sdiff_put])
    (isSch_apply_of_mem_sch (Ch.Pl.coef_sub (h.relat cv) (X.isFund N N).1 (s := s) mf hu o).1 a)

end ArtinAllFields.EF.Op.TestVectors₂
