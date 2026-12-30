import Gln.GaussianModel.Ramanujan.Cycles.Devissage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.AbelianCategory
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety Filter Module
variable {k P I F : Type} [Field k] [AddCommGroup P] [DecidableEq P] [IsAddTorsionFree P] [Fintype I] [Field F] {X : Variety k}

theorem exists_ranks {V : Type} [AddCommGroup V] [Module k V] {J : Type} {W : J → Submodule k V} (ind : iSupIndep W) {U : Submodule k V} [FiniteDimensional k U]
    (e : ⨆ j, W j = U) : ∃ c : J →₀ ℕ, (∀ j, Module.rank k (W j) = c j) ∧ (c.sum fun _ n => n) = finrank k U := by
  classical
  have (j : _) : FiniteDimensional k (W j) := Submodule.finiteDimensional_of_le ((le_iSup W j).trans_eq e)
  obtain ⟨s, le⟩ : ∃ s : Finset J, U ≤ ⨆ j ∈ s, W j := by
    obtain ⟨t, span⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional k U›
    choose s h using fun v : t => Submodule.mem_iSup_iff_exists_finset.1 (e.ge (span.le (Submodule.subset_span v.2)))
    exact ⟨Finset.univ.biUnion s, span.ge.trans (Submodule.span_le.2 fun v m => biSup_mono (f := W) (fun j k => Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, k⟩) (h ⟨v, m⟩))⟩
  refine ⟨.onFinset s (finrank k <| W ·) fun j => not_imp_comm.1 fun no => ?_, fun j => (finrank_eq_rank k (W j)).symm, ?_⟩
  · exact Submodule.finrank_eq_zero.2 ((ind.disjoint_biSup (y := s) no).eq_bot_of_le ((le_iSup W j).trans (e.trans_le le)))
  rw [Finsupp.onFinset_sum _ fun _ => rfl, le.antisymm (iSup₂_le fun j _ => (le_iSup W j).trans_eq e), ← Finset.sup_eq_iSup]
  clear le
  induction s using Finset.cons_induction with
  | empty => exact (finrank_bot k V).symm
  | cons j s no ih =>
    rw [Finset.sum_cons, Finset.sup_cons, ih, ← Submodule.finrank_sup_add_finrank_inf_eq, Finset.sup_eq_iSup,
      show W j ⊓ ⨆ a ∈ s, W a = ⊥ from (ind.disjoint_biSup (y := s) no).eq_bot, finrank_bot, add_zero]

theorem rank_one {V : Type} [AddCommGroup V] [Module k V] {U : Submodule k V} (v : U) (ne : v ≠ 0) (h : ∀ w, ∃ c : k, c • v = w) : Module.rank k U = 1 :=
  rank_eq_one v ne h

variable (X P) in
structure Action where
  part : X.G × P → Submodule k X.A
  [graded : GradedAlgebra part]
  part_le (g : X.G × P) : part g ≤ X.deg g.1
  irr_homog : X.irr.IsHomogeneous part

namespace Action
variable (T : Action P X)

@[instance_reducible] def stack : Variety k where
  G := X.G × P
  A := X.A
  deg := T.part
  graded := T.graded
  irr := X.irr
  irr_fg := X.irr_fg
  irr_homog := T.irr_homog

def forget : Map X T.stack := ⟨.id X.A, .fst X.G P, fun h => T.part_le _ h, (Map.id X).irr_le⟩

instance : T.forget.Linear := ⟨fun _ => rfl⟩

theorem homog (J : Ideal T.stack.A) [T.stack.Homog J] : X.Homog J := cast (congrArg X.Homog (Ideal.map_id (R := X.A) J)) (inferInstance : X.Homog (J.map T.forget.ring))

def point (y : T.stack.Point) : X.Point := { ideal := y.ideal, isPrime := y.isPrime, homog := T.homog y.ideal, relevant := y.relevant }

theorem iSup_part (g : X.G × P) : ⨆ p, T.part (g - (0, p)) = X.deg g.1 := by
  let := T.graded
  refine le_antisymm (iSup_le fun p => (T.part_le (g - (0, p))).trans_eq (congrArg X.deg (sub_zero _))) fun a h => ?_
  rw [← DirectSum.decompose_of_mem_same _ h]
  refine DirectSum.Decomposition.inductionOn T.part (motive := fun a => (DirectSum.decompose X.deg a g.1 : X.A) ∈ _) (by simp) (fun {l} a => ?_) (by simp +contextual [add_mem]) a
  by_cases e : l.1 = g.1
  · rw [DirectSum.decompose_of_mem_same X.deg (e ▸ T.part_le l a.2)]
    exact Submodule.mem_iSup_of_mem (g.2 - l.2) (by convert a.2; ext <;> simp [e])
  · rw [DirectSum.decompose_of_mem_ne X.deg (T.part_le l a.2) e]; exact zero_mem _

def dims (V : T.stack.Mod) (g : X.G × P) : P →₀ ℕ := Classical.epsilon fun c => ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = c p

variable {T} {U V W : T.stack.Mod} {g : X.G × P}

theorem dims_eq {c : P →₀ ℕ} (h : ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = c p) : T.dims V g = c := Finsupp.ext fun p =>
  Nat.cast_injective ((Classical.epsilon_spec (p := fun c : P →₀ ℕ => ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = c p) ⟨c, h⟩ p).symm.trans (h p))

theorem rank_ext (e : Mod.IsExt U V W) (g) : Module.rank k (V.deg g) = Module.rank k (U.deg g) + Module.rank k (W.deg g) := by
  obtain ⟨f, q, i, e, s⟩ := e
  rw [LinearMap.rank_eq_of_surjective ((Mod.surjective_iff_part q).1 s g), ((Mod.exact_iff_part f q).1 e g).linearMap_ker_eq, add_comm,
    rank_range_of_injective (f.part g) fun _ _ e => Subtype.ext (i congr(($e).1))]

variable [X.Projective]

instance : IsNoetherianRing T.stack.A := inferInstanceAs (IsNoetherianRing X.A)

theorem ranks_quot (J : Ideal T.stack.A) [T.stack.Homog J] (g : X.G × P) : haveI := T.homog J
    ∃ c : P →₀ ℕ, (∀ p, Module.rank k ((T.stack.O.quot J).deg (g - (0, p) : X.G × P)) = c p) ∧ (c.sum fun _ n => n) = finrank k ((X.O.quot J).deg g.1) :=
  have := T.homog J
  exists_ranks (V := X.O.quot J) ((T.stack.O.quot J).internal.submodule_iSupIndep.comp (f := fun p => (g - (0, p) : X.G × P))
    (sub_right_injective.comp (Prod.mk_right_injective 0))) ((Submodule.map_iSup _ _).symm.trans (congrArg _ (T.iSup_part g)))

variable (V) in
theorem rank_eq_dims [Module.Finite T.stack.A V] (g : X.G × P) : ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = T.dims V g p := by
  suffices ∃ c : P →₀ ℕ, ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = c p from this.elim fun c h => dims_eq h ▸ h
  refine V.devissage_primes (P := fun V => ∃ c : P →₀ ℕ, ∀ p, Module.rank k (V.deg (g - (0, p) : X.G × P)) = c p) (fun _ _ => ⟨0, fun _ => rank_subsingleton' _ _⟩)
    (fun J _ _ _ (l : X.G × P) => (ranks_quot J (g + l)).imp fun c h p => by rw [← h.1, add_sub_right_comm])
    fun _ _ _ _ _ _ f q i s e ⟨a, p⟩ ⟨b, r⟩ => ⟨a + b, fun _ => by rw [rank_ext ⟨f, q, i, e, s⟩, p, r]; simp⟩

theorem exists_part_notMem {x : X.Point} (h : g.1 ∈ x.cone) : ∃ p, ∃ a ∈ T.part (g - (0, p)), a ∉ x.ideal := by
  obtain ⟨a, m, no⟩ := h
  contrapose! no
  exact (iSup_le no : _ ≤ x.ideal.restrictScalars k) ((T.iSup_part g).ge m)

variable (T) (χ : AddChar P F)

def char (V : T.stack.Mod) (g : X.G × P) : F := Finsupp.linearCombination ℕ χ (T.dims V g)

variable {T}
theorem char_ext [Module.Finite T.stack.A U] [Module.Finite T.stack.A W] (e : Mod.IsExt U V W) (g) : T.char χ V g = T.char χ U g + T.char χ W g :=
  (congrArg _ (dims_eq fun p => by rw [rank_ext e, rank_eq_dims, rank_eq_dims]; simp)).trans (map_add _ (T.dims U g) (T.dims W g))

theorem char_twist [Module.Finite T.stack.A V] (l g : X.G × P) : T.char χ (V.twist l) g = T.char χ V (g + l) :=
  congrArg (Finsupp.linearCombination ℕ χ) (dims_eq (V := V.twist l) (c := T.dims V (g + l)) fun p =>
    (congrArg (fun g : X.G × P => Module.rank k (V.deg g)) (add_sub_right_comm g l (0, p)).symm).trans (rank_eq_dims V (g + l) p))

theorem char_shift [Module.Finite T.stack.A V] (g : X.G × P) (q) : T.char χ V (g + (0, q)) = T.char χ V g * χ q := by
  rw [char, dims_eq (c := (T.dims V g).equivMapDomain (.addRight q)) fun p => by
    rw [Finsupp.equivMapDomain_apply, ← rank_eq_dims, show g + (0, q) - (0, p) = g - (0, (Equiv.addRight q).symm p) by ext <;> simp; abel]]
  simp [char, Finsupp.linearCombination_apply, Finsupp.sum_mul, χ.map_add_eq_mul]

variable (T I) in
structure Fixed where
  v : I → X.Coords k
  wt : I → X.G × P →+ P
  wt_mk (i p) : wt i (0, p) = p
  wt_eq_zero {i g a} : a ∈ T.part g → (v i).eval a ≠ 0 → wt i g = 0
  injective : Function.Injective wt
  limit (y : T.stack.Point) : ∃ i, ∀ g, ∀ a ∈ T.part g, wt i g = 0 → (a ∈ y.ideal ↔ (v i).eval a = 0)

variable (X P) in
def deep : X.G × P := ((Projective.exists_polarises (X := X)).choose, 0)

theorem polarises_deep : X.Polarises (deep P X).1 := (Projective.exists_polarises (X := X)).choose_spec

namespace Fixed
variable (Z : T.Fixed I) {χ} {m m' : I → F}

def pt (i : I) : T.stack.Point := ((Z.v i).map T.forget).pt

theorem mem_pt {i a} (h : a ∈ T.part g) : a ∈ (Z.pt i).ideal ↔ (Z.v i).eval a = 0 := Coords.mem_pt (X := T.stack) _ h

variable (χ) in
def Expands (f : X.G × P → F) (m : I → F) : Prop := ∀ g, ∀ᶠ n : ℕ in atTop, f (g + n • deep P X) = ∑ i, m i * χ (Z.wt i (g + n • deep P X))

namespace Expands
variable {Z} {f f' : X.G × P → F}

theorem comb (p : Z.Expands χ f m) (q : Z.Expands χ f' m') (a b : F) (l) :
    Z.Expands χ (fun g => a * f (g + l) + b * f' g) fun i => a * χ (Z.wt i l) * m i + b * m' i := fun g => by
  filter_upwards [p (g + l), q g] with n p q
  simp only [add_right_comm g _ l, p, q, Finset.mul_sum, ← Finset.sum_add_distrib, map_add, χ.map_add_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unique (inj : Function.Injective χ) (p : Z.Expands χ f m) (q : Z.Expands χ f m') : m = m' := funext fun i => by
  classical
  have (s : Finset I) : i ∉ s → ∃ c : I → F, c i ≠ 0 ∧ (∀ j ∈ s, c j = 0) ∧ Z.Expands χ 0 fun j => c j * (m j - m' j) := by
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨1, by simpa [sub_eq_add_neg, Pi.zero_def] using p.comb q 1 (-1) 0⟩
    | insert j s _ ih =>
      rw [Finset.mem_insert, not_or]; intro no
      obtain ⟨⟨c, ne, z, e⟩, l, h⟩ := And.intro (ih no.2) (DFunLike.ne_iff.1 (Z.injective.ne no.1))
      exact ⟨fun x => (χ (Z.wt x l) - χ (Z.wt j l)) * c x, mul_ne_zero (sub_ne_zero.2 (inj.ne h)) ne, by simp +contextual [z],
        by convert e.comb e 1 (-χ (Z.wt j l)) l using 2; exacts [by simp, by ring]⟩
  obtain ⟨c, ne, z, e⟩ := this {i}ᶜ (by simp)
  obtain ⟨n, e⟩ := (e 0).exists
  rw [Fintype.sum_eq_single i (by simp +contextual [z])] at e
  simpa [ne, (χ.val_isUnit _).ne_zero, sub_eq_zero] using e.symm
end Expands

theorem expands_pt [DecidableEq I] (i) : Z.Expands χ (T.char χ (Z.pt i).sheaf) (Pi.single i 1) := fun g =>
  ((polarises_deep (P := P)).ample (Z.v i).pt g.1).mono fun n h => by
    replace h : (g + n • deep P X).1 ∈ (Z.v i).pt.cone := h
    generalize g + n • deep P X = g at h
    obtain ⟨p, u, mem, ne⟩ := T.exists_part_notMem h
    rw [Coords.mem_pt _ (T.part_le _ mem)] at ne
    have wt {p a} (m : a ∈ T.part (g - (0, p))) (ne : (Z.v i).eval a ≠ 0) : Z.wt i g = p := by simpa [Z.wt_mk, sub_eq_zero] using Z.wt_eq_zero m ne
    rw [char, dims_eq (c := .single p 1) fun q => ?_]; simp [Pi.single_apply, wt mem ne]
    obtain rfl | no := eq_or_ne p q
    · rw [Finsupp.single_eq_same, Nat.cast_one]
      refine rank_one ⟨_, u, mem, rfl⟩ (fun e => ne ((Z.mem_pt mem).1 ((Submodule.Quotient.mk_eq_zero _).1 congr(($e).1)))) ?_
      rintro ⟨_, a, m, rfl⟩
      exact ⟨(Z.v i).eval a / (Z.v i).eval u, Subtype.ext ((Submodule.Quotient.eq _).2 ((Z.mem_pt (sub_mem (Submodule.smul_mem _ _ mem) m)).2 (by simp [ne])))⟩
    · rw [Finsupp.single_eq_of_ne' no, Nat.cast_zero, Submodule.rank_eq_zero, eq_bot_iff]
      rintro _ ⟨a, m, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ((Z.mem_pt m).2 (by_contra fun z => no ((wt mem ne).symm.trans (wt m z))))

variable (inj : Function.Injective χ)
include inj

theorem exists_expands (J : Ideal T.stack.A) : ∀ (V : T.stack.Mod) [Module.Finite T.stack.A V], J ≤ annihilator _ V →
    ∃ m, Z.Expands χ (T.char χ V) m ∧ ∀ i, ¬J ≤ (Z.pt i).ideal → m i = 0 := by
  classical
  induction J using WellFoundedGT.induction with | _ J ih
  let Good (f : X.G × P → F) := ∃ m, Z.Expands χ f m ∧ ∀ i, ¬J ≤ (Z.pt i).ideal → m i = 0
  have comb {f f' f''} (a b l) (e : ∀ g, f'' g = a * f (g + l) + b * f' g) : Good f → Good f' → Good f'' := fun ⟨_, p, x⟩ ⟨_, q, y⟩ =>
    ⟨_, funext e ▸ p.comb q a b l, fun i h => by simp [x i h, y i h]⟩
  have zero {V : T.stack.Mod} (h : ∀ g : X.G × P, ∀ᶠ n : ℕ in atTop, ∀ p, V.deg (g + n • deep P X - (0, p) : X.G × P) = ⊥) : Good (T.char χ V) :=
    ⟨0, fun g => (h g).mono fun n h => by rw [char, dims_eq (c := 0) fun p => Submodule.rank_eq_zero.2 (h p)]; simp, by simp⟩
  refine fun V _ le => V.devissage_primes (P := fun V => Good (T.char χ V)) (fun _ _ => zero fun _ => .of_forall fun _ _ => Subsingleton.elim _ _)
    (fun y _ prime le' l => ?_) fun _ _ _ _ _ _ f q i s e => comb 1 1 0 (by simp [char_ext χ ⟨f, q, i, e, s⟩])
  suffices h : Good (T.char χ (T.stack.O.quot y)) from comb 1 0 l (fun g => by rw [char_twist]; simp) h h
  by_cases irr : T.stack.irr ≤ y
  · refine zero fun g => ((polarises_deep (P := P)).eventually_mem_pow g.1 1).mono fun n h p => eq_bot_iff.2 ?_
    rintro _ ⟨a, m, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (irr ((pow_one X.irr).le (h a (by simpa using T.part_le _ m))))
  obtain ⟨i, lim⟩ := Z.limit ⟨y, irr⟩
  by_cases! fix : ∀ g, ∀ a ∈ T.part g, a ∉ y → Z.wt i g = 0
  · obtain rfl : y = (Z.pt i).ideal := Ideal.ext fun a => ((Homog.out (I := y)).mem_iff _).trans <| .symm <| ((Z.pt i).homog.out.mem_iff _).trans <| forall_congr' fun g => by
      obtain ⟨a, m⟩ := DirectSum.decompose T.stack.deg a g
      have := lim g a m; have := fix g a m; have := Z.wt_eq_zero (i := i) m
      rw [Z.mem_pt m]; tauto
    exact ⟨_, Z.expands_pt i, fun j no => Pi.single_eq_of_ne (by rintro rfl; exact no (le.trans le')) _⟩
  have diff {l a} (m : a ∈ T.part l) (no : a ∉ y) : Good fun g => T.char χ (T.stack.O.quot y) (g + l) - T.char χ (T.stack.O.quot y) g := by
    let f := (T.stack.O.quot y).mul ⟨l, a, m⟩
    have e : Mod.IsExt (T.stack.O.quot y) _ (Mod.coker f) := ⟨f, Mod.toQuot _ _,
      mul_right_injective₀ (M₀ := T.stack.A ⧸ y) (mt Ideal.Quotient.eq_zero_iff_mem.1 no), LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
    obtain ⟨c, p, z⟩ := ih (y ⊔ .span {a}) ((le.trans le').trans_lt (Submodule.lt_sup_iff_notMem.2 no)) (Mod.coker f) <|
      sup_le (Ideal.annihilator_quotient.ge.trans (f.hom.range.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective _))) <|
        (Ideal.span_singleton_le_iff_mem _).2 (mem_annihilator.2 (Quot.ind fun v => (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩))
    exact ⟨c, by convert p; rw [← char_twist, char_ext χ e, add_sub_cancel_left], fun j no => z j fun h => no (le.trans (le'.trans (le_sup_left.trans h)))⟩
  obtain ⟨l, a, m, no, ne⟩ := fix
  obtain ⟨h, c₁, c₂⟩ := (Z.v i).pt.exists_add_mem_cone l.1
  have unit (g : X.G × P) (c : g.1 ∈ (Z.v i).pt.cone) : ∃ u ∈ T.part (g - (0, Z.wt i g)), u ∉ y := by
    obtain ⟨p, u, m, ne⟩ := T.exists_part_notMem c
    rw [Coords.mem_pt _ (T.part_le _ m)] at ne
    exact ⟨u, by rwa [show Z.wt i g = p by simpa [Z.wt_mk, sub_eq_zero] using Z.wt_eq_zero m ne], mt (lim _ u m (Z.wt_eq_zero m ne)).1 ne⟩
  obtain ⟨⟨u, p, q⟩, u', p', q'⟩ := And.intro (unit (h, 0) c₁) (unit (l + (h, 0)) c₂)
  set d := l + (h, 0) - (0, Z.wt i (l + (h, 0)))
  have : Good fun g => (χ (Z.wt i l) - 1) * T.char χ (T.stack.O.quot y) (g + d) := comb 1 (-1) 0 (fun g => by simp only [add_zero, ← add_assoc, char_shift]; ring)
    (diff (l := d + (0, Z.wt i l)) (T.stack.mul_mem m p (show l + ((h, 0) - (0, Z.wt i (h, 0)) : X.G × P) = d + (0, Z.wt i l) from Prod.ext (by simp [d]) (by simp [d]; abel))) (prime.mul_notMem no q)) (diff p' q')
  exact comb (χ (Z.wt i l) - 1)⁻¹ 0 (-d) (by simp [sub_ne_zero.2 (χ.map_zero_eq_one ▸ inj.ne ne)]) this this

theorem exists_term : ∃ L : T.stack.Mod → I → F, IsAdditive .univ L ∧ ∀ x, ∀ V : T.stack.Mod, V.Over x → Z.Expands χ (T.char χ V) (L V) := by
  have (V : T.stack.Mod) (_ : Module.Finite T.stack.A V) := Z.exists_expands inj _ V le_rfl
  choose! m h z using this
  have : IsFamily .univ fun (_ : T.stack.Point) => m := ⟨fun {_ V} _ o n => funext fun i => z V o.1 i fun le =>
    have := o.1; (Mod.IsCoherentSupportedIn.of_null (S := ∅) n).2 ((mem_support_iff_of_finite (p := (Z.pt i).toSpec)).2 le), fun {_ U V W} f q _ o i e s => by
    have a := (o.of_injective f i).1; have b := (o.of_surjective q s).1
    exact (h V o.1).unique inj (by simpa [← char_ext χ ⟨f, q, i, e, s⟩, Pi.add_def] using (h U a).comb (h W b) 1 1 0), fun _ _ _ => rfl⟩
  obtain ⟨L, p, q⟩ := this.exists_additive
  exact ⟨L, p, fun x V o => q x trivial V o ▸ h V o.1⟩

def term (i : I) (V : T.stack.Mod) : F := (Z.exists_term inj).choose V i

theorem isAdditive_term (i) : IsAdditive .univ (Z.term inj i) := (Z.exists_term inj).choose_spec.1.map (Pi.evalAddMonoidHom _ i)
theorem expands {x} (o : V.Over x) : Z.Expands χ (T.char χ V) (Z.term inj · V) := (Z.exists_term inj).choose_spec.2 x V o

theorem term_pt [DecidableEq I] (i j) : Z.term inj j (Z.pt i).sheaf = if j = i then 1 else 0 :=
  (congr_fun ((Z.expands inj (Z.pt i).over).unique inj (Z.expands_pt i)) j).trans (Pi.single_apply ..)

theorem term_twist (o : V.IsCoherentSupportedIn .univ) (i) (g : X.G × P) : Z.term inj i (V.twist g) = χ (Z.wt i g) * Z.term inj i V :=
  ((Z.isAdditive_term inj i).twist _).eq ((Z.isAdditive_term inj i).smul (χ (Z.wt i g))) o fun x _ l => by
    have e := Z.expands inj (x.over.twist l)
    refine congr_fun ((Z.expands inj ((x.over.twist l).twist g)).unique inj (m' := fun i => χ (Z.wt i g) * Z.term inj i (x.sheaf.twist l)) ?_) i
    rw [funext (char_twist χ g)]; simpa using e.comb e 1 0 g

theorem term_eq_zero (o : V.IsCoherentSupportedIn .univ) {i} (no : Z.pt i ∉ T.stack.supp V) : Z.term inj i V = 0 := (Z.isAdditive_term inj i).mem o ⊥ fun x m l => by
  obtain ⟨c, p, z⟩ := Z.exists_expands inj x.ideal (x.sheaf.twist l) Ideal.annihilator_quotient.ge
  exact (congr_fun ((Z.expands inj (x.over.twist l)).unique inj p) i).trans (z i fun le => no (mem_support_mono (p := x.toSpec) le m))

theorem term_cut {y z : T.stack.Point} {i a} (m : a ∈ T.part g) (no : a ∉ y.ideal) (le : y ≤ z) (mem : a ∈ z.ideal)
    (h : ∀ g, ∀ f ∈ T.part g, f ∈ z.ideal → ∃ u : X.A, u ∉ (Z.pt i).ideal ∧ ∃ b, u * f - b * a ∈ y.ideal) :
    (1 - χ (-Z.wt i g)) * Z.term inj i y.sheaf = Z.term inj i z.sheaf := by
  let f := y.sheaf.mul ⟨g, a, m⟩
  have on (x : T.stack.Point) : x.sheaf.IsCoherentSupportedIn .univ := x.over.on.mono (Set.subset_univ _)
  have e₁ := (Z.isAdditive_term inj i).exact f (Mod.toQuot _ f.hom.range) ((on y).twist _)
    (mul_right_injective₀ (M₀ := T.stack.A ⧸ y.ideal) (mt Ideal.Quotient.eq_zero_iff_mem.1 no)) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  let q : Mod.coker f ⟶ z.sheaf.twist g := ⟨f.hom.range.liftQ (Submodule.factor le) (by
    rintro _ ⟨⟨b⟩, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (z.ideal.mul_mem_right b mem)), by rintro _ _ ⟨_, ⟨b, m, rfl⟩, rfl⟩; exact ⟨b, m, rfl⟩⟩
  have o : (Mod.coker f).IsCoherentSupportedIn .univ := ((on y).twist _).quot _
  have e₂ := (Z.isAdditive_term inj i).exact (Mod.incl _ q.hom.ker) q o Subtype.val_injective (LinearMap.exact_subtype_ker_map _)
    (Quot.ind fun b => ⟨Submodule.Quotient.mk (Submodule.Quotient.mk b), rfl⟩)
  rw [Z.term_eq_zero inj (o.sub q.hom.ker) (notMem_support_iff'.2 ?_), zero_add] at e₂
  · rw [e₂, Z.term_twist inj (on y), Z.term_twist inj (on z)] at e₁
    have := (χ.val_isUnit (Z.wt i g)).ne_zero
    rw [χ.map_neg_eq_inv]; field_simp; linear_combination e₁
  rintro ⟨⟨⟨c⟩⟩, k⟩
  have : algebraMap _ (Z.pt i).Ring c ∈ (.span {a} ⊔ y.ideal : Ideal T.stack.A).map (algebraMap _ _) := by
    classical
    rw [← DirectSum.sum_support_decompose T.stack.deg c, map_sum]
    refine sum_mem fun l _ => ?_
    obtain ⟨u, p, b, r⟩ := h l _ (Subtype.prop _) (z.homog.out l ((Submodule.Quotient.mk_eq_zero _).1 k))
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (Z.pt i).ideal.primeCompl ..).2 ⟨u, p, Ideal.mem_span_singleton_sup.2 ⟨b, _, r, add_sub_cancel _ _⟩⟩
  obtain ⟨u, p, r⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Z.pt i).ideal.primeCompl ..).1 this
  obtain ⟨b, v, r, e⟩ := Ideal.mem_span_singleton_sup.1 r
  exact ⟨u, p, Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨Submodule.Quotient.mk b, .symm ((Submodule.Quotient.eq _).2
    (Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (e.symm.trans (congrArg (· + v) (mul_comm _ _)))) r))⟩)⟩

end Fixed
end Action
end ArthurParameters.Word
