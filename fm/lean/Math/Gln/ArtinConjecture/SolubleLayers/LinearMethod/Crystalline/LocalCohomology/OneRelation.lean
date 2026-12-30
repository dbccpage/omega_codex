import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
noncomputable section
namespace ArtinSoluble.FoxCalculus₃
open Function Filter Topology
variable {p : ℕ} {G M M' J : Type} [Group G] [TopologicalSpace G] {n : ℕ}
local notation "Λ" => MonoidAlgebra ℤ G
variable [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] [AddCommGroup M'] [Module (MonoidAlgebra ℤ G) M'] {h : G → M} {x : Fin (n + 2) → G}

def σ : G →* Λ := MonoidAlgebra.of ℤ G

def ofStable (N : AddSubgroup M) (h : ∀ g : G, ∀ m ∈ N, σ g • m ∈ N) : Submodule Λ M := ⟨N.toAddSubmonoid, fun a m hm => by
  induction a using MonoidAlgebra.induction_on
  exacts [h _ m hm, by rw [add_smul]; exact N.add_mem ‹_› ‹_›, by rw [smul_assoc]; exact N.zsmul_mem ‹_› _]⟩

variable (p G M) in
def Good : Prop := ∀ m : M, (∀ᶠ k in atTop, p ^ k • m = 0) ∧ (∀ a : G, ∀ᶠ g in 𝓝 a, σ g • m = σ a • m) ∧ ∀ g : G, ∀ᶠ k in atTop, σ (g ^ p ^ k) • m = m

theorem Good.sub (o : Good p G M) (T : Submodule Λ M) : Good p G T := fun m => by simp only [Subtype.ext_iff]; exact o m
theorem Good.quot (o : Good p G M) (T : Submodule Λ M) : Good p G (M ⧸ T) := T.mkQ_surjective.forall.2 fun m =>
  ⟨(o m).1.mono fun _ => congrArg T.mkQ, fun a => ((o m).2.1 a).mono fun _ => congrArg T.mkQ, fun g => ((o m).2.2 g).mono fun _ => congrArg T.mkQ⟩
theorem Good.prod (o : Good p G M) (o' : Good p G M') : Good p G (M × M') := fun m => by
  simp only [Prod.ext_iff]; exact ⟨(o m.1).1.and (o' m.2).1, fun a => ((o m.1).2.1 a).and ((o' m.2).2.1 a), fun a => ((o m.1).2.2 a).and ((o' m.2).2.2 a)⟩

def Coc (h : G → M) : Prop := (∀ a b, h (a * b) = h a + σ a • h b) ∧ IsLocallyConstant h

theorem Coc.map (c : Coc h) (f : M →ₗ[Λ] M') : Coc (f ∘ h) := ⟨by simp [c.1], c.2.comp f⟩
theorem Coc.comap {f : M →ₗ[Λ] M'} (c : Coc (f ∘ h)) (hf : Injective f) : Coc h := ⟨fun a b => hf (by simpa using c.1 a b), .desc h f c.2 hf⟩

variable (M x) in
def sol : AddSubgroup (Fin (n + 2) → M) := .ofSub {y | ∃ h : G → M, Coc h ∧ h ∘ x = y} ⟨0, 0, ⟨by simp, .const 0⟩, rfl⟩ (by
  rintro _ ⟨h, c, rfl⟩ _ ⟨k, d, rfl⟩; exact ⟨h + -k, ⟨fun a b => by simp [c.1, d.1]; abel, c.2.add d.2.neg⟩, rfl⟩)

theorem sol_map (f : M →ₗ[Λ] M') {y} : y ∈ sol M x → f ∘ y ∈ sol M' x | ⟨_, c, e⟩ => ⟨_, c.map f, e ▸ rfl⟩

variable (p G) in
def Fixed (t : M) : Prop := addOrderOf t = p ∧ ∀ g : G, σ g • t = t

omit [TopologicalSpace G] in
theorem Fixed.mem {t m : M} (h : Fixed p G t) : m ∈ Λ ∙ t ↔ m ∈ AddSubgroup.zmultiples t :=
  ⟨fun k => (Submodule.span_singleton_le_iff_mem t (ofStable (G := G) (.zmultiples t) (by rintro g _ ⟨k, rfl⟩; rw [smul_comm, h.2]; exact ⟨k, rfl⟩))).2
    (AddSubgroup.mem_zmultiples t) k, by rintro ⟨k, rfl⟩; exact zsmul_mem (Submodule.mem_span_singleton_self t) k⟩

theorem finite_closure {s : Set M} (f : s.Finite) (h : ∀ m ∈ s, IsOfFinAddOrder m) : (AddSubgroup.closure s : Set M).Finite := by
  have := f.to_subtype
  exact AddCommGroup.finite_of_fg_torsion (AddSubgroup.closure s) fun m =>
    (AddSubgroup.subtype_injective _).isOfFinAddOrder_iff.1 ((AddSubgroup.closure_le (AddCommGroup.torsion M)).2 h m.2)

variable [hp : Fact p.Prime]

theorem finOrder {m : M} (h : ∀ᶠ k in atTop, p ^ k • m = 0) : IsOfFinAddOrder m :=
  h.exists.elim fun _ h => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.out.pos _, h⟩

theorem Good.lift [CompactSpace G] (o : Good p G M) (y : J → M) (f : (Set.range y).Finite) : ∃ (T : Submodule Λ M) (_ : Finite T) (z : J → T), T.subtype ∘ z = y := by
  let N := AddSubgroup.closure (⋃ m ∈ Set.range y, Set.range fun g : G => σ g • m)
  have mem (g : G) (j) : σ g • y j ∈ N := AddSubgroup.subset_closure (Set.mem_biUnion ⟨j, rfl⟩ ⟨g, rfl⟩)
  exact ⟨ofStable N fun g _ h => (AddSubgroup.closure_le (N.comap (smulAddHom Λ M (σ g)))).2 (Set.iUnion₂_subset (by
      rintro _ ⟨j, rfl⟩ _ ⟨a, rfl⟩; simpa [mul_smul] using mem (g * a) j)) h,
    finite_closure (f.biUnion fun m _ => ((IsLocallyConstant.iff_eventually_eq _).2 (o m).2.1).range_finite) fun m _ => finOrder (o m).1,
    fun j => ⟨y j, show y j ∈ N by simpa using mem 1 j⟩, rfl⟩

theorem Good.dvd [Finite M] (o : Good p G M) {k d : ℕ} (h : d ∣ Nat.card M ^ k) (ne : d ≠ 1) : p ∣ d := by
  obtain ⟨j, e : Nat.card M = _⟩ := (IsPGroup.iff_card (p := p) (G := Multiplicative M)).1 fun m => (o m.toAdd).1.exists
  exact hp.out.dvd_iff_not_coprime.2 fun c => ne (((c.pow_left j).pow_left k).symm.eq_one_of_dvd (e ▸ h))

theorem induct {Q : ∀ (M : Type) [AddCommGroup M] [Module Λ M], Prop} (zero : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Subsingleton M], Q M)
    (step : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (t : M), Good p G M → Fixed p G t → Q (M ⧸ Λ ∙ t) → Q M) :
    ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Good p G M → Q M := by
  intro M
  induction e : Nat.card M using Nat.strong_induction_on generalizing M with | _ N ih
  intro _ _ _ o
  rcases subsingleton_or_nontrivial M with _ | _
  · exact zero M
  let φ := @MulAction.toPermHom G M _ (.compHom M (σ (G := G)))
  have : IsPGroup p φ.range := φ.rangeRestrict_surjective.forall.2 fun g => (eventually_all.2 fun m => (o m).2.2 g).exists.imp fun k h => by
    rw [← map_pow]; exact Subtype.ext (Equiv.ext h)
  obtain ⟨t, f, ne⟩ := this.exists_fixed_point_of_prime_dvd_card_of_fixed_point M (o.dvd (k := 1) (by simp) Finite.one_lt_card.ne') (a := 0)
    (by rintro ⟨_, g, rfl⟩; exact smul_zero (σ g))
  obtain ⟨t, f⟩ : ∃ t : M, Fixed p G t := ⟨_, addOrderOf_nsmul_addOrderOf_sub (addOrderOf_pos t).ne'
    (o.dvd (k := 1) (by simp [addOrderOf_dvd_natCard]) (by simpa using ne.symm)), fun g => by rw [smul_comm]; exact congrArg _ (f ⟨_, g, rfl⟩)⟩
  have : Finite (M ⧸ Λ ∙ t) := .of_surjective _ (Submodule.mkQ_surjective _)
  refine step M t o f (ih _ ?_ _ rfl (o.quot _))
  rw [← e, (Λ ∙ t).card_eq_card_quotient_mul_card]
  simp only [f.mem, Nat.card_zmultiples, f.1]; exact lt_mul_left Nat.card_pos hp.out.one_lt

variable (p x) in
def Gens : Prop := ∀ h : G → ZMod p, (∀ a b, h (a * b) = h a + h b) → IsLocallyConstant h → (∀ i, h (x i) = 0) → h = 0

theorem Gens.zero (D : Gens p x) : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Good p G M →
    ∀ h : G → M, Coc h → (∀ i, h (x i) = 0) → ∀ g, h g = 0 := by
  refine induct (fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) fun M _ _ _ t o f ih h c z => ?_
  have m (g) := f.mem.1 ((Submodule.Quotient.mk_eq_zero _).1 (ih _ (c.map (Λ ∙ t).mkQ) (by simp [z]) g))
  let e : AddSubgroup.zmultiples t ≃+ ZMod p := addEquivOfAddCyclicCardEq (by rw [Nat.card_zmultiples, f.1, Nat.card_zmod])
  refine fun g => congrArg Subtype.val (e.map_eq_zero_iff.1 (congrFun (D (fun g => e ⟨h g, m g⟩) (fun a b => ?_)
    ((IsLocallyConstant.desc (fun g => (⟨h g, m g⟩ : AddSubgroup.zmultiples t)) Subtype.val c.2 Subtype.val_injective).comp e) fun i => by simp [z]) g))
  obtain ⟨k, hk : k • t = h b⟩ := m b
  rw [← map_add]; exact congrArg e (Subtype.ext (show h _ = h a + h b by rw [c.1, ← hk, smul_comm, f.2]))

theorem Gens.mem [Finite M] (D : Gens p x) (o : Good p G M) (c : Coc h) (T : Submodule Λ M) (m : ∀ i, h (x i) ∈ T) : ∀ g, h g ∈ T := by
  have := Finite.of_surjective _ T.mkQ_surjective
  simpa using D.zero _ (o.quot T) _ (c.map T.mkQ) (by simpa)

theorem Gens.comap [Finite M'] (D : Gens p x) (o : Good p G M') {f : M →ₗ[Λ] M'} (hf : Injective f) {y} : f ∘ y ∈ sol M' x → y ∈ sol M x := fun ⟨h, c, e⟩ => by
  choose k hk using D.mem o c (LinearMap.range f) fun i => ⟨y i, (congrFun e i).symm⟩
  obtain rfl : f ∘ k = h := funext hk
  exact ⟨k, c.comap hf, hf.comp_left e⟩

theorem Gens.card [Finite M] (D : Gens p x) (o : Good p G M) : Nat.card (sol M x) = Nat.card {h : G → M // Coc h} :=
  Nat.card_image_of_injOn (f := (· ∘ x)) (s := {h : G → M | Coc h}) fun h c k d e => funext fun g => sub_eq_zero.1
    (D.zero M o (h - k) ⟨fun a b => by simp [c.1, d.1, smul_sub]; abel, c.2.sub d.2⟩ (fun i => sub_eq_zero.2 (congrFun e i)) g)

variable (G n) in
abbrev Word := (Fin (n + 2) → Λ) × (G → Fin (n + 2) → Λ)

variable (x) in
def Sol (h : G → M) (w : Word G n) : Prop := ∑ i, w.1 i • h (x i) = 0 ∧ ∀ g, ∑ i, w.2 g i • h (x i) = h g

variable (p x) in
def words : Filter (Word G n) where
  sets := {s | ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Λ M) (_ : Finite M) (h : G → M), Good p G M ∧ Coc h ∧ ∀ w, Sol x h w → w ∈ s}
  univ_sets := ⟨Unit, inferInstance, inferInstance, inferInstance, 0, by simp [Good], ⟨by simp, .const 0⟩, by simp⟩
  sets_of_superset := fun ⟨M, _, _, f, h, o, c, e⟩ le => ⟨M, _, _, f, h, o, c, fun w s => le (e w s)⟩
  inter_sets := fun ⟨M, _, _, _, h, o, c, e⟩ ⟨M', _, _, _, h', o', c', e'⟩ => ⟨M × M', _, _, inferInstance, fun g => (h g, h' g), o.prod o',
    ⟨fun a b => Prod.ext (c.1 a b) (c'.1 a b), c.2.prodMk c'.2⟩, fun w s => by
      simp only [Sol, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, forall_and] at s; exact ⟨e w ⟨s.1.1, s.2.1⟩, e' w ⟨s.1.2, s.2.2⟩⟩⟩

variable (p x) in
def Bound : Prop := ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Good p G M → ∀ T : Submodule Λ M,
  Nat.card (sol (M ⧸ T) x) * Nat.card T ^ (n + 1) ≤ Nat.card (sol M x)

theorem Bound.two [Finite M] [Finite M'] (E : Bound p x) (D : Gens p x) (o : Good p G M) (o' : Good p G M') {t : M} {t' : M'} (f : Fixed p G t) (f' : Fixed p G t')
    {y y'} (m : (Λ ∙ t).mkQ ∘ y ∈ sol _ x) (m' : (Λ ∙ t').mkQ ∘ y' ∈ sol _ x) :
    ∀ᶠ w in words p x, ∑ i, w.1 i • y' i ≠ 0 → ∑ i, w.1 i • y i = 0 → y ∈ sol M x := by
  obtain ⟨N, _, _, _, a, b, oN, ia, ib, e⟩ : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module Λ N) (_ : Finite N) (a : M →ₗ[Λ] N) (b : M' →ₗ[Λ] N),
      Good p G N ∧ Injective a ∧ Injective b ∧ a t = b t' := by
    have F : Fixed p G (t, -t') := by simp [Fixed, Prod.addOrderOf, f.1, f.2, f'.1, f'.2]
    have z (k : ℤ) : k • t = 0 ↔ k • -t' = 0 := by simp only [← addOrderOf_dvd_iff_zsmul_eq_zero, addOrderOf_neg, f.1, f'.1]
    let T := Λ ∙ (t, -t')
    refine ⟨_ ⧸ T, _, _, .of_surjective _ T.mkQ_surjective, T.mkQ ∘ₗ .inl _ _ _, T.mkQ ∘ₗ .inr _ _ _, (o.prod o').quot T, ?_, ?_,
      (Submodule.Quotient.eq _).2 (by simp [T])⟩ <;> refine (injective_iff_map_eq_zero _).2 fun m h => ?_ <;>
      obtain ⟨k, e⟩ := F.mem.1 ((Submodule.Quotient.mk_eq_zero _).1 h) <;> obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    exacts [a.symm.trans ((z k).2 b), b.symm.trans ((z k).1 a)]
  have F : Fixed p G (a t) := ⟨(addOrderOf_injective a.toAddMonoidHom ia t).trans f.1, fun g => by rw [← map_smul, f.2]⟩
  let T := Λ ∙ a t
  have := Finite.of_surjective _ T.mkQ_surjective
  let Y := (sol (N ⧸ T) x).comap (T.mkQ.toAddMonoidHom.compLeft _)
  have card : Nat.card Y ≤ Nat.card (sol N x) * p := by
    obtain ⟨s, hs⟩ := T.mkQ_surjective.hasRightInverse
    let f (a : sol (N ⧸ T) x × (Fin (n + 2) → T)) (i) := s (a.1.1 i) + a.2 i
    refine ((Nat.card_mono (s := Y) (Set.finite_range f) fun y h => ⟨(⟨_, h⟩, fun i => ⟨y i - s (T.mkQ (y i)), (Submodule.Quotient.eq T).1 (hs _).symm⟩),
      by ext; simp [f]⟩).trans (Finite.card_range_le f)).trans ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul (E N oN T) (by simp only [T, F.mem, Nat.card_zmultiples, F.1, le_rfl])
  have : ∀ᶠ w in words p x, ∀ z : sol N x, ∑ i, w.1 i • z.1 i = 0 := eventually_all.2 (by rintro ⟨_, h, c, rfl⟩; exact ⟨N, _, _, ‹_›, h, oN, c, fun _ s => s.1⟩)
  refine this.mono fun w hw ne z => D.comap oN ia ?_
  let K := Y ⊓ (AddMonoidHom.mk' (fun z : _ → N => ∑ i, w.1 i • z i) (by simp [Finset.sum_add_distrib])).ker
  obtain ⟨d, hd⟩ := AddSubgroup.card_dvd_of_le (show K ≤ Y from inf_le_left)
  have : p ≤ d := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hd ▸ Nat.card_pos)) (oN.dvd (((Dvd.intro_left _ hd.symm).trans Y.card_addSubgroup_dvd_card).trans Nat.card_fun.dvd)
    fun d1 => ne (ib (by
      have : b ∘ y' ∈ Y := sol_map ((Λ ∙ t').mapQ T b (by simp [T, e])) m'
      simpa using ((AddSubgroup.eq_of_le_of_card_ge (H := K) inf_le_left (by rw [hd, d1, mul_one])).ge this).2)))
  exact (AddSubgroup.eq_of_le_of_card_ge (H := sol N x) (K := K) (fun z h => ⟨sol_map T.mkQ h, hw ⟨z, h⟩⟩)
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ this).trans (hd ▸ card)) hp.out.pos)).ge
    ⟨sol_map ((Λ ∙ t).mapQ T a (by simp [T])) m, by simpa using congrArg a z⟩

theorem Bound.exists_ultra [CompactSpace G] (E : Bound p x) (D : Gens p x) : ∃ U : Ultrafilter (Word G n), ∀ (M : Type) [AddCommGroup M] [Module Λ M], Good p G M →
    (∀ h : G → M, Coc h → ∀ᶠ w in U, Sol x h w) ∧ ∀ y : _ → M, (∀ᶠ w : Word G n in U, ∑ i, w.1 i • y i = 0) → y ∈ sol M x := by
  obtain ⟨Q, Q1, Q2⟩ : ∃ Q : (Fin (n + 2) → Λ) → Prop,
      (∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (h : G → M), Good p G M → Coc h → ∃ r, ∑ i, r i • h (x i) = 0 ∧ Q r) ∧
      ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (t : M) y, Good p G M → Fixed p G t → (Λ ∙ t).mkQ ∘ y ∈ sol _ x →
        ∀ᶠ w in words p x, Q w.1 → ∑ i, w.1 i • y i = 0 → y ∈ sol M x := by
    by_contra no
    refine no ⟨fun _ => True, fun _ _ _ _ _ _ _ => ⟨0, by simp⟩, fun M' _ _ _ t' y' o' f' m' => .of_forall fun _ _ _ => by_contra fun bad =>
      no ⟨fun r => ∑ i, r i • y' i ≠ 0, fun M _ _ _ h o c => ?_, fun M _ _ _ t y o f m => E.two D o o' f f' m m'⟩⟩
    by_contra! k
    let a := Fintype.linearCombination Λ (h ∘ x)
    have e (i) : a (Pi.single i 1) = h (x i) := by simp [a]
    refine bad ⟨_, (Coc.comap (h := fun g => (⟨h g, D.mem o c a.range (fun i => ⟨_, e i⟩) g⟩ : a.range)) (f := a.range.subtype) c Subtype.val_injective).map
      (a.ker.liftQ (Fintype.linearCombination Λ y') k ∘ₗ a.quotKerEquivRange.symm.toLinearMap), funext fun i => by
        simp [← e]; exact (Fintype.linearCombination_apply_single Λ y' i 1).trans (one_smul _ _)⟩
  have : ∃ᶠ w in words p x, Q w.1 := fun ⟨M, _, _, _, h, o, c, e⟩ => by
    obtain ⟨r, z, q⟩ := Q1 M h o c
    choose u hu using fun g => (Submodule.mem_span_range_iff_exists_fun Λ).1 (D.mem o c (.span Λ (.range (h ∘ x))) (fun i => Submodule.subset_span ⟨i, rfl⟩) g)
    exact e (r, u) ⟨z, hu⟩ q
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 this)
  rw [le_inf_iff, le_principal_iff] at hU
  have key : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Good p G M → ∀ y : _ → M, (∀ᶠ w : Word G n in U, ∑ i, w.1 i • y i = 0) → y ∈ sol M x :=
    induct (fun _ _ _ _ y _ => Subsingleton.elim 0 y ▸ zero_mem _) fun M _ _ _ t o f ih y z => eventually_const.1 (z.mp (Eventually.mp hU.2
      (hU.1 (Q2 M t y o f (ih _ (z.mono fun w e => by simp only [Function.comp, ← map_smul, ← map_sum, e, map_zero]))))))
  refine ⟨U, fun M _ _ o => ⟨fun h c => ?_, fun y z => ?_⟩⟩
  · obtain ⟨T, _, h, rfl⟩ := o.lift h c.2.range_finite
    exact hU.1 ⟨T, _, _, ‹_›, h, o.sub T, c.comap T.injective_subtype, fun w s => by simpa [Sol, Subtype.ext_iff] using s⟩
  · obtain ⟨T, _, y, rfl⟩ := o.lift y (Set.finite_range y)
    exact sol_map _ (key T (o.sub T) y (z.mono fun w s => by simpa [Subtype.ext_iff] using s))

end ArtinSoluble.FoxCalculus₃
