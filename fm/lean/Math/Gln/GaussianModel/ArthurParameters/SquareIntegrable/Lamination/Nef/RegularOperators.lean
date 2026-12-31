import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.WordRelations
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.RegularSequencePowers
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

namespace ArthurParameters.Nef

open RamanujanBound Variety Bundles LeafTransversalData Filter Function Finset Near

variable {k : Type} [Field k] {X : Variety k} {p : ℕ} [hp : Fact p.Prime] [CharP k p] {x : X.Point} {M N : X.Mod} {J : Ideal X.A} [X.Homog J]

theorem flat_of_systems (H : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] {q : κ → X.G} {r : μ → X.G} {g : κ → μ → X.A} {z : κ → M},
    (∀ j l, g j l ∈ X.deg (r l - q j)) → (∀ j, z j ∈ M.deg (q j)) → (∀ l, ∑ j, g j l • z j = 0) → ∃ t ∉ x.ideal, ∃ (n : ℕ) (f : Fin n → κ → X.A) (y : Fin n → M),
      (∀ i l, ∑ j, g j l * f i j = 0) ∧ ∀ j, ∑ i, f i j • y i = t • z j) : Module.Flat x.Ring (x.Stalk M) := by
  refine flatAt_iff.1 (flatAt_of_rel fun n a m e => ?_)
  obtain ⟨S, hS⟩ := (eventually_all.2 fun i => eventually_sum_proj (m i) 0).exists
  obtain ⟨T, hT⟩ := (eventually_all.2 fun j : Fin n × S => eventually_sum_proj (M := X.O) (a j.1) j.2).exists
  simp only [sub_zero] at hS
  obtain ⟨t, ht, _, f, y, rel, eq⟩ := H (κ := Fin n × S) (μ := T) (fun j l => X.O.proj_mem (l - j.2) (a j.1)) (fun j => M.proj_mem j.2 (m j.1)) fun l => by
    simp only [Fintype.sum_prod_type, ← M.proj_smul_right (M.proj_mem _ _), ← map_sum, ← smul_sum, hS, e, map_zero]
  refine ⟨t, ht, ?_⟩
  rw [show t • m = ∑ l, fun i => (∑ s, f l (i, s)) • y l from funext fun i => by
    simp only [Finset.sum_apply, sum_smul]; rw [sum_comm]; simp only [eq, ← smul_sum, hS, Pi.smul_apply]]
  refine sum_mem fun l _ => smul_mem_trivialRel (fun _ => ?_) _
  have : ∑ h : T, ∑ j : Fin n × S, X.O.proj (h - j.2) (a j.1) * f l j = 0 := sum_eq_zero fun h _ => rel l h
  rw [sum_comm] at this
  simp only [← sum_mul, hT] at this
  simpa only [Fintype.sum_prod_type, mul_sum] using this

theorem tame_sup (flat : X.FlatOn .univ M) (h : ∀ j, Tame p x (fun e => M.modIdeal (J.map (X.frobenius p e).ring)) j) {t u : X.Form} (ht : t.val ∉ x.ideal)
    (colon : ∀ e a, u.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring → t.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring) (j) :
    Tame p x (fun e => M.modIdeal ((J ⊔ Ideal.span {u.val}).map (X.frobenius p e).ring)) j := by
  refine ((h (j + 1)).twist (-u.deg)).coker (h j) (fun e => ⟨LinearMap.lsmul X.A (M.modIdeal _) (u.val ^ p ^ e), fun m =>
      (M.modIdeal _).smul_mem' (X.pow_mem u.mem _) m (by module)⟩)
    (fun e => Mod.quotMap (CategoryTheory.CategoryStruct.id M) _ _ (Submodule.smul_mono_left (Ideal.map_mono le_sup_left)))
    (fun e => (Submodule.mkQ_surjective _).forall.2 fun m => ?_) (fun _ => .of_comp (g := Submodule.mkQ _) (Submodule.mkQ_surjective _)) ht
    fun e => (Submodule.mkQ_surjective _).forall.2 fun m z y => ?_
  · refine (Submodule.Quotient.mk_eq_zero (x := m) _).trans (.trans ?_ (Submodule.mkQ_surjective _).exists.symm)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Submodule.sup_smul, Submodule.ideal_span_singleton_smul, ← Submodule.comap_map_mkQ]
    exact ⟨by rintro ⟨_, ⟨n, -, rfl⟩, e⟩; exact ⟨n, e⟩, fun ⟨n, e⟩ => ⟨_, ⟨n, trivial, rfl⟩, e⟩⟩
  · exact ((flat.mono (Set.subset_univ {y})).smul_mem_colon ((Submodule.Quotient.mk_eq_zero _).1 z) (colon e)).imp
      fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2

variable [X.Projective]

theorem tame_bot (reg : M.IsRegular) (j) : Tame p x (fun e => M.modIdeal ((⊥ : Ideal X.A).map (X.frobenius p e).ring)) j := fun a g => by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, ⟨t, m, o⟩, pol⟩ := ((hh.ample x 0).and (hh.eventually a)).exists
  refine ⟨⟨_, t, m⟩, o, ((tendsto_large (p := p) pol g).eventually reg).mono fun e H => kills_of_good (u := (⟨_, t, m⟩ : X.Form) ^ p ^ e) ?_ j⟩
  exact (Mod.good_congr (M.toQuot _) (Submodule.quotEquivOfEqBot _ (by simp)).symm.bijective).1 (by convert H using 1; rw [Form.deg_pow]; module)

namespace Ops

variable [X.Integral] {E : Letters N} {δ : X.G} (O : Ops E δ p)

theorem koszulExact {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → X.Form} (hs : X.NoZero s) {g} (pol : ∀ T : Finset σ, X.Polarises (g + ∑ j ∈ T, (s j).deg))
    (i : ℕ) : O.mod.KoszulExact s i g := fun c hc z => by
  let q (T : Finset σ) := g + ∑ j ∈ T, (s j).deg
  have mem T V : Koszul.coef (fun j => (s j).val) V T ∈ X.deg (q V - q T) := sum_mem fun j m => by
    split_ifs with e
    · exact zsmul_mem (by simpa [q, ← e, sum_erase_eq_sub m] using (s j).mem) _
    · exact zero_mem _
  have pow e T V : frob X.A p e (Koszul.coef (fun j => (s j).val) V T) = Koszul.coef (fun j => (s j ^ p ^ e).val) V T := by
    simp only [Koszul.coef, map_sum, apply_ite, map_zsmul, map_zero]; rfl
  have no (n : ℕ) : X.NoZero fun j => s j ^ n :=
    hs.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ⟨n, Ideal.subset_span ⟨j, rfl⟩⟩)))
  refine (O.solves (S := (· = 1)) id (z := c) (d := q) (q := q) (r := Sum.elim q q)
    (g := fun T => Sum.elim (Koszul.coef (fun j => (s j).val) · T) fun V => if T = V then if #V = i then 0 else 1 else 0)
    mem ?_ (fun M _ reg a => ⟨1, rfl, ?_⟩) hc.mem ?_).elim fun t ⟨one, b, e⟩ => ⟨b, funext fun V => by simp [Koszul.d_eq_sum, e, one]⟩
  · rintro T (V | V)
    · exact mem ..
    · dsimp only [Sum.elim_inr]; split_ifs <;> simp [X.one_mem, *]
  · filter_upwards [eventually_all.2 fun T => (tendsto_large (p := p) (pol T) a).eventually reg] with e H m hm eq
    simp only [← frob_apply X.A p e, pow, Sum.forall, Sum.elim_inl, Sum.elim_inr, apply_ite (frob X.A p e), map_zero, map_one] at eq ⊢
    have deg (T) : p ^ e • q T + a = p ^ e • g + a + ∑ j ∈ T, (s j ^ p ^ e).deg := by simp only [q, Form.deg_pow, smul_add, smul_sum, add_right_comm]
    refine (Mod.koszulExact_of_good (M := M) (p := i) (no (p ^ e)) (fun T _ => deg T ▸ H T) m ⟨fun T => deg T ▸ hm T, fun T ne => by simpa [ne] using eq.2 T⟩
      (funext fun V => (Koszul.d_eq_sum ..).trans (eq.1 V))).imp fun b e V => ?_
    simpa [Koszul.d_eq_sum] using congrFun e V
  · rintro (V | V)
    · exact (Koszul.d_eq_sum ..).symm.trans (congrFun z V)
    · simpa using hc.zero V

theorem resolvable : O.mod.Resolvable := fun n => by
  obtain ⟨S, h, -⟩ := X.exists_noether
  obtain ⟨l, e, H⟩ := Mod.exists_resolved h S.deg n
  refine ⟨_, by rwa [List.length_map], H _ ((Mod.regular_iff S h).2 fun n => O.koszulExact (s := S.form) S.irr_le fun T => ?_)⟩
  convert h.nsmul (n + #T).succ_ne_zero using 1
  simp only [System.form_deg, sum_const, Nat.succ_eq_add_one]; module

theorem flatOn [PerfectField k] {I : Ideal X.A} (sm : X.SmoothAlong I) : X.FlatOn (X.zeros I) O.B := fun x hx => flat_of_systems (M := O.mod) fun hg hz eq =>
  let ⟨n, _, f, hf, zero, H⟩ := exists_solves p (sm.regular x hx) hg
  let ⟨_, ht, y, e⟩ := O.solves id hf hg H hz eq
  ⟨_, ht, n, f, y, zero, e⟩

theorem regAt (h : ∀ M : X.Mod, X.FlatOn .univ M → M.IsRegular → Tame p x (fun e => M.modIdeal (J.map (X.frobenius p e).ring)) 0) {t u : X.Form}
    (ht : t.val ∉ x.ideal) (colon : ∀ e a, u.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring → t.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring) :
    RegAt x.ideal.primeCompl O.B J u.val := by
  suffices X.InjOn {x} ((O.mod.modIdeal J).mul u).hom from fun z m =>
    (injOn_iff.1 this x rfl (Submodule.Quotient.mk z) ((Submodule.Quotient.mk_eq_zero _).2 m)).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).1
  refine Mod.injOn_of_deg _ ?_
  rintro x rfl g _ ⟨z, hz, rfl⟩ m
  suffices ∃ a ∉ x.ideal, a • z ∈ (J • ⊤ : Submodule X.A O.B) from this.imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2
  obtain ⟨n, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  obtain ⟨y, (e : _ = u.val • z)⟩ := mem_span_smul.1 ((Submodule.Quotient.mk_eq_zero _).1 m)
  refine (O.solves (S := (·.val ∉ x.ideal)) (μ := Unit) (fun _ : Unit => (none : Option (Fin n))) (d := fun i => g - (s i).deg) (r := fun _ => u.deg + g)
    (q := fun j => j.elim g fun i => u.deg + g - (s i).deg) (f := fun i _ => (s i).val) (g := fun j _ => j.elim u.val (s · |>.val))
    (z := fun j => j.elim z fun i => -O.mod.proj (u.deg + g - (s i).deg) (y i)) (fun i _ => by simpa using (s i).mem) (by rintro (_ | j) _ <;> simpa using Form.mem _)
    (fun M flat reg a => ?_) (Option.forall.2 ⟨hz, fun _ => neg_mem (O.mod.proj_mem ..)⟩) fun _ => ?_).elim
    fun v ⟨o, y, e⟩ => ⟨_, o, mem_span_smul.2 ⟨y, e ()⟩⟩
  · refine ((h M flat reg).colon flat ht g a).imp fun v => .imp_right fun H => H.mono fun e H m hm z => ?_
    have := H _ (hm none) _ (colon e)
    rw [Ideal.map_span, ← Set.range_comp, mem_span_smul, mem_span_smul] at this
    exact (this ⟨fun i => -m (some i), by simpa [add_eq_zero_iff_eq_neg, eq_comm (b := _ • _)] using z ()⟩).imp fun _ e _ => e
  · simp only [Fintype.sum_option, Option.elim, smul_neg, sum_neg_distrib, ← O.mod.proj_add_smul (s _).mem, add_sub_cancel, ← map_sum, e,
      O.mod.proj_of_mem (O.mod.smul_mem u.mem hz), add_neg_cancel]

theorem regularSeq {l : List X.Form} (r : X.RegularSeq X.A (l.map Form.val)) : X.RegularSeq O.B (l.map Form.val) := by
  refine regularSeq_iff_seqAt.2 fun x hx => ?_
  suffices ∀ (σ : Type) [Fintype σ] (s : σ → X.A) (J) [X.Homog J] (t : X.Form), J = .span (.range s) → t.val ∉ x.ideal → Lifts t.val s →
      (∀ M : X.Mod, X.FlatOn .univ M → M.IsRegular → ∀ j, Tame p x (fun e => M.modIdeal (J.map (X.frobenius p e).ring)) j) →
      SeqAt x.ideal.primeCompl X.A J (l.map Form.val) → SeqAt x.ideal.primeCompl O.B J (l.map Form.val) from
    this Empty 0 ⊥ 1 (by simp [Set.range_eq_empty]) x.ideal.one_notMem (by simp [Lifts]) (fun _ _ => tame_bot) (regularSeq_iff_seqAt.1 r x hx)
  clear r hx
  induction l with
  | nil => intros; trivial
  | cons u l ih =>
    rintro σ _ s J _ t e ht lifts tame ⟨reg, rest⟩
    obtain ⟨t', ht', w⟩ := x.exists_witness J
    have inj : X.InjOn {x} ((X.O.quot J).mul u).hom := injOn_iff.2 fun _ e => (Submodule.mkQ_surjective _).forall.2 fun a z =>
      e ▸ (regAt_ring.1 reg a ((Submodule.Quotient.mk_eq_zero _).1 z)).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2
    replace lifts := lifts.option (u := u.val) (t' := t'.val) <| e ▸ fun a m =>
      let ⟨v, o, z⟩ := (Mod.injOn_iff _).1 inj x rfl (Submodule.Quotient.mk a) ((Submodule.Quotient.mk_eq_zero _).2 m)
      w v a o ((Submodule.Quotient.mk_eq_zero _).1 z)
    have out := x.isPrime.mul_notMem ht ht'
    have colon (e a) : u.val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring → ((t * t') ^ (Fintype.card σ + 1)).val ^ p ^ e * a ∈ J.map (X.frobenius p e).ring := by
      rw [‹J = _›, Ideal.map_span, ← Set.range_comp]; exact lifts.colon
    refine ⟨O.regAt (tame · · · 0) (mt (x.isPrime.mem_of_pow_mem _) out) colon,
      ih _ _ _ (t * t') ?_ out lifts (fun M flat reg => tame_sup flat (tame M flat reg) (mt (x.isPrime.mem_of_pow_mem _) out) colon) rest⟩
    rw [Option.range_eq, Ideal.span_insert, sup_comm, e]; rfl

end Ops

end ArthurParameters.Nef
