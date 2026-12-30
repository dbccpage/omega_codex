import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.GeneralPosition
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

noncomputable section
namespace ArtinSoluble.C.Gal.LineConditions
open Lines Tate Selmer Module GenPos MatRep

variable {p : ℕ} [Fact p.Prime] {A κ ι σ : Type} [CommRing A] [Field κ] [Algebra A κ] [DecidableEq σ] {K : LimitField p}
  {S T Z : Set (Place p)} {z v : Place p} {Q : σ → Marked p} {ρ : MatRep K.toSubgroup Unit κ} {c : ι → 𝔾 p →₀ κ} {J : Finset σ} {q : Marked p}

theorem finrank_subPi {τ : Type} [Fintype τ] {V : τ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module κ (V j)] [∀ j, FiniteDimensional κ (V j)]
    (C : ∀ j, Submodule κ (V j)) : finrank κ (Submodule.pi Set.univ C) = ∑ j, finrank κ (C j) :=
  (LinearEquiv.finrank_eq (show Submodule.pi Set.univ C ≃ₗ[κ] ∀ j, C j from
    ⟨⟨⟨fun x j => ⟨x.1 j, x.2 j trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x => ⟨fun j => x j, fun j _ => (x j).2⟩,
      fun _ => rfl, fun _ => rfl⟩)).trans (finrank_pi_fintype κ)

theorem exists_ratio {V : Type} [AddCommGroup V] [Module κ V] (C : Submodule κ V) (f g : V →ₗ[κ] κ) (h : ∀ x ∈ C, f x = 0 → g x = 0) :
    ∃ e, ∀ x ∈ C, g x = e * f x := by
  by_cases! a : ∀ x ∈ C, f x = 0
  · exact ⟨0, fun x m => by simp [h x m (a x m)]⟩
  obtain ⟨y, hy, n⟩ := a
  refine ⟨g y / f y, fun x m => ?_⟩
  have := h _ (sub_mem m (C.smul_mem (f x / f y) hy)) (by simp [n])
  rw [map_sub, map_smul, smul_eq_mul] at this
  linear_combination this

def frm (H : Subgroup (𝔾 p)) (c : 𝔾 p →₀ κ) : (H → Unit → κ) →ₗ[κ] κ where
  toFun := evalChainOnCocycle c
  map_add' _ _ := by simp [evalChainOnCocycle, Finsupp.linearCombination_apply, mul_add]
  map_smul' _ _ := by simp [evalChainOnCocycle, Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm]

def gen (Q : σ → Marked p) (J : Finset σ) (w : σ) : 𝔾 p := if w ∈ J then (Q w).φ else (Q w).τ

variable (A) in
def LineSelmerCocycles (ρ : MatRep K.toSubgroup Unit κ) (T Z : Set (Place p)) (c : ι → 𝔾 p →₀ κ) (Q : σ → Marked p) (J : Finset σ) :
    Submodule κ (K.toSubgroup → Unit → κ) where
  carrier := {h | h ∈ ρ.selmerCocyclesTrivialOn A T Z ∧ (∀ i, frm _ (c i) h = 0) ∧ ∀ w, h (inK _ (gen Q J w)) () = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, by simp [a.2]⟩

variable (A) in
def cond (ρ : MatRep K.toSubgroup Unit κ) (Z : Set (Place p)) (c : ι → 𝔾 p →₀ κ) (u : ι → Place p) (Q : σ → Marked p) (J X : Finset σ)
    (v : Place p) : Submodule κ (ρ.localOneCocycles A v) where
  carrier := {x | (v ∈ Z → x.1 ∈ ρ.localOneCoboundaries v) ∧ (∀ i, u i = v → frm _ (c i) x.1 = 0) ∧
    ∀ w, (Q w).w = v → x.1 (inK _ (gen Q J w)) () = 0 ∧ (w ∈ X → x.1 (inK _ (gen Q ({w} \ J) w)) () = 0)}
  zero_mem' := ⟨fun _ => zero_mem _, by simp⟩
  add_mem' a b := ⟨fun h => add_mem (a.1 h) (b.1 h), fun i h => by simp [a.2.1 i h, b.2.1 i h],
    fun w h => by simp +contextual [a.2.2 w h, b.2.2 w h]⟩
  smul_mem' r _ a := ⟨fun h => Submodule.smul_mem _ r (a.1 h), fun i h => by simp [a.2.1 i h], fun w h => by simp +contextual [a.2.2 w h]⟩

theorem τ_loc (h : q.IsDeep K) : q.τ ∈ q.w.D ⊓ K.toSubgroup := ⟨q.w.I_le_D h.isTau.1.1, h.isTau.1.2⟩
theorem φ_loc (h : q.IsDeep K) : q.φ ∈ q.w.D ⊓ K.toSubgroup := ⟨h.isFrob.mem_D, h.isFrob.1⟩

theorem gen_loc {w} (h : (Q w).IsDeep K) (J) : gen Q J w ∈ (Q w).w.D ⊓ K.toSubgroup := by
  unfold gen; split_ifs; exacts [φ_loc h, τ_loc h]

theorem toK_inK {g} (h : g ∈ v.D ⊓ K.toSubgroup) : toK (inK (v.D ⊓ K.toSubgroup) g) = inK K.toSubgroup g := by
  rw [inK_of_mem h, inK_of_mem (show g ∈ K.toSubgroup from h.2)]; rfl

theorem frm_loc {c} (hc : IsCycle ρ v.D c) (h : K.toSubgroup → Unit → κ) : frm _ c (Tate.loc v h) = frm _ c h :=
  Finset.sum_congr rfl fun g hg => congrArg (fun x => c g • h x ()) (toK_inK (hc.mem g hg))

theorem exists_reps_through (hT : IsPrimeSet K T) {u : ι → Place p} (h1 : ∀ i, u i ∈ T) (h2 : ∀ i j, u j ∈ (u i).prime K → u j = u i) :
    ∃ (n : ℕ) (v : Fin n → Place p), IsReps K T v ∧ ∀ i, ∃ j, v j = u i := by
  obtain ⟨n, v, hv⟩ := hT.exists_reps
  have : ∀ j, ∃ x ∈ (v j).prime K, x ∈ T ∧ ∀ i, u i ∈ (v j).prime K → u i = x := fun j => by
    by_cases h : ∃ i, u i ∈ (v j).prime K
    · obtain ⟨i, h⟩ := h
      exact ⟨_, h, h1 i, fun k hk => h2 i k (by rwa [Place.prime_eq_of_mem h])⟩
    · exact ⟨_, Place.mem_prime_self _ _, hv.mem j, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose x a b e using this
  have eq := fun j => Place.prime_eq_of_mem (a j)
  refine ⟨n, x, { mem := b, surj := fun w hw => (hv.surj w hw).imp fun j h => (eq j).ge h, inj := fun i j g hg h => ?_ },
    fun i => (hv.surj _ (h1 i)).imp fun j h => (e j i h).symm⟩
  obtain ⟨g, hg, h⟩ := ((eq j).symm.trans ((Place.prime_eq_of_mem ⟨g, hg, h⟩).trans (eq i))).le (Place.mem_prime_self _ _)
  exact hv.inj i j g hg h

theorem reps_new {σ τ : Type} {Q : σ → Marked p} {v : τ → Place p} (hS : IsStable K S) (hv : IsReps K S v) (h : IsNew K S Q) :
    IsReps K (S ∪ primes K Q) (Sum.elim v fun w => (Q w).w) :=
  reps_sum hS Set.subset_union_left hv (by
    rw [Set.union_diff_cancel_left fun _ a => h.disjoint hS a.2 a.1]; exact h.isReps)

variable [CA.IsCNL A] [Fintype ι] [DecidableEq ι] [Fintype σ]

theorem eq_zero_of_gen {w} (h : (Q w).IsDeep K) (x : ρ.localOneCocycles A (Q w).w) (h1 : x.1 (inK _ (gen Q J w)) () = 0)
    (h2 : x.1 (inK _ (gen Q ({w} \ J) w)) () = 0) : x = 0 := by
  have a : IsContCocycle A (ρ.loc (Q w).w).lin ∅ x.1 := x.2
  have e : x.1 (inK _ (Q w).τ) () = 0 ∧ x.1 (inK _ (Q w).φ) () = 0 := by
    by_cases m : w ∈ J <;> simp [gen, m] at h1 h2 <;> exact ⟨‹_›, ‹_›⟩
  refine Subtype.ext (funext fun g => ?_)
  have cl : IsClosed (a.zeros.map (Subgroup.subtype _) : Set (𝔾 p)) :=
    ((Q w).w.isClosed_D.inter K.isClosed).isClosedMap_subtype_val _ a.cont.isClosed_zero
  obtain ⟨g', h1, h2⟩ := h.toIsOver.D_le cl ⟨_, funext fun _ => e.1, by rw [inK_of_mem (τ_loc h)]; rfl⟩
    ⟨_, funext fun _ => e.2, by rw [inK_of_mem (φ_loc h)]; rfl⟩ g.2
  exact Subtype.ext h2 ▸ h1

theorem cobd_le (P : Point A ρ S Z z c Q) (hT : S ⊆ T) (J) : LinearMap.range (cobd ρ.lin) ≤ LineSelmerCocycles A ρ T Z c Q J := by
  rintro _ ⟨x, rfl⟩
  rw [show x = x () • 1 from funext fun _ => (mul_one _).symm, map_smul]
  refine Submodule.smul_mem _ _ ⟨⟨(P.rep.mono hT).cobd 1, fun _ _ => ⟨1, fun _ _ => rfl⟩⟩, fun i => (P.indep.choose_spec.2.2.1 i).zero, fun w => ?_⟩
  unfold gen
  split_ifs <;> simp [P.line, P.rep.unr _ (τ_mem_inertiaOff (P.new.deep w) (P.new.not_mem w))]

theorem finrank_cobd_le {G : Type} [Group G] (ρ : MatRep G Unit κ) : finrank κ (LinearMap.range (cobd ρ.lin)) ≤ 1 :=
  (LinearMap.finrank_range_le _).trans (by simp)

theorem count (P : Point A ρ S Z z c Q) (J X : Finset σ) : ∃ (u : ι → Place p) (τ : Type) (_ : Fintype τ) (v : τ → Place p),
    (∀ i, IsCycle ρ (u i).D (c i)) ∧ IsReps K S v ∧ ∑ j, finrank κ (cond A ρ Z c u Q J X (Sum.elim v (fun w => (Q w).w) j)) + X.card ≤
      Fintype.card (τ ⊕ σ) + K.toSubgroup.index / 2 := by
  obtain ⟨u, u1, u2, u3, u4⟩ := P.indep
  have fd : ∀ v, FiniteDimensional κ (ρ.localOneCocycles A v) := fun v => (P.rep.isTate v).finrank_contCocycles.1
  have pd := P.level.toIsPrimeSet.diff P.stable
  obtain ⟨n, v, hv⟩ := IsPrimeSet.exists_reps (K := K) ⟨P.stable, P.level.finite.subset (Set.image_mono P.subset)⟩
  obtain ⟨n', v', hv', ex⟩ := exists_reps_through pd u1 u2
  choose k hk using ex
  refine ⟨u, _, inferInstance, _, u3, reps_sum P.stable P.subset hv hv', ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Place p → ℕ, ∀ v, finrank κ (cond A ρ Z c u Q J X v) = d v := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j, d (v j) ≤ 1 := fun j => (hd _).ge.trans (le_trans (LinearMap.finrank_le_finrank_of_injective
    (f := ⟨⟨fun x => ⟨x.1.1, x.2.1 (hv.mem j)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    fun x y e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))) (finrank_cobd_le (ρ.loc (v j))))
  have h2 : ∀ j, Fintype.card {i // k i = j} + d (v' j) ≤ 1 + Dual.pDeg K (v' j) := fun j => by
    have at' : ∀ i : {i // k i = j}, u i = v' j := fun i => by rw [← hk, i.2]
    let f : ρ.localOneCocycles A (v' j) →ₗ[κ] {i // k i = j} → κ := .pi fun i => frm _ (c i) ∘ₗ Submodule.subtype _
    have top : LinearMap.range f = ⊤ := (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun κ _)).2 fun i => by
      have := u4 i
      rw [at' i] at this
      obtain ⟨h, hh, e⟩ := this
      replace e : ∀ l, f ⟨h, hh⟩ l = 0 ↔ l ≠ i := fun l => (e l (at' l)).trans Subtype.coe_ne_coe
      refine ⟨(f ⟨h, hh⟩ i)⁻¹ • ⟨h, hh⟩, (f.map_smul _ _).trans (funext fun l => ?_)⟩
      by_cases a : l = i <;> simp [a, e]
    have r := f.finrank_range_add_finrank_ker.trans (P.rep.isTate (v' j)).finrank_contCocycles.2
    rw [top, finrank_top, finrank_pi, Submodule.finrank_eq_zero.2 ((invariants_loc _).trans (P.reg' _ (hv'.mem j))), Fintype.card_unit] at r
    have := (hd _).ge.trans (Submodule.finrank_mono (t := LinearMap.ker f) fun x hx => funext fun i => hx.2.1 i (at' i))
    omega
  have h3 : ∀ w, d (Q w).w + (if w ∈ X then 1 else 0) ≤ 1 := fun w => by
    rw [← hd]
    split_ifs with m
    · rw [Submodule.finrank_eq_zero.2 ((cond A ρ Z c u Q J X (Q w).w).eq_bot_iff.2 fun x hx =>
        eq_zero_of_gen (P.new.deep w) x (hx.2.2 w rfl).1 ((hx.2.2 w rfl).2 m))]
    · let f : cond A ρ Z c u Q J X (Q w).w →ₗ[κ] κ := ⟨⟨fun x => x.1.1 (inK _ (gen Q ({w} \ J) w)) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      refine (f.finrank_le_finrank_of_injective fun x y e => ?_).trans (finrank_self κ).le
      exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_gen (P.new.deep w) (x.1 - y.1) ((Submodule.sub_mem _ x.2 y.2).2.2 w rfl).1 (sub_eq_zero.2 e)))
  obtain ⟨m, y, hy, cnt⟩ := P.count
  have tot := sum_pDeg_level ((isLevel_pPlaces _).union pd) (reps_sum pd.stable Set.subset_union_right hv' (v' := y) (by
    convert hy using 1
    ext x; have := @P.level.2 x; simp only [Set.mem_diff, Set.mem_union, Set.mem_inter_iff]; clear * - this; tauto))
  replace h1 := Finset.sum_le_sum (s := .univ) fun j _ => h1 j
  replace h2 := Finset.sum_le_sum (s := .univ) fun j _ => h2 j
  replace h3 := Finset.sum_le_sum (s := .univ) fun j _ => h3 j
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv k)] at h2
  have ev := two_dvd_index P.complex
  simp only [hd]
  simp [Finset.sum_add_distrib, show ∀ i, Dual.pDeg K (y i) = (y i).locDeg K from fun i => if_pos (hy.mem i).2] at h1 h2 h3 tot ⊢
  omega

structure Std (K : LimitField p) (T : Set (Place p)) (o : Marked p) : Prop where
  new : IsNew K T fun _ : Fin 1 => o
  unram : o.w.I ≤ K
  tame : o.w.tame o.τ = 1

attribute [local irreducible] Tate.pair

theorem exists_dual (P : Point A ρ S Z z c Q) (J X : Finset σ)
    (big : X.Nonempty ∨ ¬ LineSelmerCocycles A ρ (S ∪ primes K Q) Z c Q J ≤ LinearMap.range (cobd ρ.lin)) :
    ∃ b, Nonzero A (ρ.tate A) (S ∪ primes K Q) b ∧ ∃ e : σ → κ, ∀ o, Std K (S ∪ primes K Q) o →
      ∀ h ∈ LineSelmerCocycles A ρ (S ∪ primes K Q ∪ primes K fun _ : Fin 1 => o) Z c Q J,
        h (inK _ o.τ) () * b (inK _ o.φ) () = ∑ w ∈ X, e w * h (inK _ (gen Q ({w} \ J) w)) () := by
  classical
  obtain ⟨u, τ, _, v, hu, hv, cnt⟩ := count P J X
  have lev := Bundle.level P.level Q
  have rep := P.rep.mono (Set.subset_union_left (t := primes K Q))
  have reps := reps_new P.level.stable hv P.new
  have fd : ∀ v, FiniteDimensional κ (ρ.localOneCocycles A v) := fun v => (P.rep.isTate v).finrank_contCocycles.1
  have mem : ∀ {T h} (hh : h ∈ LineSelmerCocycles A ρ T Z c Q J) (X v), (∀ w, (Q w).w = v → w ∈ X → h (inK _ (gen Q ({w} \ J) w)) () = 0) →
      (⟨Tate.loc v h, loc_mem hh.1.1 v⟩ : ρ.localOneCocycles A v) ∈ cond A ρ Z c u Q J X v := fun {T h} hh X v hX => by
    refine ⟨fun m => (hh.1.2 v m).imp fun x e => funext fun g => (e (toK g) g.2.1).symm, ?_, ?_⟩
    · rintro i rfl; exact (frm_loc (hu i) h).trans (hh.2.1 i)
    · rintro w rfl; simp only [Tate.loc, toK_inK (gen_loc (P.new.deep w) _)]; exact ⟨hh.2.2 w, hX w rfl⟩
  obtain ⟨b, hb, orth⟩ : ∃ b, Nonzero A (ρ.tate A) (S ∪ primes K Q) b ∧
      ∀ y ∈ Set.range (Sum.elim v fun w => (Q w).w), ∀ x ∈ cond A ρ Z c u Q J X y, pair A x.1 (Tate.loc y b) = 0 := by
    generalize (Sum.elim v fun w => (Q w).w) = y at reps cnt
    let L := Submodule.pi Set.univ fun j => cond A ρ Z c u Q J X (y j)
    have bd := fun x v => mem (cobd_le P subset_rfl J ⟨x, rfl⟩) X v fun w _ _ => (cobd_le P subset_rfl _ ⟨x, rfl⟩).2.2 w
    have pt := finrank_condition P.complex lev reps rep L fun x hx j _ => by
      obtain ⟨a, ha⟩ := hx j
      exact (congrArg (· ∈ cond A ρ Z c u Q J X (y j)) (Subtype.ext ha)).mp (bd a _)
    rw [Fintype.card_unit, mul_one] at pt
    have dL : finrank κ L = ∑ j, finrank κ (cond A ρ Z c u Q J X (y j)) := finrank_subPi (V := fun j => ρ.localOneCocycles A (y j)) _
    have := finite_cocycles P.complex lev rep
    have h1 := Submodule.finrank_map_le (Submodule.subtype _) (L.comap (locAll (S ∪ primes K Q) A y ρ))
    have le : LinearMap.range (cobd ρ.lin) ≤ (L.comap (locAll (S ∪ primes K Q) A y ρ)).map (Submodule.subtype _) :=
      fun _ ⟨x, e⟩ => ⟨⟨cobd ρ.lin x, rep.cobd x⟩, fun j _ => bd x _, e⟩
    have h2 : finrank κ (LinearMap.range (cobd ρ.lin)) = 1 := (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2
      fun x e => (P.reg z P.mem).le fun g _ => sub_eq_zero.1 (congrFun e g))).trans (by simp)
    have h3 := Submodule.finrank_mono le
    have h4 := fun e : X.card = 0 => Submodule.finrank_lt_finrank_of_lt (le.lt_of_not_ge fun k => by
      obtain rfl := Finset.card_eq_zero.1 e
      exact big.resolve_left (by simp) fun h hh => k ⟨⟨h, hh.1.1⟩, fun j _ => mem hh _ _ (by simp), rfl⟩)
    obtain ⟨_, ⟨b, hb, rfl⟩, ne⟩ := SetLike.not_le_iff_exists.1 fun k : ((L.map (pairAll rep y)).dualCoannihilator.comap
        (locAll (S ∪ primes K Q) A y (ρ.tate A))).map (Submodule.subtype _) ≤ LinearMap.range (cobd (ρ.tate A).lin) => by
      have := (Submodule.finrank_mono k).trans (finrank_cobd_le _)
      rw [Submodule.finrank_map_subtype_eq] at this
      omega
    refine ⟨b.1, ⟨b.2, ne⟩, Set.forall_mem_range.2 fun j x hx => ?_⟩
    have := (Submodule.mem_dualCoannihilator _).1 (Submodule.mem_comap.1 hb) _
      (Submodule.mem_map_of_mem (r := Pi.single j x) (p := L) fun i _ => by
        obtain rfl | a := eq_or_ne i j
        · rw [Pi.single_eq_same]; exact hx
        · rw [Pi.single_eq_of_ne a]; exact Submodule.zero_mem _)
    rw [pairAll_apply, Fintype.sum_eq_single j fun i a => by rw [Pi.single_eq_of_ne a, LinearMap.map_zero₂], Pi.single_eq_same] at this
    exact this
  have inj : ∀ {w w'}, (Q w').w = (Q w).w → w' = w := fun e => P.new.inj _ _ 1 (one_mem _) ((one_smul _ _).trans e)
  choose e he using fun w => exists_ratio (cond A ρ Z c u Q J ∅ (Q w).w)
    ⟨⟨fun x => x.1 (inK _ (gen Q ({w} \ J) w)) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (((rep.isTate (Q w).w).form κ).flip ⟨_, loc_mem hb.mem (Q w).w⟩) fun x hx h0 =>
      orth (Q w).w ⟨.inr w, rfl⟩ x ⟨hx.1, hx.2.1, fun w' a => ⟨(hx.2.2 w' a).1, fun _ => by obtain rfl := inj a; exact h0⟩⟩
  refine ⟨b, hb, -e, fun o ho h hh => ?_⟩
  have sum := sum_pair P.complex (Bundle.level lev _) (reps_new lev.stable reps ho.new) (rep.mono Set.subset_union_left) hh.1.1
    (cocycles_mono Set.subset_union_left hb.mem)
  obtain ⟨F, hF⟩ : ∃ F : Place p → κ, ∀ w, pair A (Tate.loc w h) (Tate.loc w b) = F w := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j, F (v j) = 0 := fun j => (hF _).symm.trans
    (orth (v j) ⟨.inl j, rfl⟩ _ (mem hh X _ fun w a => (P.new.not_mem w (a ▸ hv.mem j)).elim))
  have h2 : ∀ w, F (Q w).w = if w ∈ X then e w * h (inK _ (gen Q ({w} \ J) w)) () else 0 := fun w => by
    rw [← hF, ← toK_inK (gen_loc (P.new.deep w) _)]
    split_ifs with m
    · exact he w _ (mem hh ∅ _ (by simp))
    · exact orth (Q w).w ⟨.inr w, rfl⟩ _ (mem hh X _ fun w' a k => (m (inj a ▸ k)).elim)
  have h3 : F o.w = h (inK _ o.τ) () * b (inK _ o.φ) () := by
    obtain ⟨ψ⟩ := padicHom_nonempty (A := A) rep.p_mem
    have d := ho.new.deep 0
    have := (rep.isTate o.w).pair_deep (loc_mem hh.1.1 _) (loc_mem hb.mem _) (τ := ⟨_, τ_loc d⟩) (φ := ⟨_, φ_loc d⟩) d ho.unram ψ
    have un : toK ⟨_, τ_loc d⟩ ∈ inertiaOff K.toSubgroup (S ∪ primes K Q) := ⟨o.w, ho.new.not_mem 0, d.isTau.1.1⟩
    rw [hF, ho.tame, map_one, one_smul] at this
    rw [this, ← toK_inK (τ_loc d), ← toK_inK (φ_loc d), inK_of_mem (τ_loc d), inK_of_mem (φ_loc d), tensor_apply,
      show (ρ.tate A).loc o.w ⟨_, τ_loc d⟩ = 1 from (rep.tate lev.2).unr _ un]
    simp [md_eq_dotProduct, Tate.loc, IsContCocycle.unr hb.mem _ un]
  simp only [hF] at sum
  simp [h1, h2, h3] at sum ⊢
  exact eq_neg_of_add_eq_zero_right sum

end ArtinSoluble.C.Gal.LineConditions
