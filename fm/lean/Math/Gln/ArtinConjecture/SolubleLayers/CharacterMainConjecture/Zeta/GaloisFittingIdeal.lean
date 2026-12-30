import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
noncomputable section
namespace ArtinSoluble.C.Zeta.Gal
open Z Function Submodule Filter PoitouTate₃
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {K : LimitField p} {T Z : Set (Place p)} {t : Typ B} {r : ℕ}
  {w : Fin (r + 1) → Place p} (P : t.Pres K T w) {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {f : K.toSubgroup → M}

theorem exists_injective_pi_zmod (h : IsTorsionKilledByPow p M) {s : Set M} (hs : s.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℕ) (e : (∀ i, ZMod (p ^ n i)) →+ M), Injective e ∧ (∀ m ∈ s, ∃ x, e x = m) ∧
      ∀ (c : ℤ_[p]) x, pmul c (e x) = e fun i => c.toZModPow (n i) * x i := by
  classical
  suffices ∃ (ι : Type) (_ : Finite ι) (n : ι → ℕ) (e : (∀ i, ZMod (n i)) →+ M), Injective e ∧ ∀ m ∈ s, ∃ x, e x = m by
    obtain ⟨ι, _, n, e, a, b⟩ := this
    have t := h.of_injective e a
    have (i : ι) : ∃ m, n i = p ^ m := t.elim fun k hk => ((Nat.dvd_prime_pow hp.1).1
      ((ZMod.natCast_eq_zero_iff (p ^ k) _).1 (by simpa using congrFun (hk 1) i))).imp fun _ h => h.2
    choose m hm using this
    obtain rfl := funext hm
    refine ⟨ι, ‹_›, m, e, a, b, fun c x => ?_⟩
    rw [← map_pmul t h]
    exact congrArg e (funext fun i => (map_pmul t (IsTorsionKilledByPow.zmod (m i)) (Pi.evalAddMonoidHom _ i) c x).trans (pmul_zmod ..))
  have := hs.to_subtype
  obtain ⟨k, hk⟩ := h
  have := AddCommGroup.finite_of_fg_torsion (AddSubgroup.closure s) fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.1.pos k, Subtype.ext (hk x)⟩
  obtain ⟨ι, _, n, -, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (AddSubgroup.closure s)
  have e := e.trans (DirectSum.addEquivProd _)
  exact ⟨ι, inferInstance, n, (AddSubgroup.subtype _).comp e.symm.toAddMonoidHom, Subtype.val_injective.comp e.symm.injective,
    fun m h => ⟨e ⟨m, AddSubgroup.subset_closure h⟩, by simp⟩⟩

structure IsUnramifiedAdditive (T : Set (Place p)) (f : K.toSubgroup → M) : Prop where
  mul : ∀ a b, f (a * b) = f a + f b
  unr : ∀ g ∈ inertiaOff K.toSubgroup T, f g = 0

theorem IsUnramifiedAdditive.map (h : IsUnramifiedAdditive T f) (φ : M →+ M') : IsUnramifiedAdditive T fun g => φ (f g) :=
  ⟨fun a b => by simp [h.mul], fun g k => by simp [h.unr g k]⟩

theorem IsUnramifiedAdditive.lift (h : IsUnramifiedAdditive T f) (c : IsLocallyConstant f) {ι : Type} {n : ι → ℕ} {e : (∀ i, ZMod (p ^ n i)) →+ M} (j : Injective e)
    (k : ∀ g, ∃ x, e x = f g) : ∃ F : ∀ i, K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n i)),
    (∀ g, f g = e fun i => (F i g).toAdd) ∧ (∀ g, f g = 0 ↔ ∀ i, F i g = 1) ∧ ∀ i, UnrOut T (F i) := by
  choose F hF using k
  have z (g) : f g = 0 ↔ ∀ i, F g i = 0 := by rw [← hF, map_eq_zero_iff _ j, funext_iff]; rfl
  exact ⟨fun i => ⟨.mk' (fun g => .ofAdd (F g i)) fun a b => congrFun (j (by simp [hF, h.mul]) : F (a * b) = F a + F b) i,
    ((IsLocallyConstant.desc F e (by simpa only [comp_def, hF] using c) j).comp fun x => Multiplicative.ofAdd (x i)).continuous⟩,
    fun g => (hF g).symm, z, fun i v hv g hg => (z g).1 (h.unr g ⟨v, hv, hg⟩) i⟩

def el (j : P.β) (i : Fin (r + 1)) : K.toSubgroup := ⟨(P.x j i).1, (P.x j i).2.2⟩

theorem gen_rel (o : IsTorsionKilledByPow p M) (h : IsUnramifiedAdditive T f) (c : IsLocallyConstant f) :
    ((∀ a, f (P.γ a) = 0) → (∀ i (g : K.toSubgroup), g • w i = w i → f g = 0) → ∀ g, f g = 0) ∧
      ∀ j, ∑ a, pmul (P.c j a) (f (P.γ a)) + ∑ i, f (el P j i) = 0 := by
  obtain ⟨ι, _, n, e, j, k, m⟩ := exists_injective_pi_zmod o c.range_finite
  obtain ⟨F, hF, z, u⟩ := h.lift c j fun g => k _ ⟨g, rfl⟩
  refine ⟨fun a b g => (z g).2 fun i => ?_, fun b => ?_⟩
  · rw [P.gen _ _ (u i) (fun x => (z _).1 (a x) i) fun x g hg => (z _).1 (b x g hg) i]; rfl
  · simp only [hF, m, ← map_sum, ← map_add, map_eq_zero_iff _ j]
    ext i
    simp only [Pi.add_apply, Finset.sum_apply]
    exact (P.rel (n i) _ fun _ => (F i).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩).1
      ⟨F i, u i, fun _ => rfl, fun _ _ => rfl⟩ b

theorem exists_hom (o : IsTorsionKilledByPow p M) (b : P.α → M) (l : Fin (r + 1) → K.toSubgroup → M) (h : ∀ i, IsUnramifiedAdditive T (l i))
    (c : ∀ i, IsLocallyConstant (l i)) (rel : ∀ j, ∑ a, pmul (P.c j a) (b a) + ∑ i, l i (el P j i) = 0) :
    ∃ f, IsUnramifiedAdditive T f ∧ IsLocallyConstant f ∧ (∀ a, f (P.γ a) = b a) ∧ ∀ i (g : K.toSubgroup), g • w i = w i → f g = l i g := by
  obtain ⟨ι, _, n, e, j, k, m⟩ := exists_injective_pi_zmod o ((Set.finite_range b).union (Set.finite_iUnion fun i => (c i).range_finite))
  choose L hL _ using fun i => (h i).lift (c i) j fun g => k _ (.inr (Set.mem_iUnion.2 ⟨i, g, rfl⟩))
  choose b' hb using fun a => k _ (.inl ⟨a, rfl⟩)
  simp only [hL, ← hb, m, ← map_sum, ← map_add, map_eq_zero_iff _ j, funext_iff, Pi.add_apply, Finset.sum_apply] at rel
  choose F u F1 F2 using fun i => (P.rel (n i) (b' · i) fun x =>
    (L x i).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩).2 (rel · i)
  refine ⟨fun g => e fun i => (F i g).toAdd, IsUnramifiedAdditive.map ⟨fun a b => funext fun i => map_mul (F i) a b,
    fun g ⟨v, hv, hg⟩ => funext fun i => u i v hv g hg⟩ e, ?_, fun a => by simp only [F1, hb], fun x g hg => ?_⟩
  · exact ((IsLocallyConstant.iff_continuous fun g i => (F i g).toAdd).2 (continuous_pi fun i => (F i).continuous)).comp e
  · rw [hL]; exact congrArg e (funext fun i => (F2 i x ⟨g, hg, g.2⟩).symm)

variable {A : Type} [CommRing A] [Module A M] (z : ℤ_[p] →+* A)

theorem pmul_smul (o : IsTorsionKilledByPow p M) (c : ℤ_[p]) (m : M) : pmul c m = z c • m := by
  obtain ⟨k, hk⟩ := o
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.ker_toZModPow k).le
    (show PadicInt.toZModPow k (c - ((c.toZModPow k).val : ℤ_[p])) = 0 by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))
  rw [pmul_eq hk]
  conv_rhs => rw [← eq_sub_iff_add_eq.1 hd]
  simp only [← Nat.cast_pow, map_add, map_mul, map_natCast, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, hk, smul_zero, zero_add]

variable [IsLocalRing A] [IsNoetherianRing A] (hA : (p : A) ∈ IsLocalRing.maximalIdeal A)

include hA in
theorem mem_of_small [Module.Finite A M] (V : Submodule A M) (x : M)
    (h : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] (q : M →ₗ[A] Y), IsTorsionKilledByPow p Y →
      (∀ {f : K.toSubgroup → Y}, IsCont A f → IsLocallyConstant f) → (∀ v ∈ V, q v = 0) → q x = 0) : x ∈ V := by
  refine (Quotient.mk_eq_zero V).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top).le
    ((mem_iInf _).2 fun n => (Quotient.mk_eq_zero _).1 ?_))
  set U := IsLocalRing.maximalIdeal A ^ n • (⊤ : Submodule A (M ⧸ V))
  have k (a) (ha : a ∈ IsLocalRing.maximalIdeal A ^ n) : ∀ y : _ ⧸ U, a • y = 0 :=
    U.mkQ_surjective.forall.2 fun y => (Quotient.mk_eq_zero U).2 (smul_mem_smul ha mem_top)
  exact h _ (U.mkQ ∘ₗ V.mkQ) ⟨n, fun y => by rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, k _ (Ideal.pow_mem_pow hA n)]⟩
    (fun c => c.isLocallyConstant (n := n) (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]))
    fun v hv => congrArg U.mkQ ((Quotient.mk_eq_zero V).2 hv)

@[simp] def wt {α : Type} : α ⊕ Fin r → ℕ
  | .inl _ => 0
  | .inr _ => 1

def fil (α : Type) (r : ℕ) (I : Ideal A) (k : ℕ) : Submodule A (α ⊕ Fin r → A) :=
  .pi .univ fun j => I ^ (k + wt j)

def row (χ : K.toSubgroup →* Aˣ) (j : P.β) : P.α ⊕ Fin r → A := Sum.elim (fun a => z (P.c j a)) fun i => χ (el P j i.succ) - 1

def pt : P.α ⊕ Fin r → Place p × Place p := Sum.elim (fun a => (w 0, P.γ a • w 0)) fun i => (w i.succ, w 0)

variable {χ : K.toSubgroup →* Aˣ} {I : Ideal A} (hI : ∀ g, (χ g : A) - 1 ∈ I) (hZ : IsStable K.toSubgroup Z) (hw : IsReps K.toSubgroup Z w)
include hA hI hZ hw

theorem symbol_rel [Module.Finite A M] (ne : I ≠ ⊤) {s} (hs : IsSymbol A ((MatRep.ofChar χ).tensor M) (inertiaOff K.toSubgroup T) Z s) :
    ((∀ j, s (pt P j) () = 0) → s = 0) ∧ ∀ j, ∃ e ∈ fil P.α r I 1, ∑ k, e k • s (pt P k) () = ∑ k, row P z χ j k • s (pt P k) () := by
  have st (g : K.toSubgroup) (w) (hw : w ∈ Z) : g • w ∈ Z := hZ g g.2 w hw
  have c := hs.cocycle st (hw.mem 0)
  let h (g : K.toSubgroup) := s (w 0, g • w 0) ()
  let π := Fintype.linearCombination A fun k => s (pt P k) ()
  have loc (i) (g : K.toSubgroup) (hg : g • w i = w i) : h g = (χ g - 1 : A) • s (w i, w 0) () := by
    simp [h, hs.cocycle_eq st (hw.mem 0) (hw.mem i), hg, mvec, sub_smul]
  have hom {Y : Type} [AddCommGroup Y] [Module A Y] (q : M →ₗ[A] Y) (k : ∀ v ∈ I • span A (.range h), q v = 0) : IsUnramifiedAdditive T fun g => q (h g) :=
    ⟨fun a b => by simpa [h, c.mul, mvec, sub_smul, sub_eq_zero] using k _ (smul_mem_smul (hI a) (subset_span ⟨b, rfl⟩)),
      fun g hg => by simp [h, c.unr g hg]⟩
  have sg (j) (a : A) (ha : a ∈ I ^ (0 + wt j)) : a • s (pt P j) () ∈ (fil P.α r I 0).map π :=
    ⟨Pi.single j a, le_comap_single_pi (φ := fun _ => A) (fun j => I ^ (0 + wt j)) ha, by simp [π]⟩
  have gen : span A (.range h) ≤ (fil P.α r I 0).map π := by
    refine le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) ((IsLocalRing.le_maximalIdeal ne).trans (IsLocalRing.maximalIdeal_le_jacobson _))
      (span_le.2 (Set.range_subset_iff.2 fun g => mem_of_small (K := K) hA _ _ fun Y _ _ q o lc k => ?_))
    refine (gen_rel P o (hom q fun v h => k v (mem_sup_right h)) (lc ((c.cont.apply ()).map q))).1
      (fun a => k _ (mem_sup_left (one_smul A (h _) ▸ sg (.inl a) 1 (by simp)))) (fun i g hg => k _ (mem_sup_left ?_)) g
    rw [loc i g hg]
    exact i.cases (by simp [hs.self]) fun i => sg (.inr i) _ (by simpa using hI g)
  refine ⟨fun e => hs.ext ((MatRep.ofChar χ).H1 A T Z M).zero_mem st (hw.mem 0) (fun g => funext fun _ => ?_) fun v hv => ?_, fun j => ?_⟩
  · obtain ⟨x, -, hx⟩ := gen (subset_span ⟨g, rfl⟩)
    exact hx.symm.trans (by simp [π, Fintype.linearCombination_apply, e])
  · obtain ⟨i, g, hg, rfl⟩ := hw.surj v hv
    refine ⟨⟨g⁻¹, inv_mem hg⟩, ?_⟩
    rw [Subgroup.mk_smul, inv_smul_smul]
    exact i.cases (hs.self _) fun i => funext fun _ => e (.inr i)
  refine mem_of_small (K := K) hA ((fil P.α r I 1).map π) _ fun Y _ _ q o lc k => ?_
  have := (gen_rel P o (hom q fun v h => k v (smul_le.2 (fun a ha m hm => by
    obtain ⟨x, hx, rfl⟩ := gen hm
    exact ⟨a • x, fun j _ => by simpa [pow_add] using Ideal.mul_mem_mul ha (hx j trivial), π.map_smul _ _⟩) h))
    (lc ((c.cont.apply ()).map q))).2 j
  simp only [fun i => loc i (el P j i) (P.x j i).2.1, pmul_smul z o] at this
  simpa [Fin.sum_univ_succ, hs.self, row, pt, h] using this

theorem exists_symbol (hρ : (MatRep.ofChar χ).IsRep A T) (q : (P.α ⊕ Fin r → A) →ₗ[A] M) (o : IsTorsionKilledByPow p M)
    (lc : ∀ {f : K.toSubgroup → M}, IsCont A f → IsLocallyConstant f) (q1 : ∀ j, q (row P z χ j) = 0) (q2 : ∀ x ∈ fil P.α r I 1, q x = 0) :
    ∃ s, IsSymbol A ((MatRep.ofChar χ).tensor M) (inertiaOff K.toSubgroup T) Z s ∧ ∀ j, s (pt P j) () = q (Pi.single j 1) := by
  have qs (j) (a : A) : a • q (Pi.single j 1) = q (Pi.single j a) := by rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have sg (j) (a : A) (ha : a ∈ I ^ (1 + wt j)) : a • q (Pi.single j 1) = 0 :=
    (qs j a).trans (q2 _ (le_comap_single_pi (φ := fun _ => A) (fun j => I ^ (1 + wt j)) ha))
  let V := torsionBySet A M I
  let x : Fin (r + 1) → M := Fin.cons 0 fun i => q (Pi.single (.inr i) 1)
  have cb (m : Unit → M) : IsContCocycle A ((MatRep.ofChar χ).tensor M) (inertiaOff K.toSubgroup T) (cobd _ m) :=
    .cobd (hρ.cont.orbit m) fun g hg => by
      have : χ g = 1 := by simpa using congr($(hρ.unr g hg) () ())
      ext; simp [mvec, this]
  have fix (g) (m : V) : (χ g : A) • m.1 = m := by
    simpa [sub_smul, sub_eq_zero] using (mem_torsionBySet_iff _ _).1 m.2 ⟨_, hI g⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (r + 1) → K.toSubgroup → V, ∀ i g, (l i g).1 = (χ g - 1 : A) • x i :=
    ⟨fun i g => ⟨(χ g - 1 : A) • x i, (mem_torsionBySet_iff _ _).2 fun a => i.cases (by simp [x]) fun i =>
      (smul_smul _ _ _).trans (sg (.inr i) _ (by simpa [sq] using Ideal.mul_mem_mul a.2 (hI g)))⟩, fun _ _ => rfl⟩
  have hl' (i g) : (l i g).1 = cobd ((MatRep.ofChar χ).tensor M) (fun _ => x i) g () := by simp [hl, cobd, mvec, sub_smul]
  have oV : IsTorsionKilledByPow p V := o.of_injective V.subtype.toAddMonoidHom Subtype.val_injective
  obtain ⟨f, h, c, f1, f2⟩ := exists_hom P oV (fun a => ⟨_, (mem_torsionBySet_iff _ _).2 fun b => sg (.inl a) b (by simp)⟩) l
    (fun i => ⟨fun a b => Subtype.ext (by rw [coe_add, ← fix a (l i b)]; simp only [hl, map_mul, Units.val_mul]; module),
      fun g hg => Subtype.ext (by rw [hl', (cb _).unr g hg]; rfl)⟩)
    (fun i => .desc _ Subtype.val (lc (((cb _).cont.apply ()).congr fun g => (hl' i g).symm)) Subtype.val_injective) fun j => by
      have := q1 j
      rw [← Finset.univ_sum_single (row P z χ j)] at this
      refine Subtype.ext (Eq.trans ?_ this)
      simp [pmul_smul z oV, Fin.sum_univ_succ, hl, x, qs, row]
  obtain ⟨s, hs, e⟩ := IsContCocycle.exists_symbol (Z := Z) (v := w) (h := fun g (_ : Unit) => (f g).1)
    ⟨fun a b => by ext; simp [h.mul, mvec, fix], .of_isLocallyConstant (c.comp fun m (_ : Unit) => m.1), fun g hg => by rw [h.unr g hg]; rfl⟩ cb
    (fun v => ⟨fun h => let ⟨i, g, hg, e⟩ := hw.surj v h; ⟨i, ⟨g, hg⟩, e⟩, fun ⟨i, g, e⟩ => e ▸ hZ g g.2 _ (hw.mem i)⟩)
    (fun i j g => hw.inj i j g g.2) (fun i _ => x i) fun i g hg => funext fun _ => by rw [f2 i g hg, hl']; rfl
  refine ⟨s, hs, ?_⟩
  rintro (a | i)
  · simp [pt, e, f1, x, mvec]
  · simpa [pt, x, show f 1 = 0 by simpa using h.mul 1 1] using congrFun (e i.succ 0 1) ()

theorem fitt_approx (hρ : (MatRep.ofChar χ).IsRep A T) (ne : I ≠ ⊤) {n : ℕ} {D : Matrix (Fin n) (Fin n) A} {u}
    (pr : Presents ((MatRep.ofChar χ).H1 A T Z) D u) (e : P.α ⊕ Fin r → P.β) :
    (∃ R : Matrix _ _ A, (∀ j, R j - row P z χ (e j) ∈ fil P.α r I 1) ∧ D.det ∣ R.det) ∧
      D.det ∈ Ideal.span (Matrix.det '' {R | ∀ j, R j ∈ span A (.range (row P z χ)) ⊔ fil P.α r I 1}) := by
  let y (j) := mvec (u (pt P j)) (RowCoker.gen D) ()
  have sol {Y : Type} [AddCommGroup Y] [Module A Y] (q : RowCoker D →ₗ[A] Y) := (RowCoker.bijOn _ D).mapsTo (Set.mem_univ q)
  have top : span A (.range y) = ⊤ := by
    have := (symbol_rel P z hA hI hZ hw ne ((pr _).mapsTo (sol (span A (.range y)).mkQ))).1 fun j =>
      (map_matVec _ _ _ _).symm.trans ((Quotient.mk_eq_zero _).2 (subset_span ⟨j, rfl⟩))
    rw [← ker_mkQ (span A (.range y)), LinearMap.ker_eq_top]
    exact (RowCoker.bijOn _ D).injOn trivial trivial ((pr _).injOn (sol _) (sol 0) (this.trans (by ext; simp [mvec])))
  constructor
  · choose E E1 E2 using (symbol_rel P z hA hI hZ hw ne ((pr _).mapsTo (sol .id))).2
    refine ⟨fun j => row P z χ (e j) - E (e j), fun j => by simpa using E1 (e j), ?_⟩
    rw [← Ideal.mem_span_singleton, ← RowCoker.fitt_eq]
    exact det_mem_fitt top _ fun j => by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 (E2 _).symm
  refine (fitt_le_iff top).2 (fun R hR => ?_) ((RowCoker.fitt_eq D).ge (Ideal.mem_span_singleton_self _))
  refine Ideal.subset_span ⟨R, fun j => ?_, rfl⟩
  refine mem_of_small (K := K) hA _ _ fun Y _ _ q o lc k => ?_
  obtain ⟨s, hs, c⟩ := exists_symbol P z hA hI hZ hw hρ q o lc (fun j => k _ (mem_sup_left (subset_span ⟨j, rfl⟩))) fun x h => k x (mem_sup_right h)
  obtain ⟨φ, -, rfl⟩ := ((pr Y).comp (RowCoker.bijOn _ D)).surjOn hs
  have c' (j) : φ (y j) = q (Pi.single j 1) := (map_matVec _ _ _ _).trans (c j)
  rw [← φ.map_zero, ← hR j]
  conv_lhs => rw [pi_eq_sum_univ' (R j)]
  simp only [map_sum, map_smul, c']

end ArtinSoluble.C.Zeta.Gal
