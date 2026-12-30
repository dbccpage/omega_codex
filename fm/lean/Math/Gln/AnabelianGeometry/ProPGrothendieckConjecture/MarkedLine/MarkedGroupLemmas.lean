import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] {n : ℕ} {x : Fin n → Q} {y w v : Q} {a b : ℤ_[p]}
def g1_m (a : ℤ_[p]) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a)
theorem g1_mc (a : ℤ_[p]) : Continuous (g1_m a) := continuous_ofAdd.comp ((continuous_const_mul a).comp continuous_toAdd)
theorem padicMulHom_apply (a : ℤ_[p]) (t) : g1_m a t = .ofAdd (a * t.toAdd) := rfl
theorem g1_map (f : Q →* G) (h : Continuous f) : IsPadicPower₅ p y a w → IsPadicPower₅ p (f y) a (f w) := fun ⟨e, c, s, t⟩ => ⟨f.comp e, h.comp c, by simp [s], by simp [t]⟩
theorem g1_u [T2Space Q] : IsPadicPower₅ p y a w → IsPadicPower₅ p y a v → w = v := by
  rintro ⟨e, c, s, rfl⟩ ⟨f, d, t, rfl⟩
  refine congrFun ((PadicInt.denseRange_natCast (p := p)).equalizer (c.comp continuous_ofAdd) (d.comp continuous_ofAdd) (funext fun m => ?_)) a
  simp only [Function.comp]
  rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, s, t]
theorem g1_mul [T2Space Q] : IsPadicPower₅ p y a w → IsPadicPower₅ p w b v → IsPadicPower₅ p y (a * b) v := fun ⟨e, c, s, t⟩ h =>
  ⟨e, c, s, g1_u ⟨e.comp (g1_m a), c.comp (g1_mc a), by simp [padicMulHom_apply, t], rfl⟩ h⟩
theorem g1_inv (o : a * b = 1) : IsPadicPower₅ p y a w → IsPadicPower₅ p w b y := fun ⟨e, c, s, t⟩ =>
  ⟨e.comp (g1_m a), c.comp (g1_mc a), by simp [padicMulHom_apply, t], by simp [padicMulHom_apply, s, o]⟩
theorem toAdd_map_padicPow_eq_mul {l : Q →* Multiplicative ℤ_[p]} (c : Continuous l) (h : IsPadicPower₅ p y a w) : (l w).toAdd = a * (l y).toAdd := by
  rw [g1_u (g1_map l c h) ⟨g1_m (l y).toAdd, g1_mc _, by simp [padicMulHom_apply], rfl⟩, padicMulHom_apply, mul_comm]; rfl
theorem g1_l {l : Q →* Multiplicative ℤ_[p]} (h : Continuous l) {c u} (s : ConjugatesMarksToPowers p x c a u) (i) : (l (c (x i))).toAdd = a * (l (x i)).toAdd := by
  simpa using toAdd_map_padicPow_eq_mul h (s i)
theorem g1_pro (U : OpenSubgroup (Multiplicative ℤ_[p])) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : Finite (_ ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine IsPGroup.iff_card.1 fun g => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const g.toAdd
  rw [zero_mul] at t
  obtain ⟨k, h⟩ := ((continuous_ofAdd.tendsto _).comp t |>.eventually U.mem_nhds_one).exists
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  rwa [show g ^ p ^ k = .ofAdd ((p : ℤ_[p]) ^ k * g.toAdd) from Multiplicative.toAdd.injective (by simp)]
theorem g1_ext [IsTopologicalGroup Q] [T2Space G] (h : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) {f g : Q →* G} (c : Continuous f) (d : Continuous g)
    (e : ∀ i, f (x i) = g (x i)) (q) : f q = g q :=
  (h ▸ Subgroup.topologicalClosure_minimal _ (t := f.eqLocus g) ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 e)) (isClosed_eq c d) :) (Subgroup.mem_top q)
theorem g1_sd [IsTopologicalGroup Q] [T2Space Q] {c d : MulAut Q} {u v} (h : Continuous c) (s : ConjugatesMarksToPowers p x c a u) (t : ConjugatesMarksToPowers p x d b v) :
    ConjugatesMarksToPowers p x (c * d :) (a * b) fun i => c (v i) * u i := fun i => by
  have := g1_map ((MulAut.conj (u i)⁻¹).toMonoidHom.comp c.toMonoidHom) (show Continuous fun z => (u i)⁻¹ * c z * (u i)⁻¹⁻¹ by fun_prop) (t i)
  exact g1_mul (s i) (by simpa [mul_assoc] using this)
end
theorem g1_of : PW → MarksGenerate → MarkCentralizersAndCentre → G1 := by
  intro pw gn cz p _ Q _ _ _ _ _ _ n x mk hP
  obtain ⟨pw, pc, pz, -⟩ := pw p Q hP
  obtain ⟨gc, gn⟩ := gn p Q n x mk hP
  have cz := (cz p Q n x mk hP).1
  have L : ∀ j k, ∃! l, IsMarkDifferenceCharacter p x j k l := fun j k => by
    have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
    obtain ⟨l, ⟨c, e⟩, -⟩ := gn (Multiplicative ℤ_[p]) g1_pro (fun m => .ofAdd ((if m = j then 1 else 0) - if m = k then 1 else 0))
      (by rw [List.prod_ofFn, ← ofAdd_sum]; simp)
    refine existsUnique_of_exists_of_unique ⟨l, c, fun m => congrArg Multiplicative.toAdd (congrFun e m)⟩ fun f g s t =>
      MonoidHom.ext (g1_ext gc s.1 t.1 fun m => Multiplicative.toAdd.injective ((s.2 m).trans (t.2 m).symm))
  obtain ⟨o, l₀, c₀, e₀⟩ : ∃ (o : Fin n) (l : Q →* Multiplicative ℤ_[p]), Continuous l ∧ (l (x o)).toAdd = 1 := by
    have := mk.1
    obtain ⟨l, c, e⟩ := (L ⟨0, by omega⟩ ⟨1, by omega⟩).exists
    exact ⟨_, l, c, (e ⟨0, by omega⟩).trans (by simp)⟩
  have U : ∀ {c a b u v}, ConjugatesMarksToPowers p x c a u → ConjugatesMarksToPowers p x c b v → a = b := fun s t => by simpa [e₀] using (g1_l c₀ s o).symm.trans (g1_l c₀ t o)
  have W : ∀ {c : MulAut Q} {a u} {l : Q →* Multiplicative ℤ_[p]}, Continuous c → ConjugatesMarksToPowers p x c a u → Continuous l → ∀ q, (l (c q)).toAdd = a * (l q).toAdd :=
    fun {c a u l} h s t q => congrArg Multiplicative.toAdd (g1_ext gc (f := l.comp c.toMonoidHom) (g := (g1_m a).comp l) (t.comp h) ((g1_mc a).comp t)
      (fun i => Multiplicative.toAdd.injective (g1_l t s i)) q)
  refine ⟨fun y u => by simp [pz], L, fun c a b ⟨_, _, s⟩ ⟨_, _, t⟩ => U s t, fun c d a b ⟨h, u, s⟩ ⟨g, v, t⟩ => ⟨⟨h.comp g, _, g1_sd h s t⟩, ?_⟩,
    fun q => ⟨show Continuous fun z => q * z * q⁻¹ by fun_prop, fun _ => q, fun i => ?_⟩, fun i i' j k f => ?_⟩
  · have e : a * (l₀ (c⁻¹ (x o))).toAdd = 1 := by rw [← W h s c₀, ← e₀]; simp
    have r : Continuous (c⁻¹ : MulAut Q) := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h
    refine ⟨_, e, r, fun i => (c⁻¹ (u i))⁻¹, fun i => g1_inv e ?_⟩
    simpa [mul_assoc] using g1_map (c⁻¹ * MulAut.conj (u i) : MulAut Q).toMonoidHom (show Continuous fun z => (c⁻¹ : MulAut Q) (u i * z * (u i)⁻¹) by fun_prop) (s i)
  · obtain ⟨e, c, s, -⟩ := (pz (x i) 1 _).2 rfl
    exact ⟨e, c, s, by simp [s, mul_assoc]⟩
  have K : ∀ (c : MulAut Q) la u l, ConjugatesMarksToPowers p x c la u → IsMarkDifferenceCharacter p x j k l → ka p x i i' j k c = (l (u i)).toAdd - (l (u i')).toAdd := fun c a u l s t => by
    obtain ⟨b, v, l', s', t', e⟩ := Classical.epsilon_spec (p := fun t => ∃ la u l, ConjugatesMarksToPowers p x c la u ∧ IsMarkDifferenceCharacter p x j k l ∧ t = (l (u i)).toAdd - (l (u i')).toAdd) ⟨_, a, u, l, s, t, rfl⟩
    obtain rfl := U s s'
    obtain rfl := (L j k).unique t t'
    have a0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨e, -, -, z⟩ := s o
      have : x o = 1 := by simpa [mul_assoc, eq_inv_mul_iff_mul_eq] using z
      simp [this] at e₀
    have : ∀ m, m ≠ j → m ≠ k → (l (v m)).toAdd = (l (u m)).toAdd := fun m mj mk => by
      obtain ⟨r, z⟩ := cz m a _ ((u m)⁻¹ * v m) a0 (s m) (by nth_rw 1 [g1_u (s m) (s' m)]; group)
      have := toAdd_map_padicPow_eq_mul t.1 z
      rw [t.2, if_neg mj, if_neg mk, map_mul, map_inv, toAdd_mul, toAdd_inv] at this
      linear_combination this
    rw [ka, e, this i f.1 f.2.1, this i' f.2.2.1 f.2.2.2]
  obtain ⟨l, t⟩ := (L j k).exists
  refine ⟨K, fun c d a b ⟨h, u, s⟩ ⟨g, v, r⟩ => ?_, fun T _ c h g => continuous_iff_isClosed.2 fun S z => ?_⟩
  · rw [K _ _ _ _ (g1_sd h s r) t, K _ _ _ _ s t, K _ _ _ _ r t]
    simp only [map_mul, toAdd_mul, W h s t.1]; ring
  have lc := t.1
  convert isClosedMap_fst_of_compactSpace ((⋂ m, {z : T × ℤ_[p] × (Fin n → Q) | (z.2.2 m)⁻¹ * c z.1 (x m) * z.2.2 m = pw (x m) z.2.1}) ∩
    (fun z => (l (z.2.2 i)).toAdd - (l (z.2.2 i')).toAdd) ⁻¹' S) ((isClosed_iInter fun m => isClosed_eq (by have := g (x m); fun_prop)
      (pc.comp (f := fun z : T × ℤ_[p] × (Fin n → Q) => (x m, z.2.1)) (by fun_prop))).inter (z.preimage (by fun_prop))) using 1
  ext τ
  constructor
  · obtain ⟨a, -, u, s⟩ := h τ
    exact fun e => ⟨(τ, a, u), ⟨Set.mem_iInter.2 fun m => (pz _ _ _).1 (s m), by rwa [Set.mem_preimage, K _ _ _ _ s t] at e⟩, rfl⟩
  · rintro ⟨⟨τ, a, u⟩, ⟨s, e⟩, rfl⟩
    rwa [Set.mem_preimage, K _ a u _ (fun m => (pz _ _ _).2 (Set.mem_iInter.1 s m)) t]
end ProPGrothendieck.MarkedLine
