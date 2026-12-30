import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Multiplicative Filter Polynomial
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
theorem monicFamily_exists_ub : ∃ f, IsUniversalCharacterBasis (p := p) (fun _ : Unit => ofAdd (1 : ℤ_[p])) f := by
  obtain ⟨f, cf, ef⟩ := exists_padic_power_one_add_X (p := p) ()
  have zp := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  have uz : IsUniversalCharacterBasis (fun _ : Unit => ofAdd (1 : ℤ_[p])) f := ⟨inferInstance, inferInstance, fun N o _ => (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 ⟨N, o⟩, cf, fun _ => ef, fun a =>
    PadicInt.denseRange_natCast.induction_on (p := fun a => ofAdd a ∈ closure _) a.toAdd (isClosed_closure.preimage continuous_ofAdd) fun n => subset_closure (by
      rw [← nsmul_one, ofAdd_nsmul]; exact pow_mem (Subgroup.subset_closure (Set.mem_range_self ())) n)⟩
  exact ⟨f, uz⟩
theorem monic_family_roots_isOfFinOrder (bf : BoundedFunctionRingProperties) {V I : Type} [CommGroup V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {x : I → V} {χ} (u : IsUniversalCharacterBasis (p := p) x χ) (k : ocK p V) {y₀ : V} (n0 : ¬ killedByPadicCharacters p y₀)
    (dv : ∀ (t : V) (N : ℕ), (∀ l : V →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ^ N ∣ (l t).toAdd) → ∃ s, s ^ p ^ N = t) (rt : ∀ (Ψ : ContinuousCharacterPoint p V) (N : ℕ), ∃ Φ : ContinuousCharacterPoint p V, Φ.1 ^ p ^ N = Ψ.1)
    {P : (Br p V)[X]} (m : P.Monic) (h1 : ∀ a, (P.map (vl ⟨1, continuous_const⟩)).IsRoot a → a = 1) (h : ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ FiniteOrderCharacters₂ p V → Ψ.1 ≠ 1 → ∀ a, (P.map (vl Ψ)).IsRoot a → ∃ j, a ^ p ^ j = 1) :
    ∃ M : Multiset V, ∀ Ψ, P.map (vl Ψ) = (M.map fun t => X - C (Ψ.1 t)).prod := by
  classical
  have := u.1
  have := u.2.1
  obtain ⟨-, ⟨_, -⟩, -, -, -, pb⟩ := boundedRingNoetherianFactorial_holds p V k.1
  obtain ⟨f, uz⟩ := monicFamily_exists_ub (p := p)
  obtain ⟨χ', w⟩ := exists_isUniversalCharacterBasis_prod u uz
  have pr : ∀ {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W], HasFreeFiniteRankHomology p W → ∀ j : V →* W, Continuous j → ∃ σ : Br p V →+* Br p W, ∀ (Ψ : ContinuousCharacterPoint p W) (Φ : ContinuousCharacterPoint p V), Φ.1 = Ψ.1.comp j → (vl Ψ).comp σ = vl Φ := fun {W} _ _ _ q j c =>
    ⟨((RingHom.pi fun Ψ : ContinuousCharacterPoint p W => vl ⟨Ψ.1.comp j, Ψ.2.comp c⟩).codRestrict (Br p W) fun g => let ⟨φ, a, b⟩ := exists_boundedFunction_eq_value g; by
      convert (mem_Bf_iff_comp_val_mem_Br _).1 ((boundedRingNoetherianFactorial_holds p W q).2.2.2.2.2 V j (·.comp j) 1 (.const 1) c (fun _ _ => (mul_one _).symm) φ a) using 1
      exact funext fun Ψ => (b _).symm), fun Ψ ⟨_, _⟩ e => by subst e; rfl⟩
  obtain ⟨σ, hσ⟩ := pr (fv_holds₂ w) (.inl _ _) (continuous_id.prodMk continuous_const)
  have pt : ∀ (Ψ : ContinuousCharacterPoint p V) (E : Multiplicative ℤ_[p] →* ℂ_[p]) c, vl ⟨Ψ.1.coprod E, c⟩ (P.eval₂ σ (uc p _ (1, ofAdd 1))) = (P.map (vl Ψ)).eval (E (ofAdd 1)) := fun Ψ E c => by
    rw [hom_eval₂, hσ _ Ψ (MonoidHom.coprod_comp_inl _ _).symm, eval_map]; congr 1; exact (show Ψ.1 1 * _ = _ by simp)
  have cc : ∀ (Ψ : ContinuousCharacterPoint p V), ∀ E ∈ FiniteOrderCharacters₂ p (Multiplicative ℤ_[p]), Continuous (Ψ.1.coprod E) := fun Ψ E q => (Ψ.2.comp continuous_fst).mul (q.continuous.comp continuous_snd)
  obtain ⟨Y, y1, y2⟩ := (bf p _ _ _ χ' w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2).2.1 (fun ψ => ∀ c, vl ⟨ψ, c⟩ (P.eval₂ σ (uc p _ (1, ofAdd 1))) ≠ 0) (Th_iff_exists_ne_zero_function.2 ⟨_, Br_ne_zero_iff_exists_value_ne_zero.2 (by
    obtain ⟨E, e1, e2, -⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) 1
    exact ⟨_, (pt ⟨1, continuous_const⟩ E (cc _ E e1)).trans_ne fun o => e2.ne_one (by simpa using (Fact.out : p.Prime).one_lt) (h1 _ o)⟩), fun _ o _ => o⟩)
  obtain ⟨N, hN⟩ := ((eventually_all_finset (Y.filter (·.2 ≠ 1))).2 fun y o => eventually_dvd_prime_pow_padicInt (a := y.2.toAdd) (Finset.mem_filter.1 o).2).exists
  choose! t ht using fun y (o : y ∈ Y.filter (·.2 ≠ 1)) => show ∃ t : V, ∀ (Ψ : ContinuousCharacterPoint p V), ∀ E ∈ FiniteOrderCharacters₂ p (Multiplicative ℤ_[p]), Ψ.1 y.1 * E y.2 = 1 → E (ofAdd 1) ^ p ^ N = Ψ.1 t by
    obtain ⟨κ, k1, k2, -⟩ := exists_one_parameter_subgroup_character_eq k y.1⁻¹
    obtain ⟨z, e⟩ := hN y o
    refine ⟨κ (ofAdd (z * 1)), fun Ψ E q v => .trans ?_ (map_ofAdd_mul_eq_of_eq (g := Ψ.1.comp κ) q.continuous (Ψ.2.comp k1) (a := y.2.toAdd) (by simpa [k2] using eq_inv_of_mul_eq_one_right v) z)⟩
    rw [mul_comm, ← e, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow]
  let W : (Br p V)[X] := (∏ y ∈ Y.filter (·.2 ≠ 1), (X ^ p ^ N - C (uc p V (t y)))) ^ P.natDegree
  have p0 := pow_pos (Fact.out : p.Prime).pos N
  have d : P ∣ W := (modByMonic_eq_zero_iff_dvd m).1 (Polynomial.ext fun i => by_contra fun o => by
    obtain ⟨Z, z1, z2⟩ := k.2.2.1 (fun ψ => ∀ c, vl ⟨ψ, c⟩ ((W %ₘ P).coeff i) ≠ 0) (Th_iff_exists_ne_zero_function.2 ⟨_, o, fun _ o _ => o⟩)
    obtain ⟨l, l1, l2⟩ := exists_padicInt_hom_ne_one_on_finset (p := p) (insert y₀ (Z ∪ (Y.filter (·.2 = 1)).image (·.1))) (Finset.forall_mem_insert _ _ _ |>.2 ⟨n0, Finset.forall_mem_union.2 ⟨z1, Finset.forall_mem_image.2 fun y v z =>
      y1 y (Finset.mem_filter.1 v).1 fun l c => (congrArg l (show y = (y.1, 1) from Prod.ext rfl (Finset.mem_filter.1 v).2)).trans (z (l.comp (.inl _ _)) (c.comp (continuous_id.prodMk continuous_const)))⟩⟩)
    obtain ⟨n, hn⟩ := ((eventually_all_finset _).2 fun y o => eventually_dvd_prime_pow_padicInt (a := (l y).toAdd) (l2 y o)).exists
    obtain ⟨E, e1, -, e2⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (n + 1)
    have q : E.comp l ∈ FiniteOrderCharacters₂ p V := e1.comp_continuous l1
    have g := fun y o (z : E.comp l y = 1) => n.lt_succ_self.not_ge ((pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 (((e2 _).1 z).trans (hn y o)))
    let Ψ : ContinuousCharacterPoint p V := ⟨_, q.continuous⟩
    refine z2 _ q (fun b o => k.2.1 b o _ Ψ.2) (fun y o => g y (by simp [o])) Ψ.2 ?_
    have s := IsAlgClosed.splits (P.map (vl Ψ))
    rw [← coeff_map, map_modByMonic _ m, (modByMonic_eq_zero_iff_dvd (m.map _)).2, coeff_zero]
    rw [s.eq_prod_roots_of_monic (m.map _), Polynomial.map_pow, ← m.natDegree_map (vl Ψ), s.natDegree_eq_card_roots, ← Multiset.prod_replicate, ← Multiset.map_const']
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun a v => dvd_iff_isRoot.2 ?_
    replace v := isRoot_of_mem_roots v
    obtain ⟨j, e⟩ := h Ψ q (fun z => g y₀ (by simp) (DFunLike.congr_fun z _)) a v
    obtain ⟨F, f1, rfl, -⟩ := exists_padicInt_character_apply_one_eq e
    have q' : Ψ.1.coprod F ∈ FiniteOrderCharacters₂ p _ := (q.comp_continuous continuous_fst).mul (f1.comp_continuous continuous_snd)
    obtain ⟨y, v⟩ := not_forall.1 fun o => y2 _ q' (fun b o => show Ψ.1 b.1 * F b.2 = 1 by
      rw [k.2.1 b.1 (fun l c => o (l.comp (.fst _ _)) (c.comp continuous_fst)) _ Ψ.2, show b.2 = 1 from o (.snd _ _) continuous_snd, map_one, mul_one]) o (cc Ψ F f1) ((pt Ψ F _).trans v)
    obtain ⟨v, v'⟩ := Classical.not_imp.1 v
    replace v' : Ψ.1 y.1 * F y.2 = 1 := not_not.1 v'
    have : y ∈ Y.filter (·.2 ≠ 1) := Finset.mem_filter.2 ⟨v, fun z => g y.1 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨v, z⟩)))) (by simpa [z, Ψ] using v')⟩
    rw [Polynomial.map_prod, isRoot_prod]
    exact ⟨y, this, by simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]; exact ht y this Ψ F f1 v'⟩)
  obtain ⟨τ, hτ⟩ := pr k.1 (powMonoidHom (p ^ N)) (continuous_pow _)
  have : NeZero (p ^ N) := ⟨p0.ne'⟩
  obtain ⟨ω, o⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ N)
  replace o := o.map_of_injective (algebraMap _ (Br p V)).injective
  have e : W.map τ = (∏ y ∈ Y.filter (·.2 ≠ 1), ∏ i ∈ Finset.range (p ^ N), (X - C (algebraMap _ _ ω ^ i * uc p V (t y)))) ^ P.natDegree := by
    simp only [W, Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    congr 1
    exact Finset.prod_congr rfl fun y _ => X_pow_sub_C_eq_prod o p0 (VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => by
      rw [map_pow]; exact (map_pow Ψ.1 _ _).symm.trans (DFunLike.congr_fun (hτ Ψ ⟨Ψ.1.comp (powMonoidHom _), Ψ.2.comp (continuous_pow _)⟩ rfl) (uc p V (t y))).symm)
  replace d := e ▸ Polynomial.map_dvd τ d
  have s := (Splits.pow (.prod fun _ _ => .prod fun _ _ => .X_sub_C _) _).of_dvd (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _)) d
  choose! g hg using fun ρ (v : ρ ∈ (P.map τ).roots) => show ∃ s, uc p V (s ^ p ^ N) = ρ by
    replace v := isRoot_of_mem_roots v
    have r1 : ∀ Φ : ContinuousCharacterPoint p V, (∀ y, Φ.1 (y ^ p ^ N) = 1) → vl Φ ρ = 1 := fun Φ z => h1 _ (by
      rw [← hτ Φ _ (MonoidHom.ext fun y => (z y).symm), ← Polynomial.map_map]; exact v.map)
    have := v.dvd d
    rw [IsRoot.def, eval_pow] at this
    obtain ⟨y, -, a⟩ := (isRoot_prod _ _ _).1 (eq_zero_of_pow_eq_zero this)
    obtain ⟨i, -, a⟩ := (isRoot_prod _ _ _).1 a
    obtain rfl := root_X_sub_C.1 a
    have b : ω ^ i = 1 := (algebraMap _ ℂ_[p]).injective (by
      have := r1 ⟨1, continuous_const⟩ fun _ => rfl
      rw [map_mul, ← map_pow] at this; exact ((mul_one _).symm.trans this).trans (map_one _).symm)
    rw [← map_pow, b, map_one, one_mul] at r1 ⊢
    obtain ⟨E, e1, -, e2⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) N
    exact (dv (t y) N fun l c => (e2 _).1 (r1 ⟨E.comp l, e1.continuous.comp c⟩ fun z => (e2 _).2 (by simp))).imp fun _ => congrArg _
  refine ⟨(P.map τ).roots.map g, fun Ψ => ?_⟩
  obtain ⟨Φ, e⟩ := rt Ψ N
  have e' : ∀ y, Ψ.1 y = Φ.1 (y ^ p ^ N) := fun y => by rw [← e, MonoidHom.pow_apply, map_pow]
  rw [← hτ Φ Ψ (MonoidHom.ext e'), ← Polynomial.map_map]
  refine (congrArg _ (s.eq_prod_roots_of_monic (m.map _))).trans ?_
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun ρ v => by simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, e']; exact congrArg (X - C ·) (congrArg (vl Φ) (hg ρ v).symm))
end ProPGrothendieck.SO.U
