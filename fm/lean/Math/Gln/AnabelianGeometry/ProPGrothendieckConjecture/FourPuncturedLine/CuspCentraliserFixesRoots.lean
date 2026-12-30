import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerRoots

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Multiplicative
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_conj_cusp_of_character_eq_one {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) {e : X.E} (h : χ (X.M.π e) = 1) :
    ∃ q, e * X.M.j (X.Φ.y (ofAdd 1)) * e⁻¹ = X.M.j (q * X.Φ.y (ofAdd 1) * q⁻¹) := by
  obtain ⟨d, rfl⟩ := X.A.N.surj e
  obtain ⟨q, a⟩ := X.fix d (Fin.castSucc 1)
  obtain ⟨c, b⟩ := isConj_iff.1 (X.A.old 1)
  replace a := congrArg X.A.f a
  simp only [h, Units.val_one, map_mul, map_inv, X.A.fj, ← b, ← X.xy.2] at a
  obtain ⟨n, o⟩ := (X.M.ex (X.A.N.π d * (X.M.j c)⁻¹ * (X.A.f d)⁻¹)).1 (by simp [X.A.base, (X.M.ex _).2 ⟨c, rfl⟩])
  refine ⟨n * X.A.φ q * c, ?_⟩
  simp only [map_mul, map_inv, o]
  calc _ = X.A.N.π d * (X.M.j c)⁻¹ * (X.A.f d)⁻¹ * (X.A.f d * (X.M.j c * X.M.j (X.Φ.y (ofAdd 1)) * (X.M.j c)⁻¹) * (X.A.f d)⁻¹) * (X.A.N.π d * (X.M.j c)⁻¹ * (X.A.f d)⁻¹)⁻¹ := by group
    _ = _ := by rw [a]; group
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))} {j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E} (G : ArisesFromFunctionField X j) {r s u : Ω ≃ₐ[ℚ⟮t⟯] Ω} {q : X.P}
include G
theorem mem_geometric_of_eq (h : j s = X.M.j q) : s ∈ Ge ℚ⟮t⟯ := (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => by
  have := G.2.2.2.1 s ⟨x, mem_algebraicClosure_iff.2 a⟩
  rw [(X.M.ex _).2 ⟨q, h.symm⟩] at this
  exact this.symm
theorem exists_eq_of_mem_geometric (h : s ∈ Ge ℚ⟮t⟯) : ∃ q, X.M.j q = j s :=
  (X.M.ex _).1 (AlgEquiv.ext fun z => Subtype.ext ((G.2.2.2.1 s z).trans ((mem_Ge_iff_fixes_algebraic _ _).1 h _ (mem_algebraicClosure_iff.1 z.2))))
variable [IsAlgClosed Ω]
theorem cyclotomic_eq_one_of_fix_rootsOfUnity (f : ∀ m c, c ^ p ^ m = 1 → s c = c) : cy p ℚ _ (X.M.π (j s)) = 1 := by
  have := (isAlgClosure_algebraicClosure_rat Ω).isAlgClosed
  exact cyclotomic_eq_one_iff_fix_rootsOfUnity.2 fun m z e => Subtype.ext ((G.2.2.2.1 s z).trans (f m _ (congrArg Subtype.val e)))
variable [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] (ht : Transcendental ℚ t)
include ht
theorem exists_inertia_conj_cusp_generator (i : Fin 3) (c : ℚ) (e : cu t 0 i.castSucc = t - algebraMap ℚ Ω c) : ∃ (V : ValuationSubring Ω) (s u : Ω ≃ₐ[ℚ⟮t⟯] Ω), IsPlaceTrivialOnConstants ℚ V ∧ V.valuation (t - algebraMap ℚ Ω c) < 1 ∧ FinitelyGeneratedFields.In V s ∧
    j (u⁻¹ * s * u) = X.M.j (X.M.S.c i (ofAdd 1)) := by
  obtain ⟨V, v, l⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate p ht rfl).1 c
  obtain ⟨q, a⟩ := G.2.2.2.2.1 i V v (e ▸ l)
  obtain ⟨s, b, d⟩ := a.ge ⟨ofAdd 1, rfl⟩
  obtain ⟨u, f⟩ := G.2.1 (X.M.j q)
  exact ⟨V, s, u, v, l, b, by simp [d, f, mul_assoc]⟩
theorem exists_closed_subgroup_fixing_subset_kuB {T : Set Ω} (h : T ⊆ kuB p t) : ∃ D : Subgroup X.P, IsClosed (D : Set X.P) ∧ ∀ s q, j s = X.M.j q → (q ∈ D ↔ ∀ w ∈ T, s w = w) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have : IsAlgClosure ℚ⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  let U := ⨅ w ∈ T, MulAction.stabilizer (Ω ≃ₐ[ℚ⟮t⟯] Ω) w
  have m : ∀ s, s ∈ U ↔ ∀ w ∈ T, s w = w := fun s => by simp [U, Subgroup.mem_iInf]
  have c : IsClosed (U : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) := by
    simp only [U, Subgroup.coe_iInf]
    exact isClosed_biInter fun w _ => Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_algEquiv _ w)
  refine ⟨(U.map j).comap X.M.j.toMonoidHom, (c.isCompact.image G.1).isClosed.preimage X.M.j.continuous_toFun, fun s q e => ⟨fun ⟨u, a, b⟩ w o => ?_, fun a => ⟨s, (m s).2 a, e⟩⟩⟩
  have := nt_fixes_kuB ht (G.2.2.1.le (show j (u⁻¹ * s) = 1 by rw [map_mul, map_inv, e, b]; exact inv_mul_cancel _)) w (h o)
  exact (u.symm_apply_eq.1 this).trans ((m u).1 a w o)
theorem exists_closed_subgroup_fixing_primePowRoots : ∃ D : Subgroup X.P, IsClosed (D : Set X.P) ∧ ∀ s q, j s = X.M.j q → (q ∈ D ↔ ∀ w ∈ primePowRoots p t, s w = w) := by
  obtain ⟨D, c, h⟩ := exists_closed_subgroup_fixing_subset_kuB G ht (T := {w | 1 - w ∈ primePowRoots p t}) fun w o => ⟨0, by simpa using o⟩
  exact ⟨D, c, fun s q e => (h s q e).trans ⟨fun a w o => map_eq_self_of_map_one_sub_eq (a _ (by simpa using o)), fun a w o => map_eq_self_of_map_one_sub_eq (a _ o)⟩⟩
variable (hr : j r = X.M.j (X.Φ.x (ofAdd 1))) (hs : j s = X.M.j (X.Φ.y (ofAdd 1))) (sA : ∀ y ∈ primePowRoots p t, s y = y)
include hr hs
theorem geometric_fix_of_generators_fix {w : Ω} (m : w ∈ kuB p t) (a : r w = w) (b : s w = w) (g : u ∈ Ge ℚ⟮t⟯) : u w = w := by
  obtain ⟨D, c, h⟩ := exists_closed_subgroup_fixing_subset_kuB G ht (Set.singleton_subset_iff.2 m)
  obtain ⟨q, e⟩ := exists_eq_of_mem_geometric G g
  refine (h u q e.symm).1 (closure_minimal ((Subgroup.closure_le D).2 ?_) c (X.Φ.gen q)) w rfl
  rintro _ (rfl | rfl)
  exacts [(h _ _ hr).2 (by simpa), (h _ _ hs).2 (by simpa)]
include sA
theorem cusp_generator_moves_root (y : Ω) (e : y ^ p = t) : r y ≠ y := fun o =>
  let ⟨_, g, n⟩ := exists_geometric_aut_moving_root ht (.inl e)
  n (map_eq_self_of_map_one_sub_eq (geometric_fix_of_generators_fix G ht hr hs ⟨0, 1, by simpa⟩ (by simpa) (by simpa using sA y ⟨1, by simpa⟩) g))
theorem mem_iff_fix_primePowRoots (e : j u = X.M.j q) : q ∈ X.Φ.N ↔ ∀ y ∈ primePowRoots p t, u y = y := by
  obtain ⟨D, c, h⟩ := exists_closed_subgroup_fixing_primePowRoots G ht
  have le : X.Φ.N ≤ D := fun q m => closure_minimal ((Subgroup.closure_le D).2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨v, f⟩ := G.2.1 (X.M.j (X.Φ.x (ofAdd a)))
    exact (h (v * s * v⁻¹) _ (by simp [FreePair₂.Y, f, hs])).2 fun w o => v.eq_symm_apply.1 (sA _ (apply_mem_primePowRoots _ o)))) c (free_pair_kernel_generation p _ X.Φ m)
  refine (Iff.intro (@le q) fun m => by_contra fun n => ?_).trans (h u q e)
  obtain ⟨a, ha⟩ := ofAdd.surjective (X.Φ.ex q)
  have a0 : a ≠ 0 := fun z => n (ha.symm.trans (congrArg ofAdd z))
  have b : X.Φ.x (ofAdd a) ∈ D := by
    have := mul_mem m (le (show X.Φ.ex (q⁻¹ * X.Φ.x (ofAdd a)) = 1 by rw [map_mul, map_inv, X.Φ.xx, ha, inv_mul_cancel]))
    rwa [mul_inv_cancel_left] at this
  have d : ∀ z : ℤ_[p], X.Φ.x (ofAdd (z * a)) ∈ D := fun z => PadicInt.denseRange_natCast.induction_on z (c.preimage (f := fun z : ℤ_[p] => X.Φ.x (ofAdd (z * a))) (by fun_prop))
    fun i => by rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]; exact pow_mem b _
  obtain ⟨y, f⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ (a.valuation + 1)))
  refine (iterate_moves_root_and_transitive_on_roots ht (mem_geometric_of_eq G hr) (cusp_generator_moves_root G ht hr hs sA) f).1 ((h _ _ ?_).1 (d (PadicInt.unitCoeff a0)⁻¹.1) y ⟨_, f⟩)
  rw [map_pow, hr, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow, (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec a0)]
theorem commute_on_kummer_roots_of_commutator_mem {a b : Ω ≃ₐ[ℚ⟮t⟯] Ω} (k : ⁅j a, j b⁆ ∈ X.K2) (w : Ω) (m : w ∈ kuB p t) : a (b w) = b (a w) := by
  obtain ⟨D, c, h⟩ := exists_closed_subgroup_fixing_subset_kuB G ht le_rfl
  obtain ⟨q, o, e⟩ := k
  have := (h ⁅a, b⁆ q ((map_commutatorElement ..).trans e.symm)).1 (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x i y l => ?_) c o) _ (apply_mem_kummer_roots (b * a) m)
  · simpa [commutatorElement_def] using this
  obtain ⟨α, f⟩ := G.2.1 (X.M.j x)
  obtain ⟨β, g⟩ := G.2.1 (X.M.j y)
  refine (h ⁅α, β⁆ _ (by simp [commutatorElement_def, f, g])).2 fun w o => ?_
  obtain ⟨k, o⟩ := apply_mem_kummer_roots (α⁻¹ * β⁻¹) o
  simpa [commutatorElement_def] using commute_on_root_of_fix_rootsOfUnity (NeZero.ne _) (geometric_fix_rootsOfUnity (mem_geometric_of_eq G f) k) (geometric_fix_rootsOfUnity (mem_geometric_of_eq G g) k) (map_eq_self_of_map_one_sub_eq ((mem_iff_fix_primePowRoots G ht hr hs sA f).1 i _ o)) (map_eq_self_of_map_one_sub_eq ((mem_iff_fix_primePowRoots G ht hr hs sA g).1 l _ o))
theorem fix_primePowRoots_of_commute_cusp (rv : ∀ v, v ^ p = 1 - t → r v = v) (un : ∀ m y w, (1 - y ^ p) ^ p ^ m = t → (1 - w ^ p) ^ p ^ m = t → s y ≠ y → s w ≠ w → y ^ p = w ^ p)
    (f : ∀ m c, c ^ p ^ m = 1 → u c = c) (k : ⁅j u, j s⁆ ∈ X.K2) : ∀ y ∈ primePowRoots p t, u y = y := by
  rintro y ⟨m, e⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨w, a, b⟩ : ∃ w, (1 - w ^ p) ^ p ^ m = t ∧ s w ≠ w := by
    by_contra! h
    obtain ⟨v, c⟩ := IsAlgClosed.exists_pow_nat_eq (1 - t) (NeZero.pos p)
    obtain ⟨_, g, n⟩ := exists_geometric_aut_moving_root ht (.inr c)
    refine n (geometric_fix_of_generators_fix G ht hr hs ⟨1, 0, by simp [c]⟩ (rv v c) ?_ g)
    simpa using apply_eq_pow_mul_of_prod_roots (NeZero.ne (p ^ m)) (NeZero.ne p) (fun c o => geometric_fix_rootsOfUnity (p := p) (mem_geometric_of_eq G hs) 1 c (by simpa)) (c := 1) (y := v) fun w o => by simpa using h w (by simpa [c] using o)
  have := un m (u w) w (by simpa [algEquiv_apply_adjoin_gen] using congrArg u a) a (fun o => b (u.injective ((commute_on_kummer_roots_of_commutator_mem G ht hr hs sA k w ⟨1, m, by simpa⟩).trans o))) b
  simpa using apply_eq_mul_of_pow_eq (c := 1) (NeZero.ne _) (f m) (e.trans a.symm) (by simp [this])
omit G ht hr hs sA hp in
theorem existsLocalCuspMovingPair_holds (p : ℕ) [Fact p.Prime] : ExistsLocalCuspMovingPair p := by
  intro Ω _ _ t _ S V e x o ht _ _ ⟨x0, _, hk, tV, et⟩ _ _ f X j G
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have : IsAlgClosure ℚ⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨W, r, u, v, l, i, hr⟩ := exists_inertia_conj_cusp_generator G ht 0 0 (by simp [cu])
  obtain ⟨W', s, u', v', l', i', hs⟩ := exists_inertia_conj_cusp_generator G ht 1 1 (by simp [cu])
  rw [← X.xy.1] at hr
  rw [← X.xy.2] at hs
  have t1 : W'.valuation t = 1 := by simpa using W'.valuation.map_one_add_of_lt l'
  have sA : ∀ y ∈ primePowRoots p t, (u'⁻¹ * s * u') y = y := fun y m => u'.symm_apply_eq.2 (inertia_fixes_primePowRoots_of_valuation_eq_one v' i' t1 _ (apply_mem_primePowRoots _ m))
  have S := fun a => fix_primePowRoots_of_commute_cusp G ht hr hs sA (u := a) (fun y c => by
      have c : u y ^ p = 1 - t := by simpa [algEquiv_apply_adjoin_gen] using congrArg u c
      exact u.symm_apply_eq.2 (inertia_fixes_root_of_unit₄ (NeZero.ne p) v i (by simp [c, algEquiv_apply_adjoin_gen]) (c ▸ W.valuation.map_one_sub_of_lt (by simpa using l))))
    fun m y w a b c d => u'.injective (by
      simpa using pow_eq_pow_of_inertia_moves_roots (y := u' y) (w := u' w) (m := m) v' i' t1 (by simpa [algEquiv_apply_adjoin_gen] using congrArg u' a) (by simpa [algEquiv_apply_adjoin_gen] using congrArg u' b) (mt u'.symm_apply_eq.2 c) (mt u'.symm_apply_eq.2 d))
  have x1 : e ⟨t, tV⟩ ≠ 0 := by simpa [et]
  have li : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, cy p _ _ σ = 1 → ∃ γ ∈ LocalGaloisElements t V e, (∀ y : V, γ y = y → σ (e y) = e y) ∧ (∀ m c, c ^ p ^ m = 1 → γ c = c) ∧
      ((∀ m η, η ^ p ^ m = e ⟨t, tV⟩ → σ η = η) → ∀ y ∈ primePowRoots p t, γ y = y) := fun σ c => by
    obtain ⟨γ, h⟩ := exists_lift_residue_automorphism (L := ℚ⟮t⟯) e hk σ fun y ⟨a, b⟩ => residue_fixed_of_mem_adjoin e hk σ (t := ⟨t, tV⟩) (et ▸ σ.commutes x) y (b ▸ a.2)
    have k : ∀ (a : V) m (y : Ω), y ^ p ^ m = a → γ a = a → e a ≠ 0 → (∀ η, η ^ p ^ m = e a → σ η = η) → γ y = y := fun a m y b c d g => by
      have yV : y ∈ V := mem_valuationSubring_of_pow_mem₂ (NeZero.ne _) (b ▸ a.2)
      have n : e ⟨y, yV⟩ ^ p ^ m = e a := by rw [← map_pow]; exact congrArg e (Subtype.ext b)
      obtain ⟨i, z⟩ := h ⟨y, yV⟩
      exact congrArg Subtype.val (eq_of_pow_eq_of_residue_eq e (NeZero.ne (p ^ m)) (Subtype.ext (show γ y ^ _ = y ^ _ by rw [← map_pow, b, c])) (z.trans (g _ n)) fun w => d (by rw [← n, w, zero_pow (NeZero.ne _)]))
    refine ⟨γ, ⟨σ, h⟩, fun y b => ?_, fun m y b => k 1 m y b (map_one _) (by simp) (by simpa using cyclotomic_eq_one_iff_fix_rootsOfUnity.1 c m), fun a y ⟨m, b⟩ => k _ m y b (algEquiv_apply_adjoin_gen _) x1 (a m)⟩
    obtain ⟨i, z⟩ := h y
    exact z.symm.trans (congrArg e (Subtype.ext b))
  obtain ⟨⟨σ, c, m, η, a, n⟩, σ', c', a', m', k, w, b, n'⟩ := exists_two_local_elements_moving_roots o x1 (fun τ => et ▸ τ.commutes x)
    (et ▸ mt (algebraMap ℚ_[p] (PadicAlgCl p)).injective.isOfFinOrder_iff.1 f)
  obtain ⟨g, gD, g1, g2, -⟩ := li σ c
  obtain ⟨h, hD, h1, h2, h3⟩ := li σ' c'
  refine ⟨g, gD, h, hD, cyclotomic_eq_one_of_fix_rootsOfUnity G g2, cyclotomic_eq_one_of_fix_rootsOfUnity G h2, fun z => ?_, ?_, fun z => ?_⟩
  · obtain ⟨y, d, rfl⟩ := exists_root_lift_residue e (NeZero.ne _) a
    exact n (g1 y (S g g2 (hs ▸ z) _ ⟨m, congrArg Subtype.val d⟩))
  · obtain ⟨q, d⟩ := exists_conj_cusp_of_character_eq_one X (cyclotomic_eq_one_of_fix_rootsOfUnity G h2)
    obtain ⟨β, z⟩ := G.2.1 (X.M.j q)
    have := S (β⁻¹ * h) (fun m c o => β.symm_apply_eq.2 ((h2 m c o).trans (geometric_fix_rootsOfUnity (mem_geometric_of_eq G z) m c o).symm)) (by
      rw [hs, map_mul, map_inv, z, commutatorElement_eq_one_iff_mul_comm.2 (by rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 d]; simp [mul_assoc])]
      exact one_mem _)
    refine ⟨⁅q, X.Φ.y (ofAdd 1)⁆, Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ((mem_iff_fix_primePowRoots G ht hr hs sA z).2 fun y o =>
      (β.symm_apply_eq.1 (this y o)).symm.trans (h3 a' y o)) (X.Φ.xy _)), ?_⟩
    rw [commutatorElement_def, commutatorElement_def, d, map_mul, map_inv]
    rfl
  · obtain ⟨y, d, d'⟩ := exists_root_lift_residue e (NeZero.ne _) b
    obtain ⟨w, q, rfl⟩ := exists_root_lift_residue e (NeZero.ne (p ^ k)) (a := 1 - y) (z := w) (by simp [d'])
    refine n' (h1 w (fixes_kummer_roots_of_commute_of_fixes_primePowRoots ht (mem_geometric_of_eq G hr) (cusp_generator_moves_root G ht hr hs sA) h2 (h3 a') (commute_on_kummer_roots_of_commutator_mem G ht hr hs sA (hr ▸ z)) _ ⟨k, m', ?_⟩))
    exact congrArg Subtype.val (show (1 - w ^ p ^ k) ^ _ = _ by rw [q, sub_sub_cancel, d])
end ProPGrothendieck.FourPuncturedLine
