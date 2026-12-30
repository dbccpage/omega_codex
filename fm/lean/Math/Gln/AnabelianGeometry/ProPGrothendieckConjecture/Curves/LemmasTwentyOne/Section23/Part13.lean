import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : ProPGrothendieck.BranchedGaloisCover (Qb p) Y.Q} {D : Derivation (Qb p) T.KK T.KK} {U U' : OpenSubgroup Y.Q} {A C : ValuationSubring T.KK}
  {e e' : Fin 3 → Qb p} {P P' : Option (Fin 3) → ValuationSubring T.KK} {z z' : Option (Fin 3) → T.KK}
theorem exists_mul_mem_fixed_of_conjugates (n : U'.toSubgroup.Normal) {f : T.KK} (m : f ∈ fx (Qb p) T.af U') (f0 : f ≠ 0) :
    ∃ g ∈ fx (Qb p) T.af U', g ≠ 0 ∧ f * g ∈ fx (Qb p) T.af U ∧ ∀ C : ValuationSubring T.KK, (∀ d ∈ U, d ∉ U' → T.af d f ∈ C) → g ∈ C := by
  classical
  let H := U'.toSubgroup.subgroupOf U.toSubgroup
  have : Finite (Y.Q ⧸ U'.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U'.isOpen
  have : U'.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U.toSubgroup ⧸ H)
  have k {a b : U.toSubgroup} (e : (a : U.toSubgroup ⧸ H) = b) : T.af a f = T.af b f := by
    rw [← mul_inv_cancel_left a.1 b, gal_mul, (tower_mem_fixedField_iff T _ _).1 m (a.1⁻¹ * b) (QuotientGroup.eq (s := H).1 e)]
  refine ⟨∏ q ∈ Finset.univ.erase ((1 : U.toSubgroup) : U.toSubgroup ⧸ H), T.af q.out f, prod_mem fun q _ => ProPGrothendieck.CurveTowers.A.P.af_mem_fx_of_normal n _ m, Finset.prod_ne_zero_iff.2 fun q _ => by simpa using f0, ?_,
    fun C h => prod_mem fun q o => h _ q.out.2 fun i => Finset.ne_of_mem_erase o (by rw [← q.out_eq']; exact (QuotientGroup.eq.2 (by rw [inv_one, one_mul]; exact i)).symm)⟩
  have e : f = T.af ((1 : U.toSubgroup) : U.toSubgroup ⧸ H).out f := by rw [k (QuotientGroup.out_eq' _)]; simp
  rw [show f * _ = _ from (congrArg (· * _) e).trans (Finset.mul_prod_erase Finset.univ (fun q : U.toSubgroup ⧸ H => T.af q.out f) (Finset.mem_univ _)), tower_mem_fixedField_iff]
  intro d o
  rw [map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨d, o⟩ : U.toSubgroup)) _ _ fun q => (gal_mul _ _ _ _).symm.trans (k (a := ⟨d, o⟩ * q.out) (by
    rw [QuotientGroup.out_eq']; exact MulAction.Quotient.mk_smul_out H (⟨d, o⟩ : U.toSubgroup) q))
theorem w1_dn (l : U' ≤ U) (n : U'.toSubgroup.Normal) (fr : ∀ d, PlaceRelationOverLayer T U' A (mv T d A) → d ∈ U') (K : w1K T D U) (K' : w1K T D U') (M : isModelWithOrigin T D U A e P z) (M' : isModelWithOrigin T D U' A e' P' z')
    (c : IsPlaceTrivialOnConstants (Qb p) C) (h : C.valuation (D (z' none)) ≠ 1) : C.valuation (D (z none)) ≠ 1 := by
  obtain ⟨-, rfl, -, -, -, -, m⟩ := M
  obtain ⟨-, b, -, -, -, v, m'⟩ := M'
  obtain ⟨o, x, s⟩ := m none
  obtain ⟨-, ⟨x1, x2, x3⟩, s'⟩ := m' none
  rw [b] at x2 x3
  by_cases k : PlaceRelationOverLayer T U (P none) C
  · exact (s C c).2 ⟨_, k⟩
  obtain ⟨_ | j, d, i, rfl⟩ := (s' C c).1 h
  · exact (k ⟨d, l i, by rw [b]⟩).elim
  have f1 := sub_mem x1 (IntermediateField.algebraMap_mem _ (e' j))
  have v := (valuation_translate_lt_one_iff d).2 (v j)
  rw [(tower_mem_fixedField_iff T _ _).1 f1 d i] at v
  generalize mv T d (P' (some j)) = C at c h k v
  have f0 : z' none - algebraMap _ _ (e' j) ≠ 0 := fun q => x2.1 (sub_eq_zero.1 q ▸ w1_c o _)
  obtain ⟨g, g1, g0, g2, g3⟩ := exists_mul_mem_fixed_of_conjugates (U := U) n f1 f0
  have t (B) (o : IsPlaceTrivialOnConstants (Qb p) B) (d) (q : ¬ PlaceRelationOverLayer T U' (P none) (mv T d⁻¹ B)) : T.af d (z' none - algebraMap _ _ (e' j)) ∈ B := by
    rw [← w1_mv d⁻¹, gal_inv]; exact sub_mem (x3 _ (isPlace_translate o _) q) (w1_c (isPlace_translate o _) _)
  have u (B) (o : IsPlaceTrivialOnConstants (Qb p) B) (q : ¬ PlaceRelationOverLayer T U (P none) B) : g ∈ B := g3 B fun d i _ => t B o d fun r => q (w1_tr (conjugate_mono l r) (conjugate_symm ⟨_, inv_mem i, rfl⟩))
  obtain ⟨α, β, y⟩ := K.tw _ _ o x _ g2 (fun B o q => mul_mem (sub_mem (x3 B o (mt (conjugate_mono l) q)) (w1_c o _)) (u B o q)) (by
    rw [mul_div_right_comm, sub_div, div_eq_mul_inv (algebraMap _ _ _)]
    exact mul_mem (sub_mem (K'.cm _ o _ ((tower_mem_fixedField_iff T _ _).2 fun d i => (tower_mem_fixedField_iff T _ _).1 x.1 d (l i)) _ x1 x.2.1 x2) (mul_mem (w1_c o _) (((P none).mem_or_inv_mem _).resolve_left x.2.1.1)))
      (g3 _ fun d _ i => t _ o d fun r => i (inv_mem_iff.1 (fr _ r))))
  have ml {a b : T.KK} (r : C.valuation a < 1) (s : b ∈ C) : C.valuation (a * b) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_right' ((C.valuation_le_one_iff _).2 s)).trans_lt r
  have β0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at y
    exact (ml v (u C c k)).ne (y ▸ w1_c1 c fun r => mul_ne_zero f0 g0 (by rw [y, r, map_zero]))
  have := C.valuation.map_add_lt (ml v (K'.r C c g g1 (u C c k)).1) (ml (((C.valuation_le_one_iff _).2 (K'.r C c _ x1 (x3 C c (mt (conjugate_mono l) k))).1).lt_of_ne h) (u C c k))
  have w := congrArg D y
  simp only [Derivation.leibniz, map_sub, map_add, Derivation.map_algebraMap, sub_zero, zero_add, Derivation.map_smul, smul_eq_mul] at w
  rw [mul_comm _ g, w, Algebra.smul_def, map_mul, w1_c1 c β0, one_mul] at this
  exact this.ne
theorem w1_inj (cD : ∀ d a, D (T.af d a) = T.af d (D a)) (n : U.toSubgroup.Normal) (fr : ∀ A d, IsPlaceTrivialOnConstants (Qb p) A → PlaceRelationOverLayer T U A (mv T d A) → d ∈ U) (K : w1K T D U) (M : isModelWithOrigin T D U A e P z)
    {i j} (h : PlaceRelationOverLayer T ⊤ (P i) (P j)) : i = j := by
  obtain ⟨-, -, -, -, ij, -, m⟩ := M
  obtain ⟨d, -, h⟩ := h
  obtain ⟨-, ⟨x1, x2, x3⟩, s⟩ := m i
  obtain ⟨o, y, s'⟩ := m j
  have a1 := ProPGrothendieck.CurveTowers.A.P.af_mem_fx_of_normal n d x1
  have a2 : T.af d (z i) ∉ P j ∧ (P j).valuation (D (T.af d (z i)) ^ 2 / T.af d (z i) ^ 3) = 1 := by
    rwa [← h, w1_mv, cD, ← map_pow (T.af d), ← map_pow (T.af d), ← map_div₀, w1_o1]
  obtain ⟨α, β, w⟩ := K.tw _ _ o y _ a1 (fun C c q => by
    rw [← w1_mv d⁻¹, gal_inv]
    refine x3 _ (isPlace_translate c _) fun r => q ?_
    have := w1_eq n r d
    rwa [h, ← translate_mul₂, mul_inv_cancel, w1_m1] at this) (K.cm _ o _ y.1 _ a1 y.2.1 a2)
  have β0 : β ≠ 0 := by
    rintro rfl
    exact a2.1 (by rw [w, zero_smul, add_zero]; exact w1_c o _)
  replace w := congrArg D w
  rw [cD, map_add, D.map_algebraMap, zero_add, D.map_smul, Algebra.smul_def] at w
  choose π hπ using fun l => (s' _ (isPlace_translate (m l).1 d)).1 fun r => (s _ (m l).1).2 ⟨l, conjugate_refl⟩ ((w1_o1 d).1 (by rw [w, map_mul, r, w1_c1 (isPlace_translate (m l).1 d) β0, one_mul]))
  let σ : Equiv.Perm _ := .ofBijective π (Finite.injective_iff_bijective.1 fun a b r => ij _ _ (by
    have k := hπ b
    rw [← r] at k
    have := w1_eq n (w1_tr (conjugate_symm (hπ a)) k) d⁻¹
    rwa [translate_inv_translate₂, translate_inv_translate₂] at this))
  have it (r : ℕ) (l) : PlaceRelationOverLayer T U (P ((σ ^ r) l)) (mv T (d ^ r) (P l)) := by
    induction r with
    | zero => rw [pow_zero, pow_zero, w1_m1]; exact conjugate_refl
    | succ r ih => rw [pow_succ', pow_succ', translate_mul₂]; exact w1_tr (hπ _) (w1_eq n ih d)
  obtain ⟨r, hr⟩ := Y.pro U
  obtain ⟨l, q⟩ := Equiv.Perm.exists_fixed_point_of_prime (α := Option (Fin 3)) (p := p) (n := r) (σ := σ) (fun q => Y.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 2) (by simpa using q))))
    (Equiv.ext fun l => ij _ _ (w1_tr (it _ l) (conjugate_symm ⟨_, hr ▸ U.toSubgroup.pow_index_mem d, rfl⟩)))
  exact ij _ _ ⟨d, fr _ d (m l).1 ((show π l = l from q) ▸ hπ l :), h⟩
theorem w1_holds : W.W1 := by
  classical
  intro p _ Y T t t' O ⟨g, _, _, _, hK⟩ o
  obtain ⟨D, cD, kit⟩ := w1_der g
  let I := {U : OpenSubgroup Y.Q // t.ker ⊓ t'.ker ≤ U}
  have nm (U : I) : U.1.toSubgroup.Normal := ⟨fun a m b => by
    simpa using mul_mem (U.2 (show b * a * b⁻¹ * a⁻¹ ∈ _ from ⟨by simp, by simp⟩)) m⟩
  have st (U : I) (A d) (a : IsPlaceTrivialOnConstants (Qb p) A) (h : mv T d A = A) : d ∈ U.1 := U.2 (hK.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨A, a, h⟩)))
  have fr (U : I) (A d) (a : IsPlaceTrivialOnConstants (Qb p) A) : PlaceRelationOverLayer T U.1 A (mv T d A) → d ∈ U.1 := fun ⟨u, m, h⟩ => (mul_mem_cancel_left (inv_mem m)).1 (st U A _ a (by rw [translate_mul₂, ← h, translate_inv_translate₂]))
  have K (U : I) : w1K T D U.1 := kit _ (ProPGrothendieck.CurveTowers.A.P.genus_one_of_unramified g _ (nm U) fun A d a h => st U A d a (ValuationSubring.ext _ _ ((T.af d).surjective.forall.2 fun x => (w1_mv d x).trans (h x).symm)))
  choose e P z M using fun U => (K U).md O o
  have dn (U U' : I) (l : U'.1 ≤ U.1) {C} := w1_dn (C := C) l (nm U') (fr U' O · o) (K U) (K U') (M U) (M U')
  have pl (U j) := ((M U).2.2.2.2.2.2 j).1
  have ch (U) := ((M U).2.2.2.2.2.2 none).2.2
  let τ : I := ⟨⊤, le_top⟩
  have : Nonempty I := ⟨τ⟩
  have ex (i) : ∃ d, ∀ U, (mv T d (P τ i)).valuation (D (z U none)) ≠ 1 := by
    have cl (U) : IsClosed {d | (mv T d (P τ i)).valuation (D (z U none)) ≠ 1} := by
      have := ((isLocallyConstant_orbit_map₂ T.lin.2 (D (z U none))).comp_continuous continuous_inv) {a | (P τ i).valuation a = 1}
      convert this.isClosed_compl using 1
      ext d
      exact not_congr ((w1_o1 d⁻¹).symm.trans (by rw [translate_inv_translate₂]; rfl))
    refine Set.nonempty_iInter.1 (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (fun U V => ⟨⟨U.1 ⊓ V.1, le_inf U.2 V.2⟩, fun d => dn _ _ inf_le_left (isPlace_translate (pl _ _) d), fun d => dn _ _ inf_le_right (isPlace_translate (pl _ _) d)⟩) (fun U => ?_) (fun U => (cl U).isCompact) cl)
    have a (j) := (ch U _ (pl U j)).2 ⟨j, conjugate_refl⟩
    choose ρ h using fun j => (ch τ _ (pl U j)).1 (dn τ U le_top (pl U j) (a j))
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective (f := ρ)).1 (fun a b r => w1_inj cD (nm U) (fr U) (K U) (M U) (w1_tr (conjugate_symm (h a)) (r ▸ h b))) i
    obtain ⟨d, -, k⟩ := h j
    exact ⟨d, show _ ≠ _ from k ▸ a j⟩
  choose d hd using ex
  let E (i : Fin 3) := mv T (d (some i)) (P τ (some i))
  have pE (i) : IsPlaceTrivialOnConstants (Qb p) (E i) := isPlace_translate (pl _ _) _
  have cE (i) : PlaceRelationOverLayer T ⊤ (P τ (some i)) (E i) := ⟨_, trivial, rfl⟩
  have nE (U : Subgroup Y.Q) (i) : ¬ PlaceRelationOverLayer T U O (E i) := fun h => Option.some_ne_none i ((M τ).2.2.2.2.1 _ _ (by rw [(M τ).2.1]; exact w1_tr (cE i) (conjugate_symm (conjugate_mono le_top h))))
  have lv (U : Subgroup Y.Q) (a : IsOpen (U : Set Y.Q)) (b : t.ker ⊓ t'.ker ≤ U) : ∃ x, adjoin (Qb p) {x, D x / 2} = fx (Qb p) T.af U ∧ x ∉ O ∧ (∀ C, IsPlaceTrivialOnConstants (Qb p) C → ¬ PlaceRelationOverLayer T U O C → x ∈ C) ∧
      ∃ c : Fin 3 → Qb p, c 0 = 0 ∧ Function.Injective c ∧ (D x / 2) ^ 2 = ∏ i, (x - algebraMap _ _ (c i)) ∧ ∀ i, (E i).valuation (x - algebraMap _ _ (c i)) < 1 := by
    let V : I := ⟨⟨U, a⟩, b⟩
    obtain ⟨m1, m2, m3, m4, -, m6, m7⟩ := M V
    obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := m7 none
    rw [m2] at x2 x3
    have : ∀ i, ∃ j, PlaceRelationOverLayer T U (P V (some j)) (E i) := fun i => by
      obtain ⟨_ | j, h⟩ := (ch V _ (pE i)).1 (hd _ V)
      exacts [(nE U i (m2 ▸ h)).elim, ⟨j, h⟩]
    choose s hs using this
    have is : Function.Injective s := fun i j r => Option.some_injective _ ((M τ).2.2.2.2.1 _ _ (w1_tr (cE i) (w1_tr (conjugate_mono le_top (w1_tr (conjugate_symm (hs i)) (r ▸ hs j))) (conjugate_symm (cE j)))))
    refine ⟨z V none - algebraMap _ _ (e V (s 0)), ?_, fun h => x2.1 (by simpa using add_mem h (w1_c o (e V (s 0)))), fun C c h => sub_mem (x3 C c h) (w1_c c _),
      fun i => e V (s i) - e V (s 0), sub_self _, sub_left_injective.comp (m1.comp is), ?_, fun i => ?_⟩ <;> simp only [map_sub, D.map_algebraMap, sub_zero, sub_sub_sub_cancel_right]
    · refine Eq.trans (le_antisymm (adjoin_le_iff.2 (Set.pair_subset (sub_mem (subset_adjoin _ _ (.inl rfl)) (IntermediateField.algebraMap_mem _ _)) (subset_adjoin _ _ (.inr rfl))))
        (adjoin_le_iff.2 (Set.pair_subset ?_ (subset_adjoin _ _ (.inr rfl))))) m4
      exact (sub_add_cancel (z V none) _) ▸ add_mem (subset_adjoin _ _ (.inl (by simp))) (IntermediateField.algebraMap_mem _ (e V (s 0)))
    · exact m3.trans ((Finite.injective_iff_bijective.1 is).prod_comp _).symm
    · obtain ⟨u, m, h⟩ := hs i
      have := (valuation_translate_lt_one_iff u).2 (m6 (s i))
      rwa [(tower_mem_fixedField_iff T _ _).1 (sub_mem x1 (IntermediateField.algebraMap_mem _ _)) u m, h] at this
  choose! x hx using lv
  let ev (a : T.KK) (C : ValuationSubring T.KK) : Qb p := Classical.epsilon fun c => C.valuation (a - algebraMap _ _ c) < 1
  have he (a C) (h : ∃ c : Qb p, ValuationSubring.valuation C (a - algebraMap _ _ c) < 1) : C.valuation (a - algebraMap _ _ (ev a C)) < 1 := Classical.epsilon_spec h
  refine ⟨⟨D, O, E, x, fun U => ev (x U), fun U => ev (D (x U) / 2)⟩, rfl, o, cD, fun U b => ?_⟩
  obtain ⟨h1, h2, h3, c, c0, c1, c2, c3⟩ := hx U U.isOpen b
  have u (i) : ev (x U) (E i) = c i := place_value_unique (pE i) (he _ _ ⟨_, c3 i⟩) (c3 i)
  refine ⟨h1, ?_, h2, (u 0).trans c0, fun i => ⟨pE i, nE _ i⟩, fun C a n => ?_⟩
  · change V.LiesOnCubicCurve (Cubic.map _ ⟨1, -ev _ _ - ev _ _, ev _ _ * ev _ _, 0⟩) (x U) (D (x U) / 2)
    rw [u, u]
    refine ⟨map_one _, ?_, ?_⟩
    · have n (i j) (h : i ≠ j) : algebraMap _ T.KK (c i) - algebraMap _ _ (c j) ≠ 0 := sub_ne_zero.2 ((algebraMap _ T.KK).injective.ne (c1.ne h))
      convert pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (n 1 0 (by decide)) (n 2 0 (by decide))) (n 1 2 (by decide))) using 1
      simp only [Cubic.discr, Cubic.map, c0, map_one, map_sub, map_neg, map_mul, map_zero]; ring
    · rw [c2, Fin.prod_univ_three, c0]
      simp [Cubic.toPoly, Cubic.map]; ring
  · have r := (K ⟨U, b⟩).r C a _ (h1.le (subset_adjoin _ _ (.inl rfl))) (h3 C a n)
    refine ⟨he _ _ r.2, he _ _ ((K ⟨U, b⟩).r C a _ (h1.le (subset_adjoin _ _ (.inr rfl))) ?_).2⟩
    simpa only [div_eq_mul_inv, map_inv₀, map_ofNat] using mul_mem r.1 (w1_c a 2⁻¹)
end ProPGrothendieck.CurveTowers.U
