import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.OrderZeroLeadingTerm

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf mkL mk_cl)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {R S n T : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
def nsT (c : R) (B : Matrix n n R) : Matrix n n R := B - (c * B.trace) • 1
theorem trace_tracelessPart_eq_zero {c : R} (e : c * Fintype.card n = 1) (B : Matrix n n R) : (nsT c B).trace = 0 := by
  simp only [nsT, trace_sub, trace_smul, trace_one, smul_eq_mul]; linear_combination -B.trace * e
theorem commutator_eq_tracelessPart_commutator (c : R) (B U : Matrix n n R) : B * U - U * B = nsT c B * U - U * nsT c B := by simp [nsT, mul_sub, sub_mul]
theorem tracelessPart_commutator (c : R) (B U : Matrix n n R) : nsT c (B * U - U * B) = nsT c B * nsT c U - nsT c U * nsT c B := by
  rw [← commutator_eq_tracelessPart_commutator, ← neg_sub (nsT c U * B), ← commutator_eq_tracelessPart_commutator, neg_sub, nsT, trace_sub, trace_mul_comm]; simp
theorem map_trace_prod_tracelessPart (φ : R →+* S) (c : R) (N : T → Matrix n n R) (l : List T) : φ (l.map fun w => nsT c (N w)).prod.trace = (l.map fun w => nsT (φ c) ((N w).map φ)).prod.trace := by
  rw [AddMonoidHom.map_trace φ, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  congr 3
  funext w; ext i j
  simp [nsT, one_apply, apply_ite φ, trace]
theorem trace_prod_tracelessPart_mul_eq {K G : Type} [CommRing K] [Algebra K R] [Group G] (A : Subalgebra K R) (τ : G →* (A ≃ₐ[K] A)) (N : G → T → Matrix n n R)
    (h : ∀ w i j ζ, ∃ h : N ζ w i j ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = N (η * ζ) w i j) (l : List T) (c : K) (F : G → R) (f : ∀ ζ, F ζ = (l.map fun w => nsT (algebraMap K R c) (N ζ w)).prod.trace)
    {ζ ζ'} (e : F ζ = F ζ') (η) : F (η * ζ) = F (η * ζ') := by
  let S : Subalgebra K (G → R) :=
    { carrier := {f | ∀ ζ, ∃ h : f ζ ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = f (η * ζ)}
      mul_mem' := fun a b ζ => let ⟨u, a⟩ := a ζ; let ⟨v, b⟩ := b ζ; ⟨mul_mem u v, fun η => (congrArg Subtype.val (map_mul (τ η) ⟨_, u⟩ ⟨_, v⟩)).trans (congrArg₂ (· * ·) (a η) (b η))⟩
      add_mem' := fun a b ζ => let ⟨u, a⟩ := a ζ; let ⟨v, b⟩ := b ζ; ⟨add_mem u v, fun η => (congrArg Subtype.val (map_add (τ η) ⟨_, u⟩ ⟨_, v⟩)).trans (congrArg₂ (· + ·) (a η) (b η))⟩
      algebraMap_mem' := fun r ζ => ⟨A.algebraMap_mem r, fun η => congrArg Subtype.val ((τ η).commutes r)⟩ }
  let P (w : T) : Matrix n n S := of fun i j => ⟨fun ζ => N ζ w i j, h w i j⟩
  have m : F ∈ S := (funext fun ζ => (map_trace_prod_tracelessPart ((Pi.evalRingHom _ ζ).comp S.val.toRingHom) (algebraMap K S c) P l).trans (f ζ).symm : Subtype.val _ = F) ▸ Subtype.property _
  obtain ⟨u, a⟩ := m ζ
  obtain ⟨v, b⟩ := m ζ'
  rw [← a, ← b]
  simp only [e]
end
theorem sum_diag_eq_zero_of_mem_sp {F : Type} [Field F] [CharZero F] {g : ℕ} {o : Fin g} {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (a : A ∈ LieAlgebra.Symplectic.sp (Fin g) F) (b : SurfaceGroupOuterActions.A.IsSupportedOffHandle o A) :
    ∑ i : {i : Fin g ⊕ Fin g // i.elim id id ≠ o}, A i i = 0 := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at a
  have := congrArg (fun B => (B * J (Fin g) F).trace) (show Aᵀ * J (Fin g) F = J (Fin g) F * (-A) from a)
  rw [trace_mul_cycle (J _ _), mul_assoc, J_squared] at this
  have t : A.trace = 0 := by simp at this; linear_combination (-2⁻¹ : F) * this
  rw [← t, ← Finset.sum_subtype (Finset.univ.filter fun i : Fin g ⊕ Fin g => i.elim id id ≠ o) (by simp) fun i => A i i]
  exact Finset.sum_filter_of_ne fun i _ u => (b i i u).1
variable {p : ℕ} [Fact p.Prime] {Y : Fr p} {M : OnePunctureFrame Y} {o : Fin M.C.g} (L : CharacterLine M o)
theorem wordCocycleMatrix_commutator_normalises (an : LogarithmConvergenceBounds₂) (k0 : K0) (s2 : ∀ (w : WordCombination Y) f, HasGeometricDecay f → ev w f M.x = 0) {w u : WordCombination Y} (t : ∀ l, isContinuousAdditiveFunction l → (∀ i ≠ .inl o, l (M.z i) = 0) → ev w l = 0) (mu : u ∈ L.W) :
    ∃ v ∈ L.W, ∀ ε, wordCocycleMatrix (L.c ε) v = wordCocycleMatrix (L.c ε) w * wordCocycleMatrix (L.c ε) u - wordCocycleMatrix (L.c ε) u * wordCocycleMatrix (L.c ε) w := by
  obtain ⟨-, -, g, -, br, -⟩ := k0 p Y
  obtain ⟨v, e⟩ := br w u
  have c1 : ∀ y, L.ch 1 y 0 = 1 := fun y => (pow_one _).symm.trans (constantCoeff_seriesCharacter_pow_eq_one L 1 1 (by simp) y)
  refine ⟨v, fun ε f h1 h2 => ?_, fun ε => wordCocycleMatrix_bracket an (isLocallyConstant_constantCoeff_character₂ L ε) (fun I => (L.con ε I).1) (seriesCharacter_generator_values L ε).2 (line_character_generator_ne_one L ε) (line_cocycle_dual_generators L ε) g s2 (coeffwise_operator_character_eq_zero L ε an (g w) t)
    (coeffwise_operator_character_eq_zero L ε an (g u) fun f h _ => mu 1 f h.1 fun x y => (h.2 x y).trans (by rw [c1, one_mul])) e⟩
  obtain ⟨-, a, b⟩ := twisted_cocycle_decay_and_operator an (isLocallyConstant_constantCoeff_character₂ L ε) h1 h2
  rw [e f a, mu ε f h1 h2, mu ε _ (b _ (g _)).1 (b _ (g _)).2, sub_zero]
  simpa using ((g w).2.2.1 f a).1 0
theorem exists_action_wordCocycleMatrix_twist (tl : CentreChange) : ∃ (A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧) (τ : rootsOfUnity p ℂ_[p] →* (A ≃ₐ[ℂ_[p]] A)), ∀ w i j ζ, ∃ h : wordCocycleMatrix (L.c ζ) w i j ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = wordCocycleMatrix (L.c (η * ζ)) w i j := by
  obtain ⟨A, τ, h⟩ := tl p Y M o L
  refine ⟨A, τ, fun w i j => ?_⟩
  have := (h (fun f => ∀ ζ, ∃ h : f ζ ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = f (η * ζ)) (fun _ => .rfl) (M.z i.1) w).2.1 (nsι j)
  dsimp only [wordCocycleMatrix, of_apply] at this ⊢
  exact this
theorem trace_prod_constantCoeff_eq_inv_mul (tl : CentreChange) {T : Type} (q : List T) (π : T → WordCombination Y) (c : ℂ_[p]) {ζ ζ'}
    (t : (q.map fun x => nsT (C c) (wordCocycleMatrix (L.c ζ) (π x))).prod.trace = (q.map fun x => nsT (C c) (wordCocycleMatrix (L.c ζ') (π x))).prod.trace) :
    (q.map fun x => nsT c ((wordCocycleMatrix (L.c 1) (π x)).map constantCoeff)).prod.trace = (q.map fun x => nsT c ((wordCocycleMatrix (L.c (ζ⁻¹ * ζ')) (π x)).map constantCoeff)).prod.trace := by
  obtain ⟨A, τ, h⟩ := exists_action_wordCocycleMatrix_twist L tl
  have t1 := trace_prod_tracelessPart_mul_eq A τ (fun ε x => wordCocycleMatrix (L.c ε) (π x)) (fun x => h (π x)) q c
  rw [show algebraMap ℂ_[p] ℂ_[p]⟦X⟧ c = C c from rfl] at t1
  have t2 := congrArg constantCoeff (t1 _ (fun _ => rfl) (ζ := ζ) (ζ' := ζ') t ζ⁻¹)
  rwa [inv_mul_cancel, map_trace_prod_tracelessPart, map_trace_prod_tracelessPart, constantCoeff_C] at t2
theorem tracelessPart_of_equalTraceGraph : LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → LeadingTermCalculusVariant → CentreChange → NoModuleWithStandardTraces → NoIntertwinersOfSpanning := by
  intro an k0 _ sk tl nm p _ Y M o L ir ζ ζ' Z ne z
  obtain ⟨-, -, g, -, br, -, -, -, li⟩ := k0 p Y
  obtain ⟨-, s1, -, -, -, s2⟩ := sk p Y M
  obtain ⟨i1, i2⟩ := matrixBrackets_index_injective M o
  have i3 : ∀ j : M.J o, j ≠ ⟨.inr o, by simp⟩ ↔ j.1 ≠ .inr o := fun j => Subtype.ext_iff.not
  obtain ⟨z0, sp, zz⟩ := submatrix_intertwines_and_adjoin i1 i2 L.W (L.A ζ) (L.A ζ') (fun w m k => ⟨(ir ζ).1 w m _ k rfl, (ir ζ').1 w m _ k rfl⟩)
    (fun B b => (ir ζ).2 B fun l k e => (Subtype.ext e : l = ⟨_, _⟩) ▸ b k) Z fun w m l k u => z w m l k ((i3 k).1 u)
  intro l k u
  by_contra nz
  obtain ⟨k, rfl⟩ := (i2 k).1 ((i3 k).2 u)
  obtain ⟨l, rfl⟩ := (i2 l).1 fun e => nz (e ▸ z0 _ ((i3 _).2 u))
  have : Nonempty (nsV M o) := ⟨k⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ_[p], c * Fintype.card (nsV M o) = 1 := ⟨_, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)⟩
  have : CharZero (PS p Unit) := algebraRat.charZero _
  have c1 : ∀ y, constantCoeff (L.ch 1 y : ℂ_[p]⟦X⟧) = 1 := fun y => by simpa using constantCoeff_seriesCharacter_pow_eq_one L 1 1 (by simp) y
  have cz : ∀ η j x y, constantCoeff (L.c η j (x * y) : ℂ_[p]⟦X⟧) = constantCoeff (L.c η j x : ℂ_[p]⟦X⟧) + constantCoeff (L.ch η x : ℂ_[p]⟦X⟧) * constantCoeff (L.c η j y : ℂ_[p]⟦X⟧) :=
    fun η j x y => by rw [L.cocycleIdentity₂, map_add, map_mul]
  obtain ⟨η, hη⟩ : ∃ η, η = ζ⁻¹ * ζ' := ⟨_, rfl⟩
  have b0 : ∀ w, (wordCocycleMatrix (L.c η) w).map constantCoeff = (wordCocycleMatrix (fun j y => C (constantCoeff (L.c η j y : ℂ_[p]⟦X⟧))) w).map constantCoeff := fun w => Matrix.ext fun i j => by
    simp only [map_apply, wordCocycleMatrix, of_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_cf_apply, coeff_zero_C]
  refine nm p M.C.g o {x : WordCombination Y × Matrix M.C.I M.C.I ℚ_[p] // x.2 ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p] ∧ ∀ f, isContinuousAdditiveFunction f → ∀ i, ev x.1 f (M.z i) = ∑ k, x.2 i k • f (M.z k)}
    (·.1.2) (fun x => nsT c ((wordCocycleMatrix (L.c η) x.1.1).map constantCoeff)) (Fin.nontrivial_iff_two_le.1 ⟨_, _, k.2⟩)
    (Set.ext fun A => ⟨fun ⟨x, e⟩ => e ▸ x.2.1, fun a => let ⟨⟨w, s⟩, _⟩ := s1 A a (fun i => ∑ k, A (M.e.symm i) k • M.ι k) (by simp); ⟨⟨(w, A), a, fun f h => ev_additive_order_zero_eq_sum A s h⟩, rfl⟩⟩)
    (fun ⟨(w, A), a, b⟩ ⟨(w', A'), a', b'⟩ r => ⟨⟨⟨(w + r • w', A + r • A'), add_mem a (SMulMemClass.smul_mem r a'), fun f h i => ?_⟩, rfl, ?_⟩, ?_⟩) fun q m => ?_
  · simp only [li, Pi.add_apply, Pi.smul_apply, b f h, b' f h, Matrix.add_apply, Matrix.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib, Finset.smul_sum]
  · have : (wordCocycleMatrix (L.c η) (w + r • w')).map constantCoeff = (wordCocycleMatrix (L.c η) w).map constantCoeff + r • (wordCocycleMatrix (L.c η) w').map constantCoeff := Matrix.ext fun i j => congrFun (li w w' r _) _
    simp only [this, nsT, trace_add, trace_smul, mul_add, add_smul, smul_sub, mul_smul_comm, smul_assoc]
    abel
  · obtain ⟨v, e⟩ := br w w'
    refine ⟨⟨(v, ⁅A, A'⁆), LieSubalgebra.lie_mem _ a a', fun f h i => ?_⟩, rfl, ?_⟩
    · have u := isContinuousAdditiveFunction_map an h
      simp only [e f u.1, Pi.sub_apply, b _ (u.2 _ (g w')), b' _ (u.2 _ (g w)), b f h, b' f h, LieRing.of_associative_ring_bracket, Matrix.sub_apply, mul_apply, sub_smul,
        Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
      congr 1 <;> exact Finset.sum_comm
    · obtain ⟨a1, a2, a3⟩ := constantCoeffCharacter_spec an (isLocallyConstant_constantCoeff_character₂ L η)
      have := wordCocycleMatrix_bracket an a1 a2 (M := M) (o := o) (fun i n => by rw [constantCoeffCharacter_apply, (seriesCharacter_generator_values L η).2 i n]; simp) (fun e => ne (inv_mul_eq_one.1 (hη ▸ Subtype.ext (Units.ext (by
          rw [constantCoeffCharacter_apply, (seriesCharacter_generator_values L η).1] at e; simpa using congrArg constantCoeff e))))) (c := fun j y => C (constantCoeff (L.c η j y : ℂ_[p]⟦X⟧)))
        (fun j => ⟨(twisted_cocycle_decay_and_operator an (isLocallyConstant_constantCoeff_character₂ L η) ((L.con η 0).2 j) (cz η j)).1, fun i => by rw [(L.val η i).2]; split_ifs <;> simp⟩) g s2 (a3 _ (g w)) (a3 _ (g w')) e
      simp only [b0, this, LieRing.of_associative_ring_bracket, ← tracelessPart_commutator, ← RingHom.mapMatrix_apply, map_sub, map_mul]
  · have t := trace_prod_normalisers_eq_of_intertwiner L.W (fun w => wordCocycleMatrix (L.c ζ) w) (fun w => wordCocycleMatrix (L.c ζ') w) sp _ (fun e => nz (congrFun₂ e l k)) zz (fun x => nsT (C c) (wordCocycleMatrix (L.c ζ) x.1.1)) (fun x => nsT (C c) (wordCocycleMatrix (L.c ζ') x.1.1)) q fun x mx => by
      have hc' : C c * (Fintype.card (nsV M o) : ℂ_[p]⟦X⟧) = 1 := by rw [← map_natCast (C (R := ℂ_[p])), ← map_mul, hc, map_one]
      refine ⟨trace_tracelessPart_eq_zero hc' _, trace_tracelessPart_eq_zero hc' _, fun u mu => ?_⟩
      obtain ⟨v, mv, r⟩ := wordCocycleMatrix_commutator_normalises L an k0 s2 (w := x.1.1) (fun f h y => isContinuousAdditiveFunction_eq_zero M ((isContinuousAdditiveFunction_map an h).2 _ (g _)) fun i => (x.2.2 f h i).trans (Finset.sum_eq_zero fun j _ => by
        obtain rfl | n := eq_or_ne j (.inl o)
        · rw [show x.1.2 i (.inl o) = 0 from not_not.1 fun s => (m x mx i _ s).2 rfl, zero_smul]
        · rw [y j n, smul_zero])) mu
      exact ⟨v, mv, (r ζ).trans (commutator_eq_tracelessPart_commutator (C c) _ _), (r ζ').trans (commutator_eq_tracelessPart_commutator (C c) _ _)⟩
    have t1 := trace_prod_constantCoeff_eq_inv_mul L tl q (fun x => x.1.1) c (ζ := ζ) (ζ' := ζ')
    have t2 := t1 t
    rw [← hη] at t2
    rw [← t2]
    refine congrArg trace (congrArg List.prod (List.map_congr_left fun x mx => ?_))
    have : (wordCocycleMatrix (L.c 1) x.1.1).map constantCoeff = (bc x.1.2).submatrix Subtype.val Subtype.val := Matrix.ext fun i j => by
      refine (x.2.2 (fun y => constantCoeff (L.c 1 (nsι j) y : ℂ_[p]⟦X⟧)) ⟨(L.con 1 0).2 _, fun x y => by simp only [cz, c1, one_mul]⟩ i.1).trans ?_
      simp only [fun i => (L.val 1 i).2, apply_ite constantCoeff, map_one, map_zero, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact (Algebra.algebraMap_eq_smul_one _).symm
    rw [this, nsT, show ((bc x.1.2).submatrix Subtype.val (Subtype.val : nsV M o → _)).trace = 0 from
      (map_sum (algebraMap ℚ_[p] ℂ_[p]) (fun i : nsV M o => x.1.2 i i) _).symm.trans (by rw [sum_diag_eq_zero_of_mem_sp x.2.1 (m x mx), map_zero])]
    simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
