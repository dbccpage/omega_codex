import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.GenericPoints
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ} {v : WildPrime D.K} {j : Fin n} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}
open LocalRingUniversalProperty

section
variable (O v j)
def XX (g : Dec v.1) : 𝒰 O D.K n := ((uS O D.K n).c v g).y (ea v j) (ec v j)
def DD (g : Dec v.1) : 𝒰 O D.K n := (uS O D.K n).δ v g (ea v j) - (uS O D.K n).δ v g (ec v j)
end

theorem isCNL_quotient [IsCNL B] (I : Ideal B) [Nontrivial (B ⧸ I)] : IsCNL (B ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) mk_surjective
theorem lin_bas (x : Fin (v.1.place.locDeg D.K.G + 1) → B) (i) : lin O x ((bas v).g i) = x i := by simp [lin, (bas v).dual]

theorem dd_mem_of_extra_le (l : extra v j (uS O D.K n).toLoc ≤ 𝔭) (g) : DD O v j g ∈ 𝔭 := by
  have := l (Ideal.subset_span ⟨g, .inl rfl⟩)
  rcases edge v j with h | h <;> simp only [DD, h]
  exacts [this, by simpa only [neg_sub] using 𝔭.neg_mem this]

theorem exists_rep [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] {𝔠 : Cond D.K} (l : 𝔠.all O n S ≤ RingHom.ker f) (v : WildPrime D.K) :
    ∃ (ρ : Dec v.1 →* Mat n B) (χ : Fin (n + 1) → Dec v.1 →* B), (∀ g, ρ g = ((uS O D.K n).c v g).y.map f) ∧ (∀ i k, IsCont B (ρ · i k)) ∧
      (∀ i g, f ((uS O D.K n).δ v g i) = χ i g) ∧ ∀ i, IsCont B (χ i) :=
  ⟨⟨⟨fun g => ((uL O D.K n).c v g).y.map (f.comp (toLoc O D.K n)), FlaggedLoci.y_one (loc_of l) v⟩, FlaggedLoci.y_mul (loc_of l) v⟩, FlaggedLoci.chr (loc_of l) v,
    fun g => Matrix.ext fun i k => congrArg f (FlaggedLoci.toLoc_y v g i k), FlaggedLoci.y_cont (loc_of l) v, by simp [FlaggedLoci.chr_apply], FlaggedLoci.chr_cont _ v⟩

theorem omul_diagonal_single (t : Fin n → B) (d a c x) : triangularAlgebraMul t (.diagonal d) (.single a c x) = .single a c (d a * x) := by
  ext i k; rw [orderMul_apply, Fintype.sum_eq_single i fun m h => by simp [h.symm]]; simp +contextual [Matrix.single_apply]
theorem omul_single_diagonal (t : Fin n → B) (d a c x) : triangularAlgebraMul t (.single a c x) (.diagonal d) = .single a c (x * d c) := by
  ext i k; rw [orderMul_apply, Fintype.sum_eq_single k fun m h => by simp [h]]; simp +contextual [Matrix.single_apply]
theorem omul_single_single (t : Fin n → B) (a c a' c' x y) : triangularAlgebraMul t (.single a c x) (.single a' c' y) = .single a c' (if a' = c then cst t a c c' * x * y else 0) := by
  ext i k; rw [orderMul_apply, Fintype.sum_eq_single c fun m h => by simp [h.symm]]
  by_cases h : a = i <;> by_cases h' : c' = k <;> simp [Matrix.single_apply, h, h']
theorem cst_edge (t : Fin n → B) : cst t (ea v j) (ec v j) (ea v j) = t j ∧ cst t (ec v j) (ea v j) (ec v j) = t j := by
  rcases edge v j with h | h <;> simp only [h, cst, Fin.val_succ, Fin.val_castSucc] <;> constructor <;>
    rw [Fintype.prod_eq_single j fun m h => if_neg (by omega), if_pos (by omega)]

theorem edge_frame [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (l : (cnd W (NonCollisionIndices v j)).all O n S ≤ RingHom.ker f) (ht : ∀ j x, f ((uS O D.K n).t j) * x = 0 → x = 0)
    (π : CharacterOrdering D n) (hπ : ∀ u ≠ v, π u = 1) (hW : ∀ v (i : Fin (n + 1)), W' v i = W v (π v i)) {ζ : B} (m : ζ ∈ maximalIdeal B) (a c) (s : B) (hs : j.1 ∈ Z v → s = 0)
    (e : ∀ g, triangularAlgebraMul (f ∘ (uS O D.K n).t) (em v j (fun i => f ((uS O D.K n).δ v g i)) (f (XX O v j g))) (1 + .single a c ζ) =
      triangularAlgebraMul (f ∘ (uS O D.K n).t) (1 + .single a c ζ) (em v j (fun i => f ((uS O D.K n).δ v g (π v i))) (s * f (XX O v j g)))) :
    ∃ f' : 𝒰 O D.K n →ₐ[O] B, (cnd W' Z).all O n S ≤ RingHom.ker f' ∧ (∀ r, ζ ∣ f r - f' r) ∧ (∀ r, f' (data O _ n r) = f (data O _ n (permuteCharacters O π r))) ∧
      ∀ g, f' (XX O v j g) = s * f (XX O v j g) := by
  have z {u} (h : u ≠ v) (g) : f (((uS O D.K n).c u g).y (ea v j) (ec v j)) = 0 := (sat_of l).cut _ _ _ _ ((across_edge v j).2 fun k => h k.1)
  obtain ⟨f', a, b, c, d⟩ := exists_frame (Z' := Z) f l ht π (fun u g => em v j (fun i => f ((uS O D.K n).δ u g (π u i))) (s * f (((uS O D.K n).c u g).y (ea v j) (ec v j))))
    ((Ideal.span_singleton_le_iff_mem _).2 m) (fun u => by
      simp only [(sat_of l).eq_em (v := v) (j := j) fun _ => le_rfl]
      rcases eq_or_ne u v with rfl | h
      · exact ⟨_, fun i k => by rw [Matrix.single_apply]; split_ifs; exacts [Ideal.mem_span_singleton_self ζ, zero_mem _], e⟩
      · exact ⟨0, fun _ _ => zero_mem _, fun g => by simp [z h, hπ u h]⟩)
    (fun u g => em_tri fun h => by rw [z h, mul_zero]) (fun _ _ _ => em_diag) hW fun u g i k => em_cut fun m =>
      if h : u = v then by rw [hs (h ▸ m), zero_mul] else by rw [z h, mul_zero]
  exact ⟨f', a, fun r => Ideal.mem_span_singleton.1 (b r), c, fun g => (d ..).trans em_edge⟩

section
variable [IsRegularLocalRing R] {φ : 𝒰 O D.K n →+* R} (G : IsGerm ((cnd W (NonCollisionIndices v j)).all O n S) 𝔭 φ)
include G

theorem exists_line : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : 𝒰 O D.K n →ₐ[O] B) (_ : IsLocalHom f) (θ : B →+* PowerSeries R) (ζ : B),
    (cnd W (NonCollisionIndices v j)).all O n S ≤ RingHom.ker f ∧ (∀ r, θ (f r) = .C (φ r)) ∧ θ ζ = .X := by
  have := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (J := (cnd W (NonCollisionIndices v j)).all O n S) le_sup_left G.le G.prime
  obtain ⟨A, _, _, _, f, L, s, k⟩ := exists_quot ((cnd W (NonCollisionIndices v j)).all O n S)
  obtain ⟨θ, h⟩ := exists_lift s φ fun r m => G.zero (k.le m)
  obtain ⟨c, e⟩ : ∃ c : 𝒰 O D.K n →ₐ[O] PowerSeries A, ∀ r, c r = .C (f r) := ⟨(IsScalarTower.toAlgHom O A _).comp f, fun _ => rfl⟩
  exact ⟨PowerSeries A, _, _, ({} : IsCNL (MvPowerSeries Unit A)), c, ⟨fun r u => L.1 r (by simpa [e] using u.map PowerSeries.constantCoeff)⟩, PowerSeries.map θ, .X,
    fun r m => by simp [e, RingHom.mem_ker.1 (k.ge m)], by simp [e, h], by simp⟩

theorem mem_pencil_of_forall_points (x y : Dec v.1 → 𝒰 O D.K n) (r) (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (ζ : B),
    (cnd W (NonCollisionIndices v j)).all O n S ≤ RingHom.ker f → ζ ∈ maximalIdeal B → (∀ g, f (x g) + ζ * f (y g) = 0) → (∀ u ∉ 𝔭, ∀ b, f u * b = 0 → b = 0) →
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (θ : B →+* A), θ ζ ∈ maximalIdeal A → (∀ u ∉ 𝔭, ∀ b, ζ ∣ f u - b → IsUnit (θ b)) → θ (f r) = 0) :
    PowerSeries.C (φ r) ∈ pen (fun g => φ (x g)) fun g => φ (y g) := by
  by_cases top : pen (fun g => φ (x g)) (fun g => φ (y g)) = ⊤; · rw [top]; trivial
  obtain ⟨B, _, _, _, f, _, θ, ζ, l, e, z⟩ := exists_line G
  have := Ideal.Quotient.nontrivial_iff.2 top
  obtain ⟨A, _, _, π, _, hπ⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (π : PowerSeries R →+* A), IsLocalHom π ∧ ∀ a, π a = 0 ↔ a ∈ pen (fun g => φ (x g)) fun g => φ (y g) :=
    ⟨_ ⧸ pen (fun g => φ (x g)) fun g => φ (y g), _, .of_surjective' _ mk_surjective, Ideal.Quotient.mk _, .of_surjective _ mk_surjective, fun _ => eq_zero_iff_mem⟩
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top (π.comp θ))
  obtain ⟨B', _, _, _, q, _, θ', inj, h⟩ : ∃ (B' : Type) (_ : CommRing B') (_ : Algebra O B') (_ : IsCNL B') (q : B →ₐ[O] B') (_ : IsLocalHom q) (θ' : B' →+* A),
      Function.Injective θ' ∧ ∀ b, θ' (q b) = π (θ b) :=
    ⟨B ⧸ RingHom.ker (π.comp θ), _, _, isCNL_quotient _, mkₐ O _, FlaggedLoci.local_mk _, _, RingHom.kerLift_injective _, fun _ => rfl⟩
  have m : θ' (q ζ) ∈ maximalIdeal A := by rw [h, z]; exact map_nonunit π _ (ps_mem.2 (by simp))
  have un (u) (n : u ∉ 𝔭) : IsUnit (θ' (q.comp f u)) := by rw [AlgHom.comp_apply, h, e]; exact ((G.unit.2 n).map _).map _
  rw [← hπ, ← e, ← h]
  refine H B' (q.comp f) (q ζ) (fun r m => (congrArg q (l m)).trans (map_zero q)) (fun u => m (u.map θ')) (fun g => inj (by simpa [h, e, z] using (hπ _).2 (Ideal.subset_span ⟨g, rfl⟩)))
    (fun u n b k => inj ((un u n).mul_left_cancel (by rw [← map_mul, k]; simp))) A θ' m fun u n b d => by_contra fun k => ?_
  have := add_mem (Ideal.mem_of_dvd _ (map_dvd θ' d) m) (show θ' b ∈ maximalIdeal A from k)
  rw [← map_add, sub_add_cancel] at this
  exact this (un u n)

theorem flip (E : IsCol S W (fun _ => .univ) v j 𝔶 𝔭) {x y : Dec v.1 → 𝒰 O D.K n} (a b c d) (hx : ∀ g, x g = a * XX O v j g + b * DD O v j g)
    (hy : ∀ g, y g = c * XX O v j g + d * DD O v j g) (T : ∀ i, ∃ d ∈ Tan (mkₐ O 𝔭) ((cnd W (NonCollisionIndices v j)).all O n S), ∀ l, d (y ((bas v).g l)) = 0 ↔ i ≠ l) {r}
    (h : PowerSeries.C r ∈ pen (fun g => φ (x g)) fun g => φ (y g)) : PowerSeries.C r ∈ pen (fun g => φ (y g)) fun g => φ (x g) := by
  have := E.prime
  have m (a b g) : a * XX O v j g + b * DD O v j g ∈ 𝔭 := add_mem (𝔭.mul_mem_left _ (E.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.cut v g _ _ ((across_edge v j).2 trivial))))))
    (𝔭.mul_mem_left _ (dd_mem_of_extra_le E.ex g))
  refine Ideal.span_mono (Set.range_comp_subset_range (bas v).g _) (mem_pencil_swap (x := fun i => φ (x ((bas v).g i))) (fun i u => G.unit.1 u (by rw [hx]; exact m ..))
    (indep_of_tan (f := mkₐ O 𝔭) (fun _ => eq_zero_iff_mem) G (fun i => y ((bas v).g i)) (fun i => by rw [hy]; exact m ..) T) ?_)
  obtain ⟨B, _, _, _, f, _, θ, ζ, l, e, z⟩ := exists_line G
  obtain ⟨ρ, χ, hρ, cρ, hχ, cχ⟩ := exists_rep f l v
  have X (g) : f (XX O v j g) = ρ g (ea v j) (ec v j) := by rw [hρ]; rfl
  have co (a b) : IsCont B fun g => f (a * XX O v j g + b * DD O v j g) := by
    simp only [map_add, map_mul, X, DD, map_sub, hχ]; exact .add (.mul (.const _) (cρ _ _)) (.mul (.const _) ((cχ _).sub (cχ _)))
  have := span_cocycle_le_span_basis (bas v) (p_mem f) θ (fun m h => by simpa using (G.unit.2 (nat_notMem O E.char h)).map PowerSeries.C) (χ (ea v j)) (χ (ec v j)) (fun g => f (x g) + ζ * f (y g))
    (cχ _) (by simp only [hx, hy]; exact (co _ _).add (.mul (.const _) (co _ _))) (fun g h => by
      have := congr($(ρ.map_mul g h) (ea v j) (ec v j))
      simp only [hρ, (sat_of l).eq_em (v := v) (j := j) fun _ => le_rfl, em_mul, em_edge, hχ] at this
      simp only [hx, hy, XX, DD, map_add, map_mul, map_sub, hχ, this]; ring) fun g => by
      rw [← neg_sub, map_neg, neg_mem_iff, ← hχ, ← hχ, ← map_sub, e, ps_mem, PowerSeries.constantCoeff_C]; exact fun u => G.unit.1 u (dd_mem_of_extra_le E.ex g)
  simp only [map_add, map_mul, e, z] at this
  exact this h
end

namespace Ok
variable (K : Ok S W 𝔶) (st : v ∈ DistinguishedWildPrimes D ∧ (W v j = none ∨ W v (j + 1) = none))
include K st

theorem vanish {r} (hr : r ∈ hecke ((cnd W fun _ => .univ).locus 𝔶 S)) [IsLocalRing R] (θ : 𝒰 O D.K n →+* R) (z : ∀ r ∈ (cnd W (NonCollisionIndices v j)).all O n S, θ r = 0)
    (un : ∀ r ∉ col S W (fun _ => .univ) v j 𝔶, IsUnit (θ r)) {τ} (m : τ ∈ maximalIdeal R) (e : ∀ g, θ (DD O v j g) + τ * θ (XX O v j g) = 0) : θ (data O _ n r) = 0 := by
  have E := K.isCol st fun _ => Set.subset_univ _
  have N (Z) := (K.col_nice (Z' := Z) st (fun _ => Set.subset_univ _) fun _ => Set.subset_univ _).1
  obtain ⟨A, _, _, _, φ, G⟩ := exists_germ (K.U.regAt_all (K.a _) (K.U.nice_all (K.a _) (N (NonCollisionIndices v j))))
  obtain ⟨ψ, h⟩ := germ_lift G θ z un
  obtain ⟨u, H⟩ := exists_polynomial_annihilator_of_mem_pencil <| flip G E (x := XX O v j) (y := DD O v j) 1 0 0 1 (by simp) (by simp)
    (fun i => (K.tan_edge (N (NonCollisionIndices v j)) E.char st.2 i).imp fun d h => ⟨⟨h.1.1, fun r m => h.1.2 r ((K.U.nice (K.a _)).ge m)⟩, h.2⟩) <|
    mem_pencil_of_forall_points G _ _ (data O _ n r) fun B _ _ _ f _ ζ l m e reg A _ _ θ _ un => by
      obtain ⟨f', l', d, h, -⟩ := edge_frame (W' := W) (Z := fun _ => .univ) f l (fun j => reg _ (E.t j)) 1 (fun _ _ => rfl) (fun _ _ => rfl) m (ea v j) (ec v j) 0 (fun _ => rfl) fun g => by
        simp only [em, orderMul_add, add_orderMul, orderMul_one, one_orderMul, omul_diagonal_single, omul_single_diagonal, omul_single_single, if_neg (ea_ne_ec v j), eq_neg_of_add_eq_zero_left (e g), DD, map_sub, Pi.one_apply,
          Equiv.Perm.one_apply, add_assoc, ← Matrix.single_add]
        exact congrArg _ (congrArg _ (by ring))
      obtain ⟨u, n, m⟩ := (mem_sat E.prime).1 ((K.U.sat_eq (K.a _) (N _)).ge (Ideal.mem_comap.1 hr))
      exact (un u n _ (d u)).mul_right_eq_zero.1 (by simpa [h, perm_one] using congrArg θ (RingHom.mem_ker.1 (l' m)))
  have := H ψ τ (by simpa only [h] using e)
  rw [h, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul_X] at this
  exact (isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_left _ _ m)).mul_right_eq_zero.1 this

theorem le_col : hecke ((cnd W fun _ => .univ).locus 𝔶 S) ≤ hecke (col S W (NonCollisionIndices v j) v j 𝔶) := fun r hr => by
  have C := K.isCol st fun _ => le_rfl
  have := C.prime
  obtain ⟨k, _, θ, h⟩ : ∃ (k : Type) (_ : Field k) (π : 𝒰 O D.K n →+* k), ∀ f, π f = 0 ↔ f ∈ col S W (NonCollisionIndices v j) v j 𝔶 :=
    ⟨(col S W (NonCollisionIndices v j) v j 𝔶).ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  exact (h _).1 (K.vanish st hr θ (fun r m => (h r).2 (C.ge m)) (fun r n => Ne.isUnit fun z => n ((K.col_nice st (fun _ => le_rfl) fun _ => le_rfl).2 ((h r).1 z)))
    (zero_mem _) fun g => by simpa [h] using dd_mem_of_extra_le C.ex g)

theorem step (K' : Ok S W' 𝔶) (nx : AdjacentCollision W W' v j) {r} (hr : r ∈ hecke ((cnd W' fun _ => .univ).locus 𝔶 S)) :
    permuteCharacters O (.step v j) r ∈ hecke ((cnd W fun _ => .univ).locus 𝔶 S) := by
  have E := K.isCol st fun _ => Set.subset_univ _
  have N (Z) := (K.col_nice (Z' := Z) st (fun _ => Set.subset_univ _) fun _ => Set.subset_univ _).1
  have le := nx.symm.col_le (S := S) (𝔶 := 𝔶) (Z := fun _ => .univ)
  generalize col S W (fun _ => .univ) v j 𝔶 = 𝔭 at E N le
  obtain ⟨A, _, _, _, φ, G⟩ := exists_germ (K.U.regAt_all (K.a _) (K.U.nice_all (K.a _) (N (NonCollisionIndices v j))))
  have sw : (CharacterOrdering.step v j : CharacterOrdering D n) v = Equiv.swap (ea v j) (ec v j) := by rcases edge v j with h | h <;> simp only [h, step_self, Equiv.swap_comm]
  have Q := K.U.nice (K.a fun _ => .univ)
  rw [Ideal.mem_comap, ← G.mem_prime Q.prime ((all_mono fun _ => Set.subset_univ _).trans Q.ge) (N _).ge, ← PowerSeries.constantCoeff_C (φ _), ← Ideal.mem_comap]
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun g => ?_) <| flip G E (x := DD O v j) (y := fun g => (uS O D.K n).t j * XX O v j g) 0 1 ((uS O D.K n).t j) 0 (by simp) (by simp)
    (fun i => ?_) <| mem_pencil_of_forall_points G _ _ _ fun B _ _ _ f _ ζ l m e reg A _ _ θ m' un => ?_
  · simpa [XX] using Ideal.mem_map_of_mem φ (Ideal.mul_mem_left _ ((uS O D.K n).t j) (Q.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.cut v g _ _ ((across_edge v j).2 trivial))))))
  · have := E.prime
    have := isCNL_quotient_of_nice E.toNice
    have := FlaggedLoci.local_mk (O := O) 𝔭
    have l := E.ge.trans (ker_mk (O := O) 𝔭).ge
    obtain ⟨-, χ, -, -, hχ, cχ⟩ := exists_rep _ l v
    have eq (g) : χ (ea v j) g = χ (ec v j) g := by rw [← hχ, ← hχ]; exact Ideal.Quotient.eq.2 (dd_mem_of_extra_le E.ex g)
    obtain ⟨d, t, s, s0, h, -⟩ := K.tan_y (v := v) (N (NonCollisionIndices v j)) (fun g => em v j (fun _ => 0) (χ (ea v j) g * lin O (Pi.single i 1) g))
      (fun a c => by simp only [em, Matrix.diagonal_zero, zero_add, Matrix.single_apply]; split_ifs; exacts [(cχ _).mul (lin_cont (p_mem (mkₐ O 𝔭)) _), .const _])
      (fun g h => by
        simp only [(sat_of l).eq_em (v := v) (j := j) fun _ => Set.subset_univ _, em_mul, hχ, ← eq, lin_mul, map_mul, mul_zero, zero_mul]
        simp only [em, Matrix.diagonal_zero, zero_add, ← Matrix.single_add]; exact congrArg _ (by ring))
      (fun g a c h => by
        simp only [em, Matrix.diagonal_zero, zero_add, Matrix.single_apply] at h
        obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
        exact ⟨ea_ne_ec v j, not_out v j, fun h => (across_edge v j).1 h ⟨rfl, rfl⟩⟩)
    refine ⟨d, ⟨t.1, fun r m => t.2 r ((K.U.nice (K.a _)).ge m)⟩, fun k => ?_⟩
    rw [t.1, XX, h, (sat_of l).cut _ _ _ _ ((across_edge v j).2 trivial)]
    rw [zero_mul, add_zero, em_edge, lin_bas, mkₐ_eq_mk, mul_eq_zero_iff_left (mt eq_zero_iff_mem.1 (E.t j)), mul_eq_zero_iff_left s0, ((Group.isUnit _).map (χ (ea v j))).mul_right_eq_zero]
    exact ⟨fun z e => by rw [e, Pi.single_eq_same] at z; exact one_ne_zero z, fun e => Pi.single_eq_of_ne' e _⟩
  · obtain ⟨f', l', d, h, x⟩ := edge_frame (Z := NonCollisionIndices v j) f l (fun j => reg _ (E.t j)) (.step v j) (fun _ => step_ne) nx m (ec v j) (ea v j) 1 (fun h => (h ⟨rfl, rfl⟩).elim) fun g => by
      have e := e g
      have ne := ea_ne_ec v j
      simp only [em, orderMul_add, add_orderMul, orderMul_one, one_orderMul, omul_diagonal_single, omul_single_diagonal, omul_single_single, cst_edge, sw, if_true, Equiv.swap_apply_left, Function.comp_apply, DD, map_sub, map_mul] at e ⊢
      ext i k
      simp only [Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Equiv.swap_apply_def]
      obtain ⟨δ, hδ⟩ : ∃ δ : Fin (n + 1) → B, ∀ i, f ((uS O D.K n).δ v g i) = δ i := ⟨_, fun _ => rfl⟩
      simp only [hδ] at e ⊢
      generalize ea v j = a, ec v j = c, f (XX O v j g) = x, f ((uS O D.K n).t j) = t at e ne
      clear * - e ne
      grind
    rw [← h]
    refine K'.vanish (nx.st st) hr (θ.comp f'.toRingHom) (fun r m => (congrArg θ (l' m)).trans θ.map_zero) (fun r n => un r (mt (@le r) n) _ (d r))
      (Ideal.mul_mem_left _ (-θ (f ((uS O D.K n).t j))) m') fun g => ?_
    have h (i) := h ((uT O D.K n).δ v g i)
    have e := congrArg θ (e g)
    simp only [permuteCharacters_delta, data_δ, sw] at h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, x, DD, map_sub, map_add, map_mul, map_zero, map_one, h, Equiv.swap_apply_left, Equiv.swap_apply_right] at e ⊢
    linear_combination -e

theorem comap_step (K' : Ok S W' 𝔶) (nx : AdjacentCollision W W' v j) :
    (hecke ((cnd W fun _ => .univ).locus 𝔶 S)).comap (permuteCharacters O (.step v j)) = hecke ((cnd W' fun _ => .univ).locus 𝔶 S) :=
  le_antisymm (fun r m => perm_inv (O := O) (step_sq (v := v) (j := j)) r ▸ K'.step (nx.st st) K nx.symm (Ideal.mem_comap.1 m)) fun _ => K.step st K' nx
end Ok

end ArtinAllFields.EF.RankInduction₂.LociLemmas
