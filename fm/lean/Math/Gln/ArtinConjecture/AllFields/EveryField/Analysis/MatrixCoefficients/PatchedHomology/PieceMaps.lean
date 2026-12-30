import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.EndomorphismAction
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Find.GradedPieceDevissage
open ArtinSoluble.L ArtinSoluble.L.Loc Function

section
variable {O C : Type} [CommRing O] [AddCommGroup C] [Module O C] {h l h' l' h'' l'' : Submodule O C} (a : h ≤ h') (b : l ≤ l')

def sub : (h ⧸ l.comap h.subtype) →ₗ[O] h' ⧸ l'.comap h'.subtype := Submodule.mapQ _ _ (Submodule.inclusion a) fun _ m => b m
theorem sub_mk (f) : sub a b (Submodule.mkQ _ f) = Submodule.mkQ _ ⟨f.1, a f.2⟩ := rfl
theorem sub_onto (e : h' ≤ h) : Surjective (sub a b) := (Submodule.mkQ_surjective _).forall.2 fun f => ⟨Submodule.mkQ _ ⟨f.1, e f.2⟩, rfl⟩
theorem sub_inj (e : l' ≤ l) : Injective (sub a b) := (injective_iff_map_eq_zero _).2 ((Submodule.mkQ_surjective _).forall.2 fun f => by rw [sub_mk]; simpa using @e f)

theorem sub_exact (a' : h' ≤ h'') (b' : l' ≤ l'') (e : h = l'') : Exact (sub a b) (sub a' b') := by
  subst e
  refine fun y => ⟨?_, ?_⟩
  · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [sub_mk]; exact fun z => ⟨Submodule.mkQ _ ⟨f.1, by simpa using z⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [sub_mk, sub_mk]; simp
end

section
variable {O A M M' M'' ι : Type} [CommRing O] [CommRing A] [Algebra O[X] A] [AddCommGroup M] [Module O[X] M] [AddCommGroup M'] [Module O[X] M'] [AddCommGroup M''] [Module O[X] M''] [Fintype ι]

theorem smul_const (z : ∀ m : M, (.X : O[X]) • m = 0) (c : O[X]) (m : M) : c • m = Polynomial.C (c.coeff 0) • m := by
  conv_lhs => rw [← c.X_mul_divX_add, add_smul, mul_smul, z, zero_add]

theorem inj_aux [IsDomain O] [IsDiscreteValuationRing O] {n : ℕ} (nu : (n : O) ∈ IsLocalRing.maximalIdeal O) (reg : IsSMulRegular M'' n) (zA : ∀ m : A, (.X : O[X]) • m = 0)
    (z : ∀ m : M', (.X : O[X]) • m = 0) {f : M →ₗ[O[X]] M'} {g : M' →ₗ[O[X]] M''} (i : Injective f) (s : Surjective g) (ex : Exact f g) : Injective (f.baseChange A) := by
  let _ := Module.compHom A (Polynomial.C (R := O))
  let _ := Module.compHom M (Polynomial.C (R := O))
  let _ := Module.compHom M' (Polynomial.C (R := O))
  let _ := Module.compHom M'' (Polynomial.C (R := O))
  have : Module.IsTorsionFree O M'' := ⟨fun a r => by
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨k, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible r.ne_zero ir
    obtain ⟨b, e⟩ := h.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (ir.maximalIdeal_eq ▸ nu)) k)
    refine .of_mul (a := b) ?_
    rw [mul_comm, ← e]; exact .pow k fun _ _ h => reg (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩
  let F : M →ₗ[O] M' := ⟨f.toAddHom, fun c => f.map_smul (.C c)⟩
  let G : M' →ₗ[O] M'' := ⟨g.toAddHom, fun c => g.map_smul (.C c)⟩
  let κ : A ⊗[O[X]] M' →+ A ⊗[O] M' := TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk O A M').toAddMonoidHom) fun c a m => by
    rw [smul_const zA c, smul_const z c]; exact TensorProduct.smul_tmul (R := O) (c.coeff 0) a m
  let τ : A ⊗[O] M →+ A ⊗[O[X]] M := TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk O[X] A M).toAddMonoidHom) fun c a m =>
    TensorProduct.smul_tmul (R := O[X]) (Polynomial.C c) a m
  refine (injective_iff_map_eq_zero _).2 fun x => ?_
  obtain ⟨y, a, b⟩ : ∃ y, τ y = x ∧ F.lTensor A y = κ (f.baseChange A x) := by
    induction x with
    | zero => exact ⟨0, by simp⟩
    | tmul a m => exact ⟨a ⊗ₜ m, rfl, rfl⟩
    | add _ _ a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x + y, by simp [a, b]⟩
  intro h
  rw [← a, LinearMap.lTensor_injective_of_exact_of_flat G s F i ex A (a₁ := y) (a₂ := 0) (by simp [b, h]), map_zero]

theorem row_aux {j : O →+* A} (al : ∀ c : O[X], algebraMap _ A c = j (c.coeff 0)) (z : ∀ m : M, (.X : O[X]) • m = 0) {b : ι → M} {n : ℕ}
    (inj : ∀ r : ι → O, ∑ u, Polynomial.C (r u) • b u = 0 → r = 0) (onto : ∀ m, ∃ r : ι → O, ∑ u, Polynomial.C (r u) • b u = n • m) :
    letI f := Fintype.linearCombination A fun u => (1 : A) ⊗ₜ[O[X]] b u
    ∃ s : A ⊗[O[X]] M →ₗ[A] ι → A, (∀ x, s (f x) = (n : A) • x) ∧ ∀ x, f (s x) = (n : A) • x := by
  choose ρ e using onto
  have un {m} (r : ι → O) (h : ∑ u, Polynomial.C (r u) • b u = n • m) : ρ m = r := sub_eq_zero.1 (inj _ (by simp [sub_smul, e, h]))
  obtain ⟨s, k⟩ : ∃ s : M →ₗ[O[X]] ι → A, ∀ m u, s m u = j (ρ m u) :=
    ⟨⟨⟨fun m u => j (ρ m u), fun x y => by rw [un (m := x + y) (ρ x + ρ y) (by simp [add_smul, Finset.sum_add_distrib, e])]; ext; simp⟩,
      fun c m => by
        have := un (m := c • m) (c.coeff 0 • ρ m) (by rw [smul_const z c, smul_comm n, ← e]; simp [mul_smul, Finset.smul_sum])
        ext u; simp [this, Algebra.smul_def, al]⟩, fun _ _ => rfl⟩
  refine ⟨s.liftBaseChange A, fun x => funext fun v => ?_, LinearMap.congr_fun 
    (f := (Fintype.linearCombination A fun u => (1 : A) ⊗ₜ[O[X]] b u) ∘ₗ s.liftBaseChange A) (g := (n : A) • .id) ?_⟩
  · have (u : ι) := un (m := b u) (Pi.single u n) (by rw [Fintype.sum_eq_single u (by simp +contextual)]; simp [Nat.cast_smul_eq_nsmul])
    simp [Fintype.linearCombination_apply, k, this, Pi.single_apply, apply_ite j, mul_comm]
  · ext m
    have := congrArg (TensorProduct.mk O[X] A M 1) (e m)
    simp only [map_sum, map_nsmul, LinearMap.map_smul, ← algebraMap_smul A (Polynomial.C _ : O[X]) (_ : A ⊗[O[X]] M), al] at this
    simpa [Fintype.linearCombination_apply, k, Nat.cast_smul_eq_nsmul] using this
end

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {s : Bool} {𝒱 : Weight N} {A M M' : Type} [CommRing A]
  [AddCommGroup M] [Module (NormalClosureIntegers K)[X] M] [AddCommGroup M'] [Module (NormalClosureIntegers K)[X] M'] (k : ℤ) (j : NormalClosureIntegers K →+* A)

section
variable (ρ : GL (Fin N) K → Module.End (NormalClosureIntegers K)[X] M) (ρ' : GL (Fin N) K → Module.End (NormalClosureIntegers K)[X] M') (t : M →ₗ[(NormalClosureIntegers K)[X]] M') (b : (Emb p K → 𝒱.d) → M)

def bc : (LocalMonoidModule.of ρ k j 0).M →ₗ[A] (LocalMonoidModule.of ρ' k j 0).M := letI := (Polynomial.eval₂RingHom j 0).toAlgebra; t.baseChange A
def row : (LocalMonoidModule.rows 𝒱 k j).M →ₗ[A] (LocalMonoidModule.of ρ k j 0).M := letI := (Polynomial.eval₂RingHom j 0).toAlgebra; Fintype.linearCombination A fun u : Emb p K → 𝒱.d => (1 : A) ⊗ₜ[(NormalClosureIntegers K)[X]] b u

variable {k j ρ ρ' t b}

theorem bc_comp_row : bc k j ρ ρ' t ∘ₗ row k j ρ b = row k j ρ' (t ∘ b) := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  LinearMap.ext fun x => (map_sum (t.baseChange A) (fun u => x u • (1 : A) ⊗ₜ[(NormalClosureIntegers K)[X]] b u) .univ :)

theorem baseChange_comp_act {g} (h : ∀ m, t (ρ g m) = ρ' g (t m)) : bc k j ρ ρ' t ∘ₗ (LocalMonoidModule.of ρ k j 0).A g = (LocalMonoidModule.of ρ' k j 0).A g ∘ₗ bc k j ρ ρ' t := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  have (c : A) : t.baseChange A ∘ₗ (c • (ρ g).baseChange A) = (c • (ρ' g).baseChange A) ∘ₗ t.baseChange A := by ext; simp [h]
  this _

theorem row_act {g} (h : ∀ u, ρ g (b u) = ∑ v, Polynomial.C (rho 𝒱 g u v) • b v) : row k j ρ b ∘ₗ (LocalMonoidModule.rows 𝒱 k j).A g = (LocalMonoidModule.of ρ k j 0).A g ∘ₗ row k j ρ b := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  have e (a : NormalClosureIntegers K) (x : A ⊗[(NormalClosureIntegers K)[X]] M) : Polynomial.C a • x = j a • x := (algebraMap_smul A _ x).symm.trans (congrArg (· • x) (Polynomial.eval₂_C j 0))
  have (c : A) : (Fintype.linearCombination A fun u => (1 : A) ⊗ₜ[(NormalClosureIntegers K)[X]] b u) ∘ₗ (c • ((rho 𝒱 g).map j).vecMulLinear) =
      (c • (ρ g).baseChange A) ∘ₗ Fintype.linearCombination A fun u => (1 : A) ⊗ₜ[(NormalClosureIntegers K)[X]] b u := by
    ext u; simp [h, TensorProduct.tmul_sum, e]; rfl
  this _

theorem bc_surjective (h : Surjective t) : Surjective (bc k j ρ ρ' t) := letI := (Polynomial.eval₂RingHom j 0).toAlgebra; LinearMap.lTensor_surjective A h

theorem baseChange_bijective₂ (h : Bijective t) : Bijective (bc k j ρ ρ' t) := letI := (Polynomial.eval₂RingHom j 0).toAlgebra; ((LinearEquiv.ofBijective t h).lTensor A).bijective

theorem baseChange_injective_and_exact {M'' : Type} [AddCommGroup M''] [Module (NormalClosureIntegers K)[X] M''] (ρ'') {g : M' →ₗ[(NormalClosureIntegers K)[X]] M''} (reg : IsSMulRegular M'' p) (z : ∀ m : M', (.X : (NormalClosureIntegers K)[X]) • m = 0)
    (i : Injective t) (s : Surjective g) (ex : Exact t g) : Injective (bc k j ρ ρ' t) ∧ Exact (bc k j ρ ρ' t) (bc k j ρ' ρ'' g) := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  ⟨inj_aux (ArtinSoluble.PComplete.mem_maximalIdeal p _) reg (mul_eq_zero_of_left (Polynomial.eval₂_X j 0)) z i s ex, lTensor_exact A ex s⟩

theorem row_isog (z : ∀ m : M, (.X : (NormalClosureIntegers K)[X]) • m = 0) {n : ℕ} (inj : ∀ r : _ → NormalClosureIntegers K, ∑ u, Polynomial.C (r u) • b u = 0 → r = 0)
    (onto : ∀ m, ∃ r : _ → NormalClosureIntegers K, ∑ u, Polynomial.C (r u) • b u = n • m) :
    ∃ s : (LocalMonoidModule.of ρ k j 0).M →ₗ[A] (LocalMonoidModule.rows 𝒱 k j).M, (∀ x, s (row k j ρ b x) = (n : A) • x) ∧ ∀ x, row k j ρ b (s x) = (n : A) • x := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  row_aux (fun _ => Polynomial.eval₂_at_zero j) z inj onto
end

theorem ofRow_eq : LocalMonoidModule.ofRow s 𝒱 k j = row k j (Crit.act s 𝒱) fun u => Crit.of s 𝒱 (An.gen s 𝒱 u 0) := rfl

attribute [irreducible] bc row

variable {Q Q' Q'' : Piece K s 𝒱} (a : Q.hi ≤ Q'.hi) (b : Q.lo ≤ Q'.lo)

def pto : Q.M →ₗ[(NormalClosureIntegers K)[X]] Q'.M := sub a b
theorem pieceMap_mk (f) : pto a b (mk Q f) = mk Q' ⟨f.1, a f.2⟩ := sub_mk a b f
theorem pieceMap_surjective (e : Q'.hi ≤ Q.hi) : Surjective (pto a b) := sub_onto a b e
theorem pieceMap_injective (e : Q'.lo ≤ Q.lo) : Injective (pto a b) := sub_inj a b e
theorem pieceMap_exact (a' : Q'.hi ≤ Q''.hi) (b') (e : Q.hi = Q''.lo) : Exact (pto a b) (pto a' b') := sub_exact a b a' b' e
theorem pieceMap_act {g} (h : g ∈ mon K N) : ∀ m, pto a b (Q.ρ g m) = Q'.ρ g (pto a b m) := (mk_onto Q).forall.2 fun _ => by simp only [pieceMap_mk, rho_mk _ h]

variable (Q) in
theorem piece_reg : IsSMulRegular Q.M p :=
  .of_right_eq_zero_of_smul ((mk_onto Q).forall.2 fun f z => (mk_zero Q).2 (Q.sat _ ((mk_zero Q (f := p • f)).1 ((map_nsmul ..).trans z))))

theorem piece_X (lo : ∀ f : Crit K s 𝒱, (.X : (NormalClosureIntegers K)[X]) • f ∈ Q.lo) : ∀ m : Q.M, (.X : (NormalClosureIntegers K)[X]) • m = 0 := LinearMap.congr_fun (piece_kill Q lo)

theorem ofRow_single (u) : Crit.ofRow (K := K) s 𝒱 (Pi.single u 1) = Crit.of s 𝒱 (An.gen s 𝒱 u 0) := by
  rw [Crit.ofRow, Fintype.sum_eq_single u fun v n => by rw [Pi.single_eq_of_ne n, Polynomial.C_0, zero_smul], Pi.single_eq_same, Polynomial.C_1, one_smul]

variable (le : ∀ r, Crit.ofRow s 𝒱 r ∈ Q.hi)

def gens (u : Emb p K → 𝒱.d) : Q.M := mk Q ⟨_, le (Pi.single u 1)⟩

theorem pieceMap_comp_gens (le') : pto a b ∘ gens le = gens le' := funext fun _ => by simp only [comp_apply, gens, pieceMap_mk]

theorem gens_sum (r : _ → NormalClosureIntegers K) : ∑ u, Polynomial.C (r u) • gens le u = mk Q ⟨_, le r⟩ := by
  simp only [gens, ← (mk Q).map_smul, ← map_sum]
  refine congrArg (mk Q) (Subtype.ext ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul, ofRow_single]; rfl

variable (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g)
include lo

theorem gens_act {g} (h : g ∈ mon K N) (u) : Q.ρ g (gens le u) = ∑ v, Polynomial.C (rho 𝒱 g u v) • gens le v := by
  rw [gens_sum, gens, rho_mk Q h, mk_eq, lo, Crit.X_dvd_iff K s 𝒱 two_lt]
  exact fun ω z => by simp only [Crit.sub_apply, Crit.act_ofRow two_lt h _ z, Matrix.single_one_vecMul]; exact sub_self _

theorem gens_inj (r : _ → NormalClosureIntegers K) (h : ∑ u, Polynomial.C (r u) • gens le u = 0) : r = 0 := by
  simp only [gens_sum, mk_zero, lo, Crit.X_dvd_iff K s 𝒱 two_lt] at h
  exact Crit.ofRow_inj K s 𝒱 two_lt h

theorem gens_onto (hi : Q.hi = Crit.fil s 𝒱 ∅) : ∃ e : ℕ, ∀ m, ∃ r : _ → NormalClosureIntegers K, ∑ u, Polynomial.C (r u) • gens le u = p ^ e • m :=
  (Crit.ofRow_onto K s 𝒱 two_lt).imp fun e h => (mk_onto Q).forall.2 fun f => (h f (hi.le f.2)).imp fun r h => by
    rw [gens_sum, ← map_nsmul, eq_comm, mk_eq, lo]; simpa only [AddSubmonoidClass.coe_nsmul, sub_eq_iff_eq_add'] using h

omit lo in
theorem quot_isog (ρ : GL (Fin N) K → _) (ρ') {t : M →ₗ[(NormalClosureIntegers K)[X]] M'} (o : Surjective t) (ker : ∀ f, t f = 0 → ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g) : Bijective (bc k j ρ ρ' t) := by
  refine ⟨?_, bc_surjective o⟩
  letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  obtain ⟨s, e⟩ : ∃ s : M' →ₗ[(NormalClosureIntegers K)[X]] A ⊗[(NormalClosureIntegers K)[X]] M, ∀ f, s (t f) = 1 ⊗ₜ f :=
    ⟨(LinearMap.ker t).liftQ (TensorProduct.mk _ A M 1) (fun f h => (ker f h).elim fun g e => by
      rw [LinearMap.mem_ker, e, map_smul, ← algebraMap_smul A]; exact smul_eq_zero_of_left (Polynomial.eval₂_X j 0) _) ∘ₗ (t.quotKerEquivOfSurjective o).symm.toLinearMap, by simp⟩
  have := LinearMap.injective_of_comp_eq_id (t.baseChange A) (s.liftBaseChange A) (by ext; simp [e])
  unfold bc; exact this

theorem exists_crit (hi : Q.hi = ⊤) : ∃ f : (LocalMonoidModule.of (Crit.act s 𝒱) k j 0).M →ₗ[A] (LocalMonoidModule.of Q.ρ k j 0).M, Bijective f ∧ f ∘ₗ LocalMonoidModule.ofRow s 𝒱 k j = row k j Q.ρ (gens le) ∧
    ∀ g ∈ mon K N, f ∘ₗ (LocalMonoidModule.of (Crit.act s 𝒱) k j 0).A g = (LocalMonoidModule.of Q.ρ k j 0).A g ∘ₗ f := by
  have mem := Submodule.eq_top_iff'.1 hi
  obtain ⟨t, e⟩ := exists_top mem (mk Q)
  refine ⟨_, quot_isog k j _ _ (t := t) ((mk_onto Q).forall.2 fun ⟨f, _⟩ => ⟨f, e f⟩) fun f h => (lo f).1 ?_, ?_, fun g h => baseChange_comp_act fun _ => by simp only [e, rho_mk Q h]⟩
  · simpa only [e, mk_zero] using h
  · rw [ofRow_eq, bc_comp_row]; exact congrArg _ (funext fun u => by simp only [comp_apply, e, gens, ofRow_single])

end ArtinAllFields.EF.An.Find.GradedPieceDevissage
