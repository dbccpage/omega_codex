import Gln.GaussianModel.AllRanks.Families.Torus

noncomputable section

namespace Grand

open Finset Toric ParametrisedFamilies TensorProduct

variable {E L R M K : Type} [AddCommGroup E] [AddCommGroup L] [Ring R] [AddCommGroup M] [Module R M] {N : (Val E → ℝ) → Submodule R M}
  {Δ D : Val E → ℝ} [CommRing K] [Algebra ℚ K]

namespace ParametrisedFamilies

variable [Module ℚ M] {c : AddChar L K}

variable (R M) in
def value (c : AddChar L K) : (L →₀ M) →ₗ[R] M ⊗[ℚ] K := Finsupp.lsum ℕ fun m => ⟨⟨(· ⊗ₜ c m), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩

@[simp] theorem value_single (m : L) (x : M) : value R M c (.single m x) = x ⊗ₜ c m := Finsupp.lsum_single ..

theorem value_shift (n : L) (f : L →₀ M) : value R M c (shift R M n f) = (Algebra.lmul ℚ K (c n)).lTensor M (value R M c f) := by
  induction f using Finsupp.induction_linear <;> simp_all [c.map_add_eq_mul, mul_comm]

end ParametrisedFamilies

namespace Blocks

variable (V : Blocks) {J : Finset V.β} {P Q : Val (E × V.Lat) → ℝ}

def free (J : Finset V.β) : Set V.Lat := {m | 0 ≤ m ∧ ∀ b ∈ J, m (.inr b) = 0}

variable (R) in
theorem exists_shift_mem (J : Finset V.β) (f : V.Lat →₀ M) : ∃ n, shift R M n f ∈ Finsupp.supported M R (V.free J) ⊔ V.ideal R M J := by
  set S := Finsupp.supported M R (V.free J) ⊔ V.ideal R M J
  let T : AddSubmonoid V.Lat := ⟨⟨{n | ∀ f ∈ S, shift R M n f ∈ S}, fun a b f m => by simpa using a _ (b f m)⟩, by simp⟩
  have A {n} (h : n ∈ V.free J) : n ∈ T := fun f m => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]
    refine Submodule.add_mem_sup (fun m s => ?_) (shift_mem_ideal n hb)
    have k : m - n ∈ V.free J := ha (by simpa using s)
    exact ⟨h.1.trans (sub_nonneg.1 k.1), fun b j => by simpa [h.2 b j] using k.2 b j⟩
  have B (i) : Pi.single (.inl i) 1 ∈ T := A ⟨by simp, by simp⟩
  have C : ∀ j, Pi.single j 1 ∈ T := Sum.rec B fun b => by
    by_cases j : b ∈ J
    · exact fun f m => by
        simpa [rel_eq] using sub_mem (sum_mem (t := V.block b) fun i _ => B i f m) (Submodule.mem_sup_right (rel_mem j f))
    · exact A ⟨by simp, fun c m => by simp [ne_of_mem_of_not_mem m j]⟩
  have pos {n} (l : 0 ≤ n) : n ∈ T := univ_sum_single n ▸ sum_mem fun j _ => by
    convert nsmul_mem (C j) (n j).toNat using 1
    rw [← Pi.single_smul]; simpa using l j
  refine Filter.Eventually.exists (f := Filter.atTop) ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => exact (a.and b).mono fun n h => by simpa using add_mem h.1 h.2
  | single m x => exact (Filter.eventually_ge_atTop (-m)).mono fun n l => by
                    simpa using pos (neg_le_iff_add_nonneg'.1 l) (.single 0 x) (Submodule.mem_sup_left (Finsupp.single_mem_supported _ _ (by simp [free])))

def Obeys (J : Finset V.β) (c : AddChar V.Lat K) : Prop := ∀ b ∈ J, ∑ i ∈ V.block b, c (Pi.single (.inl i) 1) = c (Pi.single (.inr b) 1)

theorem unit_single (j) : V.unit (Pi.single j 1) = algebraMap _ V.K (V.gen j) := by cases j <;> simp [unit, Pi.single_apply]

theorem obeys_unit : V.Obeys J V.unit := fun _ _ => by simp [unit_single, gen]

theorem linearIndepOn_unit : LinearIndepOn ℚ V.unit (V.free univ) := by
  have := ((MvPolynomial.basisMonomials V.ι ℚ).linearIndependent.map' (algebraMap (MvPolynomial V.ι ℚ) V.K).toRatAlgHom.toLinearMap
    (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (MvPolynomial V.ι ℚ) V.K))).comp
    (fun m : V.free univ => Finsupp.equivFunOnFinite.symm fun i => (m.1 (.inl i)).toNat) fun m n e => by
      ext (i | b)
      · exact (Int.toNat_of_nonneg (m.2.1 _)).symm.trans ((congrArg Nat.cast congr($e i)).trans (Int.toNat_of_nonneg (n.2.1 _)))
      · rw [m.2.2 b (mem_univ _), n.2.2 b (mem_univ _)]
  refine (congrArg (fun v : V.free univ → V.K => LinearIndependent ℚ v) (funext fun m => ?_)).mp this
  have l (j) : 0 ≤ m.1 j := m.2.1 j
  simp [unit, m.2.2, gen, MvPolynomial.monomial_eq, ← zpow_natCast, l]

variable [Module ℚ M]

variable {V} in
theorem Obeys.le_ker {c : AddChar V.Lat K} (h : V.Obeys J c) : V.ideal R M J ≤ (value R M c).ker := fun f m =>
  ideal_induction m (zero_mem _) (fun _ _ => add_mem) fun b j f => by
    rw [LinearMap.mem_ker, rel_eq, map_sub, sub_eq_zero, value_shift, ← h b j]
    simp only [map_sum, value_shift, ← LinearMap.coe_lTensorHom, LinearMap.sum_apply]

variable {V} in
theorem Obeys.ker_eq {c : AddChar V.Lat K} (h : V.Obeys J c) (i : LinearIndepOn ℚ c (V.free J)) : (value R M c).ker = V.ideal R M J := by
  refine le_antisymm (fun f (z : _ = _) => ?_) h.le_ker
  obtain ⟨n, m⟩ := V.exists_shift_mem R J f
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  have o : value R M c a = 0 := by simpa [value_shift, z, LinearMap.mem_ker.1 (h.le_ker hb)] using congrArg (value R M c) e
  obtain rfl : a = 0 := Finsupp.ext fun m => by_contra fun n => n <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ℓ =>
    linearIndepOn_iff'.1 i a.support (fun m => ℓ (a m)) ha
      (by rw [← a.sum_single] at o; simpa [Finsupp.sum] using congrArg (lift (LinearMap.lsmul ℚ K ∘ₗ ℓ)) o) m (Finsupp.mem_support_iff.2 n)
  simpa [show b = _ by simpa using e] using shift_mem_ideal (-n) hb

theorem ker_value : (value R M V.unit).ker = V.ideal R M univ := V.obeys_unit.ker_eq V.linearIndepOn_unit

variable {V}

theorem tmul_mem {m x} (d : IsPolytope D) (l : ∀ G w, D G + w m ≤ P (.coprod G w)) (h : x ∈ N D) : x ⊗ₜ V.unit m ∈ V.times N P :=
  Submodule.subset_span ⟨m, D, d, l, x, h, rfl⟩

@[elab_as_elim] theorem times_induction {C : M ⊗[ℚ] V.K → Prop} {z} (h : z ∈ V.times N P) (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (tmul : ∀ m D, IsPolytope D → (∀ G w, D G + w m ≤ P (.coprod G w)) → ∀ x ∈ N D, C (x ⊗ₜ V.unit m)) : C z :=
  Submodule.closure_induction zero (fun x y _ _ => add x y) (by rintro r _ ⟨m, D, d, l, x, h, rfl⟩; exact tmul m D d l _ ((N D).smul_mem r h)) h

theorem times_mono : Monotone (V.times N) := fun _ _ k _ h =>
  times_induction h (zero_mem _) (fun _ _ => add_mem) fun _ _ d l _ => tmul_mem d fun G w => (l G w).trans (k _)

theorem rTensor_mem {R' M' : Type} [Ring R'] [AddCommGroup M'] [Module R' M'] [Module ℚ M'] {N' : (Val E → ℝ) → Submodule R' M'} (f : M →ₗ[ℚ] M')
    (d : IsPolytope D) (H : ∀ Δ, IsPolytope Δ → ∀ x ∈ N Δ, f x ∈ N' (D + Δ)) {z} (h : z ∈ V.times N P) : f.rTensor V.K z ∈ V.times N' (left V.Lat D + P) :=
  times_induction h (by simp) (by simp +contextual [add_mem]) fun _ _ p l x h => tmul_mem (d.add p) (by simpa [add_assoc] using l) (H _ p x h)

variable [Module ℚ E] (V)

theorem times_eq (h : ExactFrom N Δ) (p : IsPolytope P) : V.times N P = (torus N P).map (value R M V.unit) :=
  le_antisymm (fun _ m => times_induction m (zero_mem _) (fun _ _ => add_mem) fun _ _ d l _ m => ⟨_, h.single_mem p d l m, value_single ..⟩) <|
    Submodule.map_le_iff_le_comap.2 fun _ m => torus_induction p m (zero_mem _) (fun _ _ => add_mem) fun _ _ d l _ m => by simpa using tmul_mem d l m

def start (Δ : Val E → ℝ) : Val (E × V.Lat) → ℝ := left V.Lat Δ + ∑ b, V.simplex E b

theorem exact_times (h : ExactFrom N Δ) : ExactFrom (V.times N) (V.start Δ) := by
  have k := exact_partly (V := V) h univ
  refine .congr (N := fun P => (partly N univ P).map (value R M V.unit)) ⟨k.polytope, fun p q l => Submodule.map_mono (k.mono p q l),
    fun p q m => (Submodule.map_mono (k.sup p q m)).trans (Submodule.map_sup ..).le, ?_⟩
    fun P p => by simp [V.times_eq h p, partly, ← ker_value, LinearMap.le_ker_iff_map.1 le_rfl]
  rintro P Q p q m _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
  exact ⟨a, k.inf p q m ⟨ha, (Submodule.sub_mem_iff_left _ hb).1 (Submodule.mem_sup_right (by simp [← ker_value, e]))⟩, rfl⟩

variable (𝒜 : ToricAlg E)

abbrev alg : ToricAlg (E × V.Lat) where
  A := 𝒜.A ⊗[ℚ] V.K
  unit := ⟨fun u => 𝒜.unit u.1 ⊗ₜ V.unit u.2, by simp [Algebra.TensorProduct.one_def], by simp [AddChar.map_add_eq_mul]⟩
  central u a := a.inductionOn (fun _ _ => (𝒜.central _ _).tmul (.all ..)) fun _ _ => Commute.add_right
  sec := V.times 𝒜.sec
  unit_mem u := tmul_mem (isPolytope_unit u.1) (by simp) (𝒜.unit_mem _)
  mul_mem _ _ a b := times_induction a (by simp) (by simp +contextual [add_mul, add_mem]) fun m D d l x a =>
    times_induction b (by simp) (by simp +contextual [mul_add, add_mem]) fun n D' d' k y b => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← AddChar.map_add_eq_mul]
      exact tmul_mem (d.add d') (fun G w => by simp only [Pi.add_apply, map_add]; linarith [l G w, k G w]) (𝒜.mul_mem d d' a b)
  exact := 𝒜.exact.elim fun _ h => ⟨_, V.exact_times h⟩

theorem alg_unit (u : E × V.Lat) : (V.alg 𝒜).unit u = 𝒜.unit u.1 ⊗ₜ V.unit u.2 := rfl

def hom : 𝒜.Hom (V.alg 𝒜) (.inl E V.Lat) where
  ring := Algebra.TensorProduct.includeLeftRingHom
  map_unit _ := by rw [alg_unit]; simp
  map_mem {P} _ p m := by simpa using tmul_mem (V := V) (m := 0) (P := fun G => P (G.comp (.inl E V.Lat))) p (by simp) m

variable {𝒜} [Algebra ℚ R] (ρ : 𝒜.A →+* Module.End R M)

def act : (V.alg 𝒜).A →+* Module.End R (M ⊗[ℚ] V.K) :=
  let f : 𝒜.A →+* Module.End R (M ⊗[ℚ] V.K) :=
    { toFun a := AlgebraTensorModule.map (ρ a) .id
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [add_tmul] }
  let g : V.K →+* Module.End R (M ⊗[ℚ] V.K) :=
    { toFun k := AlgebraTensorModule.map .id (.mulLeft ℚ k)
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [add_mul, tmul_add] }
  (Algebra.TensorProduct.lift f.toRatAlgHom g.toRatAlgHom fun _ _ => AlgebraTensorModule.ext fun _ _ => rfl).toRingHom

@[simp] theorem act_tmul (a : 𝒜.A) (x : M) (k l : V.K) : V.act ρ (a ⊗ₜ k) (x ⊗ₜ l) = ρ a x ⊗ₜ (k * l) := rfl

theorem act_mem (H : ∀ {P Q : Val E → ℝ} {a x}, IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → x ∈ N Q → ρ a x ∈ N (P + Q)) {a z}
    (ha : a ∈ (V.alg 𝒜).sec P) (hz : z ∈ V.times N Q) : V.act ρ a z ∈ V.times N (P + Q) :=
  times_induction ha (by simp) (by simp +contextual [add_mem]) fun m D d l x a =>
    times_induction hz (by simp) (by simp +contextual [add_mem]) fun n D' d' k y b => by
      rw [act_tmul, ← AddChar.map_add_eq_mul]
      exact tmul_mem (d.add d') (fun G w => by simp only [Pi.add_apply, map_add]; linarith [l G w, k G w]) (H d d' a b)

end Blocks

end Grand
