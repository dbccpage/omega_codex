import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.ExactQuasiIsogeny

noncomputable section
namespace ArthurParameters.Ambient.Hasse
open RamanujanBound Matrix Legs Setup Legs.Gauge RamanujanBound.Witt Filter
variable {𝔖 : Setup} {R S T : Type} [CommRing R] [Algebra 𝔖.k R] [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] {n j c Q : ℕ}

def Root (_ : Setup) (_ : ℕ) (R : Type) : Type := R

namespace Root
instance instCommRing : CommRing (Root 𝔖 j R) := ‹_›
def of : R ≃+* Root 𝔖 j R := .refl R
instance : Algebra 𝔖.k (Root 𝔖 j R) := ((of.toRingHom.comp (frob (𝔖.ι₀ R) j)).comp (algebraMap _ _)).toAlgebra

variable (𝔖 j R) in
def into : R →ₐ[𝔖.k] Root 𝔖 j R := ⟨of.toRingHom.comp (frob (𝔖.ι₀ R) j), fun _ => rfl⟩

theorem into_apply (f : R) : into 𝔖 R j f = of (f ^ 𝔖.F.p ^ j) := rfl

def map (a : R →ₐ[𝔖.k] S) : Root 𝔖 j R →ₐ[𝔖.k] Root 𝔖 j S :=
  ⟨a.toRingHom, fun c => show a (algebraMap _ R c ^ 𝔖.F.p ^ j) = algebraMap _ S c ^ 𝔖.F.p ^ j by simp⟩

theorem map_into (a : R →ₐ[𝔖.k] S) : (map a).comp (into 𝔖 R j) = (into 𝔖 S j).comp a := AlgHom.ext fun f => map_pow a f (𝔖.F.p ^ j)

theorem mem_adjoin {s : Set R} {f : R} (h : f ∈ Algebra.adjoin 𝔖.k s) : (of f : Root 𝔖 j R) ∈ Algebra.adjoin 𝔖.k (of '' s) := by
  induction h using Algebra.adjoin_induction with
  | mem f h => exact Algebra.subset_adjoin ⟨f, h, rfl⟩
  | algebraMap c =>
    obtain ⟨c, rfl⟩ := (bijective_iterateFrobenius 𝔖.k 𝔖.F.p j).2 c
    rw [iterateFrobenius_def, map_pow, ← into_apply]; simp
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

instance [h : Algebra.FiniteType 𝔖.k R] : Algebra.FiniteType 𝔖.k (Root 𝔖 j R) :=
  let ⟨s, e⟩ := h
  ⟨Subalgebra.fg_def.2 ⟨_, s.finite_toSet.image of, Algebra.eq_top_iff.2 (of.surjective.forall.2 fun _ => mem_adjoin (e ▸ trivial))⟩⟩
end Root

theorem lies_mono {x : 𝔖.Display S} (l : Q ≤ c) : x.Lies Q → x.Lies c :=
  fun ⟨_, _, _, i, a, z, h⟩ => ⟨_, _, _, i, a, fun f e => pow_eq_zero_of_le l (z f e), h⟩

theorem lies_of_map {x : 𝔖.Display S} (b : S →ₐ[𝔖.k] T) (k : ∀ f, b f = 0 → f ^ c = 0) : (x.map b).Lies Q → x.Lies (Q * c) :=
  fun ⟨_, _, _, i, a, z, h⟩ => ⟨_, _, _, i, a.comp b, fun f e => pow_mul f Q c ▸ k _ (by simpa using z _ e), h⟩

variable (𝔖) in
def roots (t : ℕ × Finset R) : Subalgebra 𝔖.k R where
  __ := (Algebra.adjoin 𝔖.k (t.2 : Set R)).toSubsemiring.comap (frob (𝔖.ι₀ R) t.1)
  algebraMap_mem' c := (Algebra.adjoin 𝔖.k (t.2 : Set R)).pow_mem (Subalgebra.algebraMap_mem _ c) (𝔖.F.p ^ t.1)

theorem mem_roots {t : ℕ × Finset R} {f : R} : f ∈ roots 𝔖 t ↔ f ^ 𝔖.F.p ^ t.1 ∈ Algebra.adjoin 𝔖.k (t.2 : Set R) := .rfl

theorem roots_mono : Monotone (roots 𝔖 (R := R)) := fun s t l f h => by
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le l.1
  rw [mem_roots, e, pow_add, pow_mul]; exact pow_mem (Algebra.adjoin_mono (Finset.coe_subset.2 l.2) h) _

theorem eventually_roots (f : R) : ∀ᶠ t in atTop, f ∈ roots 𝔖 t := (eventually_ge_atTop (0, {f})).mono fun _ l => roots_mono l (by simp [mem_roots])

theorem mem_range {A : Subalgebra 𝔖.k R} {z : 𝔖.W₀ R} : z ∈ (𝔖.map₀ A.val).range ↔ ∀ i, z.coeff i ∈ A :=
  ⟨fun ⟨w, e⟩ i => e ▸ (w.coeff i).2, fun h => ⟨⟨fun i => ⟨_, h i⟩⟩, rfl⟩⟩

variable (𝔖 R) in
def small : Subalgebra 𝔖.F.O (𝔖.W₀ R) where
  carrier := {z | ∀ᶠ t in atTop, z ∈ (𝔖.map₀ (roots 𝔖 t).val).range}
  add_mem' a b := (a.and b).mono fun _ h => add_mem h.1 h.2
  mul_mem' a b := (a.and b).mono fun _ h => mul_mem h.1 h.2
  algebraMap_mem' c := .of_forall fun _ => Subalgebra.algebraMap_mem _ c

variable {z w : 𝔖.W₀ R}

theorem mem_small : z ∈ small 𝔖 R ↔ ∀ᶠ t in atTop, ∀ i, z.coeff i ∈ roots 𝔖 t := eventually_congr (.of_forall fun _ => mem_range)

theorem small_of_zero (c : ℕ) (h : ∀ i, c ≤ i → z.coeff i = 0) : z ∈ small 𝔖 R :=
  mem_small.2 ((eventually_all.2 fun i : Fin c => eventually_roots (𝔖 := 𝔖) (z.coeff i)).mono fun _ m i =>
    (lt_or_ge i c).elim (m ⟨i, ·⟩) fun l => h i l ▸ zero_mem _)

theorem small_of_ϖ (h : ϖ _ ^ c * z ∈ small 𝔖 R) : z ∈ small 𝔖 R := by
  classical
  obtain ⟨t, m⟩ := (mem_small.1 h).exists
  refine mem_small.2 ((eventually_ge_atTop (c + t.1, t.2)).mono fun _ l i => roots_mono l ?_)
  simpa [mem_roots, coeff_ϖ_pow_mul, pow_add, pow_mul] using m (i + c)

theorem small_cancel (a : Associated (ϖ _ ^ c) w) (m : w ∈ small 𝔖 R) (h : w * z ∈ small 𝔖 R) : z ∈ small 𝔖 R := by
  obtain ⟨u, rfl⟩ := a
  have : u⁻¹.1 ∈ small 𝔖 R := (Eventually.and (small_of_ϖ m) (eventually_roots (𝔖 := 𝔖) (res u⁻¹.1))).mono fun t ⟨⟨v, e⟩, m⟩ => by
    have i : IsUnit v := Witt.isUnit_iff.2 (.of_mul_eq_one ⟨_, m⟩ (Subtype.ext ((congrArg (res · * res u⁻¹.1) e).trans (by simp [← map_mul]))))
    obtain ⟨y, k⟩ := i.exists_right_inv
    exact ⟨y, (u.inv_eq_of_mul_eq_one_right (by rw [← e, ← map_mul, k, map_one])).symm⟩
  rw [mul_assoc] at h
  simpa only [Units.inv_mul_cancel_left] using mul_mem this (small_of_ϖ h)

theorem exists_parahoric_unit_of_map_res_eq_one {ι : 𝔖.F.𝔽 →+* R} (t : Finset (Fin 𝔖.N)) {H : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (Witt ι)} (e : H.map res = 1) : ∃ h : (ParahoricSubring ι t)ˣ, h.1.1 = H :=
  ⟨((ParahoricSubring.isUnit_iff (h := ⟨H, mem_parahoric_iff_blockTriangular.2 (e ▸ blockTriangular_one)⟩)).2 (isUnit_matrix_iff.2 (by simp [e]))).unit, rfl⟩

namespace Exact
variable {x : Exact 𝔖 R n}

def Good (x : Exact 𝔖 R n) : Prop :=
  ∃ Q, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (a : R →ₐ[𝔖.k] S), (x.display.map a).Lies Q

theorem Good.of_root (j : ℕ) : (x.map (Root.into 𝔖 R j)).Good → x.Good := fun ⟨Q, h⟩ =>
  ⟨Q * 𝔖.F.p ^ j, fun S _ _ _ a => lies_of_map (Root.into 𝔖 S j) (fun _ => id) (by simpa [display_map, Root.map_into] using h _ (Root.map a))⟩

theorem Good.of_gauge (g : 𝔖.Gauge R) : (x.gauge g).Good → x.Good := .imp fun Q h S _ _ _ a => by
  obtain ⟨_, _, _, i, b, z, T, _, _, f, r, c, y, h, e⟩ := h S a
  simp only [display_gauge, Display.map_smul, smul_eq_iff_eq_inv_smul, smul_smul] at e
  exact ⟨_, _, _, i, b, z, T, _, _, f, r, c, y, _, e⟩

theorem Good.map (b : R →ₐ[𝔖.k] T) : x.Good → (x.map b).Good := .imp fun _ h S _ _ _ a => h S (a.comp b)

theorem good_of_finiteType [Algebra.FiniteType 𝔖.k R] (x : Exact 𝔖 R n) : x.Good := by
  obtain ⟨j, k⟩ := 𝔖.exists_exponent R
  exact .of_root j ⟨1, fun S _ _ i a => ⟨S, _, _, i, .id .., by simp, R ⧸ nilradical R, _, _, inferInstance,
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _), a.comp (Ideal.Quotient.liftₐ _ (Root.into 𝔖 R j) k),
    x.display.map (Ideal.Quotient.mkₐ ..), 1, (one_smul ..).symm⟩⟩

theorem exists_descent (A : Subalgebra 𝔖.k R) (u : ∀ a b i, (x.U a b).coeff i ∈ A) (v : ∀ a b i, (x.V a b).coeff i ∈ A)
    (g : ∀ a b i, (x.G a b).coeff i ∈ A) (e : ϖ _ ^ (n * 𝔖.N) * w = x.G.det) (m : ∀ i, w.coeff i ∈ A) {f : R} (m' : f ∈ A)
    (inv : res x.U.1.det * res x.V.1.det * res w * f = 1) : ∃ y : Exact 𝔖 A n, y.map A.val = x := by
  obtain ⟨U, u⟩ : ∃ U : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _, U.map (𝔖.map₁ A.val) = x.U := ⟨.of fun a b => ⟨fun i => ⟨_, u a b i⟩⟩, rfl⟩
  obtain ⟨V, v⟩ : ∃ V : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _, V.map (𝔖.map₀ A.val) = x.V := ⟨.of fun a b => ⟨fun i => ⟨_, v a b i⟩⟩, rfl⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _, G.map (𝔖.map₀ A.val) = x.G := ⟨.of fun a b => ⟨fun i => ⟨_, g a b i⟩⟩, rfl⟩
  obtain ⟨w, rfl⟩ := mem_range.2 m
  have i : IsUnit (res U.det * res V.det * res w) := .of_mul_eq_one ⟨f, m'⟩ <| Subtype.ext <| by
    simp only [← u, ← v, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at inv; exact inv
  simp only [IsUnit.mul_iff, ← Witt.isUnit_iff, ← isUnit_iff_isUnit_det] at i
  have inj : Function.Injective (𝔖.map₀ A.val) := Witt.map_injective _ Subtype.val_injective
  refine ⟨⟨i.1.1.unit, i.1.2.unit, G, Matrix.map_injective inj ?_, ⟨i.2.unit, inj ?_⟩, fun j l => Subtype.ext ((𝔖.eqn_map A.val _ j).symm.trans
    ((congrArg (𝔖.eqn · j) (Window.ext (Units.ext u) (Units.ext v))).trans (x.short j l)))⟩, Exact.ext (Units.ext u) (Units.ext v) g⟩
  · simpa only [map_ϖ_σ, Matrix.map_mul, map_slope, IsUnit.unit_spec, u, v, g] using x.eq
  · simpa [AlgHom.map_det, g] using e

theorem good_of_small (u : ∀ a b, ∃ f, x.U a b = teich _ f) (g : x.G ∈ (small 𝔖 R).matrix) : x.Good := by
  classical
  have lift {M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _} (h : M ∈ (small 𝔖 R).matrix) : M.det ∈ small 𝔖 R ∧ M.adjugate ∈ (small 𝔖 R).matrix := by
    obtain ⟨M, rfl⟩ : ∃ N, (small 𝔖 R).val.mapMatrix N = M := ⟨.of fun a b => ⟨_, h a b⟩, rfl⟩
    rw [← AlgHom.map_det, ← AlgHom.map_adjugate]; exact ⟨M.det.2, fun a b => (M.adjugate a b).2⟩
  have wts (t : Finset (Fin 𝔖.N)) : wt (𝔖.ι₀ R) t ∈ (small 𝔖 R).matrix := fun a b => by
    rw [wt, diagonal_apply]; split_ifs; exacts [Subalgebra.algebraMap_mem _ _, (small 𝔖 R).one_mem, zero_mem _]
  have su := lift (M := x.U.1.map (𝔖.step₁ R).φ) fun a b => small_of_zero 1 fun i l => by
    obtain ⟨f, e⟩ := u a b; simp [e, coeff_teich, Nat.ne_of_gt l, -map_pow]
  have sg : ϖ (𝔖.ι₀ R) • x.G.map σ ∈ (small 𝔖 R).matrix := fun a b => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (mem_small.2 ((mem_small.1 (g a b)).mono fun _ m i => by simpa using pow_mem (m i) _))
  have v (a b : (Fin 𝔖.N)) : x.V a b ∈ small 𝔖 R := by
    have := mul_mem (lift g).2 (mul_mem sg (mul_mem (wts 𝔖.Tᶜ) (mul_mem su.2 (wts 𝔖.T))))
    have k (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R)) {A B : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _} {z : 𝔖.W₀ R} (e : A * B = z • 1) : A * (B * M) = z • M := by
      rw [← mul_assoc, e, smul_one_mul]
    simp only [x.eq, Legs.slope, mul_assoc, k _ wt_mul_compl, mul_smul_comm, k _ (mul_adjugate _), wt_compl_mul, k _ (adjugate_mul _), mul_one] at this
    refine small_cancel x.det (lift g).1 (small_cancel (c := 0) ?_ su.1 (small_of_ϖ (c := 2) ?_))
    · simpa [AlgHom.map_det] using (associated_one_iff_isUnit.2 ((isUnits_det_units x.U).map (𝔖.step₁ R).φ)).symm
    · convert (show _ ∈ small 𝔖 R from this a b) using 1; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨w, e⟩ := x.det
  obtain ⟨f, inv⟩ := ((((isUnits_det_units x.U).map res).mul ((isUnits_det_units x.V).map res)).mul (w.isUnit.map res)).exists_right_inv
  choose U u using u
  obtain ⟨t, h, m, m'⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b => (eventually_roots (𝔖 := 𝔖) (U a b)).and
    ((mem_small.1 (v a b)).and (mem_small.1 (g a b)))).and ((mem_small.1 (small_of_ϖ (e ▸ (lift g).1))).and (eventually_roots (𝔖 := 𝔖) f))).exists
  let A : Subalgebra 𝔖.k (Root 𝔖 t.1 R) := Algebra.adjoin _ (Root.of '' t.2)
  have : Algebra.FiniteType 𝔖.k A := .adjoin_of_finite (t.2.finite_toSet.image _)
  have mem {f} (h : f ∈ roots 𝔖 t) : Root.into 𝔖 R t.1 f ∈ A := Root.mem_adjoin (mem_roots.1 h)
  obtain ⟨y, k⟩ := exists_descent (x := x.map (Root.into 𝔖 R t.1)) (w := 𝔖.map₀ (Root.into 𝔖 R t.1) w) A
    (fun a b i => mem (f := (x.U a b).coeff i) (by rw [u, coeff_teich]; split_ifs; exacts [(h a b).1, zero_mem _]))
    (fun a b i => mem ((h a b).2.1 i)) (fun a b i => mem ((h a b).2.2 i)) (by simpa [AlgHom.map_det] using congr(𝔖.map₀ (Root.into 𝔖 R t.1) $e))
    (fun i => mem (m i)) (mem m') (by
      have := congr(Root.into 𝔖 R t.1 $inv)
      simp only [map_mul, map_one, ← res_map₀, ← res_map₁, AlgHom.map_det] at this; exact this)
  exact .of_root t.1 (k ▸ y.good_of_finiteType.map _)

theorem good_of_dvd {G H : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R)} (g : G ∈ (small 𝔖 R).matrix) (e : x.G - G = ϖ (𝔖.ι₀ R) ^ (n * 𝔖.N + 1) • H) : x.Good := by
  obtain ⟨u, d⟩ := x.det
  obtain ⟨h, a⟩ := exists_parahoric_unit_of_map_res_eq_one 𝔖.Tᶜ (H := 1 - (ϖ _ * u⁻¹.1) • (x.G.adjugate * H)) (by ext; simp [one_apply])
  obtain ⟨U, k⟩ : ∃ U : GL (Fin 𝔖.N) (𝔖.W₁ R), x.U.1 * (𝔖.step₀ R).Φ h.1 = U.1 := ⟨x.U * Φ₀ ((h, 1) : 𝔖.Gauge R), rfl⟩
  obtain ⟨h', b⟩ := exists_parahoric_unit_of_map_res_eq_one 𝔖.T (H := (U.1.map res).map (teich (𝔖.ι₁ R)) * U⁻¹.1) <| by
    rw [Matrix.map_mul, show ((U.1.map res).map (teich (𝔖.ι₁ R))).map res = U.1.map res from rfl, ← Matrix.map_mul, U.mul_inv]; simp
  refine .of_gauge (h⁻¹, h') (good_of_small (fun i j => ⟨res (U i j), ?_⟩) ?_)
  · rw [show (x.gauge (h⁻¹, h')).U.1 = h'.1.1 * x.U.1 * (𝔖.step₀ R).Φ h.1 from rfl, mul_assoc, b, k, U.inv_mul_cancel_right]; rfl
  · rwa [show (x.gauge (h⁻¹, h')).G = x.G * h.1.1 from rfl, a, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, mul_adjugate, smul_one_mul, smul_smul,
      ← d, mul_mul_mul_comm, u.inv_mul, mul_one, ← pow_succ', ← e, sub_sub_cancel]

theorem good (x : Exact 𝔖 R n) : x.Good := by
  let c := n * 𝔖.N + 1
  let G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R) := .of fun a b => ⟨fun i => if i < c then (x.G a b).coeff i else 0⟩
  choose H e using fun a b => dvd_of_roots (e := c) (z := 𝔖.map₀ (Root.into 𝔖 R c) (x.G a b - G a b))
    (fun i => ⟨Root.of ((x.G a b - G a b).coeff i), rfl⟩) (map_mem_tail _ (sub_mem_tail.2 (by simp +contextual [G])))
  refine .of_root c (good_of_dvd (G := G.map (𝔖.map₀ (Root.into 𝔖 R c))) (H := .of H) (fun a b => small_of_zero c fun i l => ?_) ?_)
  · simp [G, l.not_gt]
  · exact Matrix.ext fun a b => (map_sub ..).symm.trans (e a b)

theorem exists_lies (𝔖 : Setup) (n : ℕ) :
    ∃ Q, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : Exact 𝔖 S n), x.display.Lies Q := by
  by_contra! h
  choose S _ _ _ x h using h
  obtain ⟨y, e⟩ := exists_pi x
  obtain ⟨Q, k⟩ := y.good
  exact h Q (e Q ▸ k _ _)

end Exact
end ArthurParameters.Ambient.Hasse
