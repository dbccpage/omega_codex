import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.Lemmas
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing Br
variable {n : ℕ} {B : Br} {φ : B.A →+* PointCoefficients} {α : Fin n → Circle}
def HomogeneousPart (n : ℕ) (m : ℤ) : Submodule ℤ (WeightLaurentPolynomials n) := Submodule.span ℤ (tm '' {ν | ∑ i, ν i = m})
theorem mem_homogeneousPart_iff {m : ℤ} {f : WeightLaurentPolynomials n} : f ∈ HomogeneousPart n m ↔ ∀ ν ∈ f.coeff.support, ∑ i, ν i = m := ⟨fun h ν => not_imp_not.1 fun o => Finsupp.notMem_support_iff.2 (Submodule.span_induction (p := fun f _ => co ν f = 0)
  (by rintro _ ⟨a, e, rfl⟩; exact (coeff_monomial_weight a ν).trans (if_neg fun z : a = ν => o (z ▸ e))) (map_zero _) (fun _ _ _ _ p q => by rw [map_add, p, q, add_zero]) (fun _ _ _ p => by rw [map_zsmul, p, smul_zero]) h),
  fun h => eq_sum_coeff_smul_monomial₂ f ▸ sum_mem fun a e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, h a e, rfl⟩)⟩
theorem mul_mem_homogeneousPart {l m : ℤ} {f g : WeightLaurentPolynomials n} (a : f ∈ HomogeneousPart n l) (b : g ∈ HomogeneousPart n m) : f * g ∈ HomogeneousPart n (l + m) := by
  rw [eq_sum_coeff_smul_monomial₂ f, eq_sum_coeff_smul_monomial₂ g, Finset.sum_mul_sum]
  exact sum_mem fun ν p => sum_mem fun μ q => by
    rw [smul_mul_smul_comm, ← monomial_add_weight]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp [Finset.sum_add_distrib, mem_homogeneousPart_iff.1 a ν p, mem_homogeneousPart_iff.1 b μ q], rfl⟩)
theorem bar_mem_homogeneousPart {m : ℤ} {f : WeightLaurentPolynomials n} (a : f ∈ HomogeneousPart n m) : bar f ∈ HomogeneousPart n (-m) := mem_homogeneousPart_iff.2 fun ν p => by
  simp [← mem_homogeneousPart_iff.1 a (-ν) (by simpa [co_bar] using p)]
theorem pow_mem_homogeneousPart {m : ℤ} {f : WeightLaurentPolynomials n} (a : f ∈ HomogeneousPart n m) (k : ℕ) : f ^ k ∈ HomogeneousPart n (k * m) := k.rec (Submodule.subset_span ⟨0, by simp, rfl⟩) fun k i => by simpa [pow_succ, add_mul] using mul_mem_homogeneousPart i a
theorem esymm_one_mem_homogeneousPart : es n 1 ∈ HomogeneousPart n 1 := es1 ▸ sum_mem fun i _ => Submodule.subset_span ⟨_, by simp [e1], rfl⟩
theorem pushforward_esymm_one : pu α (es n 1) = ms α := by simp [es1, ms, tm, pushforward_single₃, mon, e1, Pi.single_apply]
theorem inj {m : ℤ} {f g : WeightLaurentPolynomials n} (a : f ∈ HomogeneousPart n m) (b : g ∈ HomogeneousPart n m) : ∃ h, ∀ α, NoRel α h → pu α f = pu α g → f = g := by
  let S := (f - g).coeff.support
  obtain ⟨h, e⟩ := ((S ×ˢ S ×ˢ Finset.univ).image fun p => (p.1 p.2.2 - p.2.1 p.2.2).natAbs).bddAbove
  refine ⟨h, fun α r z => sub_eq_zero.1 (AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn S (f := mon α) (fun ν p μ q y => by_contra fun o => r (ν - μ) (sub_ne_zero.2 o) ?_ (fun i => ?_) ?_)
    (fun _ => id) (by simp) (by rw [← coeff_pu_eq_mapDomain, ← coeff_pu_eq_mapDomain, map_sub, z, sub_self, map_zero])))⟩
  · simp [mem_homogeneousPart_iff.1 (sub_mem a b) ν p, mem_homogeneousPart_iff.1 (sub_mem a b) μ q]
  · have := e (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (a := (ν, μ, i)) (by simpa using ⟨p, q⟩)))
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  simpa [mon, zpow_sub, Finset.prod_mul_distrib, mul_inv_eq_one] using y
def HasBasedDegree (r : B.A) (m : ℤ) : Prop := ∃ a c : ℕ, m = a - c ∧ 0 ≤ B.b.repr r ∧ 0 ≤ B.b.repr (B.x ^ a * B.s B.x ^ c - r)
theorem nn_add {v w : B.A} (a : 0 ≤ B.b.repr v) (b : 0 ≤ B.b.repr w) : 0 ≤ B.b.repr (v + w) := map_add B.b.repr v w ▸ add_nonneg a b
theorem HasBasedDegree.mul {r t : B.A} {l m : ℤ} (p : HasBasedDegree r l) (q : HasBasedDegree t m) : HasBasedDegree (r * t) (l + m) :=
  let ⟨a, c, e, x, y⟩ := p; let ⟨a', c', e', x', y'⟩ := q
  ⟨a + a', c + c', by omega, nn_mul x x', by convert nn_add (nn_mul y (nn_add y' x')) (nn_mul x y') using 2; ring⟩
theorem HasBasedDegree.s {r : B.A} {m : ℤ} (p : HasBasedDegree r m) : HasBasedDegree (B.s r) (-m) := let ⟨a, c, e, x, y⟩ := p; ⟨c, a, by omega, nn_s x, by simpa [mul_comm] using nn_s y⟩
theorem HasBasedDegree.blk {r : B.A} {m : ℤ} (p : HasBasedDegree r m) {u} (o : B.b.repr r u ≠ 0) : HasBasedDegree (B.b u) m := let ⟨a, c, e, x, y⟩ := p; ⟨a, c, e, nn_b u, by simpa using nn_add y (nn_sub x o)⟩
theorem HasBasedDegree.uq {u} {l m : ℤ} (p : HasBasedDegree (B.b u) l) (q : HasBasedDegree (B.b u) m) : l = m := by_contra fun o => by
  obtain ⟨a, c, e, -, y⟩ := p.mul q.s
  have := y B.o
  simp [B.gr a c (by omega), B.ort] at this
theorem dg (u) : ∃ m, HasBasedDegree (B.b u) m := let ⟨a, c, e⟩ := le_gen u; ⟨_, a, c, rfl, nn_b u, e⟩
theorem pt_nn (h : B.IsPt φ α) {v} (a : 0 ≤ B.b.repr v) (η) : 0 ≤ (φ v).coeff η := nn_ind (p := fun v => 0 ≤ (φ v).coeff η) (h.2.2.1 · η) (by simp) (fun _ _ p q => by rw [map_add]; exact add_nonneg p q) a
theorem mass (f : WeightLaurentPolynomials n) : tr (ad 0 (pu α f)) = ev 1 f := laurent_addHom_ext (f := (tr.comp ((ad 0).comp (pu α))).toAddMonoidHom) (g := (ev 1).toAddMonoidHom) (fun a => by simp [ev, tm, pushforward_single₃, ad, mon]) f
theorem lift {r : B.A} {m : ℤ} (p : HasBasedDegree r m) : ∃ T : Set (WeightLaurentPolynomials n), T.Finite ∧ (∀ f ∈ T, f ∈ HomogeneousPart n m ∧ ∀ η, 0 ≤ f.coeff η) ∧ ∀ φ α, B.IsPt φ α → ∃ f ∈ T, φ r = pu α f := by
  obtain ⟨a, c, rfl, x, y⟩ := p
  let S := (es n 1 ^ a * bar (es n 1) ^ c).coeff.support
  refine ⟨AddMonoidAlgebra.coeff ⁻¹' Set.Icc 0 (Finsupp.indicator S fun _ _ => B.d r), (Set.finite_Icc _ _).preimage AddMonoidAlgebra.coeff_injective.injOn, fun f e => ⟨mem_homogeneousPart_iff.2 fun ν o => ?_, e.1⟩, fun φ α h => ?_⟩
  · refine (mem_homogeneousPart_iff.1 (mul_mem_homogeneousPart (pow_mem_homogeneousPart esymm_one_mem_homogeneousPart a) (pow_mem_homogeneousPart (bar_mem_homogeneousPart esymm_one_mem_homogeneousPart) c)) ν (by_contra fun z => Finsupp.mem_support_iff.1 o (((e.2 ν).trans_eq (Finsupp.indicator_of_notMem z _)).antisymm (e.1 ν)))).trans (by ring)
  have : ∀ z ∈ (φ r).coeff.support, ∃ ν ∈ S, mon α ν = z := fun z o => Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 fun e => Finsupp.mem_support_iff.1 o (by
    have := pt_nn h y z
    rw [← coeff_pu_eq_mapDomain, map_mul, map_pow, map_pow, pushforward_bar, pushforward_esymm_one, ← h.1, ← h.2.1, ← map_pow, ← map_pow, ← map_mul] at e
    rw [map_sub, coeff_sub, Finsupp.sub_apply, e, sub_nonneg] at this
    exact this.antisymm (pt_nn h x z))))
  choose! σ s t using this
  let f : WeightLaurentPolynomials n := .ofCoeff ((φ r).coeff.mapDomain σ)
  have e : φ r = pu α f := coeff_injective (by rw [coeff_pu_eq_mapDomain, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := mon α ∘ σ) (g := id) t, Finsupp.mapDomain_id])
  have o : 0 ≤ f.coeff := Finsupp.mapDomain_nonneg (pt_nn h x)
  refine ⟨f, ⟨o, fun ν => ?_⟩, e⟩
  by_cases z : ν ∈ f.coeff.support
  · obtain ⟨_, i, j⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support z)
    have := h.2.2.2 r
    rw [e, mass, ev1, Int.cast_inj] at this
    rw [Finsupp.indicator_of_mem (j ▸ s _ i), ← this]
    simpa [← sh_eq, sh] using Finset.single_le_sum (fun μ _ => o μ) z
  rw [Finsupp.notMem_support_iff.1 z, Finsupp.indicator_apply]
  split_ifs
  exacts [nn_d x, le_rfl]
theorem pat : BasedRingFirstStatement := fun n B U φ α h r => by
  have : ∀ u, ∃ f : WeightLaurentPolynomials n, (∀ m, HasBasedDegree (B.b u) m → f ∈ HomogeneousPart n m) ∧ (∀ η, 0 ≤ f.coeff η) ∧ ∀ᶠ k in U, φ k (B.b u) = pu (α k) f := fun u => by
    obtain ⟨m, p⟩ := dg u
    obtain ⟨T, a, b, c⟩ := lift (n := n) p
    obtain ⟨f, d, e⟩ := (U.eventually_exists_mem_iff a).1 (.of_forall fun k => c _ _ (h k))
    exact ⟨f, fun l q => p.uq q ▸ (b f d).1, (b f d).2, e⟩
  choose f a b c using this
  obtain ⟨Φ, rfl⟩ : ∃ Φ : B.A →+ WeightLaurentPolynomials n, (fun u => Φ (B.b u)) = f := ⟨(B.b.constr ℤ f).toAddMonoidHom, funext (B.b.constr_basis ℤ f)⟩
  have e : ∀ t, ∀ᶠ k in U, φ k t = pu (α k) (Φ t) := B.ind c (by simp) (fun _ _ p q => (p.and q).mono fun k y => by simp only [map_add, y.1, y.2]) fun _ _ p => p.mono fun k y => by simp only [map_zsmul, y]
  have i : ∀ {t m g}, HasBasedDegree t m → g ∈ HomogeneousPart n m → (∀ᶠ k in U, φ k t = pu (α k) g) → Φ t = g := fun {t m g} p q y => by
    obtain ⟨l, z⟩ := inj (f := Φ t) (by rw [B.eq_sum t, map_sum]; exact sum_mem fun u o => by rw [map_zsmul]; exact Submodule.smul_mem _ _ (a u m (p.blk (Finsupp.mem_support_iff.1 o)))) q
    obtain ⟨k, x, y, w⟩ := ((r l).and (y.and (e t))).exists
    exact z _ x (w.symm.trans y)
  have m : ∀ s t, Φ (s * t) = Φ s * Φ t := B.ind (fun u => B.ind (fun w => let ⟨_, p⟩ := dg u; let ⟨_, q⟩ := dg w
      i (p.mul q) (mul_mem_homogeneousPart (a u _ p) (a w _ q)) (((c u).and (c w)).mono fun k y => by rw [map_mul, map_mul, y.1, y.2])) (by simp) (fun _ _ p q => by simp only [mul_add, map_add, p, q]) fun _ _ p => by rw [mul_smul_comm, map_zsmul, map_zsmul, p, mul_smul_comm])
    (by simp) (fun _ _ p q _ => by simp only [add_mul, map_add, p, q]) fun _ _ p _ => by rw [smul_mul_assoc, map_zsmul, map_zsmul, p, smul_mul_assoc]
  refine ⟨⟨⟨⟨Φ, i ⟨0, 0, rfl, pow_zero B.x ▸ nn_pow nn_x 0, by simp⟩ (by simpa using pow_mem_homogeneousPart esymm_one_mem_homogeneousPart 0) (by simp)⟩, m⟩, Φ.map_zero, Φ.map_add⟩, ⟨i ⟨1, 0, rfl, nn_x, by simp⟩ esymm_one_mem_homogeneousPart (.of_forall fun k => (h k).1.trans pushforward_esymm_one.symm),
    show ∀ t, Φ (B.s t) = bar (Φ t) from B.ind (fun u => let ⟨_, p⟩ := dg u; i p.s (bar_mem_homogeneousPart (a u _ p)) ((c u).mono fun k y => by rw [(h k).2.1, y, pushforward_bar])) (by simp)
      (fun _ _ p q => by simp only [map_add, p, q]) fun _ _ p => by simp only [map_zsmul, p], b, fun t => ?_⟩, e⟩
  obtain ⟨k, y⟩ := (e t).exists
  rw [← (h k).2.2.2, y, mass]; rfl
end UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
