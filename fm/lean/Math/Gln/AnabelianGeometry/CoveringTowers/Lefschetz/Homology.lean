import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function Matrix

variable {p : ℕ} [Fact p.Prime] {E E' : Type} [Group E] [Group E'] {N U : Subgroup E}
  {N' U' : Subgroup E'}

theorem Lefschetz.eigenspaceTrace_comap (f : E →* E') (hf : Surjective f) [N'.Normal]
    {t : E' → PadicAlgCl p} (ht : ∀ n ∈ N', ∀ e, t (n * e) = t e) {χ : U' →* PadicAlgCl p}
    (hχ : ∀ u : U', u.1 ∈ N' → χ u = 1) (e : E) :
    eigenspaceTrace (fun x => t (f x)) (N'.comap f) (χ.comp (f.subgroupComap U')) e =
      eigenspaceTrace t N' χ (f e) := by
  let φ := QuotientGroup.map ((N'.comap f).subgroupOf (U'.comap f)) (N'.subgroupOf U')
    (f.subgroupComap U') fun _ h => h
  have hφ : Bijective φ := ⟨(injective_iff_map_eq_one φ).2 fun q => QuotientGroup.induction_on q
      fun x hx => (QuotientGroup.eq_one_iff x).2
        ((QuotientGroup.eq_one_iff (N := N'.subgroupOf U') (f.subgroupComap U' x)).1 hx),
    QuotientGroup.map_surjective_of_surjective _ _ _
      (QuotientGroup.mk_surjective.comp (f.subgroupComap_surjective U' hf)) _⟩
  rw [eigenspaceTrace, eigenspaceTrace, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective hf]
  refine congrArg _ (finsum_eq_of_bijective φ hφ fun q => ?_)
  obtain ⟨n, hn, h⟩ : ∃ n : U', n.1 ∈ N' ∧ (φ q).out = n * f.subgroupComap U' q.out :=
    ⟨(φ q).out / f.subgroupComap U' q.out, Subgroup.mem_subgroupOf.1
      (QuotientGroup.eq_iff_div_mem.1 ((φ q).out_eq.trans (congrArg φ q.out_eq).symm)), by simp⟩
  rw [h, _root_.mul_inv_rev, χ.map_mul, hχ n⁻¹ (inv_mem hn), mul_one, Subgroup.coe_mul, mul_assoc, ht _ hn,
    f.map_mul, MonoidHom.comp_apply, map_inv (f.subgroupComap U')]
  rfl

variable [TopologicalSpace E] [TopologicalSpace E']

namespace firstCohomology

def toHom (f : firstCohomology p N) : N →ₜ* Multiplicative (PadicAlgCl p) :=
  ⟨.mk' (fun x => .ofAdd (f.1 x)) f.2.2, f.2.1⟩

def ofHom (f : N →ₜ* Multiplicative (PadicAlgCl p)) : firstCohomology p N :=
  ⟨fun x => (f x).toAdd, f.continuous, f.toMonoidHom.map_mul⟩

theorem apply_mul (f : firstCohomology p N) (x y : N) : f.1 (x * y) = f.1 x + f.1 y := f.2.2 x y

theorem apply_inv (f : firstCohomology p N) (x : N) : f.1 x⁻¹ = -f.1 x := map_inv (toHom f) x

theorem apply_pow (f : firstCohomology p N) (x : N) (n : ℕ) : f.1 (x ^ n) = n • f.1 x :=
  map_pow (toHom f) x n

theorem apply_conj (f : firstCohomology p N) (x y : N) : f.1 (x * y * x⁻¹) = f.1 y := by
  simp [apply_mul, apply_inv]

variable (p) in
def comap (φ : N →ₜ* N') : firstCohomology p N' →ₗ[PadicAlgCl p] firstCohomology p N where
  toFun f := ofHom ((toHom f).comp φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p) in
def restrict (h : N ≤ U) : firstCohomology p U →ₗ[PadicAlgCl p] firstCohomology p N :=
  comap p ⟨Subgroup.inclusion h, continuous_inclusion h⟩

theorem restrict_apply (h : N ≤ U) (f : firstCohomology p U) (x : N) :
    (restrict p h f).1 x = f.1 (Subgroup.inclusion h x) := rfl

theorem restrict_injective [N.Normal] (h : N ≤ U) (hi : N.relIndex U ≠ 0) : Injective (restrict p h) :=
  fun f f' hf => Subtype.ext <| funext fun x => by
    have : f.1 (x ^ N.relIndex U) = f'.1 (x ^ N.relIndex U) :=
      congr(($hf).1 ⟨_, N.pow_relIndex_mem x.2⟩)
    simpa [apply_pow, hi] using this

theorem values_injective {S : Set N} (hS : TopologicallyGenerates S) :
    Injective (LinearMap.funLeft (PadicAlgCl p) _ (Subtype.val : S → N) ∘ₗ (firstCohomology p N).subtype) :=
  have : T2Space (Multiplicative (PadicAlgCl p)) := inferInstanceAs (T2Space (PadicAlgCl p))
  fun f f' h => congrArg ofHom (hS.hom_ext (f := toHom f) (g := toHom f') fun x hx => congrFun h ⟨x, hx⟩)

instance instFiniteDimensionalPadicAlgClSubtypeForallMemSubgroupSubmoduleOfIsTopologicallyFG [IsTopologicallyFG N] : FiniteDimensional (PadicAlgCl p) (firstCohomology p N) := by
  obtain ⟨S, hS, h⟩ := IsTopologicallyFG.exists_finite (H := N)
  have := hS.to_subtype
  exact Module.Finite.of_injective _ (values_injective h)

end firstCohomology

variable [IsTopologicalGroup E] [IsTopologicalGroup E'] [N.Normal]

theorem firstCohomologyMap_apply (e : E) (f : firstCohomology p N) (x : N) :
    (firstCohomologyMap p N e f).1 x = f.1 (MulAut.conjNormal e x) := rfl

theorem firstCohomologyMap_mul (e e' : E) :
    firstCohomologyMap p N (e * e') = firstCohomologyMap p N e' * firstCohomologyMap p N e := by
  ext
  simp [firstCohomologyMap_apply]

theorem firstCohomologyMap_of_mem {n : E} (hn : n ∈ N) : firstCohomologyMap p N n = 1 := by
  ext f x
  exact firstCohomology.apply_conj f ⟨n, hn⟩ x

theorem homologyTrace_eq (e : E) :
    homologyTrace p N e = LinearMap.trace _ _ (firstCohomologyMap p N e) := dite_eq_left ‹N.Normal›

theorem homologyTrace_mul_of_mem {n : E} (hn : n ∈ N) (e : E) :
    homologyTrace p N (n * e) = homologyTrace p N e := by
  simp only [homologyTrace_eq, firstCohomologyMap_mul, firstCohomologyMap_of_mem hn, mul_one]

theorem homologyTrace_eq_of_bijective {W : Type*} [AddCommGroup W] [Module (PadicAlgCl p) W]
    (i : W →ₗ[PadicAlgCl p] firstCohomology p N) (hi : Bijective i) {e : E}
    (a : Module.End (PadicAlgCl p) W) (ha : ∀ w, firstCohomologyMap p N e (i w) = i (a w)) :
    homologyTrace p N e = LinearMap.trace _ _ a := by
  rw [homologyTrace_eq, ← LinearMap.trace_conj' a (.ofBijective i hi)]
  exact congrArg _ (LinearMap.ext (hi.2.forall.2 fun w => by simp [ha]))

variable (p N) in
theorem exists_representation_homologyTrace [IsTopologicallyFG N] :
    ∃ (n : ℕ) (r : E →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, homologyTrace p N e = (r e).trace := by
  let b := Module.finBasis (PadicAlgCl p) (firstCohomology p N)
  obtain ⟨S, hS, h⟩ := IsTopologicallyFG.exists_finite (H := N)
  have := hS.to_subtype
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (firstCohomology.values_injective (p := p) h))
  let r (e : E) := (LinearMap.toMatrix b b (firstCohomologyMap p N e))ᵀ
  have hr (x) (hx : x ∈ N) : r x = 1 := by simp [r, firstCohomologyMap_of_mem hx]
  refine ⟨_, ⟨⟨⟨r, hr 1 N.one_mem⟩, fun e e' => ?_⟩, continuous_matrix fun i j => ?_⟩, hr, fun e => ?_⟩
  · simp [r, firstCohomologyMap_mul, LinearMap.toMatrix_mul]
  · have : Continuous fun e (x : S) => (firstCohomologyMap p N e (b i)).1 x :=
      continuous_pi fun x => (b i).2.1.comp
        (Continuous.subtype_mk (by fun_prop : Continuous fun e : E => e * x.1 * e⁻¹) _)
    exact ((b.coord j ∘ₗ l).continuous_on_pi.comp this).congr fun e =>
      (congrArg (b.coord j) (LinearMap.congr_fun hl (firstCohomologyMap p N e (b i)))).trans
        (LinearMap.toMatrix_apply b b (firstCohomologyMap p N e) j i).symm
  · rw [homologyTrace_eq, LinearMap.trace_eq_matrix_trace _ b]
    rfl

theorem homologyTrace_comap [CompactSpace E] [T2Space E'] (f : E →ₜ* E') (hf : Surjective f) [N'.Normal]
    (hN : IsClosed (N' : Set E')) (hker : f.toMonoidHom.ker ≤ derived (N'.comap f.toMonoidHom) 1) (e : E) :
    homologyTrace p (N'.comap f.toMonoidHom) e = homologyTrace p N' (f e) := by
  have : CompactSpace (N'.comap f.toMonoidHom) :=
    Profinite.compactSpace_of_isClosed (hN.preimage f.continuous)
  have : T2Space (Multiplicative (PadicAlgCl p)) := inferInstanceAs (T2Space (PadicAlgCl p))
  let φ : N'.comap f.toMonoidHom →ₜ* N' := Profinite.restrict f fun _ h => h
  have hφ : Surjective φ := f.toMonoidHom.subgroupComap_surjective N' hf
  rw [homologyTrace_eq (N := N')]
  refine homologyTrace_eq_of_bijective (firstCohomology.comap p φ) ⟨fun c c' h => ?_, fun c => ?_⟩ _
    fun c => Subtype.ext (funext fun x => congrArg c.1 (Subtype.ext ?_))
  · exact Subtype.ext (hφ.injective_comp_right (congrArg Subtype.val h))
  · have hc : φ.toMonoidHom.ker ≤ (firstCohomology.toHom c).toMonoidHom.ker := fun x hx =>
      Layer.apply_eq_one (firstCohomology.toHom c) (hker (congrArg Subtype.val hx))
    exact ⟨firstCohomology.ofHom (Profinite.descend φ hφ _ hc),
      Subtype.ext (funext (Profinite.descend_apply φ hφ _ hc))⟩
  · change f (e * x * e⁻¹) = f e * f x * (f e)⁻¹
    simp

theorem homologyTrace_eq_trace {ι : Type} [Fintype ι] (b : Layer N ≃ₜ* Multiplicative (ι → ℤ_[p])) {e : E}
    {A : Matrix ι ι ℤ_[p]}
    (hA : ∀ x, (b (Layer.mk N (MulAut.conjNormal e x))).toAdd = A *ᵥ (b (Layer.mk N x)).toAdd) :
    homologyTrace p N e = algebraMap ℚ_[p] _ (A.trace : ℤ_[p]) := by
  classical
  have : T2Space (Multiplicative (PadicAlgCl p)) := inferInstanceAs (T2Space (PadicAlgCl p))
  let j : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have hj : Continuous j := (continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val
  let i : (ι → PadicAlgCl p) →ₗ[PadicAlgCl p] firstCohomology p N :=
    Fintype.linearCombination _ fun l => ⟨fun x => j ((b (Layer.mk N x)).toAdd l),
      hj.comp ((continuous_apply l).comp (b.continuous.comp (Layer.mk N).continuous)), by simp⟩
  have hi (v x) : (i v).1 x = v ⬝ᵥ j ∘ (b (Layer.mk N x)).toAdd := by
    simp [i, Fintype.linearCombination_apply, dotProduct]
  choose x hx using fun l : ι => Layer.mk_surjective N (b.symm (.ofAdd (Pi.single l 1)))
  have hix (v l) : (i v).1 (x l) = v l := by simp [hi, hx, dotProduct, Pi.single_apply, apply_ite j]
  rw [homologyTrace_eq_of_bijective i ⟨fun v v' h => funext fun l => by rw [← hix v, h, hix], fun c => ?_⟩
    (toLin' (A.map j)ᵀ) fun v => ?_, trace_toLin'_eq, trace_transpose]
  · exact (AddMonoidHom.map_trace j A).symm
  · have hgen : TopologicallyGenerates (Set.range fun l => Layer.mk N (x l)) := by
      simp only [hx]
      exact (topologicallyGenerates_single p ι).range_comp
        (b.symm : Multiplicative (ι → ℤ_[p]) →ₜ* Layer N) b.symm.surjective
    have := hgen.hom_ext (f := Layer.lift (firstCohomology.toHom (i fun l => c.1 (x l))))
      (g := Layer.lift (firstCohomology.toHom c)) (Set.forall_mem_range.2 (hix _))
    exact ⟨fun l => c.1 (x l), Subtype.ext (funext fun y => DFunLike.congr_fun this (Layer.mk N y))⟩
  · ext y
    rw [firstCohomologyMap_apply, hi, hi, hA, toLin'_apply, mulVec_transpose, ← dotProduct_mulVec]
    exact congrArg _ (funext (j.map_mulVec _ _))

theorem firstCohomology.exists_restrict_eq (h : IsOpenIn N U) (hi : N.relIndex U ≠ 0)
    {f : firstCohomology p N} (hf : ∀ u ∈ U, firstCohomologyMap p N u f = f) :
    ∃ f', firstCohomology.restrict p h.le f' = f := by
  have := Subgroup.fintypeOfIndexNeZero hi
  have := QuotientGroup.discreteTopology h.isOpen
  let n (x : U) (q : U ⧸ N.subgroupOf U) : N :=
    ⟨(q.out * x * (q * x).out⁻¹ : U), by
      rw [← Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff]
      simp [mul_assoc]⟩
  have hn (q : U ⧸ N.subgroupOf U) : Continuous fun x : U => q.out * x * (q * x).out⁻¹ :=
    (continuous_const.mul continuous_id).mul ((continuous_of_discreteTopology
      (f := fun r : U ⧸ N.subgroupOf U => (q * r).out⁻¹)).comp QuotientGroup.continuous_mk)
  have hmem : (fun x => ∑ q, f.1 (n x q)) ∈ firstCohomology p U := by
    refine ⟨continuous_finsetSum _ fun q _ => f.2.1.comp ((hn q).subtype_val.subtype_mk _), fun x y => ?_⟩
    have hq (q) : n (x * y) q = n x q * n y (q * x) := Subtype.ext (by simp [n, mul_assoc])
    simp only [hq, apply_mul, Finset.sum_add_distrib]
    exact congrArg _ (Equiv.sum_comp (.mulRight (x : U ⧸ N.subgroupOf U)) fun q => f.1 (n y q))
  refine ⟨(N.relIndex U : PadicAlgCl p)⁻¹ • ⟨_, hmem⟩, Subtype.ext (funext fun x => ?_)⟩
  have hx : (Subgroup.inclusion h.le x : U ⧸ N.subgroupOf U) = 1 := (QuotientGroup.eq_one_iff _).2 x.2
  have (q : U ⧸ N.subgroupOf U) : f.1 (n (Subgroup.inclusion h.le x) q) = f.1 x := by
    rw [show n _ q = MulAut.conjNormal q.out.1 x from Subtype.ext (by simp [n, hx]),
      ← firstCohomologyMap_apply, hf _ q.out.2]
  change (N.relIndex U : PadicAlgCl p)⁻¹ * ∑ q, f.1 (n (Subgroup.inclusion h.le x) q) = _
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hi) _

theorem eigenspaceTrace_homologyTrace [IsTopologicallyFG N] (hN : N.relIndex U ≠ 0)
    {χ : U →* PadicAlgCl p} (hχ : ∀ u : U, u.1 ∈ N → χ u = 1) {W : Type*} [AddCommGroup W]
    [Module (PadicAlgCl p) W] (i : W →ₗ[PadicAlgCl p] firstCohomology p N) (hi : Injective i)
    (hW : ∀ f, (∃ w, i w = f) ↔ ∀ u : U, firstCohomologyMap p N u f = χ u • f) {e : E}
    (a : Module.End (PadicAlgCl p) W) (ha : ∀ w, firstCohomologyMap p N e (i w) = i (a w)) :
    eigenspaceTrace (homologyTrace p N) N χ e = LinearMap.trace _ _ a := by
  have := Subgroup.fintypeOfIndexNeZero hN
  have := Module.Finite.of_injective i hi
  let T (u : U) := χ u⁻¹ • firstCohomologyMap p N u
  have hT (u v : U) : T (u * v) = T v * T u := by
    simp only [T, _root_.mul_inv_rev, χ.map_mul, Subgroup.coe_mul, firstCohomologyMap_mul, smul_mul_smul_comm]
  have hout (u : U) : T (u : U ⧸ N.subgroupOf U).out = T u := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf U) u
    have : T n = 1 := by
      simp only [T, hχ n.1⁻¹ n⁻¹.2, firstCohomologyMap_of_mem (N := N) (n := n.1.1) n.2, one_smul]
    rw [hn, hT, this, one_mul]
  replace hW (f) : (∃ w, i w = f) ↔ ∀ u, T u f = f := (hW f).trans <| forall_congr' fun u => by
    simp only [T, LinearMap.smul_apply, map_inv, inv_smul_eq_iff₀ ((Group.isUnit u).map χ).ne_zero]
  let π := (N.relIndex U : PadicAlgCl p)⁻¹ • ∑ q : U ⧸ N.subgroupOf U, T q.out
  have hπ (u : U) : T u * π = π := by
    rw [mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Fintype.sum_equiv (.mulRight (u : U ⧸ N.subgroupOf U)) _ _ fun q => by
      rw [← hT, ← hout]; simp)
  have hπi (w) : π (i w) = i w := by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, (hW _).1 ⟨w, rfl⟩, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul (PadicAlgCl p)]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 hN) _
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  replace hr (w) : r (i w) = w := congr($hr w)
  have he : firstCohomologyMap p N e * π = i ∘ₗ a ∘ₗ r ∘ₗ π := LinearMap.ext fun f => by
    obtain ⟨w, hw⟩ := (hW (π f)).2 fun u => congr($(hπ u) f)
    simp [← hw, hr, ha]
  trans LinearMap.trace _ _ (firstCohomologyMap p N e * π)
  · simp [eigenspaceTrace, π, T, finsum_eq_sum_of_fintype, Finset.mul_sum, homologyTrace_eq,
      firstCohomologyMap_mul]
  · rw [he, LinearMap.trace_comp_comm' _ i]
    exact congrArg _ (LinearMap.ext fun w => by simp [hπi, hr])

theorem homologyTrace_eq_eigenspaceTrace [IsTopologicallyFG N] [U.Normal] (h : IsOpenIn N U)
    (hi : N.relIndex U ≠ 0) (e : E) :
    homologyTrace p U e = eigenspaceTrace (homologyTrace p N) N (1 : U →* PadicAlgCl p) e := by
  refine (homologyTrace_eq e).trans (eigenspaceTrace_homologyTrace hi (fun _ _ => rfl) _
    (firstCohomology.restrict_injective h.le hi) (fun f => ⟨?_, fun hf => ?_⟩) _ fun _ => rfl).symm
  · rintro ⟨f, rfl⟩ u
    rw [MonoidHom.one_apply, one_smul]
    exact Subtype.ext (funext fun x => firstCohomology.apply_conj f u (Subgroup.inclusion h.le x))
  · exact firstCohomology.exists_restrict_eq h hi fun u hu => by simpa using hf ⟨u, hu⟩

end MainClauses.AnabelianReciprocity.Tower
