import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Homology

open Matrix

variable {R ι : Type} [CommRing R] [Fintype ι] {a b : ι → R} (h : ∑ i, a i * b i = 0)

variable (b) in
abbrev cycles : Submodule R (ι → R) := LinearMap.ker (Fintype.linearCombination R b)

theorem mem_cycles {v : ι → R} : v ∈ cycles b ↔ v ⬝ᵥ b = 0 := Iff.rfl

def mk : cycles b →ₗ[R] Homology a b h := Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk h) := Submodule.mkQ_surjective _

theorem mk_eq_zero (v : cycles b) : mk h v = 0 ↔ ∃ t : R, v.1 = t • a := by
  rw [mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  exact exists_congr fun t => eq_comm.trans Subtype.ext_iff

theorem mk_eq_mk (v w : cycles b) : mk h v = mk h w ↔ ∃ t : R, v.1 - w.1 = t • a := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  rfl

variable (b) in
def koszul [DecidableEq ι] (i j : ι) : cycles b :=
  ⟨b i • Pi.single j 1 - b j • Pi.single i 1, mem_cycles.2 (by simp [mul_comm])⟩

variable [IsDomain R]

omit [Fintype ι] in
theorem ne_zero_of_depth {x : ι → R} {k : ℕ} (hx : HasDepthGE R (.span (Set.range x)) (k + 1)) :
    x ≠ 0 := fun h0 =>
  one_ne_zero (α := R) (Koszul.cochain_zero (hx.of_le (by omega)) fun i => by simp [h0])

theorem isTorsionFree (ha : HasDepthGE R (.span (Set.range a)) 3) :
    Module.IsTorsionFree R (Homology a b h) := by
  refine .of_smul_eq_zero fun c m hm => or_iff_not_imp_left.2 fun hc => ?_
  obtain ⟨v, rfl⟩ := mk_surjective h m
  rw [← map_smul, mk_eq_zero] at hm
  obtain ⟨t, ht⟩ := hm
  have ht (i) : c * v.1 i = t * a i := congrFun ht i
  obtain ⟨s, hs⟩ := Koszul.cochain_one (ha.of_le (by omega)) (a := v.1) fun i j =>
    mul_left_cancel₀ hc (by simp only [smul_eq_mul]; linear_combination a i * ht j - a j * ht i)
  exact (mk_eq_zero h v).2 ⟨s, funext fun i => (hs i).trans (mul_comm _ _)⟩

theorem isReflexive [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (ha : HasDepthGE R (.span (Set.range a)) 3) : Module.IsReflexive R (Homology a b h) := by
  have := isTorsionFree h ha
  refine ReflexiveModule.of_forall_prime fun π c hπ hc m m' hm => ?_
  obtain ⟨v, rfl⟩ := mk_surjective h m
  obtain ⟨v', rfl⟩ := mk_surjective h m'
  rw [← map_smul, ← map_smul, mk_eq_mk] at hm
  obtain ⟨t, ht⟩ := hm
  have ht (i) : c * v.1 i - π * v'.1 i = t * a i := congrFun ht i
  have hw (i j) : π ∣ a i * v.1 j - a j * v.1 i := (hπ.dvd_or_dvd (a := c)
    ⟨a i * v'.1 j - a j * v'.1 i, by linear_combination a i * ht j - a j * ht i⟩).resolve_left hc
  choose w hw using hw
  obtain ⟨k, hk⟩ := Koszul.cochain_two ha (a := w) fun i j k => mul_left_cancel₀ hπ.ne_zero (by
    simp only [smul_eq_mul]
    linear_combination -a i * hw j k + a j * hw i k - a k * hw i j)
  obtain ⟨s, hs⟩ := Koszul.cochain_one (ha.of_le (by omega)) (a := v.1 - π • k) fun i j => by
    simp only [smul_eq_mul, Pi.sub_apply, Pi.smul_apply] at hk ⊢
    linear_combination hw i j + π * hk i j
  have hs : v.1 - π • k = s • a := funext fun i => (hs i).trans (mul_comm _ _)
  have hkb : k ⬝ᵥ b = 0 := by
    simpa [mem_cycles.1 v.2, show a ⬝ᵥ b = 0 from h, hπ.ne_zero] using congrArg (· ⬝ᵥ b) hs
  exact ⟨mk h ⟨k, hkb⟩, by rw [← map_smul, mk_eq_mk]; exact ⟨s, hs⟩⟩

theorem exists_chainMap {α : R →+* R} (ha : HasDepthGE R (.span (Set.range a)) 3)
    (hb : HasDepthGE R (.span (Set.range (α ∘ b))) 4) (φ : Homology a b h →ₛₗ[α] Homology a b h) :
    ∃ (f : Matrix ι ι R) (c t : R), f *ᵥ b = c • (α ∘ b) ∧ (α ∘ a) ᵥ* f = t • a ∧
      ∀ v : cycles b, ∃ w : cycles b, w.1 = (α ∘ v.1) ᵥ* f ∧ φ (mk h v) = mk h w := by
  classical
  have := isTorsionFree h ha
  choose y hy using fun i j => mk_surjective h (φ (mk h (koszul b i j)))
  have ht (i j k) : ∃ t : R,
      α (b i) • (y j k).1 - α (b j) • (y i k).1 + α (b k) • (y i j).1 = t • a := by
    refine (mk_eq_zero h (α (b i) • y j k - α (b j) • y i k + α (b k) • y i j)).1 ?_
    have : b i • koszul b j k - b j • koszul b i k + b k • koszul b i j = 0 := Subtype.ext (by
      simp only [koszul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero]
      module)
    simpa only [map_add, map_sub, map_smulₛₗ, RingHom.id_apply, map_zero, hy]
      using congrArg (fun v => φ (mk h v)) this
  choose t ht using ht
  obtain ⟨s, hs⟩ := Koszul.cochain_three hb (a := t) fun i j k l =>
    smul_left_injective R (ne_zero_of_depth ha) (by
      simp only [smul_eq_mul, Function.comp_apply, sub_smul, add_smul, mul_smul, ← ht]
      module)
  let y' (i j) : cycles b := y i j - s i j • ⟨a, h⟩
  have hy' (i j) : mk h (y' i j) = φ (mk h (koszul b i j)) :=
    ((mk_eq_mk h _ _).2 ⟨-s i j, by simp [y']⟩).trans (hy i j)
  obtain ⟨f, hf⟩ := Koszul.cochain_two ((hb.of_le (by omega)).of_flat (ι → R))
    (a := fun i j => (y' i j).1) fun i j k => by
      have := ht i j k
      simp only [hs, y', smul_eq_mul, Function.comp_apply, Submodule.coe_sub, Submodule.coe_smul] at this ⊢
      linear_combination (norm := module) this
  obtain ⟨c, hc⟩ := Koszul.cochain_one (hb.of_le (by omega)) (a := fun i => f i ⬝ᵥ b) fun i j => by
    simpa [hf, sub_eq_zero] using mem_cycles.1 (y' i j).2
  have hc : Matrix.of f *ᵥ b = c • (α ∘ b) := funext fun i => (hc i).trans (mul_comm _ _)
  have key (v : cycles b) : ∃ w : cycles b, w.1 = (α ∘ v.1) ᵥ* Matrix.of f ∧ φ (mk h v) = mk h w := by
    have hv : ∑ j, v.1 j * b j = 0 := v.2
    have hv' : ∑ j, α (v.1 j) * α (b j) = 0 := by simpa using congrArg α hv
    let w : cycles b := ⟨(α ∘ v.1) ᵥ* Matrix.of f, mem_cycles.2 (by
      rw [← dotProduct_mulVec, hc, dotProduct_smul]
      exact mul_eq_zero_of_right _ hv')⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_of_depth hb)
    have sum (x u : ι → R) (e : ι → ι → R) (h0 : ∑ j, u j * x j = 0) :
        ∑ j, u j • (x i • e j - x j • e i) = x i • ∑ j, u j • e j := by
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, h0, zero_smul,
        sub_zero, Finset.smul_sum, mul_comm (x i)]
    have h₁ : b i • v = ∑ j, v.1 j • koszul b i j := Subtype.ext (by
      simp only [koszul, Submodule.coe_sum, Submodule.coe_smul]
      rw [sum b v.1 (fun j => Pi.single j 1) hv, ← pi_eq_sum_univ'])
    have h₂ : α (b i) • w = ∑ j, α (v.1 j) • y' i j := Subtype.ext (by
      simp only [Submodule.coe_sum, Submodule.coe_smul, hf]
      rw [sum (α ∘ b) (fun j => α (v.1 j)) f hv']
      exact congrArg _ (vecMul_eq_sum _ _))
    refine ⟨w, rfl, smul_right_injective _ hi ?_⟩
    change α (b i) • _ = α (b i) • _
    rw [← φ.map_smulₛₗ, ← (mk h).map_smul, ← (mk h).map_smul, h₁, h₂]
    simp only [map_sum, map_smulₛₗ, RingHom.id_apply, hy']
  obtain ⟨w, hw, hw'⟩ := key ⟨a, h⟩
  rw [(mk_eq_zero h ⟨a, h⟩).2 ⟨1, (one_smul _ _).symm⟩, map_zero, eq_comm, mk_eq_zero, hw] at hw'
  exact hw'.elim fun t ht => ⟨_, c, t, hc, ht, key⟩

theorem exists_homotopy (ha : a ≠ 0) (hb : HasDepthGE R (.span (Set.range b)) 4) {D : Matrix ι ι R}
    (hD : ∀ v : cycles b, ∃ t : R, v.1 ᵥ* D = t • a) :
    ∃ u s : ι → R, D = vecMulVec b u + vecMulVec s a := by
  classical
  have ht (i j) : ∃ t : R, b i • D.row j - b j • D.row i = t • a := by
    simpa only [koszul, sub_vecMul, smul_vecMul, single_one_vecMul] using hD (koszul b i j)
  choose t ht using ht
  obtain ⟨s, hs⟩ := Koszul.cochain_two (hb.of_le (by omega)) (a := t) fun i j k =>
    smul_left_injective R ha (by
      simp only [smul_eq_mul, sub_smul, add_smul, mul_smul, ← ht]
      module)
  obtain ⟨u, hu⟩ := Koszul.cochain_one ((hb.of_le (by omega)).of_flat (ι → R))
    (a := fun i => D.row i - s i • a) fun i j => by
      have := ht i j
      simp only [hs, smul_eq_mul] at this
      linear_combination (norm := module) this
  exact ⟨u, s, Matrix.ext fun i j => sub_eq_iff_eq_add.1 (congrFun (hu i) j)⟩

omit [IsDomain R] in
theorem dotProduct_mem (u x : ι → R) : u ⬝ᵥ x ∈ Ideal.span (Set.range x) :=
  Ideal.mem_span_range_iff_exists_fun.2 ⟨u, rfl⟩

theorem apply_mem_span [IsLocalRing R] (α : R ≃+* R) (ha : HasDepthGE R (.span (Set.range a)) 3)
    (hb : ∀ β : R ≃+* R, HasDepthGE R (.span (Set.range (β ∘ b))) 4)
    (ha' : Ideal.span (Set.range a) ≠ ⊤) (hb' : Ideal.span (Set.range b) ≠ ⊤)
    (φ : Homology a b h →ₛₗ[(α : R →+* R)] Homology a b h) (hφ : Function.Bijective φ) (i : ι) :
    α (a i) ∈ Ideal.span (Set.range a) ∧ α (b i) ∈ Ideal.span (Set.range b) := by
  classical
  choose ψ hψ using hφ.2
  obtain ⟨f, c, t, hc, ht, hf⟩ := exists_chainMap h (α := α) ha (hb α) φ
  obtain ⟨f', c', t', hc', ht', hf'⟩ := exists_chainMap h (α := α.symm) ha (hb α.symm)
    ⟨⟨ψ, fun v w => hφ.1 (by simp only [map_add, hψ])⟩, fun s v => hφ.1 (by simp [hψ])⟩
  simp only [RingHom.coe_coe] at hc ht hf hc' ht' hf'
  have hmap (v : ι → R) : α ∘ ((α.symm ∘ v) ᵥ* f') = v ᵥ* f'.map α := by
    ext j
    simp [vecMul, dotProduct]
  have hc'' : f'.map α *ᵥ (α ∘ b) = α c' • b := by
    ext j
    simpa [mulVec, dotProduct] using congrArg α (congrFun hc' j)
  have ht'' : a ᵥ* f'.map α = α t' • (α ∘ a) := by
    rw [← hmap, ht']
    ext j
    simp
  have hb₀ : HasDepthGE R (.span (Set.range b)) 4 := hb (.refl R)
  obtain ⟨u, s, hD⟩ := exists_homotopy (ne_zero_of_depth ha) hb₀ (D := f'.map α * f - 1) fun v => by
    obtain ⟨w, hw, h₁⟩ := hf' v
    obtain ⟨w', hw', h₂⟩ := hf w
    rw [vecMul_sub, vecMul_one, ← vecMul_vecMul, ← hmap, ← hw, ← hw', ← mk_eq_mk h, ← h₂, ← h₁]
    exact hψ _
  have hab : a ⬝ᵥ b = 0 := h
  have unit {x u : ι → R} {c c' : R} (hx : Ideal.span (Set.range x) ≠ ⊤) (h0 : x ≠ 0)
      (h : c • c' • x - x = (u ⬝ᵥ x) • x) : IsUnit c := by
    have : c * c' - u ⬝ᵥ x = 1 := smul_left_injective R h0 (by linear_combination (norm := module) h)
    by_contra hc
    exact (IsLocalRing.maximalIdeal R).one_notMem (this ▸ sub_mem (Ideal.mul_mem_right _ _ hc)
      (IsLocalRing.le_maximalIdeal hx (dotProduct_mem u x)))
  have h₁ : IsUnit c := unit (c' := α c') (u := u) hb' (ne_zero_of_depth hb₀) (by
    simpa [sub_mulVec, add_mulVec, ← mulVec_mulVec, hc, mulVec_smul, hc'', vecMulVec_mulVec, hab]
      using congrArg (· *ᵥ b) hD)
  have h₂ : IsUnit (α t') := unit (c' := t) (u := s) ha' (ne_zero_of_depth ha) (by
    simpa [vecMul_sub, vecMul_add, ← vecMul_vecMul, ht, smul_vecMul, ht'', vecMul_vecMulVec, hab,
      dotProduct_comm s] using congrArg (a ᵥ* ·) hD)
  constructor
  · rw [← Ideal.unit_mul_mem_iff_mem _ h₂, ← show _ = α t' * α (a i) from congrFun ht'' i, ← mulVec_transpose]
    exact dotProduct_mem _ _
  · rw [← Ideal.unit_mul_mem_iff_mem _ h₁, ← show _ = c * α (b i) from congrFun hc i]
    exact dotProduct_mem _ _

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Homology
