import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K K' K'' : PField p} {R S T n m k : Type} [NormedCommRing R] [NormedCommRing S] [NormedCommRing T]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {f : R →+* S} {g : S →+* T} {f' : R →+* T}

section
variable [Algebra (Unr p) R] [Algebra (Unr p) S] [Algebra (Unr p) T] {ρ : ContinuousWeilRep K R n} {δ : Kˣ →ₜ* Rˣ}

theorem Over.comp {ρ' ρ''} (k : Over g ρ' ρ'') (h : Over f ρ ρ') : Over (g.comp f) ρ ρ'' := ⟨k.hom.comp h.hom, by simp [h.eq, k.eq]⟩
theorem Spec.comp {δ' δ''} (k : Spec g δ' δ'') (h : Spec f δ δ') : Spec (g.comp f) δ δ'' := ⟨k.hom.comp h.hom, by simp [h.eq, k.eq]⟩
theorem Over.refl (ρ : ContinuousWeilRep K R n) : Over (.id R) ρ ρ := ⟨.id, fun _ _ _ => rfl⟩
theorem Spec.refl (δ : Kˣ →ₜ* Rˣ) : Spec (.id R) δ δ := ⟨.id, fun _ => rfl⟩

variable [Coef p R] [Coef p S] [Coef p T]

@[simp] theorem tw_one (x) : tw ρ 1 x = x := by ext; simp [tw_apply, Matrix.one_apply]
theorem tw_mul (v w x) : tw ρ (v * w) x = tw ρ v (tw ρ w x) := by
  ext
  simp only [tw_apply, map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, Subgroup.coe_mul, mul_smul, smul_comm v.1 (_ : R)]
  exact Finset.sum_comm

@[simp] theorem Over.map_id (h : Over (.id R) ρ ρ) (x) : h.map x = x := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls; simp [h.map_cls hc]
theorem Over.map_map {ρ' ρ''} (k : Over g ρ' ρ'') (h : Over f ρ ρ') (h' : Over f' ρ ρ'') (e : ∀ a, g (f a) = f' a) (x) :
    k.map (h.map x) = h'.map x := by
  obtain rfl : g.comp f = f' := RingHom.ext e
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  simp only [h.map_cls hc, k.map_cls (h.mem hc), h'.map_cls hc, Per.map_map]
@[simp] theorem Spec.map_id (h : Spec (.id R) δ δ) (x) : h.map x = x := h.over.map_id x
theorem Spec.map_map {δ' δ''} (k : Spec g δ' δ'') (h : Spec f δ δ') (h' : Spec f' δ δ'') (e : ∀ a, g (f a) = f' a) (x) :
    k.map (h.map x) = h'.map x := k.over.map_map h.over h'.over e x

theorem IsPeriod.mul_mul {ρ' : ContinuousWeilRep K R m} {ρ'' : ContinuousWeilRep K R k} {X Y Z} (b : IsPeriod Y ρ' ρ'') (a : IsPeriod X ρ ρ')
    (d : IsPeriod Z ρ ρ'') (e : Y * X = Z) (x) : b.mul (a.mul x) = d.mul x := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  simp [a.mul_cls hc, b.mul_cls (a.mem hc), d.mul_cls hc, e]

theorem Over.map_mul {τ : ContinuousWeilRep K R m} {ρ' τ' X Y} (h : Over f ρ ρ') (k : Over f τ τ') (a : IsPeriod X ρ τ) (b : IsPeriod Y ρ' τ')
    (e : X.map (Per.map h.hom) = Y) (x) : k.map (a.mul x) = b.mul (h.map x) := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  simp only [a.mul_cls hc, k.map_cls (a.mem hc), h.map_cls hc, b.mul_cls (h.mem hc), RingHom.map_mulVec, e]; rfl

variable {s t u : Weil p} {τ : ContinuousWeilRep K' R n}

@[simp] theorem Conj.pull_one (h : Conj 1 ρ ρ) (x) : h.pull x = x := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls; simp [h.pull_cls hc]
theorem Conj.pull_pull {τ' : ContinuousWeilRep K'' R n} (b : Conj t τ τ') (a : Conj s ρ τ) (d : Conj u ρ τ') (e : t * s = u) (x) :
    b.pull (a.pull x) = d.pull x := by
  subst e
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  rw [a.pull_cls hc, b.pull_cls (a.mem hc), d.pull_cls hc]; simp [mul_smul, mul_assoc]
theorem Over.map_pull {ρ' τ'} (h : Over f ρ ρ') (k : Over f τ τ') (a : Conj s ρ τ) (b : Conj s ρ' τ') (x) :
    k.map (a.pull x) = b.pull (h.map x) := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  rw [a.pull_cls hc, k.map_cls (a.mem hc), h.map_cls hc, b.pull_cls (h.mem hc)]
  exact congrArg _ (by ext; simp)
theorem Conj.pull_mul {ρ' : ContinuousWeilRep K R m} {τ' : ContinuousWeilRep K' R m} {X Y} (h : Conj s ρ τ) (k : Conj s ρ' τ') (a : IsPeriod X ρ ρ')
    (b : IsPeriod Y τ τ') (e : ∀ i j, s • X i j = Y i j) (x) : k.pull (a.mul x) = b.mul (h.pull x) := by
  obtain ⟨c, hc, rfl⟩ := x.exists_cls
  rw [a.mul_cls hc, k.pull_cls (a.mem hc), h.pull_cls hc, b.mul_cls (h.mem hc)]
  exact congrArg _ (by ext; simp [Matrix.mulVec, dotProduct, Finset.smul_sum, e])

def H.cast {δ' : Kˣ →ₜ* Rˣ} (e : δ = δ') : H δ ≃ₗ[R] H δ' := e ▸ .refl R _
@[simp] theorem H.cast_self (e : δ = δ) (x) : H.cast e x = x := rfl
end

variable [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra (PadicAlgCl p) S] {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Sˣ} {κ : Kˣ → PadicAlgCl p}

theorem Avoids.of_isUnit {u} (h : IsUnit ((δ u : R) - algebraMap _ R (κ u))) : Avoids δ κ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨u, rfl⟩) h

theorem avoids_iff [IsLocalRing R] : Avoids δ κ ↔ ∃ u, IsUnit ((δ u : R) - algebraMap _ R (κ u)) := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => .of_isUnit h⟩
  by_contra! k
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (h.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 k))))

theorem Avoids.map (a : Avoids δ κ) (h : Spec f δ η) (l : IsLin p f) : Avoids η κ := by
  simpa [Ideal.map_span, ← Set.range_comp, Function.comp_def, h.eq, l _, Ideal.map_top, Avoids] using congrArg (Ideal.map f) a

theorem IsLin.cp [CompleteSpace R] [CompleteSpace S] (l : IsLin p f) (hf : Continuous f) (x) : f (cp p R x) = cp p S x :=
  UniformSpace.Completion.induction_on x (isClosed_eq (hf.comp (isHom_scalarMap p R).cont) (isHom_scalarMap p S).cont) fun a => by
    rw [cp_coe_eq_algebraMap, cp_coe_eq_algebraMap, l]

variable [FiniteDimensional ℚ_[p] K]
theorem AvoidsH0Collisions.map (a : AvoidsH0Collisions δ) (h : Spec f δ η) (l : IsLin p f) : AvoidsH0Collisions η := fun m k => (a m k).map h l
theorem AvoidsH2Collisions.map (a : AvoidsH2Collisions δ) (h : Spec f δ η) (l : IsLin p f) : AvoidsH2Collisions η := fun m k => (a m k).map h l
theorem Off.map (a : Off δ) (h : Spec f δ η) (l : IsLin p f) : Off η := ⟨a.1.map h l, a.2.map h l⟩

end ArtinSoluble.L.Blk
