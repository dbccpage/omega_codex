import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilCohomology
open PadicHodge Filter Topology UniformSpace
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n : Type} [NormedCommRing R] [Fintype n] [DecidableEq n]

structure IsScale (T : R) : Prop where
  unit : IsUnit T
  lt : ‖T‖ < 1
  mul : ∀ x, ‖T * x‖ = ‖T‖ * ‖x‖

variable (K) in
structure InertiaSubgroupWithElement where
  L : PField p
  fin : FiniteDimensional ℚ_[p] L
  le : K ≤ L
  γ : weil K
  mem : γ.1 ∈ inertia L
  ne : cyc γ.1 ≠ 1
  lt : ‖(cyc γ.1 : ℤ_[p]) - 1‖ < 1

structure InertiaSubgroupWithElement.Near (U : InertiaSubgroupWithElement K) (c : ℕ) (T : R) (ρ : ContinuousWeilRep K R n) : Prop where
  scale : IsScale T
  prime : ‖(p : R)‖ ≤ ‖T‖ ^ c
  ker : ∀ w : weil K, w.1 ∈ inertia U.L → cyc w.1 = 1 → ∀ i j, ‖(ρ w - 1) i j‖ ≤ ‖T‖ ^ c
  gen : ∀ i j, ‖(ρ U.γ - (1 + T) • 1 : Matrix n n R) i j‖ ≤ ‖T‖ ^ c

variable (p) in
def centre (l τ : ℝ) : ℝ := Real.logb p (l * ((p - 1) / p) * -Real.logb p τ)

def InertiaSubgroupWithElement.centre (U : InertiaSubgroupWithElement K) (T : R) : ℝ := Blk.centre p ‖(cyc U.γ.1 : ℤ_[p]) - 1‖ ‖T‖

def about (s : ℝ) : Ivl := ⟨(s - 1 / 2, s + 1 / 2), by dsimp only; linarith⟩

variable [Algebra (Unr p) R] {J J' J'' : Ivl}

namespace Ann

instance : IsUltrametricDist (Ann p R J) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm <|
  (dense p R J).induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun u v => by
    simpa only [← map_add, norm_of] using Pre.size_add J u v

theorem norm_algebraMap_le (x : R) : ‖algebraMap R (Ann p R J) x‖ ≤ ‖x‖ :=
  (norm_of J (Pre.inl p x)).trans_le <| Pre.IsSumOfBoundedTerms.size_le
    (by simpa [Pre.mon] using Pre.IsSumOfBoundedTerms.mon (p := p) (J := J) (M := ‖x‖) x 1 1 (by simp)) (norm_nonneg _)

instance : IsBoundedSMul R (Ann p R J) := .of_norm_smul_le fun a x => by
  rw [Algebra.smul_def]; exact norm_mul_le_of_le (norm_algebraMap_le a) le_rfl

unseal Ann Ann.of in
theorem exists_lift {B : Type} [NormedCommRing B] [CompleteSpace B] (F : Pre p R →+* B) (M : ℝ) (h : ∀ u, ‖F u‖ ≤ M * Pre.size J u) :
    ∃ G : Ann p R J →+* B, (∀ u, G (of J u) = F u) ∧ Continuous G ∧ ∀ x, ‖G x‖ ≤ M * ‖x‖ := by
  let F' : PreAnn p R J →+* B := F
  have hc : Continuous F' := AddMonoidHomClass.continuous_of_bound F' M h
  obtain ⟨G, e, c⟩ : ∃ G : Ann p R J →+* B, (∀ u, G (of J u) = F u) ∧ Continuous G :=
    ⟨Completion.extensionHom F' hc, Completion.extensionHom_coe F' hc, Completion.continuous_extension (α := PreAnn p R J)⟩
  exact ⟨G, e, c, fun x => (dense p R J).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => by
    rw [e, norm_of]; exact h u⟩

theorem exists_mor (w : Weil p) (h : ∀ s ∈ J', s + deg w ∈ J) :
    ∃ G : Ann p R J →ₐ[R] Ann p R J', (∀ u, G (of J u) = of J' (Pre.mor (.id R) w u)) ∧ Continuous G ∧ ∀ x, ‖G x‖ ≤ ‖x‖ := by
  obtain ⟨G, e, c, b⟩ := exists_lift (J := J) ((of J').comp (Pre.mor (.id R) w)) 1 fun u => by
    rw [RingHom.comp_apply, norm_of, one_mul, Pre.size_le_iff (Pre.size_nonneg ..)]
    exact fun N hN => (Pre.le_of_size_lt hN).mor (fun _ => rfl) w fun x ρ _ k s hs => k _ (h s hs)
  exact ⟨⟨G, fun x => (e (Pre.inl p x)).trans (congrArg (of J') (Pre.mor_inl ..))⟩, e, c, by simpa using b⟩

def mor (w : Weil p) (h : ∀ s ∈ J', s + deg w ∈ J) : Ann p R J →ₐ[R] Ann p R J' := (exists_mor w h).choose

section
variable (w : Weil p) (h : ∀ s ∈ J', s + deg w ∈ J)
theorem mor_of (u : Pre p R) : mor w h (of J u) = of J' (Pre.mor (.id R) w u) := (exists_mor w h).choose_spec.1 u
@[fun_prop] theorem continuous_mor : Continuous (mor (R := R) w h) := (exists_mor w h).choose_spec.2.1
theorem norm_mor_le (x : Ann p R J) : ‖mor w h x‖ ≤ ‖x‖ := (exists_mor w h).choose_spec.2.2 x
@[simp] theorem mor_res [Coef p R] (x : Per p R) : mor w h (Per.res J x) = Per.res J' (w • x) :=
  Per.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by simp [mor_of, Per.smul_eq]
end

theorem dense_res : DenseRange (Per.res (p := p) (R := R) J) :=
  Dense.mono (by rintro _ ⟨u, rfl⟩; exact ⟨_, Per.res_of J u⟩) (dense p R J)

def res (h : J' ≤ J) : Ann p R J →ₐ[R] Ann p R J' :=
  mor 1 fun s hs => by simpa using show s ∈ J from ⟨h.1.trans hs.1, hs.2.trans h.2⟩
def act {w : Weil p} (h : deg w = 0) : Ann p R J →ₐ[R] Ann p R J := mor w (by simp [h])

@[fun_prop] theorem continuous_res (h : J' ≤ J) : Continuous (res (p := p) (R := R) h) := continuous_mor ..
@[fun_prop] theorem continuous_act {w : Weil p} (h : deg w = 0) : Continuous (act (R := R) (J := J) h) := continuous_mor ..

variable [Coef p R]
@[simp] theorem res_res (h : J' ≤ J) (x : Per p R) : res h (Per.res J x) = Per.res J' x := by simp [res]
@[simp] theorem act_res {w : Weil p} (h : deg w = 0) (x : Per p R) : act h (Per.res J x) = Per.res J (w • x) := by simp [act]
@[simp] theorem mor_one (h) (x : Ann p R J) : mor 1 h x = x :=
  dense_res.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
theorem mor_mor (v w : Weil p) (k : ∀ s ∈ J'', s + deg v ∈ J') (h : ∀ s ∈ J', s + deg w ∈ J) (x : Ann p R J) :
    mor v k (mor w h x) = mor (v * w) (fun s hs => by simpa [add_assoc] using h _ (k s hs)) x :=
  dense_res.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [mul_smul])

end Ann

def twA (ρ : ContinuousWeilRep K R n) (w : weil K) (h : ∀ s ∈ J', s + deg w.1 ∈ J) : (n → Ann p R J) →L[R] n → Ann p R J' where
  toFun x i := ∑ j, ρ w i j • Ann.mor w.1 h (x j)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum, smul_comm _ a]
  cont := by fun_prop

theorem annulusTwist_apply (ρ : ContinuousWeilRep K R n) (w : weil K) (h : ∀ s ∈ J', s + deg w.1 ∈ J) (x i) :
    twA ρ w h x i = ∑ j, ρ w i j • Ann.mor w.1 h (x j) := rfl

def ofI : inertia K →ₜ* weil K := ⟨Subgroup.inclusion inf_le_left, continuous_subtype_val.subtype_mk _⟩
@[simp] theorem coe_ofInertia (g : inertia K) : (ofI g).1 = g.1 := rfl
@[simp] theorem deg_inertia (g : inertia K) : deg g.1 = 0 := g.2.2

variable (ρ : ContinuousWeilRep K R n) (J)

def twI (g : inertia K) : (n → Ann p R J) →L[R] n → Ann p R J := twA ρ (ofI g) (by simp)

def InertiaCocycles : Submodule R (inertia K → n → Ann p R J) where
  carrier := {c | Continuous c ∧ ∀ v w, c (v * w) = c v + twI J ρ v (c w)}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2, map_add]; abel⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun g h => by simp [a.2]⟩

def inertiaCoboundary₃ : (n → Ann p R J) →ₗ[R] inertia K → n → Ann p R J := .pi fun g => (twI J ρ g).toLinearMap - .id
theorem inertiaCoboundary_apply (x g) : inertiaCoboundary₃ J ρ x g = twI J ρ g x - x := rfl

def inertiaRestrict₂ : (weil K → n → Per p R) →ₗ[R] inertia K → n → Ann p R J where
  toFun c g i := Per.res J (c (ofI g) i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def Acyclic : Prop := Function.Injective (inertiaCoboundary₃ J ρ) ∧ InertiaCocycles J ρ ≤ LinearMap.range (inertiaCoboundary₃ J ρ)

def Cut (s : ℝ) : Prop := ∀ j : ℤ, Acyclic (.pure (s + j + 1 / 2)) ρ

variable [Coef p R]

def inertiaTrivialClasses : Submodule R (Coh ρ) := ((LinearMap.range (inertiaCoboundary₃ J ρ)).comap (inertiaRestrict₂ J ∘ₗ (Z1 ρ).subtype)).map (Coh.mk ρ)

def pos (s : ℝ) (t : Bool) : Submodule R (Coh ρ) := ⨅ (j : ℤ) (_ : j.bodd = t), inertiaTrivialClasses (about (s + j)) ρ

end ArtinSoluble.L.Blk
