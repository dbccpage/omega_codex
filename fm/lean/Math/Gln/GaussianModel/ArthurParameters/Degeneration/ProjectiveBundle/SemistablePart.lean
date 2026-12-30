import Gln.GaussianModel.ArthurParameters.Degeneration.ProjectiveBundle.StabilityPerturbation
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Smooth
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace ArthurParameters.Cut.Total
open RamanujanBound Variety Filter
variable {k σ : Type} [Field k] [Fintype σ] {M : Variety k} [Algebra.FiniteType k M.A] (d : σ → M.G) (θ : M.G × ℤ)

abbrev total : Variety k := (M.regrade (AddMonoidHom.inl M.G ℤ)).poly fun s => ((-d s, 1) : M.G × ℤ)

irreducible_def unstable : Ideal (MvPolynomial σ M.A) := .span {a | ∃ n : ℕ, 0 < n ∧ a ∈ (total d).deg (n • θ : M.G × ℤ)}

@[instance_reducible] def bundle : Variety k where
  G := M.G × ℤ
  A := MvPolynomial σ M.A
  deg := (total d).deg
  graded := (total d).graded
  irr := unstable d θ
  irr_fg := IsNoetherian.noetherian _
  irr_homog := by
    rw [unstable_def]
    exact ((total d).homog_span (s := {a | ∃ n : ℕ, 0 < n ∧ a ∈ (total d).deg (n • θ : M.G × ℤ)}) fun _ ⟨_, _, h⟩ => ⟨_, h⟩).out

instance : Algebra.FiniteType k (bundle d θ).A := inferInstanceAs (Algebra.FiniteType k (MvPolynomial σ M.A))
instance [IsDomain M.A] : IsDomain (bundle d θ).A := inferInstanceAs (IsDomain (MvPolynomial σ M.A))

def const : M.A →ₐ[k] (bundle d θ).A := IsScalarTower.toAlgHom k M.A (MvPolynomial σ M.A)

def var (s : σ) : (bundle d θ).A := MvPolynomial.X s

def inl : M.G →+ (bundle d θ).G := .inl M.G ℤ

def omega : (bundle d θ).G := ((0, 1) : M.G × ℤ)

variable {d θ} {g : M.G} {a : M.A} {P : (bundle d θ).Point}

theorem exists_eq (γ : (bundle d θ).G) : ∃ (g : M.G) (j : ℤ), γ = inl d θ g + j • omega d θ :=
  have (γ : M.G × ℤ) : γ = (γ.1, 0) + γ.2 • (0, 1) := by simp
  ⟨γ.1, γ.2, this γ⟩

theorem const_mem (h : a ∈ M.deg g) : const d θ a ∈ (bundle d θ).deg (inl d θ g) :=
  ((M.regrade (AddMonoidHom.inl M.G ℤ)).polyMap fun s => ((-d s, 1) : M.G × ℤ)).map_mem (M.mem_regrade _ h)

theorem var_mem (s : σ) : var d θ s ∈ (bundle d θ).deg (omega d θ - inl d θ (d s)) :=
  (congrArg (total d).deg (show ((-d s, 1) : M.G × ℤ) = (0, 1) - (d s, 0) by simp)).le
    ((M.regrade (AddMonoidHom.inl M.G ℤ)).polyVar (fun s => ((-d s, 1) : M.G × ℤ)) s).mem

theorem monomial_eq (α : σ →₀ ℕ) (a : M.A) : const d θ a * ∏ s, var d θ s ^ α s = MvPolynomial.monomial α a :=
  (MvPolynomial.monomial_eq.trans (congrArg _ (α.prod_pow _))).symm

theorem deg_le {j : ℤ} {V : Submodule k (bundle d θ).A}
    (h : ∀ α : σ → ℕ, (∑ s, α s : ℕ) = j → ∀ a ∈ M.deg (g + ∑ s, α s • d s), const d θ a * ∏ s, var d θ s ^ α s ∈ V) :
    (bundle d θ).deg (inl d θ g + j • omega d θ) ≤ V := fun (F : MvPolynomial σ M.A) m => by
  refine Set.mem_of_eq_of_mem F.as_sum (sum_mem (S := V) fun α ne => Set.mem_of_eq_of_mem (monomial_eq (d := d) (θ := θ) α _).symm ?_)
  have e : ((g, 0) + j • (0, 1) - Finsupp.weight (fun s => ((-d s, 1) : M.G × ℤ)) α : M.G × ℤ) = (g + ∑ s, α s • d s, j - (∑ s, α s : ℕ)) := by
    ext <;> simp [Finsupp.weight_eq_sum, Prod.fst_sum, Prod.snd_sum]
  have c := (congrArg (M.regrade (AddMonoidHom.inl M.G ℤ)).deg e).le (((M.regrade (AddMonoidHom.inl M.G ℤ)).mem_poly _).1 m α)
  have z : j - (∑ s, α s : ℕ) = 0 := by_contra fun n => MvPolynomial.mem_support_iff.1 ne <|
    (M.regrade_deg_eq_bot (AddMonoidHom.inl M.G ℤ) fun _ e => n (congrArg Prod.snd e).symm).le c
  rw [z] at c
  exact h α (sub_eq_zero.1 z).symm _ ((M.regrade_deg (AddMonoidHom.inl M.G ℤ) (fun _ _ => congrArg Prod.fst) _).le c)

theorem exists_monomial {j : ℤ} (h : inl d θ g + j • omega d θ ∈ P.cone) :
    ∃ α : σ → ℕ, (∑ s, α s : ℕ) = j ∧ (∀ s, α s ≠ 0 → var d θ s ∉ P.ideal) ∧ ∃ a ∈ M.deg (g + ∑ s, α s • d s), const d θ a ∉ P.ideal := by
  obtain ⟨F, m, n⟩ := h
  by_contra z
  refine n (deg_le (V := P.ideal.restrictScalars k) (fun α e a m => by_contra fun n => z ⟨α, e, fun s ne h => n ?_, a, m, fun h => n ?_⟩) m)
  exacts [P.ideal.mul_mem_left _ (P.ideal.prod_mem (Finset.mem_univ s) (P.ideal.pow_mem_of_mem h _ ne.bot_lt)), P.ideal.mul_mem_right _ h]

theorem fg_zero (h : (M.deg 0).FG) : ((bundle d θ).deg 0).FG := (h.map (const d θ).toLinearMap).of_le <| by
  simpa using deg_le (d := d) (θ := θ) (g := 0) (j := 0) (V := (M.deg 0).map (const d θ).toLinearMap) fun α e a m => by
    obtain rfl : α = 0 := funext fun s => Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 e) s (by simp)
    exact ⟨a, by simpa using m, by simp⟩

theorem mem_irr {n : ℕ} {F : (bundle d θ).A} (p : 0 < n) (m : F ∈ (bundle d θ).deg (n • θ : M.G × ℤ)) : F ∈ (bundle d θ).irr :=
  (unstable_def d θ).ge (Ideal.subset_span ⟨n, p, m⟩)

theorem self_stable (P : (bundle d θ).Point) : θ ∈ stable P := by_contra fun n =>
  P.relevant ((unstable_def d θ).trans_le <| Ideal.span_le.2 fun a ⟨j, p, m⟩ => by_contra fun h => n ⟨j, p, a, m, h⟩)

def change (P : (bundle d θ).Point) (θ' : M.G × ℤ) (h : θ' ∈ stable P) : (bundle d θ').Point :=
  @Point.mk _ _ (bundle d θ') P.ideal P.isPrime ⟨P.homog.out⟩ fun l => let ⟨j, p, _, m, n⟩ := h; n (l (mem_irr (θ := θ') p m))

theorem stable_change {θ' : M.G × ℤ} (h : θ' ∈ stable P) (γ : M.G × ℤ) : γ ∈ stable (change P θ' h) ↔ γ ∈ stable P := .rfl

theorem inner_change {θ' : M.G × ℤ} (h : θ' ∈ stable P) (γ δ : M.G × ℤ) : γ ∈ inner (change P θ' h) δ ↔ γ ∈ inner P δ :=
  exists_congr fun N => stable_change h (N • δ + γ)

theorem const_change {θ' : M.G × ℤ} (h : θ' ∈ stable P) (a : M.A) : const d θ' a ∈ (change P θ' h).ideal ↔ const d θ a ∈ P.ideal := .rfl

theorem smoothAt_const (P : (bundle d θ).Point) : SmoothAt P.ideal (const d θ : M.A →+* (bundle d θ).A) :=
  have e (p : MvPolynomial σ M.A) : p.eval₂ (const d θ : M.A →+* (bundle d θ).A) (var d θ) = p := MvPolynomial.eval₂_eta p
  .of_poly (var d θ) (fun a => ⟨1, a, by simpa using P.ideal.one_notMem, by rw [MvPolynomial.eval₂_one, one_mul]; exact (e a).symm⟩) fun p => (e p).symm.trans

instance (P : (bundle d θ).Point) : M.Homog (P.ideal.comap (const d θ)) := .of_mod <| M.O.homog_of_proj fun g a m =>
  Ideal.mem_comap.2 <| Set.mem_of_eq_of_mem (M.O.proj_comm (bundle d θ).O (const d θ) (e := inl d θ) (fun _ _ => congrArg Prod.fst) (fun _ _ => const_mem) g a).symm
    ((bundle d θ).O.proj_mem_of_mem (S := P.ideal) m _)

variable {X : Variety k} {Z : Set X.Point} {ω : X.G}

theorem exists_free (c : IsClosed Z) (h : ∀ y ∈ Z, ω ∈ stable y) : ∃ q : ℕ, 0 < q ∧ ∀ y ∈ Z, q • ω ∈ y.cone := by
  obtain ⟨n, s, p, free⟩ := exists_forms_of_closed c (P := fun s => ∃ q : ℕ, 0 < q ∧ s.deg = q • ω) fun y z =>
    let ⟨q, p, a, m, n⟩ := h y z; ⟨⟨_, a, m⟩, n, q, p, rfl⟩
  choose q p e using p
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => p i, fun y z => ?_⟩
  obtain ⟨i, n⟩ := free y z
  obtain ⟨j, h⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  rw [h, mul_nsmul, ← e]
  exact nsmul_mem (show _ ∈ y.cone from ⟨_, (s i).mem, n⟩) j

theorem eventually_free {g : X.G} (c : IsClosed Z) (free : ∀ y ∈ Z, ω ∈ y.cone) (h : ∀ y ∈ Z, ∃ j : ℕ, g + j • ω ∈ y.cone) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ Z, g + j • ω ∈ y.cone := by
  obtain ⟨n, s, p, cover⟩ := exists_forms_of_closed c (P := fun s => ∃ j : ℕ, s.deg = g + j • ω) fun y z =>
    let ⟨j, a, m, n⟩ := h y z; ⟨⟨_, a, m⟩, n, j, rfl⟩
  choose q e using p
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (q i)] with j l y z
  obtain ⟨i, n⟩ := cover y z
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (l i)
  rw [add_smul, ← add_assoc, ← e]
  exact add_mem ⟨_, (s i).mem, n⟩ (nsmul_mem (free y z) j)

end ArthurParameters.Cut.Total
