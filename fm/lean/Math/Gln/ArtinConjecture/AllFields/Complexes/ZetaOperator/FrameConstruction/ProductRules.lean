import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.EndOperators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.TensorBockstein
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}
  {H : Hyp n R X S} {b : Bool} {χ : (Af K)ˣ →* Rˣ} {e e₁ e₂ : ℤ}

structure IsEndFactorisation (J : H.low.Ch ⊗[R] (X.one S χ).Ch →ₗ[R] (H.high χ {b}).Ch) : Prop where
  ok : H.Ok χ
  hom : IsHom (deg K * n : ℕ) J
  sim : Sim R (inc (H.edge χ b) (H.high χ {b})) (J ∘ₗ H.endMap χ b)

theorem exists_J (h : H.Ok χ) (b) : ∃ J : H.low.Ch ⊗[R] (X.one S χ).Ch →ₗ[R] (H.high χ {b}).Ch, IsEndFactorisation J := by
  obtain ⟨g, hg, l, -⟩ := exists_inv h b
  exact ⟨inc _ _ ∘ₗ g, h, hom_comp (comm_edge h b).hom hg, l.symm.left (comm_edge h b).hom⟩

theorem IsEndFactorisation.comm {J : H.low.Ch ⊗[R] (X.one S χ).Ch →ₗ[R] (H.high χ {b}).Ch} (h : IsEndFactorisation J) {a : Module.End R (H.edge χ b).Ch}
    {l : Module.End R (H.low.Ch ⊗[R] (X.one S χ).Ch)} {y : Module.End R (H.high χ {b}).Ch} (ha : IsHom e a) (hl : IsHom e₁ l) (hy : IsHom e₂ y)
    (sl : Sim R (fun x => H.endMap χ b (a x)) fun x => l (H.endMap χ b x)) (sy : Sim R (fun x => inc _ _ (a x)) fun x => y (inc _ _ x)) :
    Sim R (y ∘ₗ J) (J ∘ₗ l) := by
  obtain ⟨g, hg, gl, r⟩ := exists_inv h.ok b
  have : Sim R (fun x => y (J (H.endMap χ b x))) fun x => J (l (H.endMap χ b x)) :=
    (h.sim.symm.left hy).trans (sy.symm.trans ((h.sim.right ha).trans (sl.left h.hom)))
  exact ((r.symm.left h.hom).left hy).trans ((this.right hg).trans ((r.left hl).left h.hom))

section
variable {M : Type} [AddCommGroup M] [Module (Cyc R q) M]
theorem add_at (x y : Fix R q M) (k) : (x + y) k = x k + y k := rfl
theorem smul_at (a : R) (x : Fix R q M) (k) : (a • x) k = algebraMap R (Cyc R q) a • x k := rfl
theorem zsmul_at (a : ℤ) (x : Fix R q M) (k) : (a • x) k = a • x k := rfl
theorem fix_comp {N : Type} [AddCommGroup N] [Module (Cyc R q) N] (f : M →ₗ[Cyc R q] N) (g : Module.End (Cyc R q) M) (y) : Fix.map (f ∘ₗ g) y = Fix.map f (Fix.map g y) := rfl
theorem fix_sum {ι : Type} [Fintype ι] (f : ι → Module.End (Cyc R q) M) (y) : Fix.map (∑ i, f i) y = ∑ i, Fix.map (f i) y :=
  funext fun k => (LinearMap.sum_apply _ _ _).trans (Finset.sum_apply k _ fun i k => f i (y k)).symm
end

variable (H) in
def tms (τ : Chr q K) : Fix R q (X.one S (univ R τ)).Ch →ₗ[R] H.low.Ch →ₗ[R] Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] (X.one S (univ R τ)).Ch) :=
  .mk₂ R (H.times τ) (fun _ _ _ => funext fun k => by rw [add_at]; simp only [Hyp.times, add_at, TensorProduct.tmul_add])
    (fun _ _ _ => funext fun k => by rw [smul_at]; simp only [Hyp.times, smul_at, TensorProduct.tmul_smul])
    (fun _ _ _ => funext fun k => by rw [add_at]; simp only [Hyp.times, map_add, TensorProduct.add_tmul])
    fun _ _ _ => funext fun k => by rw [smul_at]; simp only [Hyp.times, map_smulₛₗ, RingHom.id_apply, TensorProduct.smul_tmul']

variable {τ : Chr q K} {ω ω' : Fix R q (X.one S (univ R τ)).Ch}

theorem tms_apply_of_mem {i : ℕ} {x} (m : x ∈ DifferentialGrading.X i) (k) : tms H τ ω x k = (-1 : ℤ) ^ (k * i) • change (H.upW q) H.low (H.ext q).low x ⊗ₜ[Cyc R q] ω k := by
  change change (H.upW q) H.low (H.ext q).low (H.low.scale _ x) ⊗ₜ[Cyc R q] ω k = _
  rw [Sys.scale_apply _ m, TensorProduct.smul_tmul', ← map_zsmul, ← Int.cast_smul_eq_zsmul R]
  simp only [Int.natAbs_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem IsEndFactorisation.fromEnd {J : (H.ext q).low.Ch ⊗[Cyc R q] (X.one S (univ R τ)).Ch →ₗ[Cyc R q] ((H.ext q).high (univ R τ) {b}).Ch} (h : IsEndFactorisation J) {z f} :
    H.FromEnd τ b ω z f → Sim R f fun x => Fix.map J (tms H τ ω (z x)) := fun ⟨_, he, s, t⟩ =>
  (Sim.of s).trans (((sim_fix _ _ h.sim).right he).trans ((Sim.of t).left (Fix.isHom_map h.hom)))

theorem top_smul (h : IsTop X S τ ω) (c : Rˣ) : IsTop X S τ (c.val • ω) :=
  have dg : IsDifferentialGraded (Cyc R q) (X.one S (univ R τ)).Ch := X.valid_sys.isDifferentialGraded₂
  ⟨⟨Fix.smul_mem dg _ h.deg, by rw [Fix.d_smul dg, h.cycle, smul_zero], fun g => let ⟨y, e⟩ := h.inv g; ⟨c.val • y, by rw [map_smul, e, smul_add, Fix.d_smul dg]⟩⟩,
    fun _ i => let ⟨a, y, e⟩ := h.gen _ i; ⟨a * c⁻¹.val, y, by rwa [smul_smul, Units.inv_mul_cancel_right]⟩⟩

variable [NeZero q] (h : H.Ok 1)
include h

theorem d_times_leibniz {i : ℕ} {x} (m : x ∈ DifferentialGrading.X i) : d (tms H τ ω x) = tms H τ ω (d x) + (-1 : ℤ) ^ i • tms H τ (d ω) x := by
  have u := (hom_up q h).low
  have dg : IsDifferentialGraded (Cyc R q) (X.one S (univ R τ)).Ch := X.valid_sys.isDifferentialGraded₂
  have t (k) : tms H τ ω (d x) k = (-1 : ℤ) ^ (k * (i + 1)) • change (H.upW q) H.low (H.ext q).low (d x) ⊗ₜ[Cyc R q] ω k := by
    have := u.src.dg.d_mem m
    rcases i with _ | i
    · exact tms_apply_of_mem (i := 0 + 1) (by rw [AddSubgroup.mem_bot.1 ((u.src.dg.neg _ (by simp)).le this)]; exact zero_mem _) k
    · rw [tms_apply_of_mem (i := i) (by simpa using this), show (-1 : ℤ) ^ (k * (i + 1 + 1)) = (-1) ^ (k * i) by simp [pow_mul', pow_succ]]
  have m' := u.hom.deg m
  rw [add_zero] at m'
  funext k
  rw [add_at, zsmul_at, t, tms_apply_of_mem m]
  rcases k with _ | k <;>
    simp only [Fix.d_zero, Fix.d_succ, tms_apply_of_mem m, map_zsmul, d_tmul u.tgt.dg dg m', u.hom.comm, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      pow_mul', pow_succ, pow_zero, one_smul]
  rcases neg_one_pow_eq_or ℤ i with s | s <;> rcases neg_one_pow_eq_or ℤ k with t | t <;>
    simp only [s, t, one_pow, mul_one, mul_neg, neg_neg, one_smul, neg_smul, smul_neg] <;> abel

theorem isHom_tms (m : ω ∈ DifferentialGrading.X e) (c : d ω = 0) : IsHom e (tms H τ ω) := by
  refine ⟨fun i x a => Fix.mem_iff.2 fun k => KunnethModels.tmul_mem ((hom_up q h).low.hom.deg (n := i) ?_) (Fix.mem_iff.1 m k) (by omega),
    KunnethModels.ind (ord_low h).dg (fun i x a => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  · rw [Sys.scale_apply _ a]; exact (ord_low h).dg.smul_mem _ a
  · rw [d_times_leibniz h a, c, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

theorem sim_tms_of_eq_smul_add_d {a : R} {y} (e : ω = a • ω' + d y) : Sim R (tms H τ ω) fun x => tms H τ ω' (a • x) := by
  obtain ⟨s, hs⟩ := exists_sign (ord_low h).dg
  refine ⟨tms H τ y ∘ₗ s, ?_⟩
  simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_sub_cancel_left, LinearMap.comp_apply]
  refine KunnethModels.ind (ord_low h).dg (fun i x m => ?_) fun x y a b => by simp only [map_add, a, b]; abel
  rcases neg_one_pow_eq_or ℤ i with k | k <;> simp only [hs m, k, one_smul, neg_smul, map_neg, d_times_leibniz h m] <;> abel

theorem map_times₂ {F : Module.End R H.low.Ch} {F' : Module.End (Cyc R q) (H.ext q).low.Ch} (hF : Deg 0 F)
    (e : ∀ x, F' (change (H.upW q) _ _ x) = change (H.upW q) _ _ (F x)) (G : Module.End (Cyc R q) (X.one S (univ R τ)).Ch) :
    ∀ x, Fix.map (TensorProduct.map F' G) (tms H τ ω x) = tms H τ (Fix.map G ω) (F x) := by
  refine KunnethModels.ind (ord_low h).dg (fun i x m => funext fun k => ?_) fun x y a b => by simp only [map_add, a, b]
  change TensorProduct.map F' G (tms H τ ω x k) = _
  rw [tms_apply_of_mem m, tms_apply_of_mem (i := i) (x := F x) (by simpa only [add_zero] using hF m), map_zsmul, TensorProduct.map_tmul, e]; rfl

end ArtinAllFields.Zeta.FrameConstruction
