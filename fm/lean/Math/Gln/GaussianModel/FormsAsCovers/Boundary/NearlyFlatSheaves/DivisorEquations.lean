import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.StrictTransform
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox
open Big (on)

open Polynomial in
theorem logPoly_zero {n : ℕ} (l : 2 ≤ n) : (exists_logPoly n).choose.eval 0 = 1 := by
  have z : (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 := by simp
  have e := (exists_logPoly n).choose_spec _ _ (pow_eq_zero_of_le l z)
  have x := congrArg IsNilpotent.exp e
  rw [(nilLog_spec (by simpa using ⟨2, z⟩)).2, IsNilpotent.exp_eq_sum (k := 2) (a := -(DualNumber.eps * _))
    (by ext <;> simp [sq]), ← X_mul_divX_add (exists_logPoly n).choose] at x
  simpa [Finset.sum_range_succ, coeff_zero_eq_eval_zero, TrivSqZeroExt.algebraMap_eq_inl] using (congrArg TrivSqZeroExt.snd x).symm

open Polynomial in
theorem act_todd {P : Type} {T : Sheaves P} {u t M x} (d : u ∈ T.Div) (h : ∀ k : ℕ, t (T.twist (k • -u) M) = x) : T.act (T.todd u) t M = x := by
  have (L : ℝ[X]) : ∀ k : ℕ, T.act (aeval (T.shift (-u)) L) t (T.twist (k • -u) M) = L.eval 1 * x := by
    induction L using Polynomial.induction_on with
    | C r => intro k; rw [aeval_C, AlgHom.commutes, eval_C, ← h k]; rfl
    | add _ _ a b => intro k; rw [map_add, map_add, eval_add, add_mul, ← a k, ← b k]; rfl
    | monomial _ _ a =>
      intro k
      rw [pow_succ, ← mul_assoc, eval_mul_X, mul_one, ← a (k + 1), map_mul, aeval_X, mul_comm, map_mul, succ_nsmul', T.twist_add (neg_mem d) (nsmul_mem (neg_mem d) k)]
      exact Sheaves.act_shift (neg_mem d)
  have := this ((exists_logPoly (2 * T.C)).choose.comp (1 - X)) 0
  rwa [aeval_comp, map_sub, map_one, aeval_X, zero_smul, T.twist_zero, eval_comp, eval_sub, eval_one, eval_X, sub_self,
    logPoly_zero (by simpa using T.one_le), one_mul] at this

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {u v : P → ℝ}

def eqn (u : P → ℝ) : Form 𝒜 := K.form (K.deg u)

def Acts (u : P → ℝ) : Prop := ∃ g, 0 ≤ K.ord g ∧ K.ord g = u

variable {K}

@[simp] theorem eqn_ord (g) : eqn K (K.ord g) = K.form g := by simp [eqn]

theorem Acts.add : Acts K u → Acts K v → Acts K (u + v) | ⟨g, p, e⟩, ⟨h, q, f⟩ => ⟨g + h, by simpa using add_nonneg p q, by simp [e, f]⟩

theorem Acts.nsmul (k : ℕ) : Acts K u → Acts K (k • u) | ⟨g, p, e⟩ => ⟨k • g, map_nsmul K.ord k g ▸ nsmul_nonneg p k, by rw [map_nsmul, e]⟩

theorem Acts.eqn_add : Acts K u → Acts K v → eqn K (u + v) = eqn K u * eqn K v := by
  rintro ⟨g, p, rfl⟩ ⟨h, q, rfl⟩; simp [eqn, K.form_add p q]

theorem Acts.eqn_nsmul (h : Acts K u) (k : ℕ) : eqn K (k • u) = eqn K u ^ k := by
  obtain ⟨g, p, rfl⟩ := h; rw [← map_nsmul, eqn_ord, eqn_ord, ← K.form_smul p, Nat.cast_smul_eq_nsmul]

theorem Acts.dvd : Acts K u → Acts K v → u ≤ v → eqn K u ∣ eqn K v := by
  rintro ⟨g, p, rfl⟩ ⟨h, -, rfl⟩ l; exact ⟨_, by simpa using (K.form_sub p l).symm⟩

theorem Acts.noZero : Acts K u → Acts K v → u ⊓ v = 0 → 𝔸.NoZero {(eqn K u).x, (eqn K v).x} := by
  rintro ⟨g, -, rfl⟩ ⟨h, -, rfl⟩ l; simpa using K.noZero l

variable [NeZero r] {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

include reg in
theorem Nearly.dvd {t} {y z z' : Form 𝒜} {ε} {Q : ∀ {R : Type} [Ring R] [BigLength R], 𝔸.Large R → Prop} (h : Nearly y t z ε Q) (f : Level K z) (f' : Level K z')
    (d : z ∣ z') : Nearly y t z' ε Q := by
  obtain ⟨s, ex⟩ := exists_scale K reg 0
  have := s.one_le_C
  refine h.imp fun _ => .imp_right fun h n => ?_
  obtain ⟨C, p, h⟩ := h n
  refine ⟨C * s.C * s.C, by positivity, fun R _ _ _ X k q => ?_⟩
  obtain ⟨σ, st, -, -, flat⟩ := ex R
  grw [h R X k q, st.norm_le (res z X), mass_res_mono (flat f) (flat f') d, st.mass_le]; linarith

variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {M : 𝔸.Large R} {g b : G} (pos : 0 ≤ K.ord g) (fin : isFin _ (on (K.form g) M))

theorem obj_single {N : 𝔸.Mod R} (e : on (K.form b) M ≅ N.obj) :
    (Big.cones K M reg pos fin).obj {K.ord b} = (K.sheaves reg R).twist (-K.ord b) (ob N) :=
  congrArg₂ IsomorphismClass.twist (by simp) (Big.sheaf_eq N (Big.iterCons K M b 0 ≪≫ Big.onIso _ (Big.iterZero K M) ≪≫ e))

theorem res_eq_layer {t c} (test : (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn (K.ord b)) c t) (flat : Level K (K.form g)) (p : 0 ≤ K.ord b)
    (le : K.ord b ≤ K.ord g) (a : Avoids (K.form (g - b)) M) :
    (K.sheaves reg R).act ((K.sheaves reg R).todd (K.ord b)) t ((Big.cones K M reg pos fin).obj {K.ord b}) = t (ob ⟨_, fin⟩) := by
  obtain ⟨e⟩ := (K.form_sub p le ▸ Big.ext_on_mul (K.form b) (K.form (g - b)) M).nonempty_iso₁₂ (Functor.map_isZero _ (avoids_iff.1 a))
  have on : (K.sheaves reg R).LiesOn (K.ord b) (ob ⟨_, fin⟩) := (K.liesOn_ord p).2 (nil_of_pow (n := 2) (nil_of_kills (kills_iso e (sq (K.form b) ▸ Mods.kills_cone ..))))
  have fix (k : ℕ) : (ob ⟨_, fin⟩).twist (k • (g - b)) = ob ⟨_, fin⟩ := by
    rw [twist_isoClass, show k • (g - b) = (K.form (g - b) ^ k).g by simp]
    exact ob_eq_ob_iff_nonempty_iso.2 ⟨(Avoids.iso (M := ⟨_, fin⟩) (Avoids.pow ((avoidsClass _).ext₃ (Descent.ext_cone _) a (a.twist _)) k)).symm⟩
  have f (k : ℕ) : (K.sheaves reg R).Flat (K.ord b) (K.ord (k • -g)) := ⟨K.mem_div.2 ⟨_, rfl⟩, fun x => ⟨_, ⟨x • k • -g, by
    obtain s | s := le_total 0 x
    exacts [K.nef.smul_mem s (nsmul_mem flat.2 k), by simpa using K.nef.smul_mem (neg_nonneg.2 s) (nsmul_mem flat.1 k)], K.ord.map_smul x (k • -g)⟩, fun _ _ => rfl⟩⟩
  rw [obj_single reg pos fin (N := ⟨_, fin⟩) e]
  refine act_todd (K.mem_div.2 ⟨_, rfl⟩) fun k => Eq.trans (congrArg t ?_) ((f (k + 1)).test_twist test on)
  change IsomorphismClass.twist (K.deg _) (IsomorphismClass.twist (K.deg _) _) = IsomorphismClass.twist (K.deg _) _
  nth_rw 2 [← fix (k + 1)]
  simp only [IsomorphismClass.twist_twist, map_nsmul, map_neg, deg_ord]
  congr 1; module

end FormsAsCovers.Boundary.Flat
