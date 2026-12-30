import Gln.GaussianModel.FiniteCovers.Statement.Purity
import Gln.GaussianModel.FiniteCovers.Assembly.StageGroups
import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.FiniteCovers.Rigidity.Main

namespace FiniteCoverTheory.Join
open GaussianFoundations Filter

theorem purity : Statement.Covers.Purity := fun _ _ _ _ Z _ _ h abs _ Λ R frob real rational integral bounded spread => by
  obtain ⟨_, _, _, _, S, -, m, -⟩ := exists_stage h abs
  obtain ⟨Z', _, q, R, rfl, -⟩ := exists_quotient (d := 0) R 1
  have good : ∀ᶠ p in cofinite, p ∈ {p ∈ Λ.good | (∀ u ∈ S.T.inertia p, q u = 1) ∧ IsConj (q (S.T.cls p)) (q (Λ.cls p))} := by
    filter_upwards [Λ.eventually_good, Square.Build.eventually_good S (.ofHom q) (Linear.lie Z'), S.eventually_inClass, m.frobenius q.1 (Linear.lie Z')]
      with p good un ⟨θ, ⟨g, i⟩, f⟩ conj
    obtain ⟨x, e : q θ = q _⟩ := conj _ θ (frob p) f
    have k : q (_ * _) = 1 := un _ i
    rw [map_mul, map_inv, inv_mul_eq_one] at k
    exact ⟨good, un, .trans (b := q θ) (isConj_iff.2 ⟨q g, by simpa using k⟩) (isConj_iff.2 ⟨q x, by simp [e]⟩).symm⟩
  let Λ' : Local Z' := ⟨_, good, fun p => q (Λ.cls p), by simp [Λ.pos_cls], flatPlace Z', fun _ => Z'.pos_real _⟩
  have power p (P : Z' → Prop) : (∀ y, Λ'.IsPower p y → P y) ↔ ∀ z, Λ.IsPower p z → P (q z) := by
    refine ⟨fun h z ⟨r, pos, c⟩ => h _ ⟨r, pos, map_pow q (Λ.cls p) r ▸ q.1.1.map_isConj c⟩, fun h y ⟨r, pos, c⟩ => ?_⟩
    obtain ⟨g, rfl⟩ := q.surjective.exists.1 (isConj_iff.1 c)
    simpa using h _ ⟨r, pos, isConj_iff.2 ⟨g, rfl⟩⟩
  have := Stage.HasClasses.isPure (S := S) (q := .ofHom q) (Λ := Λ') (R := R) ⟨q.map_real, fun _ h => h.2.1, fun _ h => h.2.2⟩
    ⟨q.surjective.forall.2 real.mem, q.surjective.forall.2 fun z => tr_comap R q z ▸ real.im z⟩
  simp only [Rep.IsRational, Rep.IsIntegral, Rep.IsBounded, Rep.IsPure, Rep.NotIsolated, power, tr_comap, charpoly_comap, q.pos_map, map_pow]
    at this rational integral bounded spread ⊢
  exact this (rational.imp fun _ => .imp_right fun h p g => h p g.1) (fun p g => integral p g.1) bounded spread

end FiniteCoverTheory.Join
