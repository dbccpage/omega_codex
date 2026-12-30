import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.PoleCountTwist
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.Eigenform

open NumberField RamanujanSelberg Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedFormClasses
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.PoleCountTwist (poleCount_add₂)
open GeneralLinearForms.Proofs₂.EigenformOfParameters (eig)

variable {k : Type} [Field k] [NumberField k]

theorem ord_sh (H : ℂ → ℂ) (y s : ℂ) : analyticOrderAt (fun z => H (z - y)) s = analyticOrderAt H (s - y) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => z - y) s := analyticAt_id.sub analyticAt_const
  have hd : deriv (fun z : ℂ => z - y) s ≠ 0 := by simp
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := H) hg hd

theorem poleCount_realShift (a : Multiset (ℤ × ℂ)) (y : ℝ) (s : ℂ) : pc (shR a y) s = pc a (s - y) := by
  unfold pc lR shR
  rw [Multiset.map_map, Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp only [Function.comp]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linear_combination hj⟩

theorem map_rel {α β : Type} {r : α → α → Prop} {s t : Multiset α} (h : Multiset.Rel r s t) (f : α → β) (hf : ∀ a b, r a b → f a = f b) : s.map f = t.map f :=
  Multiset.rel_eq.1 (Multiset.rel_map.2 (h.mono fun a _ b _ hab => hf a b hab))

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.St_tw → GodementJacquet.St_same → EntireClassFunctionOrderBound := by
  intro hq htw hsame k _ _ P τ T η κ L S mm a s j hO hLd hLs hLo hP ha ⟨x, S', hx, hax, hj⟩
  have : Infinite (Pl k) := (hq k).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset T
  have hn : η.n = 1 := by rw [← (hO.1 v₀ hv₀).1]; simp [SatakeSystemBackground.ch]
  choose g hg using fun e : Form k => htw k e η hn
  let tw : ℝ × Form k × Sys k → ℝ × Form k × Sys k := fun p => (p.1, g p.2.1, fun v => (p.2.2 v).map (· * κ v))
  have hTw : ∀ p ∈ mm, IsTwistAlmostEverywhere κ p.2.1 (g p.2.1) := fun p hp => by
    have : ∀ᶠ v in cofinite, v ∉ S ∪ T := (S ∪ T).finite_toSet.compl_mem_cofinite
    filter_upwards [this] with v hv
    have h1 : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    have h2 : v ∉ T := fun h => hv (Finset.mem_union_right _ h)
    exact ⟨p.2.2 v, hP p hp v h1, hg p.2.1 v _ _ (hP p hp v h1) (hO.1 v h2)⟩
  have hev : ∀ v, shiftedSatakeUnion (mm + mm.map tw) v = ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm) v := fun v => by
    simp only [shiftedSatakeUnion, ArchimedeanConverse.dbl, Multiset.add_bind, Multiset.bind_map, Multiset.map_bind, tw]
    congr 1
    refine Multiset.bind_congr fun p _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring
  have hrel := hsame k x (mm + mm.map tw) (S ∪ T ∪ S') (by
      intro p hp v hv
      have h1 : v ∉ S := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have h2 : v ∉ T := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have h3 : v ∉ S' := fun h => hv (Finset.mem_union_right _ h)
      rcases Multiset.mem_add.1 hp with h | h
      · exact hx p h v h3
      · rcases Multiset.mem_add.1 h with h | h
        · exact hP p h v h1
        · obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 h
          exact hg p'.2.1 v _ _ (hP p' hp' v h1) (hO.1 v h2)) (by
      have : ∀ᶠ v in cofinite, v ∉ S' := S'.finite_toSet.compl_mem_cofinite
      filter_upwards [this, ha] with v hv hav
      show _ = shiftedSatakeUnion (mm + mm.map tw) v
      rw [← hax v hv, hav, hev])
  have hfun : (fun z => (1 : ℂ) * (x.map fun p => L p.2.1 (z - p.1)).prod) = fun z => (mm.map fun p => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)).prod := by
    funext z
    rw [one_mul, map_rel hrel (fun p => L p.2.1 (z - p.1)) fun p p' ⟨h1, h2⟩ => by rw [h1, hLs _ _ h2], Multiset.map_add, Multiset.prod_add, Multiset.map_map, ← Multiset.prod_map_mul]
    rfl
  rw [hfun] at hj
  have key : ∀ m' : Multiset (ℝ × Form k × Sys k), (∀ p ∈ m', p ∈ mm) →
      analyticOrderAt (fun z => (m'.map fun p => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)).prod) s ≤ pc (lsm m' P τ) s ∧
      Differentiable ℂ fun z => (m'.map fun p => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)).prod := by
    intro m'
    induction m' using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, by simp⟩
      have : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) s = 0 := (analyticAt_const).analyticOrderAt_eq_zero.2 one_ne_zero
      simp [this]
    | cons p m' ih =>
      intro hsub
      obtain ⟨i1, i2⟩ := ih fun p' hp' => hsub p' (Multiset.mem_cons_of_mem hp')
      have hp := hsub p (Multiset.mem_cons_self _ _)
      have dp : Differentiable ℂ fun z => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1) :=
        ((hLd _).comp (differentiable_id.sub_const _)).mul ((hLd _).comp (differentiable_id.sub_const _))
      simp only [Multiset.map_cons, Multiset.prod_cons]
      refine ⟨?_, dp.mul i2⟩
      have hm : analyticOrderAt (fun z => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1) * (m'.map fun p => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)).prod) s =
          analyticOrderAt (fun z => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)) s + analyticOrderAt (fun z => (m'.map fun p => L p.2.1 (z - p.1) * L (g p.2.1) (z - p.1)).prod) s :=
        analyticOrderAt_mul (dp.analyticAt s) (i2.analyticAt s)
      rw [hm]
      have e1 : lsm (p ::ₘ m') P τ = shR (P p.2.1 τ) p.1 + lsm m' P τ := by simp [lsm]
      rw [e1, poleCount_add₂, poleCount_realShift]
      have e2 := ord_sh (fun z => L p.2.1 z * L (g p.2.1) z) p.1 s
      have e3 := hLo p.2.1 (g p.2.1) (eig (hP p hp)) (hTw p hp) (s - p.1)
      push_cast
      exact add_le_add (e2 ▸ e3) i1
  exact_mod_cast hj.trans (key mm fun _ h => h).1

end GeneralLinearForms.Proofs₂.TwistedFormClasses
