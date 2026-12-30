import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Hexagon

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open K

theorem artinCoxeter_hopfOf : HopfOf := by
  intro p G _ fg s hs
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.1 fg
  refine (p.hopf (Hat G) (Hat.of '' S) (hf.image _) ?_).2 s hs
  rw [eq_top_iff]
  intro w _
  refine hat_ind (Subgroup.isClosed_topologicalClosure _) (fun g => ?_) w
  apply Subgroup.le_topologicalClosure
  rw [← MonoidHom.map_closure, hS]
  exact ⟨g, trivial, rfl⟩

theorem artinCoxeter_centerOf : CenOf := by
  intro p q
  refine ⟨fun g c => ?_, fun j k n hn h => ?_⟩
  · have fr : Free ![fx, fy] := fun a b h => by rw [← ev_id a, ← ev_id b]; exact h
    have hg : g ∈ cl (Set.range ![fx, fy]) := f2_ind _ (Subgroup.isClosed_topologicalClosure _)
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_range_self (f := ![fx, fy]) 0)))
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_range_self (f := ![fx, fy]) 1))) g
    rw [(p.zp F2 F2 fx).2.2.2.2.2.2.2.1]
    refine (q.cx F2 (Fin 2) _ fr g hg).1 0 1 one_pos ?_
    show g * fx ^ 1 * g⁻¹ ∈ cl {fx}
    rw [pow_one, c.mul_inv_cancel]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)
  · apply mul_inv_eq_one.1
    apply p.zh.2.2.2.2.1 _ n hn
    rw [(profiniteInt_commute _ _).mul_pow, inv_pow, h, mul_inv_cancel]

theorem artinCoxeter_texof : TExOf := by
  intro p I _ A a
  obtain ⟨o, ho⟩ := ((p.ord I).1 [A] (by
    intro B hB C hC
    rw [List.mem_singleton] at hB hC
    rw [hB, hC]; exact Or.inl subset_rfl)).1
  obtain ⟨⟨g, hg⟩, -, h⟩ := p.fr I o a
  exact ⟨g A, ((h g hg).1 A (ho A (by simp))).2⟩

theorem isT_mem {I : Type} {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) : g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map _ (cls_mem γ))) (P.inv ht))

theorem exists_winding_of_pair_twist (p : ModuliFrameLemmas.All) {I : Type} [Finite I] {u v k : I} (h1 : u ≠ v) (h2 : u ≠ k) (h3 : v ≠ k) :
    ∃ w : G (M I) →ₜ* ProfiniteInt₃, ∀ a t, IsClusterTwist {u, v} a t → w t = o := by
  obtain ⟨⟨w, hw⟩, h⟩ := p.wd.2 I u v u k h1 h2
  refine ⟨w, fun a t ht => ?_⟩
  rw [(h w hw).2 _ a t ht]
  simp [cnt, h2.symm, h3.symm, zi, o]

theorem zs (j k : ProfiniteInt₃) : zp j k = zp k j := by
  refine sep fun K _ _ _ _ u => ?_
  have h : ∀ a : ProfiniteInt₃, ∃ n : Multiplicative ℤ, ∀ x : K, zp x a = x ^ n.toAdd := fun a => by
    obtain ⟨n, hn⟩ := profinitePow_mem_of_isClosed (Subgroup.zpowers (id : K → K)) (isClosed_discrete _)
      (Subgroup.mem_zpowers _) a
    refine ⟨.ofAdd n, fun x => ?_⟩
    have := map_profinitePow (⟨Pi.evalMonoidHom (fun _ : K => K) x, continuous_apply x⟩ : (K → K) →ₜ* K) id a
    rw [← hn] at this
    exact this.symm
  obtain ⟨a, ha⟩ := h j
  obtain ⟨b, hb⟩ := h k
  rw [map_profinitePow, map_profinitePow, ← generator_profinitePow j, ← generator_profinitePow k, map_profinitePow, map_profinitePow, generator_profinitePow, generator_profinitePow, ha, ha, hb, hb, ← zpow_mul,
    ← zpow_mul, mul_comm]

theorem SAOf_holds : BraidEndomorphismImplication := by
  intro p m B s
  have H : ∀ (I : Type) [Finite I] (a : M I) (w : G (M I) →ₜ* ProfiniteInt₃),
      ∀ g ∈ ProfiniteFundamentalGroup a, w (B I g) = lp (w g) m := by
    intro I _ a w x hx
    obtain ⟨o, -⟩ := ((p.ord I).1 [] (by intro B hB; simp at hB)).1
    obtain ⟨⟨g, hg⟩, -, h⟩ := p.fr I o a
    have e := (p.tw I o [] a g ⟨hg, by intro B hB; simp at hB, by simp⟩).1
    have hx' : x ∈ dec [] a g := ⟨hx, by intro y hy; simp at hy⟩
    rw [e] at hx'
    have zz : ∀ k : ProfiniteInt₃, lp k m = zp (lp K.o m) k := fun k => hat_ext (u := fun k => lp k m) ?_
      (continuous_profinitePow _) ?_ k
    · let q := (Hat.lift (zpowersHom ProfiniteInt₃ (lp K.o m))).comp w
      rw [zz]
      refine Subgroup.topologicalClosure_minimal
        (t := (w.comp (B I)).toMonoidHom.eqLocus q.toMonoidHom) _ ?_
        (isClosed_eq (w.comp (B I)).continuous q.continuous) hx'
      rw [Subgroup.closure_le]
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨c, -, hc⟩ := s.tw I A a _ ((h g hg).1 A hA.1).2
      show w (B I (g A)) = zp _ (w (g A))
      rw [hc, map_mul, map_mul, map_inv, (profiniteInt_commute _ _).mul_inv_cancel, lp_map, zz]
    · simp only [lp, zs _ m]
      exact ((continuous_profinitePow _).mul (continuous_profinitePow _)).mul continuous_id
    · intro k
      simp only [lp, zs _ m, zp_o_eq_self, profinitePow_of]
      rw [(profiniteInt_commute _ _).mul_zpow, (profiniteInt_commute _ _).mul_zpow, ← profinitePow_of K.o, generator_profinitePow]
  refine ⟨?_, H⟩
  obtain ⟨w, hw⟩ := exists_winding_of_pair_twist p (I := Fin 3) (u := 0) (v := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨t, ht⟩ := artinCoxeter_texof p (Fin 3) {0, 1} (mk (e0 3))
  obtain ⟨x, hx, e⟩ := (s.bij (Fin 3) _ _).surjOn (mem_Pi.1 (isT_mem ht))
  exact ⟨w x, by rw [← H _ _ w x (mem_Pi.2 hx), e, hw _ _ ht]; rfl⟩

theorem STOf_holds : BraidConfigurationImplication := by
  intro p st m B s I _ o o' L a a' g g' h h'
  obtain ⟨c, hc, e⟩ := st m B s I o L a g h
  obtain ⟨k, hk, e1⟩ := (p.ro I a o').1 o L g h h'.2.2
  obtain ⟨q, hq, e2⟩ := ((p.fr I o' a).2.2 k hk).2.2.2.1 o' a' g' (fun _ _ => Iff.rfl) h'.1
  refine ⟨q * c⁻¹, P.mul hq (P.inv (mem_Pi.1 hc)), fun A hA => ?_⟩
  rw [e A hA, e2 A (h'.2.2 A hA), e1 A hA, lp_conj]; group

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
