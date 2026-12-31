import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.CohomologyLines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMaps
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
open CategoryTheory IsLocalRing Function
open Ex (OrdinaryComplexParts Unital emap)
open ArtinAllFields.OperatorCalculus (tens)
open PurityFamilies (hm homologyMap_comp_apply₃ homologyMap_eq_of_homotopy₃ homologyMap_id₂)
variable {B R L L' H : Type} {Ω : Type*} [CommRing B] [CommRing R] {X : OrdinaryComplexParts B Ω} {e : Ω →₀ B} {j : ℤ} {I : Ideal B} {val : Ω → B}

theorem homologyMap_apply_eq_smul_of_hasVal {P : CyclicPatchedModules.Cx B} (res : CyclicPatchedModules.CommonCurve.IsRes P j I) {f : B →+* R} (C : ArtinAllFields.OperatorCalculus.Coeff f) {u : P ⟶ P} {r} (v : CyclicPatchedModules.HasVal ⊥ j u r) (i z) : hm i (C.cx.map u) z = f r • z := by
  have n := (Ex.GoodMapLemmas.null_hasVal res v).coeff C Ideal.map_bot.le
  rw [map_sub, CyclicPatchedModules.cmat_map_smul, CyclicPatchedModules.cmat_mat_eq_mat_map, CyclicPatchedModules.cmat_mat_eq_mat_map, C.cx.map_id] at n
  generalize C.cx.map u = w at n
  obtain ⟨x, c, cy⟩ := PurityFamilies.exists_cycle z
  have key {Q : CyclicPatchedModules.Cx R} (w : Q ⟶ Q) (x) : (CyclicPatchedModules.mat w - f r • CyclicPatchedModules.mat (𝟙 Q)) i i x = (w.f i).hom x - f r • x := by simp
  obtain ⟨y, l⟩ := OrdinaryComplexParts.mem_boundaries_bot_iff₄.1 (n.map_cyc (OrdinaryComplexParts.cyc_bot.2 cy) i)
  exact (c.map w).eq (c.smul (f r)) y (l.trans (key w x))

theorem exists_retract [IsLocalRing B] (h : X.Resolves e j I val) {f : B →+* R} {Y} (q : (X.bc f).Eqv Y) (i) : ∃ (V : ModuleCat.{0} R) (a : V →ₗ[R] _) (b : _ →ₗ[R] V),
    (∀ z, hm i (Y.act (emap f e)) z = a (b z)) ∧ (∀ z, b (a z) = z) ∧ (∀ T z, b (hm i (Y.op T) (a z)) = f (val T) • z) ∧ ∀ r ∈ I, ∀ z : V, f r • z = 0 := by
  obtain ⟨m, res, hv⟩ := h
  obtain ⟨a, b, ab, ba, c⟩ := q.retract (m.part_homotopic_baseChange f).1 (m.part_homotopic_baseChange f).2
  refine ⟨_, hm i a, hm i b, fun z => by rw [← homologyMap_comp_apply₃, homologyMap_eq_of_homotopy₃ ba], fun z => by rw [← homologyMap_comp_apply₃, homologyMap_eq_of_homotopy₃ ab, homologyMap_id₂, Module.End.one_apply], fun T z => ?_, fun r mr z => ?_⟩
  · have := c (.single T 1)
    rw [OrdinaryComplexParts.act_single, OrdinaryComplexParts.act_single] at this
    rw [← homologyMap_apply_eq_smul_of_hasVal res _ (hv T), Functor.map_comp, Functor.map_comp, ← homologyMap_eq_of_homotopy₃ this, homologyMap_comp_apply₃, homologyMap_comp_apply₃]
  · rw [← homologyMap_apply_eq_smul_of_hasVal res _ (u := 0), Functor.map_zero, PurityFamilies.homologyMap_zero₂, LinearMap.zero_apply]
    intro x cy
    obtain ⟨v, -, g, an⟩ := res.line.gen
    obtain ⟨s, k⟩ := g x cy
    simpa [smul_sub, smul_smul] using add_mem (Submodule.smul_mem _ r k) ((an _).2 (I.mul_mem_right s mr))

theorem exists_graph {U V : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] {N : Submodule R U} {π : U →ₗ[R] V} (su : N.map π = ⊤) :
    ∃ Γ : Subalgebra R (Module.End R U × Module.End R V), (∀ (a : Module.End R U) (b : Module.End R V), (∀ x ∈ N, a x ∈ N ∧ π (a x) = b (π x)) → (a, b) ∈ Γ) ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, (∀ x, a.1 x = b.1 x) → a.2 = b.2 := by
  use { carrier := {a | ∀ x ∈ N, a.1 x ∈ N ∧ π (a.1 x) = a.2 (π x)}
        add_mem' := fun a b x m => ⟨add_mem (a x m).1 (b x m).1, by simp [(a x m).2, (b x m).2]⟩
        mul_mem' := fun a b x m => ⟨(a _ (b x m).1).1, by simp [(a _ (b x m).1).2, (b x m).2]⟩
        algebraMap_mem' := fun r x m => ⟨N.smul_mem r m, π.map_smul r x⟩ }
  refine ⟨fun _ _ => id, fun a ha b hb e => LinearMap.ext fun v => ?_⟩
  obtain ⟨x, m, rfl⟩ := su.ge (x := v) trivial
  rw [← (ha x m).2, ← (hb x m).2, e]

set_option maxHeartbeats 600000 in
theorem of_sub [Ring Ω] [IsLocalRing B] [IsLocalRing R] (res : X.Resolves e j I val) {f : B →+* R} (M : GeometricPointModule R L') (inj : Injective M.g) {Y} (q : (X.bc (M.g.comp f)).Eqv Y)
    (hom : ∃ φ : Ω →+* CategoryTheory.End Y.X, ⇑φ = Y.op) (op : L' → Ω) (hk : H → Ω) (c : H → R) (sub : Purity₃.Sub Y.X (fun l => Y.op (Sum.elim op hk l)) (Sum.elim M.ρ fun h => M.g (c h) • 1))
    {ι : L → L'} {θ : L → ResidueField R} (le : kerOf M.g (M.ρ ∘ ι) ≤ kerOf (residue R) θ) {Z : Set Ω} {θ₀} (un : Unital (Submonoid.closure Z : Set Ω) θ₀ e)
    (t : Ω → ResidueField R) (ht : ∀ T ∈ Submonoid.closure Z, residue R (f (θ₀ T)) = t T) (one : t 1 = 1) (mul : ∀ T ∈ Submonoid.closure Z, ∀ T' ∈ Submonoid.closure Z, t (T * T') = t T * t T')
    (gen : ∀ T ∈ Z, (∃ l, op (ι l) = T ∧ θ l = t T) ∨ (T = 0 ∧ t 0 = 0) ∨ ∃ h, T = hk h ∧ t T = residue R (c h)) :
    I ≤ RingHom.ker f ∧ (∀ h, f (val (hk h)) = c h) ∧ ∃ e : Pol R L, ev (residue R) θ e ≠ 0 ∧ ∀ w,
      ev M.g (M.ρ ∘ ι) e * FreeMonoid.lift M.ρ w * ev M.g (M.ρ ∘ ι) e = M.g (f (val (FreeMonoid.lift op w))) • ev M.g (M.ρ ∘ ι) e := by
  obtain ⟨i, N, π, su, sub⟩ := sub
  obtain ⟨Γ, mem, fn⟩ := exists_graph su
  obtain ⟨V, a, b, hE, ba, hv, kill⟩ := exists_retract res q i
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω →+* Module.End M.k (Y.X.homology i), ∀ T, hm i (Y.op T) = φ T :=
    ⟨(Sh.OperatorProjectors.hAlg i _).toRingHom.comp hom.choose, fun T => congrArg (hm i) (congrFun hom.choose_spec T).symm⟩
  have m₁ (l) : (φ (op l), M.ρ l) ∈ Γ := by rw [← hφ]; exact mem _ _ (sub (.inl l))
  have m₂ (h) : (φ (hk h), M.g (c h) • 1) ∈ Γ := by rw [← hφ]; exact mem _ _ (sub (.inr h))
  rw [show hm i (Y.act (emap (M.g.comp f) e)) = ∑ T ∈ e.support, M.g (f (e T)) • hm i (Y.op T) from
    (PurityFamilies.homologyMap_act ..).trans (Finsupp.sum_mapRange_index (h := fun T r => r • hm i (Y.op T)) fun _ => zero_smul M.k _)] at hE
  simp only [hφ] at hE hv
  have ex (T) (m : T ∈ Submonoid.closure Z) : ∃ q : Pol R L, (φ T, ev M.g (M.ρ ∘ ι) q) ∈ Γ ∧ ev (residue R) θ q = t T := by
    induction m using Submonoid.closure_induction with
    | one => exact ⟨1, by rw [map_one, map_one]; exact Γ.one_mem, by rw [map_one, one]⟩
    | mul T T' m m' x y =>
      obtain ⟨⟨x, a, b⟩, y, c, d⟩ := And.intro x y
      exact ⟨x * y, by rw [map_mul, map_mul]; exact Γ.mul_mem a c, by rw [map_mul, b, d, mul T m T' m']⟩
    | mem T m =>
      obtain ⟨l, rfl, k⟩ | ⟨rfl, k⟩ | ⟨h, rfl, k⟩ := gen T m
      · exact ⟨.single (.of l) 1, by simp [ModuleAnnihilators.ev_single, m₁, k]⟩
      · exact ⟨0, by rw [map_zero, map_zero]; exact Γ.zero_mem, by rw [map_zero, k]⟩
      · exact ⟨.single 1 (c h), by simp [ModuleAnnihilators.ev_single, m₂, k]⟩
  obtain ⟨Q, m, ne⟩ : ∃ Q : Pol R L, (a ∘ₗ b, ev M.g (M.ρ ∘ ι) Q) ∈ Γ ∧ ev (residue R) θ Q ≠ 0 := by
    choose! q x y using ex
    use ∑ T ∈ e.support, f (e T) • q T
    simp only [map_sum, ModuleAnnihilators.ev_smul]
    rw [← LinearMap.ext (g := a ∘ₗ b) hE, prod_mk_sum]
    refine ⟨Γ.sum_mem fun T m => Γ.smul_mem (x T (un.supp T m)) _, Eq.trans_ne ?_ ((un.unit.map f).map (residue R)).ne_zero⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun T m => by simp only [smul_eq_mul, map_mul, ht T (un.supp T m), y T (un.supp T m)]
  have n : ev M.g (M.ρ ∘ ι) Q ≠ 0 := fun h => ne (le h)
  simp only [← exists_and_left]; use Q
  generalize ev M.g (M.ρ ∘ ι) Q = E at m n
  have cp {T u} (h : (φ T, u) ∈ Γ) : E * u * E = M.g (f (val T)) • E := fn _ (Γ.mul_mem (Γ.mul_mem m h) m) _ (Γ.smul_mem m _) fun x => (congrArg a (hv T (b x))).trans (a.map_smul ..)
  have idem : E * E = E := fn _ (Γ.mul_mem m m) _ m fun x => congrArg a (ba (b x))
  have can {r s} (h : M.g r • E = M.g s • E) : r = s := inj (smul_left_injective M.k n h)
  refine ⟨fun r l => can (fn _ (Γ.smul_mem m _) _ (Γ.smul_mem m _) fun x => by simpa using congrArg a (kill r l (b x))),
    fun h => can ((cp (m₂ h)).symm.trans (by simp [idem])), ne, fun w => cp ?_⟩
  induction w using FreeMonoid.inductionOn' with
  | one => simp only [map_one]; exact Γ.one_mem
  | _ l w ih => simp only [map_mul, FreeMonoid.lift_eval_of]; exact Γ.mul_mem (m₁ l) ih

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
