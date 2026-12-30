import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.WithPoints.BasisExistence
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.SymmetricGroup
set_option autoImplicit false
open Filter Topology MeasureTheory MonoidAlgebra
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
open ChamberAlternants
variable {n : ℕ}
def mon (a : Fin n → Circle) (η : WeightLattice n) : Circle := ∏ i, a i ^ η i
def pu (a : Fin n → Circle) : WeightLaurentPolynomials n →+* PointCoefficients := (AddMonoidAlgebra.lift ℤ PointCoefficients (WeightLattice n) ((of ℤ Circle).comp ⟨⟨fun η => mon a η.toAdd, by simp [mon]⟩, by simp [mon, zpow_add, Finset.prod_mul_distrib]⟩)).toRingHom
theorem pushforward_single₃ (a : Fin n → Circle) (η r) : pu a (.single η r) = single (mon a η) r := by simp [pu]; rfl
theorem coeff_pu_eq_mapDomain (a : Fin n → Circle) (f) : (pu a f).coeff = f.coeff.mapDomain (mon a) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g p q => simp [p, q, Finsupp.mapDomain_add]
  | single η r => simp [pushforward_single₃]
theorem pushforward_bar (a : Fin n → Circle) (f) : pu a (bar f) = ad (-1) (pu a f) := DFunLike.congr_fun (show (pu a).comp bar = (ad (-1)).comp (pu a) from AddMonoidAlgebra.ringHom_ext
  (by simp [ad, pushforward_single₃, mon, bar, mp]) (by simp [ad, pushforward_single₃, mon, bar, mp])) f
theorem pm {α β : Type} {p : α → Prop} (W : Multiset α) (H : ∀ a ∈ W, p a) (g : α → β) : (W.pmap Subtype.mk H).map (fun a => g a.1) = W.map g := by simp [Multiset.map_pmap, Multiset.pmap_eq_map]
namespace Pre
variable (P : Pre) (α : P.I → Fin n → Circle)
def Iso (f : WeightLaurentPolynomials n) (W : Multiset P.E) : Prop := ∀ i, pu (α i) f = (W.map (P.p · i)).sum
variable {P α}
theorem Iso.mul {f g W V} (a : P.Iso α f W) (b : P.Iso α g V) : P.Iso α (f * g) (W.bind fun u => V.bind fun v => (P.mul u v).choose) := fun i => by
  simp only [map_mul, a i, b i, Multiset.map_bind, Multiset.sum_bind, p, ← (P.mul _ _).choose_spec i, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
theorem Iso.bar {f W} (a : P.Iso α f W) : P.Iso α (ChamberAlternants.bar f) (W.map fun u => (P.dual u).choose) := fun i => by
  simp only [pushforward_bar, a i, map_multiset_sum, Multiset.map_map, Function.comp_def, p, (P.dual _).choose_spec i]
theorem Iso.one : P.Iso α 1 {P.o} := fun i => by simp [p, P.one]
theorem Iso.mem {f W u} (a : P.Iso α f W) (m : u ∈ W) (i j) : ∃ t ∈ f.coeff.support, mon (α i) t = P.y i u j := by
  have n : ∀ v z, 0 ≤ (P.p v i).coeff z := fun v z => by simp only [p, ms, coeff_sum, Finsupp.finsetSum_apply, of_apply, coeff_single, Finsupp.single_apply]; positivity
  let c : PointCoefficients →+ ℤ := (Finsupp.applyAddHom (P.y i u j)).comp coeffAddEquiv.toAddMonoidHom
  refine Finset.mem_image.1 (Finsupp.mapDomain_support (coeff_pu_eq_mapDomain _ f ▸ Finsupp.mem_support_iff.2 (ne_of_gt (show 0 < c (pu (α i) f) from ?_))))
  rw [a i, map_multiset_sum, Multiset.map_map]
  refine lt_of_lt_of_le ?_ (Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 fun v _ => n v _) _ (Multiset.mem_map_of_mem _ m))
  exact (map_sum c _ _).ge.trans_lt' (Finset.sum_pos' (fun _ _ => by simp [c, Finsupp.single_apply]; positivity) ⟨j, Finset.mem_univ j, by simp [c]⟩)
variable (P α) in
def sub (R : Subring (WeightLaurentPolynomials n)) (h : ∀ f ∈ R, bar f ∈ R) : Pre where
  E := {u // ∃ f ∈ R, ∃ W, P.Iso α f W ∧ u ∈ W}
  I := P.I
  d u := P.d u
  y i u := P.y i u
  o := ⟨P.o, 1, one_mem R, _, .one, by simp⟩
  m := P.m
  one := P.one
  mul := fun ⟨u, f, a, W, b, c⟩ ⟨v, g, a', V, b', c'⟩ => ⟨(P.mul u v).choose.pmap Subtype.mk fun w x => ⟨_, mul_mem a a', _, b.mul b', Multiset.mem_bind.2 ⟨u, c, Multiset.mem_bind.2 ⟨v, c', x⟩⟩⟩,
    fun i => ((P.mul u v).choose_spec i).trans (congrArg _ (pm _ _ fun w => ms (P.y i w)).symm)⟩
  dual := fun ⟨u, f, a, W, b, c⟩ => ⟨⟨_, _, h f a, _, b.bar, Multiset.mem_map_of_mem _ c⟩, (P.dual u).choose_spec⟩
  orth u v := by convert P.orth u v using 3; exact Subtype.val_inj.symm
theorem Iso.sub {R h f W} (m : f ∈ R) (a : P.Iso α f W) : (P.sub α R h).Iso α f (W.pmap Subtype.mk fun _ x => ⟨f, m, W, a, x⟩) := fun i =>
  (a i).trans (congrArg _ (pm _ _ (P.p · i)).symm)
variable {b s σ} (h : P.Bas b s σ)
include h
theorem Bas.nn {a} (p : ∀ i, 0 ≤ P.χ i a) : 0 ≤ b.repr a P.o := by exact_mod_cast ge_of_tendsto' (h.mean a) fun _ => integral_nonneg p
theorem Bas.fib (g : ∀ κ ≠ 0, P.IsNullSet {i | mon (α i) κ = 1}) (k : ∀ u, ∃ f W, P.Iso α f W ∧ u ∈ W) {a : P.A} (a0 : a ≠ 0) : ∃ Φ : P.A →+* WeightLaurentPolynomials n, Φ a ≠ 0 ∧
    (∀ u, P.d u ≠ 0 ∧ ∃ t : Fin (P.d u) → WeightLattice n, Φ (b u) = ∑ j, tm (t j)) ∧ ∀ x f, (∀ i, P.φ i x = pu (α i) f) → Φ x = f := by
  let F : Filter P.I := .comk P.IsNullSet (by simp [IsNullSet]) (fun t x s y => squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono y) x) fun s x t y =>
    squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le s t) (add_zero (0 : ℝ) ▸ x.add y)
  obtain ⟨U, u⟩ := Ultrafilter.exists_le (F ⊓ 𝓟 {i | P.χ i a ≠ 0}) (h := ⟨fun x => a0 (h.tf a _ (compl_mem_comk.1 (inf_principal_eq_bot.1 x)) fun i => not_not.1)⟩)
  let Θ := (Germ.coeRingHom (U : Filter P.I)).comp (RingHom.pi fun i => pu (α i))
  let Ψ := (Germ.coeRingHom (U : Filter P.I)).comp P.A.subtype
  have i : Function.Injective Θ := (injective_iff_map_eq_zero _).2 fun f z => by
    obtain ⟨i, x, y⟩ := ((Germ.coe_eq.1 z).and ((eventually_all_finset f.coeff.support).2 fun t _ => (eventually_all_finset f.coeff.support).2 fun t' _ => show ∀ᶠ i in U, mon (α i) t = mon (α i) t' → t = t' from
      (em _).elim (fun e => .of_forall fun _ _ => e) fun e => mem_of_superset ((le_inf_iff.1 u).1 (compl_mem_comk.2 (g _ (sub_ne_zero.2 e)))) fun i x y => (x (by
        simpa [mon, zpow_sub, Finset.prod_mul_distrib, mul_inv_eq_one] using y)).elim)).exists
    exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn _ y (fun _ => id) (by simp) (((coeff_pu_eq_mapDomain _ f).symm.trans (congrArg coeff x)).trans Finsupp.mapDomain_zero.symm))
  choose t e using fun v j => let ⟨f, _, x, y⟩ := k v; ((U.eventually_exists_mem_iff f.coeff.support.finite_toSet).1 (.of_forall fun i => x.mem y i j)).imp fun _ => And.right
  replace e : ∀ v, Θ (∑ j, tm (t v j)) = Ψ (b v) := fun v => Germ.coe_eq.2 ((eventually_all.2 (e v)).mono fun i x => .trans ((map_sum (pu (α i)) _ _).trans (by simp [ms, x, tm, pushforward_single₃])) (h.val v i).symm)
  have r : ∀ x, Ψ x ∈ Θ.range := fun x => b.linearCombination_repr x ▸ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; exact sum_mem fun v _ => map_zsmul Ψ _ _ ▸ zsmul_mem (Θ.mem_range.2 ⟨_, e v⟩) _
  let E := RingEquiv.ofBijective Θ.rangeRestrict ⟨fun _ _ x => i (congrArg Subtype.val x), Θ.rangeRestrict_surjective⟩
  have c : ∀ x, Θ (E.symm ⟨_, r x⟩) = Ψ x := fun x => congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨E.symm.toRingHom.comp (Ψ.codRestrict _ r), fun z => ?_, fun v => ⟨fun z => b.ne_zero v (Subtype.ext (funext fun j => (h.val v j).trans (Finset.sum_eq_zero fun l _ => (z ▸ l).elim0))),
    t v, i ((c _).trans (e v).symm)⟩, fun x f y => i ((c x).trans (congrArg Germ.ofFun (funext y)))⟩
  obtain ⟨j, x, y⟩ := ((Germ.coe_eq.1 ((c a).symm.trans ((congrArg Θ z).trans (map_zero Θ)))).and (le_principal_iff.1 (le_inf_iff.1 u).2)).exists
  exact y ((congrArg tr x).trans (map_zero tr))
omit h in
theorem Iso.cl {F} (h : ∀ f ∈ F, ∃ W, P.Iso α f W) {f} (m : f ∈ Subsemiring.closure F) : ∃ W, P.Iso α f W := Subsemiring.closure_induction h ⟨0, fun _ => map_zero _⟩ ⟨_, .one⟩
  (fun _ _ _ _ ⟨W, a⟩ ⟨V, b⟩ => ⟨W + V, fun i => by simp [a i, b i]⟩) (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) m
theorem Bas.iso {f W} (a : P.Iso α f W) {x} (e : ∀ i, P.φ i x = pu (α i) f) (u) : b.repr x u = W.count u := by
  rw [show x = (W.map b).sum from Subtype.ext (funext fun i => (e i).trans ((a i).trans (.symm ((map_multiset_sum (P.φ i) _).trans (by simp [h.val, p])))))]
  exact W.induction_on (by simp) fun v W i => by simp [i, Multiset.count_cons, Finsupp.single_apply, add_comm, eq_comm]
end Pre
end UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
