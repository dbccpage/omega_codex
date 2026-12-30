import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LinearInvolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Embedded GaussianVarieties.Fibre GaussianCohomology RamanujanBound RamanujanBound.Variety Function Finset Module Jets Contract

variable {A A' : Type} [CommRing A] [CommRing A'] {X : Variety A} {P : Factor} {m : ℕ} (e : Embedded X (P.power m)) (q : ℕ) (B : Matrix P.Var P.Var ℤ)

abbrev IsTw (Φ : Map X X) : Prop := ∀ k a, Φ.ring ((e.system k).val a) = ∑ b, B a b • (e.system k).val b ^ q

theorem equationB_mem (s) : equationB e q B s ∈ (X.prod X).deg (q • (e.system s.1).deg, (e.system s.1).deg) := by
  refine sub_mem ?_ ?_ <;> exact (X.prod X).mul_mem (sum_mem fun b _ => zsmul_mem ((X.prod X).pow_mem ((X.fst X).map_mem ((e.system s.1).mem b)) q) _)
    ((X.snd X).map_mem ((e.system _).mem _)) (Prod.ext (add_zero _) ((congrArg (· + _) (smul_zero (A := X.G) q)).trans (zero_add _)))

instance : (X.prod X).Homog (graphB e q B) := homog_span _ (Set.forall_mem_range.2 fun s => ⟨_, equationB_mem e q B s⟩)

theorem map_graphB [Algebra A A'] {Y : Variety A'} (e' : Embedded Y (P.power m)) : (graphB e q B).map (e.two.change e'.two).ring = graphB e' q B := by
  rw [graphB, Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span <| .range ·) (funext fun s => by
    simp only [comp_apply, equationB, ← two_inl, ← two_inr, map_sub, map_mul, map_pow, map_sum, map_zsmul, change_system])

theorem exists_good_graphB [IsNoetherianRing A] : ∃ g, ∀ t, e.two.GoodFrom ((X.prod X).O.sub (graphB e q B ^ t)) (e.two.unit (g + t • Sum.elim (fun _ => q) 1)) := by
  obtain ⟨g, h⟩ := Jets.exists_goodFrom_prod (e := e.two) (X.prod X).O (fun _ : Unit => graphB e q B) (fun _ => e.two.unit (Sum.elim (fun _ => q) 1))
    fun _ => Ideal.span_mono <| Set.range_subset_iff.2 fun s => ⟨Ideal.subset_span ⟨s, rfl⟩, by
      obtain ⟨v, h⟩ := e.two.sub_mem_cone (v := Sum.elim (q • Pi.single s.1 1) (Pi.single s.1 1)) (w := Sum.elim (fun _ => q) 1)
        (by rintro (i | i) <;> simp [Pi.single_apply] <;> split_ifs <;> simp)
      exact ⟨v, by rw [show e.two.unit v = _ from h, sub_sub_cancel, prod_unit, Sum.elim_comp_inl, Sum.elim_comp_inr, unit_times, unit_single]; exact equationB_mem e q B s⟩⟩
  exact ⟨g, fun t => by rw [e.two.unit_plus, e.two.unit_times]; simpa only [Fintype.sum_unique] using h (fun _ => t) (graphB e q B ^ t) (by simp)⟩

variable {B} in
theorem exists_tw (p n : ℕ) [Fact p.Prime] [CharP A p] (s : Stable P (B.map (Int.cast : ℤ → A))) : ∃ Ψ : Map X X, Ψ.Linear ∧ IsTw e (p ^ n) B Ψ :=
  have ⟨β, h⟩ := exists_lin e s
  have := h.linear
  ⟨β.comp (e.frob p n), inferInstance, fun k a => (congrArg (e.frob p n).ring (h.val k a)).trans <| by
    simp only [Matrix.map_apply, Int.cast_smul_eq_zsmul, map_sum, map_zsmul, frob_system]⟩

section
variable {q B} {Φ : Map X X} [Φ.Linear] (h : IsTw e q B Φ)
include h

theorem graphB_le : graphB e q B ≤ (X.prod X).core (RingHom.ker ((Map.id X).pair Φ).ring) := by
  have l (a) : ((Map.id X).pair Φ).ring ((X.fst X).ring a) = a := congr(($((Map.id X).fst_pair Φ)).ring a)
  have r (a) : ((Map.id X).pair Φ).ring ((X.snd X).ring a) = Φ.ring a := congr(($((Map.id X).snd_pair Φ)).ring a)
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun s => (mem_core (equationB_mem e q B s)).2 (by
    simp only [RingHom.mem_ker, equationB, map_sub, map_mul, map_pow, map_sum, map_zsmul, l, r, h s.1]; ring))

theorem exists_mul_mem_graphB (x : (X.prod X).Point) {f} (hf : f ∈ (X.prod X).core (RingHom.ker ((Map.id X).pair Φ).ring)) : ∃ u ∉ x.ideal, u * f ∈ graphB e q B := by
  have l (a) : ((Map.id X).pair Φ).ring ((X.fst X).ring a) = a := congr(($((Map.id X).fst_pair Φ)).ring a)
  have r (a) : ((Map.id X).pair Φ).ring ((X.snd X).ring a) = Φ.ring a := congr(($((Map.id X).snd_pair Φ)).ring a)
  obtain ⟨C, _, _, ψ, ker, unit⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (ψ : (X.prod X).A →ₐ[A] C),
      (∀ f, ψ f = 0 ↔ ∃ u ∉ x.ideal, u * f ∈ graphB e q B) ∧ ∀ u ∉ x.ideal, IsUnit (ψ u) :=
    ⟨_, _, _, (Ideal.Quotient.mkₐ A ((graphB e q B).map (algebraMap _ x.Ring))).comp (IsScalarTower.toAlgHom A _ x.Ring),
      fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Point.algebraMap_mem_map, fun u n => (IsLocalization.map_units (M := x.ideal.primeCompl) x.Ring ⟨u, n⟩).map (Ideal.Quotient.mk _)⟩
  have (i : Fin m) : ∃ c, ∀ j, ψ ((X.snd X).ring ((e.system i).val j)) = c * ψ ((X.fst X).ring (Φ.ring ((e.system i).val j))) := by
    obtain ⟨a, n⟩ := not_forall.1 (not_exists.1 (mt e.irr_le_iff.2 ((Φ.comp (X.fst X)).pt x).relevant) i)
    obtain ⟨c, one⟩ := (unit ((X.fst X).ring (Φ.ring ((e.system i).val a))) fun k => n (((Φ.comp (X.fst X)).mem_pt ((e.system i).mem a)).2 k)).exists_left_inv
    refine ⟨c * ψ ((X.snd X).ring ((e.system i).val a)), fun j => ?_⟩
    have := (ker (equationB e q B (i, a, j))).2 ⟨1, x.ideal.one_notMem, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)⟩
    simp only [equationB, h i, map_sub, map_mul, map_pow, map_sum, map_zsmul] at this one ⊢
    linear_combination c * this - ψ ((X.snd X).ring ((e.system i).val j)) * one
  choose c eq using this
  refine (ker f).1 (le_of_forms (J := RingHom.ker ψ) (fun s m => ?_) hf)
  have z : ((Map.id X).pair Φ).ring s.val = 0 := core_le m
  refine (Fibre.map_eq_prod_mul e.two (φ := ψ.comp ((X.fst X).alg.comp ((Map.id X).pair Φ).alg)) (c := Sum.elim 1 c) ?_ s.mem).trans
    (mul_eq_zero_of_right _ (show ψ ((X.fst X).ring (((Map.id X).pair Φ).ring s.val)) = 0 by rw [z, map_zero, map_zero]))
  intro i j
  change _ = Sum.elim (1 : Fin _ → C) c i * ψ ((X.fst X).ring (((Map.id X).pair Φ).ring ((e.two.system i).val j)))
  obtain i | i := i
  · rw [two_inl, l]; exact (one_mul _).symm
  · rw [two_inr, r]; exact eq i j

end

theorem sum_zsmul_pow (k : Type) [Field k] {C ι : Type} [CommRing C] [Algebra k C] [Fintype ι] (p n : ℕ) [Fact p.Prime] [CharP k p] (c : ι → ℤ) (x : ι → C) :
    (∑ b, c b • x b) ^ p ^ n = ∑ b, c b • x b ^ p ^ n := by
  obtain h | h := subsingleton_or_nontrivial C
  · exact Subsingleton.elim ..
  have : CharP C p := charP_of_injective_algebraMap' k p
  simp only [← iterateFrobenius_def, map_sum, map_zsmul]

theorem finrank_graphB {k : Type} [Field k] {Y : Variety k} (e : Embedded Y (P.power m)) (p n : ℕ) [Fact p.Prime] [CharP k p] {B : Matrix P.Var P.Var ℤ}
    (s : Stable P (B.map (Int.cast : ℤ → k))) (g) (t : ℕ) : finrank k ↥((Y.prod Y).deg g ⊓ (graphB e (p ^ n) B ^ t).restrictScalars k) =
      finrank k ↥((Y.prod Y).deg g ⊓ (e.graph (p ^ n) 1 ^ t).restrictScalars k) := by
  obtain ⟨β, h⟩ := exists_lin e s
  have := h.linear
  let Φ := β.prodMap (.id Y)
  have fst (a) : Φ.ring ((Y.fst Y).ring a) = (Y.fst Y).ring (β.ring a) := pair_fst ..
  have snd (a) : Φ.ring ((Y.snd Y).ring a) = (Y.snd Y).ring a := pair_snd ..
  have sq : Φ.comp Φ = .id _ := by
    simp [Φ, Map.prodMap, ← Maps.comp_assoc β, h.sq s.sq, -Maps.comp_assoc, Maps.comp_assoc _ (Y.fst Y)]
  have inv (a) : Φ.ring (Φ.ring a) = a := congr(($sq).ring a)
  have deg {a} (m : a ∈ (Y.prod Y).deg g) : Φ.ring a ∈ (Y.prod Y).deg g :=
    (Y.prod Y).O.mem_of_eq (Φ.map_mem m) (Prod.ext ((add_zero _).trans (h.deg _)) (zero_add _))
  have map : (e.graph (p ^ n) 1 ^ t).map Φ.ring = graphB e (p ^ n) B ^ t := by
    rw [Ideal.map_pow, Embedded.graph, Ideal.map_span, ← Set.range_comp]
    congr 3; funext _
    simp only [comp_apply, Embedded.equation, equationB, map_sub, map_mul, fst, snd, h.val, map_pow, Matrix.map_apply, Int.cast_smul_eq_zsmul, map_sum, map_zsmul,
      sum_zsmul_pow k, Equiv.Perm.one_apply]
  let E := LinearEquiv.ofInvolutive Φ.alg.toLinearMap inv
  rw [← E.finrank_map_eq ((Y.prod Y).deg g ⊓ (e.graph (p ^ n) 1 ^ t).restrictScalars k)]
  refine congrArg (fun V : Submodule k (Y.prod Y).A => finrank k V) (le_antisymm (fun a ⟨u, v⟩ => ⟨Φ.ring a, ⟨deg u, ?_⟩, inv a⟩) ?_)
  · rintro _ ⟨a, ⟨u, v⟩, rfl⟩
    exact ⟨deg u, map.le (Ideal.mem_map_of_mem _ v)⟩
  · obtain ⟨b, w, rfl⟩ := (Ideal.mem_map_iff_of_surjective Φ.ring fun a => ⟨_, inv a⟩).1 (map.ge v)
    exact (inv b).symm ▸ w

theorem map_graphB_eq_map_imageIdeal [e : Embedded X (P.power m)] [base : Base X] {k : Type} [Field k] [Algebra A k] {Y : Variety k} (e' : Embedded Y (P.power m)) {q B} {Φ : Map Y Y} [Φ.Linear]
    (h : IsTw e' q B Φ) : (Y.prod Y).IsLocalCompleteIntersection ((Map.id Y).pair Φ).imageIdeal ∧
    ∀ y : (Y.prod Y).Point, ((graphB e q B).map (e.two.change e'.two).ring).map (algebraMap _ y.Ring) = ((Map.id Y).pair Φ).imageIdeal.map (algebraMap _ y.Ring) :=
  have ⟨_, p⟩ := e'.smooth_of_jacobian fun i => (base.jacobian i).tower k
  ⟨(Map.isLocalCompleteIntersectionOf_imageIdeal _ (p.prod p) p).isLocalCompleteIntersection₂, map_graphB e q B e' ▸ map_of_near (graphB_le e' h) fun x _ => exists_mul_mem_graphB e' h x⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
