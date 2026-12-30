import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Multiplicative
variable {p : ℕ} [Fact p.Prime]
theorem mem_Hm_iff_continuous_additive {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]} : E ∈ HomClassModule p ↔ Continuous E ∧ ∀ a b, E (a * b) = E a + E b :=
  ⟨fun m => Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩ (fun a b _ _ u v => ⟨u.1.add v.1, fun y z => by simp [u.2, v.2]; ring⟩)
    (fun r a _ u => ⟨continuous_const.mul u.1, fun y z => by simp [u.2]; ring⟩) m, fun h => Submodule.subset_span h⟩
variable (p) in
@[ext] structure omH where (x y z : ℤ_[p])
instance omT : TopologicalSpace (omH p) := .induced (fun a => (a.x, a.y, a.z)) inferInstance
def omE : omH p ≃ₜ ℤ_[p] × ℤ_[p] × ℤ_[p] := Equiv.toHomeomorphOfIsInducing ⟨fun a => (a.x, a.y, a.z), fun a => ⟨a.1, a.2.1, a.2.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩
instance omM : Mul (omH p) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + (a.x * b.y - b.x * a.y)⟩⟩
instance omI : Inv (omH p) := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩
instance omO : One (omH p) := ⟨⟨0, 0, 0⟩⟩
theorem heisenberg_mul_eq (a b : omH p) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + (a.x * b.y - b.x * a.y)⟩ := rfl
theorem heisenberg_inv_eq (a : omH p) : a⁻¹ = ⟨-a.x, -a.y, -a.z⟩ := rfl
theorem heisenberg_one_eq : (1 : omH p) = ⟨0, 0, 0⟩ := rfl
instance omG : Group (omH p) := .ofLeftAxioms (fun _ _ _ => by ext1 <;> simp only [heisenberg_mul_eq] <;> ring) (fun _ => by ext1 <;> simp [heisenberg_mul_eq, heisenberg_one_eq]) fun _ => by ext1 <;> simp [heisenberg_mul_eq, heisenberg_one_eq, heisenberg_inv_eq]
theorem continuous_omH_x : Continuous (omH.x (p := p)) := omE.continuous.fst
theorem continuous_heisenberg_y : Continuous (omH.y (p := p)) := omE.continuous.snd.fst
theorem continuous_heisenberg_z : Continuous (omH.z (p := p)) := omE.continuous.snd.snd
instance omP : MeasureValuedCocycles.Pf (omH p) :=
  have := (omE (p := p)).symm.compactSpace
  have := (omE (p := p)).symm.totallyDisconnectedSpace
  have := continuous_omH_x (p := p)
  have := continuous_heisenberg_y (p := p)
  have := continuous_heisenberg_z (p := p)
  { continuous_mul := continuous_induced_rng.2 (show Continuous fun z : omH p × omH p => (z.1.x + z.2.x, z.1.y + z.2.y, z.1.z + z.2.z + (z.1.x * z.2.y - z.2.x * z.1.y)) by fun_prop)
    continuous_inv := continuous_induced_rng.2 (show Continuous fun a : omH p => (-a.x, -a.y, -a.z) by fun_prop) }
theorem heisenberg_pow_eq (a : omH p) (n : ℕ) : a ^ n = ⟨n * a.x, n * a.y, n * a.z⟩ := by
  induction n with
  | zero => simp [heisenberg_one_eq]
  | succ n ih => rw [pow_succ, ih, heisenberg_mul_eq]; ext1 <;> simp only [Nat.cast_succ] <;> ring
theorem Pp_omH : CuspidalExtension.IsProPGroup₃ p (omH p) := CuspidalExtension.Pp_of_pow_prime_pow_mem_nhds fun x O o => by
  have h (y : ℤ_[p]) : Tendsto (fun k : ℕ => ((p ^ k : ℕ) : ℤ_[p]) * y) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by
      rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const y
  exact (((omE.symm.continuous.tendsto _).comp ((h x.x).prodMk_nhds ((h x.y).prodMk_nhds (h x.z)))).eventually o).exists.imp fun k m => heisenberg_pow_eq x _ ▸ m
theorem heisenberg_surfaceRelator_eq {g : ℕ} (α β : Fin g → omH p) : rel α β = ⟨0, 0, 2 * ∑ i, ((α i).x * (β i).y - (β i).x * (α i).y)⟩ := by
  induction g with
  | zero => simp [rel, heisenberg_one_eq]
  | succ g ih =>
    have := ih (fun i => α i.succ) fun i => β i.succ
    rw [rel] at this ⊢
    rw [List.ofFn_succ, List.prod_cons, this, Fin.sum_univ_succ]
    ext1 <;> simp only [heisenberg_mul_eq, heisenberg_inv_eq] <;> ring
theorem classesAndPairing_holds : ClassesAndPairing := by
  intro p _ P _ _ _ _ _ g a b p2 sf
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  have un : ∀ α β, ∃! E, E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β := fun α β => by
    obtain ⟨s, ⟨c, e⟩, u⟩ := HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 sf (ofAdd ∘ α) (ofAdd ∘ β) (by simp [rel])
    rw [Sum.comp_elim, Sum.elim_eq_iff] at e
    refine ⟨toAdd ∘ s, ⟨mem_Hm_iff_continuous_additive.2 ⟨c, map_mul s⟩, e⟩, fun E ⟨m, e'⟩ => ?_⟩
    rw [← u (.mk' (ofAdd ∘ E) (mem_Hm_iff_continuous_additive.1 m).2) ⟨(mem_Hm_iff_continuous_additive.1 m).1, by rw [Sum.comp_elim, Sum.elim_eq_iff]; exact e'⟩]
    rfl
  refine ⟨un, fun E m E' m' => ⟨fun ⟨f, _, e⟩ => ?_, fun z => ?_⟩⟩
  · let t : P →* omH p := .mk' (fun x => ⟨E x, E' x, 2 * f x - E x * E' x⟩) fun x y => by
      rw [heisenberg_mul_eq, (mem_Hm_iff_continuous_additive.1 m).2, (mem_Hm_iff_continuous_additive.1 m').2, e]
      exact omH.ext rfl rfl (by ring)
    have := (heisenberg_surfaceRelator_eq (t ∘ a) (t ∘ b)).symm.trans ((rel_comp_monoidHom t a b).trans (by rw [sf.2.1, map_one]))
    exact (mul_eq_zero.1 (congrArg omH.z this)).resolve_left two_ne_zero
  obtain ⟨s, ⟨c, e⟩, -⟩ := HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup Pp_omH sf (fun i => ⟨E (a i), E' (a i), 0⟩) (fun i => ⟨E (b i), E' (b i), 0⟩) (by rw [heisenberg_surfaceRelator_eq, z, mul_zero]; rfl)
  rw [Sum.comp_elim, Sum.elim_eq_iff] at e
  have e1 : (fun x => (s x).x) = E := (un _ _).unique ⟨mem_Hm_iff_continuous_additive.2 ⟨(continuous_omH_x.comp c), fun x y => by rw [map_mul]; rfl⟩, funext fun i => congrArg omH.x (congrFun e.1 i), funext fun i => congrArg omH.x (congrFun e.2 i)⟩ ⟨m, rfl, rfl⟩
  have e2 : (fun x => (s x).y) = E' := (un _ _).unique ⟨mem_Hm_iff_continuous_additive.2 ⟨(continuous_heisenberg_y.comp c), fun x y => by rw [map_mul]; rfl⟩, funext fun i => congrArg omH.y (congrFun e.1 i),
    funext fun i => congrArg omH.y (congrFun e.2 i)⟩ ⟨m', rfl, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℤ_[p], h * 2 = 1 := (PadicInt.isUnit_iff.2 (by
    exact_mod_cast (PadicInt.norm_natCast_eq_one_iff (n := 2)).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 p2))).exists_left_inv
  subst e1 e2
  refine ⟨fun x => h * ((s x).z + (s x).x * (s x).y), continuous_const.mul ((continuous_heisenberg_z.comp c).add ((continuous_omH_x.comp c).mul (continuous_heisenberg_y.comp c))), fun x y => ?_⟩
  simp only [map_mul, heisenberg_mul_eq]
  linear_combination ((s x).x * (s y).y) * hh
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
