import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Unitarisation
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.TensorProductSchurLemma
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : κ → Type} [∀ i, Group (G i)]
  {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (∀ i, G i) W)
abbrev res (i : κ) : Representation ℂ (G i) W := ρ.comp (MonoidHom.mulSingle G i)
def GeneratesIrreducible {H : Type} [Group H] (π : Representation ℂ H W) (x : W) : Prop :=
  ∀ B ≤ gen π {x}, Inv π B → B = ⊥ ∨ B = gen π {x}
def alg (i : κ) : Submodule ℂ (Module.End ℂ W) := Submodule.span ℂ (Set.range (res ρ i))
variable {ρ}
theorem alg_comm {i j} (h : i ≠ j) {a b} (ha : a ∈ alg ρ i) (hb : b ∈ alg ρ j) : Commute a b :=
  Submodule.span_induction₂ (p := fun a b _ _ => Commute a b)
    (by rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩; exact (Pi.mulSingle_commute h g g').map ρ)
    (fun _ _ => Commute.zero_left _) (fun _ _ => Commute.zero_right _) (fun _ _ _ _ _ _ => Commute.add_left)
    (fun _ _ _ _ _ _ => Commute.add_right) (fun c _ _ _ _ h => h.smul_left c) (fun c _ _ _ _ h => h.smul_right c) ha hb
theorem alg_gen {i} {x y : W} (h : y ∈ gen (res ρ i) {x}) : ∃ a ∈ alg ρ i, a x = y :=
  gen_le' (A := (alg ρ i).map (LinearMap.applyₗ x)) (by
    rintro g _ rfl; exact ⟨_, Submodule.subset_span ⟨g, rfl⟩, rfl⟩) h
theorem GeneratesIrreducible.map {H : Type} [Group H] {π : Representation ℂ H W} {x} (h : GeneratesIrreducible π x) {a : Module.End ℂ W}
    (e : EqOn π π ⊤ a) : GeneratesIrreducible π (a x) := fun B hB hB' => by
  have h1 : (gen π {x}).map a = gen π {a x} := by rw [e.gen]; simp
  have h2 : (B.comap a ⊓ gen π {x}).map a = B := by
    refine le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy.1) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := h1.ge (hB hy); exact ⟨z, ⟨hy, hz⟩, rfl⟩
  rcases h _ inf_le_right (fun g y hy => ⟨e.comap hB' g y hy.1, gen_inv _ g y hy.2⟩ :
    Inv π (B.comap a ⊓ gen π {x})) with e' | e'
  · left; rw [← h2, e', Submodule.map_bot]
  · right; rw [← h2, e', h1]
theorem exists_generatesIrreducible_forall_factors [Nontrivial W] (h : ∀ i (x : W), x ≠ 0 → ∃ y ∈ gen (res ρ i) {x}, y ≠ 0 ∧ GeneratesIrreducible (res ρ i) y) :
    ∃ x, x ≠ 0 ∧ ∀ i, GeneratesIrreducible (res ρ i) x := by
  have : ∀ s : Finset κ, ∃ x, x ≠ 0 ∧ ∀ i ∈ s, GeneratesIrreducible (res ρ i) x := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using exists_ne (0 : W)
    | insert j s hj ih =>
      obtain ⟨x, h0, hx⟩ := ih
      obtain ⟨y, h1, h2, h3⟩ := h j x h0
      obtain ⟨a, ha, rfl⟩ := alg_gen h1
      refine ⟨_, h2, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ h3) fun hi => (hx i hi).map fun g z _ => ?_⟩
      exact LinearMap.congr_fun (alg_comm (by rintro rfl; exact hj hi) ha (Submodule.subset_span ⟨g, rfl⟩)).eq z
  simpa using this Finset.univ
theorem exists_tensor (x : W) : ∃ m : (⨂[ℂ] i, gen (res ρ i) {x}) →ₗ[ℂ] W,
    m (PiTensorProduct.tprod ℂ fun i => ⟨x, mem_gen' rfl⟩) = x ∧ ∀ l y,
      m (PiTensorProduct.map (fun i => sub (res ρ i) _ (gen_inv {x}) (l i)) y) = ρ l (m y) := by
  let P : (∀ i, alg ρ i) → Finset κ → Module.End ℂ W := fun a s =>
    s.noncommProd (fun i => (a i).1) fun i _ j _ h => alg_comm h (a i).2 (a j).2
  have cm : ∀ a s i (b : alg ρ i), i ∉ s → Commute b.1 (P a s) := fun a s i b hi =>
    Finset.noncommProd_commute _ _ _ _ fun j hj => alg_comm (by rintro rfl; exact hi hj) b.2 (a j).2
  have ins : ∀ a s i, i ∉ s → P a (insert i s) = (a i).1 * P a s := fun a s i hi =>
    Finset.noncommProd_insert_of_notMem _ _ _ _ hi
  have wd : ∀ a b : ∀ i, alg ρ i, ∀ s, (∀ i ∈ s, (a i).1 x = (b i).1 x) → P a s x = P b s x := fun a b s => by
    induction s using Finset.induction_on with
    | empty => intro _; rfl
    | insert i s hi ih =>
      intro h
      rw [ins a s i hi, ins b s i hi, Module.End.mul_apply, ih fun j hj => h j (by simp [hj]), ← Module.End.mul_apply,
        (cm b s i _ hi).eq, (cm b s i _ hi).eq, Module.End.mul_apply, Module.End.mul_apply, h i (by simp)]
  choose c hc hc' using fun i (y : gen (res ρ i) {x}) => alg_gen y.2
  let C : (∀ i, gen (res ρ i) {x}) → ∀ i, alg ρ i := fun y i => ⟨c i (y i), hc i (y i)⟩
  have up : ∀ y i z, P (C (Function.update y i z)) Finset.univ x = P (C y) (Finset.univ.erase i) z.1 := fun y i z => by
    have e : P (C (Function.update y i z)) (Finset.univ.erase i) = P (C y) (Finset.univ.erase i) :=
      Finset.noncommProd_congr rfl (fun j hj => by simp [C, Finset.ne_of_mem_erase hj]) _
    rw [← Finset.insert_erase (Finset.mem_univ i), ins _ _ _ (by simp), (cm _ _ i _ (by simp)).eq, Module.End.mul_apply, e]
    simp [C, hc']
  let M : MultilinearMap ℂ (fun i => gen (res ρ i) {x}) W := MultilinearMap.mk' (fun y => P (C y) Finset.univ x)
    (fun y i z z' => by simp [up]) fun y i r z => by simp [up]
  have one : ∀ i, (1 : Module.End ℂ W) ∈ alg ρ i := fun i => Submodule.subset_span ⟨1, map_one _⟩
  refine ⟨PiTensorProduct.lift M, ?_, fun l y => ?_⟩
  · simp only [PiTensorProduct.lift.tprod, M, MultilinearMap.mk'_apply]
    rw [wd _ (fun i => ⟨1, one i⟩) _ fun i _ => by simp [C, hc']]
    rw [show P _ _ = _ from Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl]; simp
  · induction y using PiTensorProduct.induction_on with
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_tprod r y =>
      simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, M, MultilinearMap.mk'_apply]
      congr 1
      have mu : ∀ i, res ρ i (l i) * c i (y i) ∈ alg ρ i := fun i => by
        refine Submodule.span_induction (p := fun a _ => res ρ i (l i) * a ∈ alg ρ i) ?_ (by simp)
          (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
          (fun r _ _ a => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a) (hc i (y i))
        rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨l i * g, map_mul _ _ _⟩
      rw [wd _ (fun i => ⟨_, mu i⟩) _ fun i _ => by simp [C, hc']]
      have : ∀ s : Finset κ, P (fun i => ⟨_, mu i⟩) s = ρ (fun i => if i ∈ s then l i else 1) * P (C y) s := fun s => by
        induction s using Finset.induction_on with
        | empty => exact ((mul_one _).trans ((congrArg ρ (by simp; rfl)).trans (map_one ρ))).symm
        | insert i s hi ih =>
          have e : (fun j => if j ∈ insert i s then l j else 1) =
              Pi.mulSingle i (l i) * fun j => if j ∈ s then l j else 1 := funext fun j => by
            by_cases e : j = i
            · subst e; simp [hi]
            · simp [e]
          have c2 : Commute (c i (y i)) (ρ fun j => if j ∈ s then l j else 1) :=
            Submodule.span_induction (p := fun a _ => Commute a _) (by
              rintro _ ⟨g, rfl⟩
              refine Commute.map (funext fun j => ?_) ρ
              by_cases e : j = i
              · subst e; simp [hi]
              · simp [e]) (Commute.zero_left _) (fun _ _ _ _ => Commute.add_left) (fun r _ _ h => h.smul_left r) (hc i (y i))
          rw [ins _ _ _ hi, ins _ _ _ hi, ih, e, map_mul, mul_assoc, mul_assoc, ← mul_assoc (c i _), c2.eq, mul_assoc]; rfl
      rw [this]; simp
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem invariant_dl_eq_bot_or_top (𝔣 : Fam n v) (N : Submodule ℂ 𝔣.Y) (hN : Inv (G4.dl 𝔣) N) : N = ⊥ ∨ N = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun h0 => eq_top_iff.2 fun y _ => ?_
  obtain ⟨p, hp, h⟩ := (Submodule.ne_bot_iff N).1 h0
  have key : ∀ A : ∀ i, Module.End ℂ (𝔣.δ i).V, PiTensorProduct.map A p ∈ N := fun A => by
    obtain ⟨S, hS⟩ := GenericIrreducibility.loc p
    choose r hr hr' using fun i => GenericIrreducibility.dens (𝔣.δ i).π (𝔣.δ i).irr.1 (𝔣.δ i).irr.2
      (GenericIrreducibility.schur _ (admissible_of_smooth_irreducible_GL v _ (𝔣.δ i).smooth (𝔣.δ i).irr)) (A i) (S i)
    rw [hS A r hr']
    choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hr i)
    obtain rfl : r = _ := funext fun i => (hc i).symm
    simp only [Finsupp.sum, GenericIrreducibility.map_sum, GenericIrreducibility.map_smul']
    exact N.sum_mem fun a _ => N.smul_mem _ (hN a p hp)
  obtain ⟨x₀, hx⟩ := not_forall.1 fun e => h (G1.cof_sep 𝔣 _ e)
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    have := N.smul_mem (a / 𝔣.cof x₀ p) (key fun i => ((𝔣.δ i).ip (x₀ i)).smulRight (x i))
    rwa [GenericIrreducibility.map_smulRight_inner_eq_smul_tprod, smul_smul, div_mul_cancel₀ _ hx] at this
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
end LocalHarmonicAnalysis.Jac
