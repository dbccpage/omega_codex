import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.FixedIntegralElement
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Polynomial

variable {ι β P R K : Type} [Fintype β] [Fintype P] [CommRing R] [Field K] {c : ι → ι} {lab : ι → P} {f : R →+* K}
  {v : (β → ι ⊕ ι) → K}

theorem exists_sqrt (I : Ideal R) [HenselianRing R I] (two : IsUnit (2 : R)) {x z : R} (u : IsUnit x) (h : x ^ 2 - z ∈ I) : ∃ a, a ^ 2 = z := by
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := I) (X ^ 2 - C z) (monic_X_pow_sub_C _ two_ne_zero) x (by simpa)
    (IsUnit.map _ (by simpa [one_add_one_eq_two] using two.mul u))
  exact ⟨a, by simpa [sub_eq_zero] using ha⟩

variable (h : ∀ m, orbitSum₂ c lab m v ∈ Set.range f)
include h

theorem exists_act_of_fix [CharZero K] (σ : K ≃+* K) (hσ : ∀ a, σ (f a) = f a) : ∃ s, σ.toRingHom ∘ v = Sym.act c lab s v :=
  exists_act fun m => by obtain ⟨a, e⟩ := h m; rw [orbitSum_map, ← e]; exact hσ a

variable (hc : Involutive c) (two : IsUnit (2 : R))
include hc two

theorem isIntegralElem_of_orbitSum (a) : f.IsIntegralElem (v a) := by
  classical
  let := f.toAlgebra
  let A := Algebra.adjoin R (Set.range fun a s => Sym.act c lab s v a)
  have const (x : K) (k : (fun _ => x) ∈ A) : x ∈ Set.range f := by
    have := sum_mem_bot_of_orbitSum h k
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul R] at this
    exact ((⊥ : Subalgebra R K).toSubmodule.smul_mem_iff_of_isUnit (by simp [two, two.pow])).1 this
  have mem (a) : (fun s : Sym P => v (flipPerm c s.2.1 ∘ a) ^ 2) ∈ A := by
    convert A.pow_mem (Algebra.subset_adjoin ⟨a, rfl⟩) 2 with s
    have one (k) : flipCoef (fun z => ((s.2.2 (lab z) : ℤ) : K)) s.2.1 k ^ 2 = 1 := by
      cases k <;> simp [flipCoef, mul_pow, sq (Int.cast _ : K), sign_mul_self]
    simp [Sym.act, monomialTensorAction, mul_pow, ← Finset.prod_pow, one, sq (Int.cast _ : K), sign_mul_self]
  let b := flipPerm c (-1) ∘ a
  have e : flipPerm c (-1) ∘ flipPerm c (-1) ∘ a = a := funext fun _ => flipPerm_invol hc _ _
  obtain ⟨x, hx⟩ := const (v a ^ 2 + v b ^ 2) (by
    convert A.add_mem (mem a) (mem b) using 1; ext s; rcases Int.units_eq_one_or s.2.1 with k | k <;> simp [k, b, e, add_comm])
  obtain ⟨y, hy⟩ := const (v a ^ 2 * v b ^ 2) (by
    convert A.mul_mem (mem a) (mem b) using 1; ext s; rcases Int.units_eq_one_or s.2.1 with k | k <;> simp [k, b, e, mul_comm])
  exact ⟨X ^ 4 - C x * X ^ 2 + C y, by monicity!, by simp [hx, hy]; ring⟩

theorem mem_range_of_orbitSum [IsAlgClosed K] [CharZero K] [IsLocalRing R] [IsIntegrallyClosed R] (hl : ∀ z, lab (c z) = lab z) (hf : Injective f)
    (I : Ideal R) [HenselianRing R I] (red : Subring (K × R)) (ker : ∀ x y, (f x, y) ∈ red → y - x ∈ I) {v₁ : (β → ι ⊕ ι) → R}
    (h₁ : ∀ a, (v a, v₁ a) ∈ red) (asym : ∀ s, (∀ a, ¬ IsUnit (Sym.act c lab s v₁ a - v₁ a)) → Sym.act c lab s v = v) (a) : v a ∈ Set.range f := by
  classical
  refine mem_range_of_fixed hf (isIntegralElem_of_orbitSum h hc two a) fun σ hσ => ?_
  obtain ⟨s, hs⟩ := exists_act_of_fix h σ hσ
  refine congrFun (hs.trans (asym s fun a u => ?_)) a
  let V (a) : K × R := (v a, v₁ a)
  let M := Subring.closure (Set.range V)
  have ind {S : Subring (K × R)} (k : ∀ a, V a ∈ S) : M ≤ S := Subring.closure_le.2 (Set.range_subset_iff.2 k)
  have mem (g a) : (Sym.act c lab g v a, Sym.act c lab g v₁ a) ∈ M := by
    let W (a) : M := ⟨V a, Subring.subset_closure ⟨a, rfl⟩⟩
    convert (Sym.act c lab g W a).2 using 1
    exact Prod.ext (congrFun (Sym.act_map ((RingHom.fst K R).comp M.subtype) g W) a) (congrFun (Sym.act_map ((RingHom.snd K R).comp M.subtype) g W) a)
  let Acts (τ : K →+* K) (g) := τ ∘ v = Sym.act c lab g v
  have same {τ τ' g} (a : Acts τ g) (b : Acts τ' g) {x y} (m : (x, y) ∈ M) : τ x = τ' x :=
    ind (S := (τ.eqLocus τ').comap (RingHom.fst K R)) (congrFun (a.trans b.symm)) m
  have comp {τ τ' g g'} (a : Acts τ g) (b : Acts τ' g') : Acts (τ.comp τ') (g' * g) := by
    change τ ∘ τ' ∘ v = _
    rw [show τ' ∘ v = _ from b, ← Sym.act_map, show τ ∘ v = _ from a, Sym.act_act hc hl]
  have invol {τ g} (a : Acts τ g) {x y} (m : (x, y) ∈ M) : τ (τ x) = x :=
    same (τ' := .id K) (comp a a) (by rw [show g * g = 1 by ext <;> simp]; exact (Sym.act_one _).symm) m
  have stable {τ g} (a : Acts τ g) {x y} (m : (x, y) ∈ M) : ∃ y', (τ x, y') ∈ M := by
    simpa using ind (S := (M.map (RingHom.fst K R)).comap (τ.comp (RingHom.fst K R))) (fun b => ⟨_, mem g b, (congrFun a b).symm⟩) m
  have key (T : Finset (Sym P)) : ∃ x y, (x, y) ∈ M ∧ IsUnit y ∧ σ x = -x ∧ ∀ g ∈ T, ∀ τ, Acts τ g → τ x = x ∨ τ x = -x := by
    induction T using Finset.induction_on with
    | empty =>
      have m : (v a, v₁ a) ∈ M := Subring.subset_closure ⟨a, rfl⟩
      refine ⟨Sym.act c lab s v a - v a, _, sub_mem (mem s a) m, u, ?_, by simp⟩
      rw [← hs]; simpa using invol hs m
    | insert g T _ ih =>
      obtain ⟨x, y, m, u, neg, ih⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases ex : ∃ τ, Acts τ g
      swap; exact ⟨x, y, m, u, neg, fun τ a => (ex ⟨τ, a⟩).elim, ih⟩
      obtain ⟨τ, a⟩ := ex
      obtain ⟨y', m'⟩ := stable a m
      have comm {τ' g'} (b : Acts τ' g') : τ' (τ x) = τ (τ' x) := same (comp b a) (mul_comm g' g ▸ comp a b) m
      obtain ⟨e, u⟩ : ∃ e : ℤˣ, IsUnit (y + (e : ℤ) • y') := by
        rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := y + y') (b := y + -y') (by convert two.mul u using 1; ring) with k | k
        exacts [⟨1, by simpa⟩, ⟨-1, by simpa⟩]
      refine ⟨x + (e : ℤ) • τ x, _, add_mem m (zsmul_mem m' e), u, ?_, fun τ' b => ?_, fun g' k τ' b => ?_⟩
      · simp [show σ (τ x) = τ (σ x) from comm hs, neg, add_comm]
      · rw [map_add, map_zsmul, same b a m, same b a m', invol a m]
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp [add_comm]
      · rcases ih g' k τ' b with k | k <;> simp [comm b, k, add_comm]
  obtain ⟨x, y, m, u, neg, all⟩ := key .univ
  let := f.toAlgebra
  have int : x ∈ integralClosure R K := ind (S := (integralClosure R K).toSubring.comap (RingHom.fst K R)) (isIntegralElem_of_orbitSum h hc two) m
  obtain ⟨z, hz⟩ := mem_range_of_fixed hf (IsIntegral.pow int 2) fun τ hτ => by
      obtain ⟨g, hg⟩ := exists_act_of_fix h τ hτ
      rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg]; exact all g (Finset.mem_univ _) _ hg
  obtain ⟨z, rfl⟩ := exists_sqrt I two u (ker z _ (hz ▸ ind h₁ (pow_mem m 2)))
  rw [map_pow, eq_comm, sq_eq_sq_iff_eq_or_eq_neg] at hz
  obtain rfl : x = 0 := CharZero.eq_neg_self_iff.1 (Eq.trans (by rcases hz with rfl | rfl <;> simp [hσ]) neg)
  exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top |>.le (HenselianRing.jac (ker 0 y (by simpa using ind h₁ m))) (by simpa using u)

end ArtinSoluble.L.LagrangianBundles
