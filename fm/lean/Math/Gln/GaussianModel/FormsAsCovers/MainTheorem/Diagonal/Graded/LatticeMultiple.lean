import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulProjectiveSpace
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Infinity.True.Inverse.Down Finset
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [BigLength R] {b m n : ℕ}
  {E : Fin (n + 1) → Fin (n + 1) → Module.End R V}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

section
variable {ρ : MvPolynomial (Fin (r + 1)) ℤ →+* Module.End R V} {N N' : ℤ → Submodule R V} (h : Keeps (spaceDeg r) ρ N)
include h

theorem Keeps.flaw_sup_eq_add (k : Keeps (spaceDeg r) ρ N') {p : Module.End R V} (c : Commutes ρ ρ p) (one : ∀ a, ∀ v ∈ N a, p v = v) (zero : ∀ a, ∀ v ∈ N' a, p v = 0) (a) :
    koszulIrregularity ρ (N ⊔ N') a = koszulIrregularity ρ N a + koszulIrregularity ρ N' a := by
  have parts (a v) (m : v ∈ (N ⊔ N') a) : p v ∈ N a ∧ (1 - p) v ∈ N' a := by
    obtain ⟨u, x, v, y, rfl⟩ := Submodule.mem_sup.1 m
    simp [one a u x, zero a v y, x, y]
  let e : h.mod ⊞ k.mod ≅ (h.sup k).mod :=
    { hom := biprod.desc (h.hom (φ := .id) (h.sup k) (fun _ _ => rfl) fun _ _ => Submodule.mem_sup_left)
        (k.hom (φ := .id) (h.sup k) (fun _ _ => rfl) fun _ _ => Submodule.mem_sup_right)
      inv := biprod.lift ((h.sup k).hom h c fun a v m => (parts a v m).1) ((h.sup k).hom (φ := 1 - p) k (fun x v => by simp [c x v]) fun a v m => (parts a v m).2)
      hom_inv_id := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;> simp <;> ext a v
        exacts [one a v v.2, sub_eq_zero.2 (one a v v.2).symm, zero a v v.2, sub_eq_self.2 (zero a v v.2)]
      inv_hom_id := by rw [biprod.lift_desc]; ext a v; exact add_sub_cancel (p v) v }
  rw [(h.sup k).koszulIrregularity_eq_total, h.koszulIrregularity_eq_total, k.koszulIrregularity_eq_total, total, ← kl_iso (PartialClassEmbedding.one.mapIso e)]
  simp only [total, Robustness.Ranks.kl_sum, ENNReal.tsum_add]

theorem Keeps.mul_koszulIrregularity_corner_le (u : Hall.IsUnits E) (c : ∀ i j, Commutes ρ ρ (E i j)) (k : ∀ a i j, ∀ v ∈ N a, E i j v ∈ N a) (a) :
    (n + 1) * koszulIrregularity ρ (fun a => (N a).map (E 0 0)) a ≤ koszulIrregularity ρ N a := by
  have sum (s : Finset _) : Commutes ρ ρ (∑ i ∈ s, E i i) := fun x v => by simp [c _ _ x v]
  have mul (i j k l v) : E i j (E k l v) = if j = k then E i l v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  suffices ∀ s : Finset _, #s * koszulIrregularity ρ (fun a => (N a).map (E 0 0)) a ≤ koszulIrregularity ρ (fun a => (N a).map (∑ i ∈ s, E i i)) a by
    simpa [u.sum, Module.End.one_eq_id] using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s no ih =>
    have same := ((h.map (c i i)).koszulIrregularity_map_ker (c 0 i) a).2
    grw [((h.map (c i i)).ker (c 0 i)).flaw_le_two_pow_mul (c := 0) fun _ _ _ => ((𝔤).eq_zero (by
      rintro _ ⟨⟨v, -, rfl⟩, e⟩; simpa [mul] using congrArg (E i 0) e)).le] at same
    have split := (h.map (sum s)).flaw_sup_eq_add (h.map (c i i)) (sum s) (by rintro a _ ⟨v, -, rfl⟩; simp +contextual [mul]) (by rintro a _ ⟨v, -, rfl⟩; simp [mul, no]) a
    rw [card_insert_of_notMem no, Nat.cast_succ, add_one_mul]
    refine (add_le_add ih (le_trans (le_of_eq ?_) (same.trans (by simp)))).trans (split.ge.trans (le_of_eq ?_)) <;> congr 1 <;> refine funext fun a => le_antisymm ?_ ?_
    · rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, k a i 0 v m, rfl⟩, by simp [mul]⟩
    · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, k a 0 i v m, by simp [mul]⟩
    · refine sup_le ?_ ?_ <;> rintro _ ⟨v, m, rfl⟩
      exacts [⟨_, sum_mem (t := s) fun j _ => k a j j v m, by simp +contextual [mul]⟩, ⟨_, k a i i v m, by simp [mul]⟩]
    · rintro _ ⟨v, m, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, ⟨v, m, rfl⟩, by simp [no, add_comm]⟩

end

theorem gauge_corner (u : Hall.IsUnits E) {Z Z' : Submodule R V} (k : ∀ i j, ∀ v ∈ Z, E i j v ∈ Z) (k' : ∀ i j, ∀ v ∈ Z', E i j v ∈ Z') :
    (n + 1) * 𝔤 (Z.map (E 0 0)) (Z'.map (E 0 0)) ≤ 𝔤 Z Z' := by
  have mul (i j k l v) : E i j (E k l v) = if j = k then E i l v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  refine le_trans ?_ (((𝔤).mono (X := .pi .univ fun _ => Z.map (E 0 0)) (Y := .pi .univ fun _ => Z'.map (E 0 0)) (fun v m => ?_) ?_).trans ((𝔤).map_le (.pi (E 0)) Z Z'))
  · simp
  · choose w m e using fun i => m i trivial
    exact ⟨_, sum_mem (t := univ) fun i _ => k i 0 _ (m i), by ext; simp [mul, e]⟩
  · rintro _ ⟨v, m, rfl⟩ i -; exact ⟨_, k' 0 i v m, by simp [mul]⟩

namespace Test
variable [Module ℝ G] [NeZero r] [Algebra ℚ R] {T : Test 𝔸} {ρ : B →+* Module.End R V} {ρ' : B →+* Module.End R W} {N : G → Submodule R V} {η δ : ℝ≥0} {x : ℝ}

theorem lt_next : b < next r b := by have := le_next (r := r) (b := b); grind

theorem Acts.has_small (i : T.Acts ρ) (k : Keeps 𝒜 ρ N) (l : ∀ n ≤ next r b, 𝔤 (N (n • 𝔸.h)) ⊥ ≤ η) : T.Has ρ b N (next r b * η) 0 :=
  i.has_sum (m := 0) (ε := 0) (u := 0) k (isFlag_ker (φ := .id) (ρ' := ρ) fun _ _ => rfl) (fun n o => (QuaternionForms.Gauge.mono_left _ inf_le_left).trans (l n o)) nofun (by simp)

variable (m V R) in
def onPi : Module.End R V →+* Module.End R (Fin m → V) := .mk' ⟨⟨(·.compLeft _), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp] theorem onPi_apply (f : Module.End R V) : onPi R V m f = f.compLeft _ := rfl

theorem Has.copies (h : T.Has ρ (next r (next r b)) N η x) (k : Keeps 𝒜 ρ N) (i : T.Acts ρ) (j : T.Acts ρ') {φ : Fin m → V →ₗ[R] W} (c : ∀ l, Commutes ρ ρ' (φ l))
    (le : m * η ≤ δ) (l : ∀ n ≤ next r b, m * 𝔤 (N (n • 𝔸.h)) ⊥ ≤ 𝔤 (⨆ l, (N (n • 𝔸.h)).map (φ l)) ⊥ + δ) :
    T.Has ρ' b (fun a => ⨆ l, (N a).map (φ l)) (next r b * (next r (next r b) * δ)) (m * x) := by
  have acts : T.Acts ((onPi R V m).comp ρ) := ⟨i.unit.comp_left, fun δ p => by
    simpa [i.null p, LinearMap.ker_compLeft] using (𝔤).pi (fun _ : Fin m => (ρ (T.ξ δ).x).ker) fun _ => ⊥⟩
  have keeps : Keeps 𝒜 ((onPi R V m).comp ρ) fun a => .pi .univ fun _ => N a := fun _ _ _ x _ v i a => k x _ (v i a)
  have image (Z : Submodule R V) : (Submodule.pi .univ fun _ => Z).map (∑ l, φ l ∘ₗ .proj l) = ⨆ l, Z.map (φ l) := by
    rw [← Submodule.iSup_map_single, Submodule.map_iSup]; simp only [← Submodule.map_comp]; congr! 3; ext; simp [Pi.single_apply, apply_ite]
  have sum := acts.has_sum (b := next r b) (m := m) (η := δ) (ε := fun _ => η) (u := fun _ => x) (π := fun _ => ρ)
    (ψ := fun i => if h : i < m then .proj ⟨i, h⟩ else 0) (K := fun i => .pi {j | j.1 < i} fun _ => ⊥) keeps
    ⟨by simp, fun i => by ext; split <;> simp <;> grind, fun i x v => by split; exacts [rfl, (map_zero _).symm]⟩
    (fun _ _ => ((𝔤).eq_zero (by simp)).trans_le bot_le) (fun i l => by
      convert h using 2 with a
      rw [dite_eq_left l]
      exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ x => x.1 _ trivial) fun v x =>
        ⟨Pi.single ⟨i, l⟩ v, ⟨fun j _ => by by_cases e : j = ⟨i, l⟩ <;> simp [e, x], fun j k => Pi.single_eq_of_ne (Fin.ne_of_lt k) _⟩, by simp⟩) (by simpa)
  simpa only [image, sum_const, card_range, nsmul_eq_mul] using sum.push (φ := ∑ l, φ l ∘ₗ .proj l) keeps (fun x v => by simp [c _ x _]) j fun n o => by
    have e := (𝔤).map_add_ker (∑ l, φ l ∘ₗ .proj l) (.pi .univ fun _ => N (n • 𝔸.h))
    rw [image, show 𝔤 (.pi .univ fun _ : Fin m => N (n • 𝔸.h)) ⊥ = m * 𝔤 (N (n • 𝔸.h)) ⊥ by simpa using (𝔤).pi (fun _ : Fin m => N (n • 𝔸.h)) fun _ => ⊥] at e
    refine ((ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.1 (e ▸ ENNReal.mul_ne_top (by simp) ((h.isNearlyRegularLattice_of_has k).finite (o.trans lt_next.le)))).1).1 (e.trans_le (l n o))).trans ?_
    exact mod_cast le_mul_of_one_le_left' (mod_cast Nat.one_le_of_lt lt_next)

variable (r) in
irreducible_def cut (b : ℕ) : ℕ := ⌈sumCost r + 2⌉₊ * (2 * next r (wider r b)) * (more r (next r (wider r b)) * (2 ^ (r + 1) * (3 * r + 5)))

theorem Has.corner (h : T.Has ρ (cut r b) N ((n + 1) * η) ((n + 1) * x)) (k : Keeps 𝒜 ρ N) (i : T.Acts ρ) (u : Hall.IsUnits E) (c : ∀ i j, Commutes ρ ρ (E i j))
    (mem : ∀ a i j, ∀ v ∈ N a, E i j v ∈ N a) : T.Has ρ b (fun a => (N a).map (E 0 0)) (cut r b * η) x := by
  have mul (i j k l v) : E i j (E k l v) = if j = k then E i l v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  have pos := cost_filtration_const_pos (r := r)
  obtain ⟨⟨w, -⟩, a, a'⟩ := And.intro (le_next (r := r) (b := b)) (And.intro (lt_next (r := r) (b := wider r b)) (lt_more (r := r) (b := next r (wider r b))))
  have z : 0 < next r (wider r b) := by lia
  have top : more r (next r (wider r b)) ≤ cut r b := cut_def r b ▸ (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have fair := (h.isNearlyRegularLattice_of_has k).mono top le_rfl
  obtain ⟨y, has⟩ := i.exists_has (η := 2 ^ (r + 1) * (3 * r + 5) * η) (k.map (c 0 0))
    ⟨fun n l => ne_top_of_le_ne_top (fair.finite l) (((𝔤).map_bot ..).trans_le ((𝔤).anti_right bot_le)), fun a p q =>
      (ENNReal.mul_le_mul_iff_right (a := n + 1) (by simp) (by simp)).1 (((k.toSpace 𝔸).mul_koszulIrregularity_corner_le u (fun i j _ => c i j _) (fun _ => mem _) a).trans
        ((fair.flaw a p q).trans (le_of_eq (by push_cast; ring))))⟩
  have sum := i.has_sum (b := wider r b) (m := n + 1) (ε := fun _ => more r (next r (wider r b)) * (2 ^ (r + 1) * (3 * r + 5) * η)) (u := fun _ => y) (π := fun _ => ρ)
    (ψ := fun i => if h : i < n + 1 then E 0 ⟨i, h⟩ else 0) (K := fun i => ⨅ (j : Fin _) (_ : j.1 < i), (E 0 j).ker) k
    ⟨by simp, fun i => by ext; split <;> simp <;> grind, fun i x v => by split; exacts [c _ _ x v, (map_zero _).symm]⟩
    (fun _ _ => ((𝔤).eq_zero fun v x => by
      have this (j) : E j j v = 0 := by simpa [mul] using congrArg (E j 0) ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 x.2 j) j.2)
      simpa [this] using congr($u.sum.symm v)).trans_le bot_le) (fun i l => by
      convert has using 2 with a
      rw [dite_eq_left l]
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, x, rfl⟩
      exacts [⟨_, mem a 0 ⟨i, l⟩ v x.1, by simp [mul]⟩, ⟨_, ⟨mem a ⟨i, l⟩ 0 v x, by simp [mul]; grind⟩, by simp [mul]⟩]) le_rfl
  have near := (h.mono (by grind) le_rfl).unique (sum.mono (Nat.le_add_left ..) le_rfl)
  simp only [sum_const, card_range, nsmul_eq_mul] at near
  push_cast at near
  rw [← mul_sub, abs_mul, abs_of_pos n.cast_add_one_pos, mul_left_comm (next r _ : ℝ), ← mul_add, mul_left_comm, mul_le_mul_iff_right₀ n.cast_add_one_pos, abs_sub_comm] at near
  refine (has.congr (δ := (y - x).nnabs) le_rfl).mono (by grind) (NNReal.coe_le_coe.1 ?_)
  have one : (η : ℝ) ≤ more r (next r (wider r b)) * (2 ^ (r + 1) * (3 * r + 5) * η) := by
    rw [← mul_assoc]; exact le_mul_of_one_le_left η.2 (mod_cast Nat.mul_pos (z.trans a') (by positivity))
  rw [cut_def]; push_cast; grw [← Nat.le_ceil, near]
  simp only [mul_assoc] at one ⊢
  generalize (more r _ : ℝ) * _ = t at one ⊢
  have := le_mul_of_one_le_left (η.2.trans one) (Nat.one_le_cast.2 z)
  nlinarith [η.coe_nonneg]

end Test

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
