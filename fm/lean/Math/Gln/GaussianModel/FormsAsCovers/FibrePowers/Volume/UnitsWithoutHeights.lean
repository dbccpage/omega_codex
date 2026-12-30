import Gln.GaussianModel.AllRanks.Variety.Cover.GradedFamilies
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Inclusions

noncomputable section
namespace FormsAsCovers.Powers.Vol
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Grand.Variety Filter Topology
open scoped Pointwise

variable {K F I E α : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {Λ : ℝ} {M N : I → Finset F}

theorem tail_mul_copy (p : 0 < Λ) {g : I → 𝔖} (a : Apt N M) (b : Apt N (g • M)) : 𝓒.tail (N * g • M) Λ = 𝓒.tail (N * M) Λ := by
  choose j u v using fun n => exists_fix (a.1 n) (b.1 n)
  rw [← 𝓒.tail_copy p j (N * M), copy_mul', show j • N = N from funext u, show j • M = g • M from funext v]

theorem tail_familyProduct (p : 0 < Λ) {g h : I → 𝔖} (a : Apt (g • N) (h • M)) : 𝓒.tail (g • N * h • M) Λ = 𝓒.tail (familyProduct N M) Λ := by
  obtain ⟨g', h', b, e⟩ := exists_familyProduct N M
  rw [e, ← 𝓒.tail_copy p (g' * g⁻¹), ← tail_mul_copy (g := g' * g⁻¹ * h * h'⁻¹) p b (by simpa [mul_smul] using a.copy (g' * g⁻¹))]
  simp [mul_smul]

theorem tail_mul_smul_eq_tail_familyProduct (p : 0 < Λ) {h : I → 𝔖} (a : Apt N (h • M)) : 𝓒.tail (N * h • M) Λ = 𝓒.tail (familyProduct N M) Λ := by
  simpa using tail_familyProduct (𝓒 := 𝓒) (g := 1) p (by simpa using a)

section
variable {l : Filter α} {Z Z₁ Z₂ : α → I → Finset F}

theorem tendsto_small : Tendsto Z l 𝓒.small ↔ (∀ᶠ m in l, 1 ≤ Z m) ∧ ∀ M, ∀ Λ > 0, ∀ ε > 0, ∀ᶠ m in l, 𝓒.tail (familyProduct (Z m) M) Λ ≤ 𝓒.tail M Λ + ε := by
  refine 𝓒.tendsto_small.trans (and_congr_right' (forall₅_congr fun M Λ p ε _ => eventually_congr (.of_forall fun m => ?_)))
  have e {g : I → 𝔖} (a : Apt M (g • Z m)) : 𝓒.tail (M * g • Z m) Λ = 𝓒.tail (familyProduct (Z m) M) Λ := by
    rw [a.commute.eq]; simpa using tail_familyProduct (𝓒 := 𝓒) (h := 1) p (by simpa using a.symm)
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul (Z m) M
  exact ⟨fun h => e a.symm ▸ h g a.symm, fun h g a => (e a).trans_le h⟩

theorem one_le_small : ∀ᶠ Z in 𝓒.small, 1 ≤ Z := (tendsto_small.1 tendsto_id).1

theorem small_of_le (h : Tendsto Z₁ l 𝓒.small) (k : Tendsto Z₂ l 𝓒.small) (le : ∀ᶠ m in l, 1 ≤ Z m ∧ ∀ N, Apt (Z m) N → Apt (Z₁ m) N → ∀ Λ > 0,
    𝓒.tail (Z m * N) Λ + 𝓒.tail N Λ ≤ 𝓒.tail (Z₁ m * N) Λ + 𝓒.tail (Z₂ m * N) Λ) : Tendsto Z l 𝓒.small := by
  refine tendsto_small.2 ⟨le.mono fun _ => And.left, fun M Λ p ε e => ?_⟩
  filter_upwards [le, (tendsto_small.1 h).2 M Λ p _ (half_pos e), (tendsto_small.1 k).2 M Λ p _ (half_pos e)] with m le h k
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul M (Z m ⊔ Z₁ m ⊔ Z₂ m)
  simp only [separatedFamilies_sup_right] at a
  have := le.2 _ a.1.1.symm a.1.2.symm Λ p
  rw [tail_mul_smul_eq_tail_familyProduct p a.1.1.symm, tail_mul_smul_eq_tail_familyProduct p a.1.2.symm, tail_mul_smul_eq_tail_familyProduct p a.2.symm, 𝓒.tail_copy p] at this
  linarith

theorem small_one : Tendsto (fun _ => 1) l 𝓒.small := 𝓒.tendsto_small.2 ⟨by simp, fun _ _ _ _ e => .of_forall fun _ g _ => by
  simpa [show g • (1 : I → Finset F) = 1 from funext fun _ => copy_eq (by simp)] using e.le⟩

theorem small_of_sub (h : Tendsto Z₁ l 𝓒.small) (le : ∀ᶠ m in l, 1 ≤ Z m ∧ 𝓒.Sub (Z m) (Z₁ m)) : Tendsto Z l 𝓒.small :=
  small_of_le h small_one (le.mono fun _ h => ⟨h.1, fun N a b _ p => by simpa using (h.2 N a b).tail_le p⟩)

theorem eventually_sub {U} (u : U ∈ 𝓒.small) : ∀ᶠ M in 𝓒.small, ∀ N, 1 ≤ N → 𝓒.Sub N M → N ∈ U := by
  have := (small_of_sub (l := comap Prod.snd 𝓒.small ⊓ 𝓟 {p : (I → Finset F) × _ | 1 ≤ p.1 ∧ 𝓒.Sub p.1 p.2}) (Z := Prod.fst) (tendsto_inf_left tendsto_comap)
    (mem_inf_of_right (mem_principal_self _))).eventually_mem u
  exact (eventually_comap.1 (eventually_inf_principal.1 this)).mono fun M h N a b => h (N, M) rfl ⟨a, b⟩

theorem small_sup (h : Tendsto Z₁ l 𝓒.small) (k : Tendsto Z₂ l 𝓒.small) : Tendsto (Z₁ ⊔ Z₂) l 𝓒.small := small_of_le h k <| by
  filter_upwards [h.eventually one_le_small, k.eventually one_le_small] with m a b
  have le {Z : I → Finset F} (o : 1 ≤ Z) (N) : N ≤ Z * N := fun n => Finset.subset_mul_right _ (Finset.one_subset.1 (o n))
  exact ⟨le_sup_of_le_left a, fun N _ _ _ p => 𝓒.tail_submodular p (sup_mul' ..).le (le_inf (le a N) (le b N))⟩

theorem small_copy (h : Tendsto Z l 𝓒.small) (g : α → I → 𝔖) : Tendsto (fun m => g m • Z m) l 𝓒.small :=
  have ⟨a, b⟩ := 𝓒.tendsto_small.1 h
  𝓒.tendsto_small.2 ⟨a.mono fun _ o => one_le_copy o _, fun M Λ p ε e => (b M Λ p ε e).mono fun m h j => by simpa only [smul_smul] using h (j * g m)⟩

end

variable (𝓒) in
structure Null (c : I → I → F) : Prop where
  unit : IsUnit c
  small : Tendsto (fun m => 1 ⊔ single (c m)) 𝒰 𝓒.small

variable (𝓒) in
def Same (a b : I → I → F) : Prop := ∃ c, Null 𝓒 c ∧ b * c = a

variable (𝓒) in
structure Central (a : I → I → F) : Prop where
  unit : IsUnit a
  copy (g : I → I → 𝔖) : Same 𝓒 (g • a) a

section
variable {a b c d : I → I → F}

theorem tail_unit (p : 0 < Λ) {a : I → F} (u : IsUnit a) (N) : 𝓒.tail (single a * N) Λ = 𝓒.tail N Λ := by
  obtain ⟨b, e⟩ := u.exists_left_inv
  exact (𝓒.tail_single_mul p a N).antisymm (by grw [← 𝓒.tail_single_mul p b (_ * N), ← mul_assoc, ← map_mul, e]; simp)

theorem Null.one : Null 𝓒 1 := ⟨isUnit_one, by simpa using small_one⟩

theorem Null.mul (h : Null 𝓒 a) (k : Null 𝓒 b) : Null 𝓒 (a * b) := ⟨h.1.mul k.1, small_of_le h.2 k.2 <| .of_forall fun m => ⟨le_sup_left, fun N _ _ _ p => by
  rw [← tail_unit p (h.1.apply m) N, ← tail_unit p (h.1.apply m) ((1 ⊔ single (b m)) * N)]
  simp only [sup_mul', mul_sup', one_mul, Pi.mul_apply, map_mul, mul_assoc]
  exact 𝓒.tail_submodular p (by order) (by order)⟩⟩

theorem Null.inv (h : Null 𝓒 a) : ∃ b, Null 𝓒 b ∧ a * b = 1 := by
  obtain ⟨a, rfl⟩ := h.1
  refine ⟨_, ⟨a⁻¹.isUnit, small_of_le h.2 small_one <| .of_forall fun m => ⟨le_sup_left, fun N _ _ _ p => ?_⟩⟩, a.mul_inv⟩
  rw [← tail_unit p (h.1.apply m), ← mul_assoc, mul_sup', ← map_mul, ← Pi.mul_apply, a.mul_inv]; simp [sup_comm]

theorem copy_mul₂ (g : I → I → 𝔖) (a b : I → I → F) : g • (a * b) = g • a * g • b := by ext; simp

theorem Null.copy (h : Null 𝓒 a) (g : I → I → 𝔖) : Null 𝓒 (g • a) :=
  ⟨h.1.map (MulDistribMulAction.toMonoidHom _ g), (small_copy h.2 g).congr fun m => by
    rw [copy_sup, copy_single, show g m • (1 : I → Finset F) = 1 from funext fun _ => copy_eq (by simp)]; rfl⟩

namespace Same
@[refl] theorem refl (a) : Same 𝓒 a a := ⟨1, .one, mul_one a⟩
theorem symm : Same 𝓒 a b → Same 𝓒 b a | ⟨_, h, e⟩ => let ⟨d, k, i⟩ := h.inv; ⟨d, k, by rw [← e, mul_assoc, i, mul_one]⟩
theorem trans : Same 𝓒 a b → Same 𝓒 b c → Same 𝓒 a c | ⟨_, h, e⟩, ⟨_, k, f⟩ => ⟨_, k.mul h, by rw [← mul_assoc, f, e]⟩
theorem mul_left (c) : Same 𝓒 a b → Same 𝓒 (c * a) (c * b) | ⟨d, h, e⟩ => ⟨d, h, by rw [mul_assoc, e]⟩
theorem copy (g : I → I → 𝔖) : Same 𝓒 a b → Same 𝓒 (g • a) (g • b) | ⟨_, h, e⟩ => ⟨_, h.copy g, by rw [← copy_mul₂, e]⟩
theorem central (h : Same 𝓒 a b) (k : Central 𝓒 b) : Central 𝓒 a :=
  ⟨let ⟨_, n, e⟩ := h; e ▸ k.1.mul n.1, fun g => ((h.copy g).trans (k.2 g)).trans h.symm⟩
end Same

theorem exists_commute (a b : I → I → F) : ∃ g : I → I → 𝔖, g • a * b = b * g • a := by
  choose g h using fun m n => exists_sep {a m n} {b m n}
  exact ⟨g, funext₂ fun m n => (h m n _ (by simp) _ (by simp)).commute.eq⟩

theorem Same.mul (h : Same 𝓒 a b) (k : Same 𝓒 c d) (z : Central 𝓒 d) : Same 𝓒 (a * c) (b * d) := by
  obtain ⟨e, h, rfl⟩ := h
  obtain ⟨g, c⟩ := exists_commute d e
  exact ((k.trans (z.2 g).symm).mul_left _).trans (.trans ⟨e, h, by rw [mul_assoc, c, mul_assoc]⟩ ((z.2 g).mul_left b))

theorem Central.one : Central 𝓒 1 := ⟨isUnit_one, fun g => by convert Same.refl (𝓒 := 𝓒) 1; ext; simp⟩

theorem Central.mul (h : Central 𝓒 a) (k : Central 𝓒 b) : Central 𝓒 (a * b) := ⟨h.1.mul k.1, fun g => copy_mul₂ g a b ▸ (h.2 g).mul (k.2 g) k⟩

theorem Central.comm (h : Central 𝓒 a) (k : Central 𝓒 b) : Same 𝓒 (a * b) (b * a) :=
  have ⟨g, c⟩ := exists_commute b a
  ((k.2 g).symm.mul_left a).trans (c ▸ (k.2 g).mul (.refl a) h)

end

variable (𝓒) in
structure Agree (a b : I → F) : Prop where
  central : Central 𝓒 fun _ => b
  same : Same 𝓒 (fun _ => a) fun _ => b
  left : Same 𝓒 (fun m _ => a m) fun _ => b
  right : Same 𝓒 (fun m _ => b m) fun _ => b

namespace Agree
variable {a b c d : I → F}

theorem one : Agree 𝓒 1 1 := ⟨.one, .refl _, .refl _, .refl _⟩
theorem symm (h : Agree 𝓒 a b) : Agree 𝓒 b a := ⟨h.2.central h.1, h.2.symm, h.4.trans h.2.symm, h.3.trans h.2.symm⟩
theorem trans (h : Agree 𝓒 a b) (k : Agree 𝓒 b c) : Agree 𝓒 a c := ⟨k.1, h.2.trans k.2, h.3.trans k.2, k.4⟩
theorem mul (h : Agree 𝓒 a b) (k : Agree 𝓒 c d) : Agree 𝓒 (a * c) (b * d) := ⟨h.1.mul k.1, h.2.mul k.2 k.1, h.3.mul k.3 k.1, h.4.mul k.4 k.1⟩
theorem isUnit (h : Agree 𝓒 a b) : IsUnit a := h.symm.1.1.apply 𝒰.toFilter.nonempty_of_neBot.some

theorem comm (h : Agree 𝓒 a b) (k : Agree 𝓒 c d) : Agree 𝓒 (a * c) (d * b) :=
  ⟨(k.mul h).1, (h.mul k).2.trans (h.1.comm k.1), (h.mul k).3.trans (h.1.comm k.1), (k.mul h).4⟩

theorem copy (h : Agree 𝓒 a b) (g : I → 𝔖) : Agree 𝓒 (g • a) b :=
  ⟨h.1, (h.2.copy fun _ => g).trans (h.1.2 _), (h.3.copy fun m _ => g m).trans (h.1.2 _), h.4⟩

theorem of_mul (h : Agree 𝓒 a b) (k : Agree 𝓒 (a * c) (a * d)) (z : Agree 𝓒 d d) : Agree 𝓒 c d := by
  have key {a c d} (u : IsUnit a) (h : Same 𝓒 (a * c) (a * d)) : Same 𝓒 c d := by
    obtain ⟨b, e⟩ := u.exists_left_inv
    simpa only [← mul_assoc, e, one_mul] using h.mul_left b
  exact ⟨z.1, key h.symm.1.1 k.2, (key (c := fun m _ => c m) (d := fun m _ => d m) (h.3.central h.1).1 (k.3.trans k.4.symm)).trans z.4, z.4⟩

theorem list_prod {f g : α → I → F} (h : ∀ j, Agree 𝓒 (f j) (g j)) : ∀ L : List α, Agree 𝓒 (L.map f).prod (L.map g).prod
  | [] => .one
  | j :: L => (h j).mul (list_prod h L)

theorem list_mul {f g : α → I → F} (h : ∀ j, Agree 𝓒 (f j) (f j)) (k : ∀ j, Agree 𝓒 (g j) (g j)) :
    ∀ L : List α, Agree 𝓒 (L.map fun j => f j * g j).prod ((L.map f).prod * (L.map g).prod)
  | [] => by simpa using .one
  | j :: L => (((h j).mul (k j)).mul (list_mul h k L)).trans <| by
    simpa only [List.map_cons, List.prod_cons, mul_assoc] using ((h j).mul ((k j).comm (list_prod h L))).mul (list_prod k L)

end Agree

def monos (u : E → I → F) (add : ∀ ψ χ, Agree 𝓒 (u ψ * u χ) (u (ψ + χ))) : Monos E 𝓒 :=
  have self ψ : Agree 𝓒 (u ψ) (u ψ) := by simpa using (add ψ 0).symm.trans (add ψ 0)
  have zero : Agree 𝓒 (u 0) 1 := (self 0).of_mul (by simpa using add 0 0) .one
  { Mono ψ a := Agree 𝓒 a (u ψ)
    exists_mono ψ := ⟨_, self ψ⟩
    mul h k := (h.mul k).trans (add ..)
    inv {ψ _} h := by
      obtain ⟨a, rfl⟩ := h.isUnit
      refine ⟨_, h.of_mul ?_ (self _), a.mul_inv, a.inv_mul⟩
      rw [a.mul_inv]
      exact (((h.mul (self (-ψ))).trans (add ..)).trans (by simpa using zero)).symm
    copy h := h.copy
    zero {a} h := by
      obtain ⟨c, n, e⟩ := (h.trans zero).2
      obtain rfl : c = fun _ => a := (one_mul c).symm.trans e
      exact .of_small (n.2.frequently (.of_forall fun _ => ⟨1, .one, .of_le (by simp)⟩)) }

end FormsAsCovers.Powers.Vol
