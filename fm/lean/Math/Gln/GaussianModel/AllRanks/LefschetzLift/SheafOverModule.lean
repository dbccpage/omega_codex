import Gln.GaussianModel.AllRanks.Families.InverseImage
import Gln.GaussianModel.AllRanks.LefschetzLift.ExactFunctor
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.FiniteLengthModules
import Gln.GaussianModel.AllRanks.LefschetzLift.ModuleProduct

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Submodule RamanujanBound Chow CategoryTheory

variable {U K R ι : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] [Ring R] [BigLength R]

structure Source (S : Set Site) (ρ : ι → 𝒜.A →+* K) where
  sec : (Val U → ℝ) → Submodule Kᵐᵒᵖ (ι → K)
  act_mem {P Q : Val U → ℝ} {a ξ} : IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → ξ ∈ sec Q → (fun i => ρ i a * ξ i) ∈ sec (P + Q)
  exact : ExactFrom sec 0
  chi : Chow U →ₗ[ℝ] ℝ
  generators {P} : IsPolytope P → ∃ s : Finset (ι → K), span Kᵐᵒᵖ s = sec P ∧ ∀ ξ ∈ s, ∀ i, Lies S (ξ i)
  rank {P} : IsPolytope P → (Rk (sec P) ⊥).toReal = chi (ch P)
  seen {P} : IsPolytope P → ∃ F, Seen (sec P) F

variable (K R) in
structure Carrier where
  V : Type
  [group : AddCommGroup V]
  [module : Module R V]
  φ : K →+* Module.End R V
  fin : moduleLength R V ≠ ⊤

namespace Carrier
attribute [instance] group module
variable (M : Carrier K R) {X : Submodule R M.V}

abbrev sub (h : Stable (.range M.φ) X) : Carrier K R :=
  ⟨X, .mk' ⟨⟨fun a => (M.φ a).restrict (h _ ⟨a, rfl⟩), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp, ne_top_of_le_ne_top M.fin (moduleLength_submodule_le X)⟩

abbrev quot (h : Stable (.range M.φ) X) : Carrier K R :=
  have k a : X ≤ X.comap (M.φ a) := h _ ⟨a, rfl⟩
  ⟨M.V ⧸ X, .mk' ⟨⟨fun a => mapQ X X (M.φ a) (k a), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp, ne_top_of_le_ne_top M.fin (moduleLength_quotient_le X)⟩

abbrev points (ρ : 𝒜.A →+* K) {ε : Chow U →ₗ[ℝ] ℝ} (e : ∀ P, IsPolytope P → ε (ch P) = 1) (h : Stable (M.φ '' .range ρ) X) : 𝒜.Sheaf R where
  M := M.V
  act := M.φ.comp ρ
  sec _ := X
  act_mem _ _ _ := h _ ⟨_, ⟨_, rfl⟩, rfl⟩ _
  exact := ⟨.zero, by simp, by simp, by simp⟩
  chi := (moduleLength R X).toReal • ε
  finite _ := ne_top_of_le_ne_top M.fin (moduleLength_submodule_le X)
  len_sec p := by simp [e _ p]

end Carrier

section
variable {V : Type} [AddCommGroup V] [Module R V] (φ : K →+* Module.End R V)

def diagAct (ρ : ι → 𝒜.A →+* K) : 𝒜.A →+* Module.End R (ι → V) :=
  .mk' ⟨⟨fun a => .pi fun i => φ (ρ i a) ∘ₗ .proj i, by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp

@[simp] theorem diagAct_apply (ρ : ι → 𝒜.A →+* K) (a y i) : diagAct φ ρ a y i = φ (ρ i a) (y i) := rfl

def rowOn (F : Finset ι) (π : ι → K) : (ι → V) →ₗ[R] V := ∑ i ∈ F, φ (π i) ∘ₗ .proj i

@[simp] theorem rowOn_apply (F : Finset ι) (π y) : rowOn φ F π y = ∑ i ∈ F, φ (π i) (y i) := by simp [rowOn]

theorem rowOn_act {ρ : ι → 𝒜.A →+* K} {F : Finset ι} {π : ι → K} {a x} (h : ∀ i, π i * ρ i a = x * π i) (y) :
    rowOn φ F π (diagAct φ ρ a y) = φ x (rowOn φ F π y) := by simp [-map_mul, ← Module.End.mul_apply, ← map_mul φ, h]

end

namespace Source
variable {S : Set Site} {ρ : ι → 𝒜.A →+* K} (N : Source S ρ) {P Q : Val U → ℝ} {V : Type} [AddCommGroup V] [Module R V] {φ φ' : K →+* Module.End R V}

theorem fg (p : IsPolytope P) : (N.sec P).FG := (N.generators p).imp fun _ => And.left

theorem moduleProduct_congr (h : ∀ x, Lies S x → φ' x = φ x) (p : IsPolytope P) : moduleProduct φ' (N.sec P) = moduleProduct φ (N.sec P) := eq_of_forall_ge_iff fun Y => by
  obtain ⟨s, e, o⟩ := N.generators p
  rw [← e, moduleProduct_span_le_iff, moduleProduct_span_le_iff]
  exact forall₂_congr fun ξ m => by simp only [vec, h _ (o ξ m _)]

theorem diagAct_mem_moduleProduct_sec {a y} (p : IsPolytope P) (q : IsPolytope Q) (h : a ∈ 𝒜.sec P) (m : y ∈ moduleProduct φ (N.sec Q)) : diagAct φ ρ a y ∈ moduleProduct φ (N.sec (P + Q)) :=
  moduleProduct_le_iff (Y := .comap (diagAct φ ρ a) (moduleProduct φ (N.sec (P + Q)))).2 (fun _ m v => by rw [mem_comap]; convert vec_mem (φ := φ) (N.act_mem p q h m) v; ext; simp) m

theorem moduleProduct_sec_mono (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : moduleProduct φ (N.sec P) ≤ moduleProduct φ (N.sec Q) := (gc_moduleProduct φ).monotone_l (N.exact.mono p q l)

theorem moduleProduct_sec_sup_inf_le (p : IsPolytope P) (q : IsPolytope Q) (r : IsPolytope (P ⊓ Q)) :
    moduleProduct φ (N.sec (P ⊔ Q)) ≤ moduleProduct φ (N.sec P) ⊔ moduleProduct φ (N.sec Q) ∧ moduleProduct φ (N.sec P) ⊓ moduleProduct φ (N.sec Q) ≤ moduleProduct φ (N.sec (P ⊓ Q)) := by
  have a := N.exact.sup_eq p q r
  have b := N.exact.inf_eq p q r
  simp only [zero_add] at a b
  obtain ⟨F, h⟩ := N.seen (p.sup q)
  exact ⟨by rw [a, (gc_moduleProduct φ).l_sup], b ▸ (a ▸ h).moduleProduct_inf (N.fg p) (N.fg q)⟩

theorem rowOn_inj {F : Finset ι} {π : ι → K} (p : IsPolytope P) (h : ∀ ξ ∈ N.sec P, ∑ i ∈ F, π i * ξ i = 0 → ξ = 0) (y) (m : y ∈ moduleProduct φ (N.sec P))
    (z : rowOn φ F π y = 0) : y = 0 := by
  obtain ⟨_, s⟩ := N.seen p
  refine moduleProduct_le_iff (Y := ⊥).2 (fun ξ n v => ?_) (s.mem_moduleProduct_inf_ker (κ := Unit) (N.fg p) (.pi fun _ => ∑ i ∈ F, π i • .proj i) (.pi fun _ => rowOn φ F π)
    (fun _ _ => by ext; simp) m (funext fun _ => z))
  rw [h ξ n.1 (by simpa using congrFun n.2 ()), mem_bot]; ext; simp

abbrev sheaf (M : Carrier K R) (p : IsPolytope P) : 𝒜.Sheaf R :=
  have len {Q} (q : IsPolytope Q) : moduleLength R (moduleProduct M.φ (N.sec Q)) = moduleLength R M.V * Rk (N.sec Q) ⊥ :=
    (N.seen q).elim fun _ s => by simpa using s.gauge_moduleProduct_bot (φ := M.φ) (ParametrisedFamilies.gauge R) (by simpa using M.fin) (N.fg q)
  { M := ι → M.V
    act := diagAct M.φ ρ
    sec Q := moduleProduct M.φ (N.sec (P + Q))
    act_mem d q a m := add_left_comm _ P _ ▸ N.diagAct_mem_moduleProduct_sec d (p.add q) a m
    exact := by
      refine ⟨.zero, fun a b l => N.moduleProduct_sec_mono (p.add a) (p.add b) (by gcongr), fun a b c => ?_, fun a b c => ?_⟩ <;> simp only [zero_add]
      · rw [add_sup]; exact (N.moduleProduct_sec_sup_inf_le (p.add a) (p.add b) (add_inf _ _ P ▸ p.add c)).1
      · rw [add_inf]; exact (N.moduleProduct_sec_sup_inf_le (p.add a) (p.add b) (add_inf _ _ P ▸ p.add c)).2
    chi := (moduleLength R M.V).toReal • N.chi ∘ₗ .mulLeft ℝ (ch P)
    finite q := len (p.add q) ▸ ENNReal.mul_ne_top M.fin (Rk_ne_top (N.fg (p.add q)) _)
    len_sec q := by simp [len (p.add q), N.rank (p.add q), chernCharacter_add p.toric q.toric] }

def hom (M M' : Carrier K R) (p : IsPolytope P) (f : M.V →ₗ[R] M'.V) (h : ∀ x v, f (M.φ x v) = M'.φ x (f v)) : N.sheaf M p ⟶ N.sheaf M' p :=
  ⟨f.compLeft ι, fun _ _ => funext fun _ => h .., fun _ _ => moduleProduct_le_iff (Y := .comap (f.compLeft ι) _).2 fun ξ m v =>
    mem_comap.2 ((funext fun _ => h .. : f.compLeft ι (vec M.φ ξ v) = vec M'.φ ξ (f v)) ▸ vec_mem m _)⟩

theorem short (M : Carrier K R) (p : IsPolytope P) {X} (h : Stable (.range M.φ) X) :
    ToricAlg.Sheaf.Short (N.hom (M.sub h) M p X.subtype fun _ _ => rfl) (N.hom M (M.quot h) p X.mkQ fun _ _ => rfl) where
  zero := Subtype.ext (LinearMap.ext fun y => funext fun i => (Quotient.mk_eq_zero X).2 (y i).2)
  inj _ _ _ z := funext fun i => Subtype.ext (congrFun z i)
  mid q y m z := by
    obtain ⟨F, s⟩ := N.seen (p.add q)
    obtain ⟨w, n, e⟩ := s.exists_frame (N.fg (p.add q))
    exact ⟨∑ k, vec (M.sub h).φ (w k) ⟨y k, (Quotient.mk_eq_zero X).1 (congrFun z k)⟩, sum_mem fun k _ => vec_mem (n k) _, (map_sum ..).trans (sum_vec_eq_of_mem_moduleProduct e m)⟩
  onto _ := moduleProduct_le_iff (Y := .map (X.mkQ.compLeft ι) _).2 fun _ m => X.mkQ_surjective.forall.2 fun v => ⟨_, vec_mem m v, rfl⟩

end Source
end Grand.Lift
