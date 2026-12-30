import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.TorusNorm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Matrix Chevalley Filter
open GaussianFoundations.Ideles (Place norm_nat_le multiples fin atFin)
open GaussianFoundations.Ideles renaming ev → evAt
open scoped AdeleRing
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  {l M : ℕ} {θ : F →+* F}

def principal (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (G.points 𝔸[F]) := ⨅ u, (cong G (M : u.adicCompletion F)).comap (G.component u)

variable {G}

theorem mem_principal {g} : g ∈ principal G F M ↔ ∀ u, G.component u g ∈ cong G (M : u.adicCompletion F) := Subgroup.mem_iInf

theorem mem_principal' {g} : g ∈ principal G F M ↔ ∀ a b, g.1 a b - (if a = b then 1 else 0) ∈ multiples F M := by
  simp only [mem_principal, mem_cong (norm_nat_le ..), GaussianFoundations.Ideles.mem_multiples, map_sub, one_apply, MonoidWithZeroHom.map_ite_one_zero]
  exact ⟨fun h a b u => h u a b, fun h u a b => h a b u⟩

theorem map_mem_principal (f : E →+* F) {g} : G.mapPoints (adeleMap f) g ∈ principal G F M ↔ g ∈ principal G E M := by
  simp only [mem_principal', ← adeleMap_mem_multiples f, map_sub, MonoidWithZeroHom.map_ite_one_zero]; rfl

structure Good (θ : F →+* F) (l M : ℕ) : Prop where
  prime : l.Prime
  odd : 2 < l
  order : orderOf θ = l
  unit (u) : below θ u = u → ‖(l : u.adicCompletion F)‖ = 1
  moves : ∃ a, ∀ u : Place F, ‖algebraMap F (u.adicCompletion F) a‖ ≤ 1 ∧ ‖(M : u.adicCompletion F)‖ ≤ ‖algebraMap F (u.adicCompletion F) (θ a - a)‖

namespace Good
variable (h : Good θ l M)
include h

theorem pow_eq : θ ^ l = 1 := h.order ▸ pow_orderOf_eq_one θ
theorem iterate (x) : (adeleMap θ)^[l] x = x := by rw [iterate_adeleMap, h.pow_eq]; exact adeleMap_id x

theorem isTame {u} (e : below θ u = u) : IsTame (localMap θ e) l M := by
  obtain ⟨a, p⟩ := h.moves
  refine ⟨h.prime, norm_localMap_self e, fun x => ?_, h.unit u e, _, (p u).1, by rw [localMap_algebraMap, ← map_sub]; exact (p u).2⟩
  simpa [h.iterate] using (Function.Semiconj.iterate_right (ev_adeleMap e) l (adeleAt u x)).symm

theorem extend (f : F →+* E) {Θ : E →+* E} (comm : Θ.comp f = f.comp θ) (order : Θ ^ l = 1) : Good Θ l M := by
  have := Fact.mk h.prime
  obtain ⟨a, p⟩ := h.moves
  refine ⟨h.prime, h.odd, orderOf_eq_prime order ?_, fun u e => ?_, f a, fun u => ?_⟩
  · rintro rfl; exact h.prime.ne_one (h.order.symm.trans (orderOf_eq_one_iff.2 (RingHom.ext fun x => f.injective congr($comm x).symm)))
  · rw [← map_natCast (localMap f rfl), norm_localMap, h.unit (below f u) (congr(below $comm u).symm.trans congr(below f $e)), one_pow]
  · rw [show Θ (f a) = f (θ a) from congr($comm a), ← map_sub, ← map_natCast (localMap f rfl)]
    simp only [← localMap_algebraMap (f := f) (w := u) rfl, localMap_le_one, (p _).1, true_and]
    grw [norm_localMap, norm_localMap, (p _).2]

theorem exists_place {p : Spot F} (e : p.under θ = p) : ∃ u, p = .inr u ∧ below θ u = u := by
  obtain w | u := p
  exacts [(Spot.under_inl_ne (h.order ▸ h.odd) w e).elim, ⟨u, rfl, Sum.inr_injective e⟩]

theorem exists_fixed {c} (m : c ∈ principal G F M) (e : twistedNorm (G.mapPoints (adeleMap θ)) c l = 1) : ∃ x ∈ principal G F M, c * G.mapPoints (adeleMap θ) x = x := by
  have := Fact.mk h.prime
  obtain ⟨κ, hκ⟩ := Spot.exists_index h.prime h.pow_eq
  let N (k : ZMod l) := twistedNorm (G.mapPoints (adeleMap θ)) c k.val
  have step (k) : c * G.mapPoints (adeleMap θ) (N k) = N (k + 1) := by
    have per : Function.IsPeriodicPt (c * G.mapPoints (adeleMap θ) ·) l 1 := (iterate_twisted ..).trans (by simp [e])
    simpa only [N, ZMod.val_add, ZMod.val_one, iterate_twisted, iterate_map_one, mul_one, twistedNorm] using (per.iterate_mod_apply (k.val + 1)).symm
  have (p : Spot F) : ∃ x, (p.under θ ≠ p → x = N (-κ p)) ∧ ∀ u, p = .inr u → G.component u x ∈ cong G (M : u.adicCompletion F) ∧
      (below θ u = u → G.component u (c * G.mapPoints (adeleMap θ) x) = G.component u x) := by
    by_cases fix : p.under θ = p
    · obtain ⟨u, rfl, b⟩ := h.exists_place fix
      obtain ⟨x, mx, ex⟩ := (h.isTame b).exists_fixed (mem_principal.1 m u) (by rw [← map_twistedNorm _ (component_map G b), e, map_one])
      exact ⟨G.place u x, (absurd fix ·), by rintro _ ⟨⟩; simp [mx, component_map G b, ex]⟩
    · exact ⟨_, fun _ => rfl, fun u e => ⟨mem_principal.1 (twistedNorm_mem (fun _ => (map_mem_principal θ).2) m _) u, fun b => (fix (e ▸ congrArg Sum.inr b)).elim⟩⟩
  choose x split inert using this
  choose X hX using fun a b => Spot.exists_adele (fun p => p.eval ((x p).1 a b)) (.of_forall fun u => norm_le_of_cong (inert _ u rfl).1 a b)
  obtain ⟨g, hg⟩ := exists_of_zeros G X fun P m => Spot.ext fun p => map_ev_eq_zero (G.mapPoints p.eval (x p)) (hX · · p) m
  simp only [← hg] at hX
  have at' (p : Spot F) : G.mapPoints p.eval g = G.mapPoints p.eval (x p) := ext_entries (hX · · p)
  have (p : Spot F) : G.mapPoints p.eval (c * G.mapPoints (adeleMap θ) g) = G.mapPoints p.eval g := by
    rw [at', map_mul, show G.mapPoints p.eval (G.mapPoints (adeleMap θ) g) = G.mapPoints p.eval (G.mapPoints (adeleMap θ) (x (p.under θ))) from
      ext_entries fun a b => Spot.map_congr θ (hX a b _), ← map_mul]
    by_cases fix : p.under θ = p
    · obtain ⟨u, rfl, b⟩ := h.exists_place fix
      rw [fix]; exact (inert _ u rfl).2 b
    · have one : κ (p.under θ) = κ p + 1 := by simpa using hκ p fix 1
      rw [split p fix, split _ fun e => by simpa [e, one, ← one_add_one_eq_two] using hκ p fix 2, step, one]; simp
  exact ⟨g, mem_principal.2 fun u => Set.mem_of_eq_of_mem (at' (.inr u)) (inert _ u rfl).1, ext_entries fun a b => Spot.ext fun p => congr($(this p).1 a b)⟩

theorem exists_root (big : Large G l) {z : ι → 𝔸[F]ˣ} (fix : ∀ i, adeleMap θ (z i) = z i) {g} (m : g * toral G z * g⁻¹ ∈ principal G F M) : ∃ y : ι → 𝔸[F]ˣ,
    (∀ i, twistedNorm (adeleMap θ) (y i).1 l = z i) ∧ ∀ k, k * toral G z * k⁻¹ ∈ principal G F M → k * toral G y * k⁻¹ ∈ principal G F M := by
  have := Fact.mk h.prime
  obtain ⟨κ, hκ⟩ := Spot.exists_index h.prime h.pow_eq
  have mem {k y} : k * toral G y * k⁻¹ ∈ principal G F M ↔ ∀ u, G.component u k * toral G (fin u ∘ y) * (G.component u k)⁻¹ ∈ cong G (M : u.adicCompletion F) := by
    simp only [mem_principal, map_mul, map_inv, component, map_toral]; rfl
  have (p : Spot F) : ∃ y : ι → 𝔸[F]ˣ, (p.under θ ≠ p → y = if κ p = 0 then z else 1) ∧ ∀ u, p = .inr u → (∀ i, ‖(fin u (z i)).1‖ = 1 → ‖(fin u (y i)).1‖ = 1) ∧
      (∀ k, k * toral G (fin u ∘ z) * k⁻¹ ∈ cong G (M : u.adicCompletion F) → k * toral G (fin u ∘ y) * k⁻¹ ∈ cong G (M : u.adicCompletion F)) ∧
      ∀ (b : below θ u = u) i, twistedNorm (localMap θ b) (fin u (y i)).1 l = fin u (z i) := by
    by_cases e : p.under θ = p
    · obtain ⟨u, rfl, b⟩ := h.exists_place e
      obtain ⟨y, norm, sub⟩ := (h.isTame b).exists_root big (fun i => (ev_adeleMap b _).symm.trans congr(evAt u $(fix i))) (mem.1 m u)
      refine ⟨atFin u ∘ y, (absurd e ·), ?_⟩
      rintro _ ⟨⟩
      simp only [Function.comp_def, GaussianFoundations.Ideles.fin_self]
      exact ⟨fun i _ => (norm i).1, sub, fun _ i => (norm i).2⟩
    · refine ⟨_, fun _ => rfl, fun u q => ⟨?_, ?_, fun b => (e (q ▸ congrArg Sum.inr b)).elim⟩⟩ <;> split_ifs <;> simp
  choose x split inert using this
  choose y hy using fun i => Spot.exists_adele (fun p => p.eval (x p i)) ((GaussianFoundations.Ideles.eventually_unit (z i)).mono fun u e => ((inert _ u rfl).1 i e).le)
  have norm (i) : twistedNorm (adeleMap θ) (y i) l = z i := Spot.ext fun p => by
    by_cases e : p.under θ = p
    · obtain ⟨u, rfl, b⟩ := h.exists_place e
      exact (map_twistedNorm _ (ev_adeleMap b) ..).trans (congr(twistedNorm (localMap θ b) $(hy i (.inr u)) l).trans ((inert _ u rfl).2.2 b i))
    have (k : ℕ) : p.eval ((adeleMap θ)^[k] (y i)) = if κ p + k = 0 then p.eval (z i) else 1 := by
      rw [Spot.iterate_congr θ k (hy i _), split _ fun q => by simpa [-Function.iterate_succ, Function.iterate_succ_apply', q, hκ p e k] using hκ p e (k + 1), hκ p e]
      split_ifs <;> simp [Function.iterate_fixed (fix i)]
    rw [twistedNorm_eq_prod, map_prod, Finset.prod_eq_single_of_mem (-κ p).val (Finset.mem_range.2 (ZMod.val_lt _)), this, ite_eq_left (by simp)]
    exact fun k m ne => (this k).trans (ite_eq_right fun e => ne (by rw [neg_eq_of_add_eq_zero_right e, ZMod.val_cast_of_lt (Finset.mem_range.1 m)]))
  have unit (i) : IsUnit (y i) := IsUnit.prod_iff.1 (twistedNorm_eq_prod (adeleMap θ) .. ▸ norm i ▸ (z i).isUnit) 0 (Finset.mem_range.2 h.prime.pos)
  refine ⟨fun i => (unit i).unit, norm, fun k m => mem.2 fun u => ?_⟩
  rw [show (fin u ∘ fun i => (unit i).unit) = fin u ∘ x (.inr u) from funext fun i => Units.ext (hy i (.inr u))]
  exact (inert _ u rfl).2.1 _ (mem.1 m u)

end Good
end ArthurParameters.Change.Norms
