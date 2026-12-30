import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinSoluble ArtinSoluble.CA Module ArtinAllFields ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_separating {K X : Type} [Field K] : ∀ (r : ℕ) (W : Submodule K (X → K)), FiniteDimensional K W → finrank K W ≤ r →
    ∃ t : Fin r → Option X, ∀ ψ ∈ W, (∀ a x, t a = some x → ψ x = 0) → ψ = 0
  | 0, W, hf, h => ⟨fun _ => none, fun ψ m _ => by
      have := (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h))
      simpa [this] using m⟩
  | r + 1, W, hf, h => by
    by_cases e : ∃ ψ ∈ W, ∃ x, ψ x ≠ 0
    · obtain ⟨ψ, m, x, hx⟩ := e
      let W' := W ⊓ LinearMap.ker (LinearMap.proj x : (X → K) →ₗ[K] K)
      have lt : W' < W := lt_of_le_of_ne inf_le_left fun eq => hx (show ψ ∈ W' from eq ▸ m).2
      have := Submodule.finrank_lt_finrank_of_lt lt
      obtain ⟨t, ht⟩ := exists_separating r W' (Submodule.finiteDimensional_of_le inf_le_left) (by omega)
      refine ⟨Fin.cons (some x) t, fun φ hφ H => ht φ ⟨hφ, H 0 x (by simp)⟩ fun a y hy => H a.succ y (by simpa using hy)⟩
    · push Not at e
      exact ⟨fun _ => none, fun ψ m _ => funext (e ψ m)⟩

variable (S : F.Lev)

def torsHoms : Submodule (ZMod p) (F.G → ZMod p) where
  carrier := {ψ | ψ ∈ S.homs (ZMod p) ∧ ∀ w ∈ S, ¬ w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D →
    IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ψ g = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun ⟨a, a'⟩ ⟨c, c'⟩ => ⟨add_mem a c, fun w hw hd g hg ho => by simp [a' w hw hd g hg ho, c' w hw hd g hg ho]⟩
  smul_mem' := fun r _ ⟨a, a'⟩ => ⟨Submodule.smul_mem _ r a, fun w hw hd g hg ho => by simp [a' w hw hd g hg ho]⟩

theorem finrank_torsHoms (hS : S.Full) (hd : S.IsDeep) :
    FiniteDimensional (ZMod p) (torsHoms S) ∧ finrank (ZMod p) (torsHoms S) ≤ F.d + tamePrimeCount S.primes + 1 := by
  classical
  let bs := Module.finBasis ℤ_[p] (S.homs ℤ_[p])
  have le : torsHoms S ≤ Submodule.span (ZMod p) (Set.range fun a => BaseChange₃.bar (bs a).1) := by
    rintro ψ ⟨hψ, ht⟩
    obtain ⟨η, hη, rfl⟩ := BaseChange₃.exists_lift hS hψ ht
    have e : BaseChange₃.bar η = ∑ a, PadicInt.toZMod (bs.repr ⟨η, hη⟩ a) • BaseChange₃.bar (bs a).1 := by
      funext g
      have := congrArg (fun x : S.homs ℤ_[p] => PadicInt.toZMod (x.1 g)) (bs.sum_repr ⟨η, hη⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      simp [BaseChange₃.bar, ← this, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) (Set.range fun a => BaseChange₃.bar (bs a).1)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans ?_)⟩
  rw [Fintype.card_fin, BaseChange₃.finrank_homs hS, tamePrimeCount]
  refine le_of_eq (congrArg (fun s : Finset F.Prime => F.d + s.card + 1) (Finset.filter_congr fun v hv => ?_))
  exact ⟨fun d => Deep.not_wild d, fun w => (hd _ (S.mem_primes.1 hv)).resolve_left w⟩

variable {S} {A k : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [Field k] [Algebra A k]

variable (S A k) in
def kHoms : Submodule k (F.G → k) where
  carrier := {h | (∀ a c, h (a * c) = h a + h c) ∧ IsCont A h ∧ (∀ g ∈ inertiaOff F.G S.set, h g = 0) ∧
    ∀ v, Wild v → ∀ g ∈ Tors v, h g = 0}
  zero_mem' := ⟨by simp, .const 0, by simp, by simp⟩
  add_mem' := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => ⟨fun x y => by simp [a1, b1]; ring, a2.add b2,
    fun g h => by simp [a3 g h, b3 g h], fun v hv g hg => by simp [a4 v hv g hg, b4 v hv g hg]⟩
  smul_mem' := fun r _ ⟨a1, a2, a3, a4⟩ => ⟨fun x y => by simp [a1, mul_add], a2.const_smul r,
    fun g h => by simp [a3 g h], fun v hv g hg => by simp [a4 v hv g hg]⟩

theorem finrank_kHoms (p0 : (p : k) = 0) (hS : S.Full) (hd : S.IsDeep) :
    FiniteDimensional k (kHoms S A k) ∧ finrank k (kHoms S A k) ≤ F.d + tamePrimeCount S.primes + 1 := by
  classical
  obtain ⟨fW, leW⟩ := finrank_torsHoms S hS hd
  obtain ⟨t, ht⟩ := exists_separating _ (torsHoms S) fW leW
  let ev : kHoms S A k →ₗ[k] Fin (F.d + tamePrimeCount S.primes + 1) → k :=
    LinearMap.pi fun a => ((t a).elim 0 fun x => LinearMap.proj x) ∘ₗ (kHoms S A k).subtype
  have inj : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun ⟨h, h1, ⟨N, fg, mem, cont⟩, unr, tor⟩ e => by
    refine Subtype.ext (funext fun g => by_contra fun (ne : h g ≠ 0) => ?_)
    have := (Module.Finite.iff_fg.2 fg : Module.Finite A N)
    have bot := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := N) (I := Ring.jacobson A)
      (by rw [Ring.jacobson_eq_sInf_isMaximal]; exact le_of_eq (Ideal.jacobson_bot (R := A) ▸ (Ring.jacobson_eq_sInf_isMaximal A).symm))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, h g ∉ Ring.jacobson A ^ m • N := by
      by_contra! all
      have : (⟨h g, mem g⟩ : N) ∈ ⨅ i : ℕ, Ring.jacobson A ^ i • (⊤ : Submodule A N) := by
        refine Submodule.mem_iInf _ |>.2 fun i => ?_
        have := all i
        rw [← Submodule.range_subtype N, LinearMap.range_eq_map, ← Submodule.map_smul'',
          show h g = N.subtype ⟨h g, mem g⟩ from rfl, Submodule.mem_map] at this
        obtain ⟨y, hy, e⟩ := this
        rwa [← Submodule.injective_subtype N e]
      rw [bot] at this
      exact ne (congrArg Subtype.val ((Submodule.mem_bot A).1 this))
    have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    let M : Submodule (ZMod p) k := (Ring.jacobson A ^ m • N).toAddSubgroup.toZModSubmodule p
    obtain ⟨φ, hφ⟩ : ∃ φ : (k ⧸ M) →ₗ[ZMod p] ZMod p, φ (M.mkQ (h g)) ≠ 0 := by
      by_contra! all
      exact hm ((Submodule.Quotient.mk_eq_zero M).1 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 all))
    let ψ : F.G → ZMod p := fun x => φ (M.mkQ (h x))
    have add (a c) : ψ (a * c) = ψ a + ψ c := by simp [ψ, h1]
    have hone : h 1 = 0 := by simpa using h1 1 1
    let U : Subgroup F.G :=
      { carrier := {x | ψ x = 0}
        one_mem' := show ψ 1 = 0 by simp [ψ, hone]
        mul_mem' := fun {a c} (x : ψ a = 0) (y : ψ c = 0) => show ψ (a * c) = 0 by simp [add, x, y]
        inv_mem' := fun {a} (x : ψ a = 0) => show ψ a⁻¹ = 0 by
          have := add a a⁻¹
          rw [mul_inv_cancel, x, zero_add] at this
          rw [← this]; simp [ψ, hone] }
    have op : IsOpen (U : Set F.G) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((cont m 1).mono fun x hx => ?_)
      show ψ x = 0
      rw [hone, sub_zero] at hx
      have : M.mkQ (h x) = 0 := (Submodule.Quotient.mk_eq_zero M).2 hx
      show φ (M.mkQ (h x)) = 0
      rw [this, map_zero]
    have hψ : ψ ∈ S.homs (ZMod p) := ⟨add, fun x hx => show x ∈ U from Subgroup.mem_sInf.1 hx U ⟨op, ?_, ⟨1, ?_⟩, ?_⟩⟩
    · have hW : ψ ∈ torsHoms S := ⟨hψ, fun w hw nd x hx ho => ?_⟩
      · refine hφ (congrFun (ht ψ hW fun a x hx => ?_) g)
        have := congrFun e a
        simp only [ev, LinearMap.pi_apply, LinearMap.comp_apply, hx, Option.elim_some, LinearMap.proj_apply, Submodule.subtype_apply, Pi.zero_apply] at this
        simp [ψ, this]
      have hp' : w ∈ pPlaces p := (hd w hw).resolve_right nd
      have wv : Wild (F.prime w) := by
        show (F.prime w).place ∈ pPlaces p
        rw [← F.mover_smul]
        exact ((wildLev F).isLevel.1.stable.smul_mem_iff (F.mover_mem w)).2 hp'
      let m : F.G := ⟨_, F.mover_mem w⟩
      have hD : ∀ a ∈ w.D ⊓ F.G, F.mover w * a * (F.mover w)⁻¹ ∈ (F.prime w).D := fun a ha => Fld.Lev.mover_conj_mem.2 ha
      have tm : m * x * m⁻¹ ∈ Tors (F.prime w) := by
        refine ⟨Subgroup.mem_subgroupOf.2 (hD _ ⟨hx, x.2⟩).1, ?_⟩
        have := MonoidHom.isOfFinOrder (Cl.conj (S := Set.univ) (T := Set.univ) (F.mover w) hD fun _ _ => Set.mem_univ _).toMonoidHom ho
        simpa [Cl.conj_cl (S := Set.univ) (T := Set.univ) hD (fun _ _ => Set.mem_univ _) (show (x : 𝔾 p) ∈ w.D ⊓ F.G from ⟨hx, x.2⟩)] using this
      have := tor _ wv _ tm
      rw [h1, h1, add_right_comm, ← h1, mul_inv_cancel, hone, zero_add] at this
      simp [ψ, this]
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ c _
      show ψ _ = 0
      have i (a) : ψ a⁻¹ = - ψ a := eq_neg_of_add_eq_zero_right (by rw [← add, mul_inv_cancel]; simp [ψ, hone])
      simp only [commutatorElement_def, add, i]; ring
    · intro a
      show ψ _ = 0
      have pw (j : ℕ) : ψ (a ^ j) = j * ψ a := by
        induction j with
        | zero => simp [ψ, hone]
        | succ j ih => rw [pow_succ, add, ih]; push_cast; ring
      simp [pw]
    · intro w hw a ha
      show ψ a = 0
      simp [ψ, unr a ⟨w, hw, ha⟩]
  have : FiniteDimensional k (kHoms S A k) := FiniteDimensional.of_injective ev inj
  exact ⟨this, (LinearMap.finrank_le_finrank_of_injective inj).trans (by simp)⟩

end ArtinAllFieldsProofs.YSeeds
