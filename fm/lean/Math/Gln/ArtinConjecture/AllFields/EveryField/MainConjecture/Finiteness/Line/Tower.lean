import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Basis
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open CategoryTheory Sh.PatchedBaseChange Function IsLocalRing
variable {O N P : Type} [CommRing O] [AddCommGroup N] [Module O N] [AddCommGroup P] [Module O P] {R M M' : ℕ → Type} [∀ j, CommRing (R j)]
  [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)] [∀ j, AddCommGroup (M' j)] [∀ j, Module (R j) (M' j)] {ϖ : O} {q : ∀ j, O →+* R j} {φ : ∀ j, R (j + 1) →+* R j}
  {m : ∀ j, M (j + 1) →ₛₗ[φ j] M j} {π : ∀ j, N →ₛₗ[q j] M j} {m' : ∀ j, M' (j + 1) →ₛₗ[φ j] M' j} {π' : ∀ j, P →ₛₗ[q j] M' j}

theorem exists_seq {X : ℕ → Type} {P : ∀ j, X j → X (j + 1) → Prop} (h : ∀ j x, ∃ y, P j x y) (x : X 0) : ∃ z : ∀ j, X j, z 0 = x ∧ ∀ j, P j (z j) (z (j + 1)) := by
  choose f h using h; exact ⟨Nat.rec x f, rfl, fun j => h j _⟩

theorem exists_smul [Module.Projective O N] {a : O} {z : N} (h : ∀ ℓ : N →ₗ[O] O, a ∣ ℓ z) : ∃ y, a • y = z := by
  obtain ⟨s, e⟩ := ‹Module.Projective O N›
  choose c hc using fun i => show a ∣ s z i from h (Finsupp.lapply i ∘ₗ s)
  exact ⟨∑ i ∈ (s z).support, c i • i, .trans (by simp [Finset.smul_sum, Finsupp.linearCombination_apply, Finsupp.sum, hc, mul_smul]) (e z)⟩

variable (m π) in
structure IsLim : Prop where
  comp : ∀ j x, m j (π (j + 1) x) = π j x
  ext : ∀ {x y}, (∀ j, π j x = π j y) → x = y
  ex : ∀ z : ∀ j, M j, (∀ j, m j (z (j + 1)) = z j) → ∃ x, ∀ j, π j x = z j

theorem IsLim.lift (l : IsLim m π) (g : ∀ j, P →ₛₗ[q j] M j) (h : ∀ x j, m j (g (j + 1) x) = g j x) : ∃ f : P →ₗ[O] N, ∀ x j, π j (f x) = g j x := by
  choose f e using fun x => l.ex (g · x) (h x)
  exact ⟨⟨⟨f, fun _ _ => l.ext (by simp [e])⟩, fun _ _ => l.ext (by simp [e])⟩, e⟩

variable (ϖ q φ) in
structure Tow : Prop where
  irr : Irreducible ϖ
  sur : ∀ j, Surjective (q j)
  ker : ∀ j a, q j a = 0 ↔ ϖ ^ (j + 1) ∣ a
  comp : ∀ j a, φ j (q (j + 1) a) = q j a

namespace Tow
variable (t : Tow ϖ q φ)
include t

variable (m) in
theorem exists_lim : ∃ (N : ModuleCat.{0} O) (π : ∀ j, N →ₛₗ[q j] M j), IsLim m π := by
  let _ := fun j => Module.compHom (M j) (q j)
  let N : Submodule O (∀ j, M j) := ⟨⟨⟨{z | ∀ j, m j (z (j + 1)) = z j}, fun a b j => by simp [a j, b j]⟩, by simp⟩,
    fun c z h j => ((m j).map_smulₛₗ (q _ c) _).trans (by rw [h j, t.comp]; rfl)⟩
  exact ⟨.of O N, fun j => ⟨⟨(·.1 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun j x => x.2 j, fun h => Subtype.ext (funext h), fun z h => ⟨⟨z, h⟩, fun _ => rfl⟩⟩

theorem down (j) : Surjective (φ j) := (t.sur j).forall.2 fun a => ⟨_, t.comp j a⟩
theorem onto (u : ∀ j, Univ (m j)) (j) : Surjective (m j) := have : RingHomSurjective (φ j) := ⟨t.down j⟩; (u j).mem (m j).range fun v => ⟨v, rfl⟩

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem mem_pow {n : ℕ} {x : N} : x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O N) ↔ ∃ y, ϖ ^ n • y = x := by
  simp [t.irr.maximalIdeal_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem isLim [IsAdicComplete (maximalIdeal O) O] : IsLim (fun j => (φ j).toSemilinearMap) fun j => (q j).toSemilinearMap := by
  have k {j x y} : x ≡ y [SMOD (maximalIdeal O ^ (j + 1) • ⊤ : Submodule O O)] ↔ q j x = q j y := by
    rw [SModEq.sub_mem, t.mem_pow, ← sub_eq_zero, ← map_sub, t.ker]; exact exists_congr fun _ => eq_comm
  have w {j x y} (h : q j x = q j y) := (k.2 h).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right j.le_succ))
  refine ⟨t.comp, fun h => IsHausdorff.eq_iff_smodEq.2 fun j => w (h j), fun z h => ?_⟩
  choose a e using fun j => t.sur j (z j)
  have s (j) : q j (a (j + 1)) = z j := by rw [← t.comp, e]; exact h j
  exact (IsPrecomplete.prec' a ((AdicCompletion.isAdicCauchy_iff (maximalIdeal O) O a).2 fun j => w ((e j).trans (s j).symm))).imp fun x h j => (k.1 (h _)).symm.trans (s j)

variable [∀ j, Module.Projective (R j) (M j)] (u : ∀ j, Univ (m j))
include u

theorem step (j z) : (m j z = 0 → ∃ y, q (j + 1) ϖ • y = z) ∧ (m j z = 0 ↔ q (j + 1) ϖ • z = 0) := by
  have k (h : m j z = 0) : ∃ y, q (j + 1) (ϖ ^ (j + 1)) • y = z := exists_smul fun ℓ => by
    obtain ⟨g, e⟩ := (u j).lift ((φ j).toSemilinearMap.comp ℓ)
    obtain ⟨a, ha⟩ := t.sur _ (ℓ z)
    exact ha ▸ map_dvd _ ((t.ker j a).1 (by rw [← t.comp, ha]; simpa [h] using (e z).symm))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, rfl⟩ := k h; rw [pow_succ', map_mul, mul_smul]; exact ⟨_, rfl⟩
  · obtain ⟨y, rfl⟩ := k h; rw [smul_smul, ← map_mul, ← pow_succ', (t.ker _ _).2 dvd_rfl, zero_smul]
  obtain ⟨y, rfl⟩ : ∃ y, q (j + 1) (ϖ ^ (j + 1)) • y = z := exists_smul fun ℓ => by
    obtain ⟨a, ha⟩ := t.sur _ (ℓ z)
    refine ha ▸ map_dvd _ ((mul_dvd_mul_iff_left t.irr.ne_zero).1 ?_)
    rw [← pow_succ', ← t.ker]; simpa [ha] using congrArg ℓ h
  rw [map_smulₛₗ, t.comp, (t.ker _ _).2 dvd_rfl, zero_smul]

theorem eq_iff {j y z} : m j y = m j z ↔ q (j + 1) ϖ • y = q (j + 1) ϖ • z := by simpa only [map_sub, smul_sub, sub_eq_zero] using (t.step u j (y - z)).2

variable (l : IsLim m π)
include l

theorem shift {j x y} (h : π (j + 1) (ϖ • x) = π (j + 1) (ϖ • y)) : π j x = π j y := by
  rwa [map_smulₛₗ, map_smulₛₗ, ← t.eq_iff u, l.comp, l.comp] at h

theorem div {x} (h : π 0 x = 0) : ∃ y, ϖ • y = x := by
  have ex (j) : ∃ z, q j ϖ • z = π j x := by
    induction j with
    | zero => exact ⟨0, by simp [h]⟩
    | succ j ih =>
      obtain ⟨z, e⟩ := (t.onto u j).exists.1 ih
      obtain ⟨y, e⟩ := (t.step u j (π _ x - q (j + 1) ϖ • z)).1 (by simp [l.comp, t.comp, e])
      exact ⟨y + z, by simp [e]⟩
  choose z e using ex
  have k (j) : q j ϖ • m j (z (j + 1)) = π j x := by simpa [l.comp, t.comp] using congrArg (m j) (e _)
  exact (l.ex (fun j => m j (z _)) fun j => (t.eq_iff u).2 (by rw [k, e])).imp fun y h => l.ext (by simpa [h])

theorem zero_iff {j x} : π j x = 0 ↔ ∃ y, ϖ ^ (j + 1) • y = x := by
  refine ⟨fun h => ?_, by rintro ⟨y, rfl⟩; rw [map_smulₛₗ, (t.ker _ _).2 dvd_rfl, zero_smul]⟩
  induction j generalizing x with
  | zero => simpa using t.div u l h
  | succ j ih =>
    obtain ⟨y, rfl⟩ := ih (x := x) (by rw [← l.comp, h, map_zero])
    rw [pow_succ' ϖ j, mul_smul] at h ⊢
    exact (ih ((t.shift u l (y := 0) (h.trans (by simp))).trans (map_zero _))).imp fun z e => by rw [pow_succ', mul_smul, e]

theorem proj_onto (j) : Surjective (π j) := by
  induction j with intro z
  | zero => obtain ⟨z, rfl, h⟩ := exists_seq (t.onto u) z; exact (l.ex z h).imp fun _ h => h 0
  | succ j ih =>
    obtain ⟨x, e⟩ := ih (m j z)
    obtain ⟨y, e⟩ := (t.step u j (z - π _ x)).1 (by simp [l.comp, e])
    obtain ⟨x', h⟩ := ih (m j y)
    rw [← l.comp, t.eq_iff u] at h
    exact ⟨ϖ • x' + x, by simp [h, e]⟩

theorem univ (j) : Univ (π j) := by
  have su := t.proj_onto u l j
  refine ⟨fun g => ?_, fun _ _ h => su.forall.2 h⟩
  obtain ⟨f, e⟩ : ∃ f : M j → _, ∀ v, f (π j v) = g v := ⟨fun z => g (surjInv su z), fun v => by
    obtain ⟨y, e⟩ := (t.zero_iff u l (j := j) (x := surjInv su (π j v) - v)).1 (by simp [surjInv_eq])
    rw [← sub_eq_zero, ← map_sub, ← e, map_smulₛₗ, (t.ker _ _).2 dvd_rfl, zero_smul]⟩
  exact ⟨⟨⟨f, su.forall₂.2 fun a b => by rw [← map_add, e, e, e, map_add]⟩, (t.sur j).forall.2 fun c => su.forall.2 fun a => by simpa [e] using e (c • a)⟩, e⟩

theorem complete : IsAdicComplete (maximalIdeal O) N := by
  have k {j x y} : x ≡ y [SMOD (maximalIdeal O ^ (j + 1) • ⊤ : Submodule O N)] ↔ π j x = π j y := by rw [SModEq.sub_mem, t.mem_pow, ← t.zero_iff u l, map_sub, sub_eq_zero]
  refine { haus' := fun x h => l.ext fun j => k.1 (h _), prec' := fun f h => ?_ }
  exact (l.ex (fun j => π j (f (j + 1))) fun j => (l.comp _ _).trans (k.1 (h (Nat.le_succ _))).symm).imp fun x e => by
    rintro (_ | j); exacts [by simp, k.2 (e j).symm]

theorem div_map (f : P →ₗ[O] N) (h : ∀ x, π 0 (f x) = 0) : ∃ g, ϖ • g = f := by
  choose g e using fun x => t.div u l (h x)
  have inj {x y : N} (h : ϖ • x = ϖ • y) := l.ext fun j => t.shift u l (congrArg (π _) h)
  exact ⟨⟨⟨g, fun _ _ => inj (by simp [e])⟩, fun c _ => inj (by simp [e, smul_comm ϖ c])⟩, LinearMap.ext e⟩
end Tow

theorem IsLim.lift_zero [∀ j, Module.Projective (R j) (M j)] (l : IsLim m π) (l' : IsLim m' π') (su : ∀ j, Surjective (m' j)) (a : M 0 →ₗ[R 0] M' 0) :
    ∃ f : N →ₗ[O] P, ∀ x, π' 0 (f x) = a (π 0 x) := by
  obtain ⟨a, rfl, h⟩ := exists_seq (X := fun j => M j →ₗ[R j] M' j) (P := fun j a b => ∀ x, m' j (b x) = a (m j x)) (fun j a => by
    let := Module.compHom (M' j) (φ j)
    exact lift_range (A := R (j + 1)) ⟨(m' j).toAddHom, (m' j).map_smulₛₗ⟩ ⟨(a.comp (m j)).toAddHom, (a.comp (m j)).map_smulₛₗ⟩ fun _ => su j _) a
  exact (l'.lift (fun j => (a j).comp (π j)) (by simp [h, l.comp])).imp fun _ h x => h x 0

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {Y : ∀ j, ArtinAllFields.OperatorCalculus.Cx (R j)}

theorem Tow.exists_limit_complex_of_tower (t : Tow ϖ q φ) (m : ∀ j, SemilinearChainMap₂ (φ j) (Y (j + 1)) (Y j)) :
    ∃ (Z : ArtinAllFields.OperatorCalculus.Cx O) (π : ∀ j, SemilinearChainMap₂ (q j) Z (Y j)), ∀ n, IsLim (M := fun j => (Y j).X n) (fun j => (m j).f n) fun j => (π j).f n := by
  choose N π l using fun n => t.exists_lim (M := fun j => (Y j).X n) fun j => (m j).f n
  have ex (i k) : ∃ D : N i ⟶ N k, ∀ v j, π k j (D.hom v) = ((Y j).d i k).hom (π i j v) :=
    ((l k).lift (fun j => ((Y j).d i k).hom.comp (π i j)) fun v j => ((m j).d ..).symm.trans (congrArg _ ((l i).comp j v))).elim fun D h => ⟨ModuleCat.ofHom D, h⟩
  choose D e using ex
  refine ⟨⟨N, D, fun i k n => ?_, fun i k n _ _ => ?_⟩, fun j => ⟨(π · j), fun i k v => (e i k v j).symm⟩, l⟩ <;> ext v <;> refine (l _).ext fun j => ?_
  · simp [e, (Y j).shape i k n]
  · rw [ModuleCat.hom_comp, LinearMap.comp_apply, e, e]; exact congr($((Y j).d_comp_d i k n).hom (π i j v)).trans (π n j).map_zero.symm

theorem Tow.rankAt (t : Tow ϖ q φ) [∀ n j, Module.Projective (R j) ((Y j).X n)] {m : ∀ j, SemilinearChainMap₂ (φ j) (Y (j + 1)) (Y j)} (u : ∀ n j, Univ ((m j).f n)) {Z} {π : ∀ j, SemilinearChainMap₂ (q j) Z (Y j)}
    (l : ∀ n, IsLim (M := fun j => (Y j).X n) (fun j => (m j).f n) fun j => (π j).f n) {ι : Type} [Fintype ι] {n} (r : FiniteRankHomotopy ι (n - 1) n (n + 1) (Y 0) 1) :
    ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (maximalIdeal O)) (𝟙 Z) n (Fintype.card ι) := by
  have e := (Fintype.equivFin ι).symm
  have su (n) := t.onto (M := fun j => (Y j).X n) (u n)
  obtain ⟨a, ha⟩ := (l n).lift_zero (l (n - 1)) (su _) r.a
  obtain ⟨b, hb⟩ := (l (n + 1)).lift_zero (l n) (su _) r.b
  choose s hs using fun i => show ∃ s : Z.X n →ₗ[O] O, ∀ x, q 0 (s x) = r.s (e i) ((π 0).f n x) from (l n).lift_zero t.isLim t.down _
  choose v hv using fun i => t.proj_onto (M := fun j => (Y j).X n) (u n) (l n) 0 (r.t (e i))
  have div (f : Z.X n ⟶ Z.X n) (h : ∀ x, (π 0).f n (f.hom x) = 0) : ∃ g, ϖ • g = f :=
    (t.div_map (M := fun j => (Y j).X n) (u n) (l n) f.hom h).elim fun g e => ⟨ModuleCat.ofHom g, ModuleCat.hom_ext e⟩
  refine ⟨1, isUnit_one, ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.ofHom (.pi s), ModuleCat.ofHom (Fintype.linearCombination O v), ?_⟩
  rw [Ideal.mk_ker, ← pow_one (maximalIdeal O), t.mem_pow, pow_one]
  refine div _ fun x => .trans ?_ (sub_eq_zero.2 (r.eq ((π 0).f n x)).symm)
  rw [← e.sum_comp]; simp [← SemilinearChainMap₂.d, ha, hb, hs, hv, Fintype.linearCombination_apply, sub_sub]

theorem projective_baseChange_of_univ {B Q : Type} [CommRing B] [AddCommGroup Q] [Module B Q] {A : Type} [CommRing A] [Module A N] {ψ : A →+* B} {f : N →ₛₗ[ψ] Q} (u : Univ f) :
    Module.Projective A N → Module.Projective B Q := fun ⟨s, e⟩ => by
  obtain ⟨g, h⟩ := u.lift (N := N →₀ B) ((Finsupp.mapRange.linearMap ψ.toSemilinearMap).comp s)
  refine .of_split g (Finsupp.linearCombination _ f) (LinearMap.ext (u.ext _ _ fun v => .trans ?_ (congrArg f (e v))))
  simp [h, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem Tow.exists_bas (t : Tow ϖ q φ) {κ : ℕ → Type 1} {a : ∀ j, κ j → (Y (j + 1) ⟶ Y (j + 1))} {b : ∀ j, κ j → (Y j ⟶ Y j)}
    (ov : ∀ j, IsOver (φ j) 0 (Y (j + 1)) (Y j) (a j) (b j)) (rk : ∀ d, ∃ (ι : Type) (_ : Fintype ι) (j : ℕ), Nonempty (FiniteRankHomotopy ι (d - 1) d (d + 1) (Y j) 1)) (d) :
    ∃ r, ∃ w ≠ 0, ∃ β : ∀ j, Bas r (Y j) d (q j w), ∀ j T, (β j).mat (b j T) = ((β (j + 1)).mat (a j T)).map (φ j) := by
  choose m u sq using fun j => (ov j).2
  have pr (n j) := projective_baseChange_of_univ (u j n) ((ov j).1.1 n)
  obtain ⟨Z, π, l⟩ := t.exists_limit_complex_of_tower m
  have co (n) := t.complete (M := fun j => (Y j).X n) (u · n) (l n)
  obtain ⟨C, ι, ρ, ff, e, h⟩ := ArtinAllFields.OperatorCalculus.Mod.exists_split (J := maximalIdeal O) (Z := Z) (one_mul 1) fun n => by
    obtain ⟨ι, _, j, ⟨r⟩⟩ := rk n
    induction j with
    | zero => exact ⟨_, 𝟙 _, rfl, t.rankAt (swap u) l r⟩
    | succ j ih => exact ih ((φ j).map_one ▸ (r.exists_over (u j)).choose)
  obtain ⟨_, _⟩ := forall_and.1 ff
  obtain ⟨r, w, ne, ⟨β⟩⟩ := FinitenessOnLine.exists_bas C d
  obtain ⟨β⟩ := β.retract e ((ArtinAllFields.OperatorCalculus.Mod.cl_eq (g := 𝟙 _)).1 h).some
  choose γ hv hℓ using fun j => β.exists_over (m := π j) fun n => t.univ (M := fun j => (Y j).X n) (u · n) (l n) j
  exact ⟨r, w, ne, γ, fun j T => Bas.Over.mat ⟨fun i => by rw [hv, hv, (l d).comp],
    fun i => (t.proj_onto (M := fun j => (Y j).X d) (u · d) (l d) (j + 1)).forall.2 fun y => by rw [(l d).comp, hℓ, hℓ, t.comp]⟩ (sq j T)⟩

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
