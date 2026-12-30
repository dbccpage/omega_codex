import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FrobeniusLiftSlice
noncomputable section
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open RingHom (ker mem_ker)
variable {O U C k Λ R : Type} {τ : Type*} [CommRing O] [CommRing U] [CommRing C] [CommRing k] [CommRing Λ] [CommRing R]

theorem exists_field (I : Ideal C) [I.IsPrime] : ∃ (k : Type) (_ : Field k) (g : C →+* k), ker g = I ∧ ∀ x, ∃ a, ∃ c ∉ I, g c * x = g a := by
  refine ⟨I.ResidueField, inferInstance, algebraMap _ _, I.ker_algebraMap_residueField, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨⟨a, c⟩, e⟩ := IsLocalization.surj I.primeCompl x
  exact ⟨a, c, c.2, (mul_comm ..).trans ((map_mul (residue _) _ _).symm.trans (congrArg _ e))⟩

def Reg (g : C →+* k) (σ : C →+* R) (x : k) (y : R) : Prop := ∃ a c, σ c ≠ 0 ∧ g c * x = g a ∧ σ c * y = σ a

section
variable [IsDomain R] {g : C →+* k} {σ : C →+* R}
theorem reg_of (a) : Reg g σ (g a) (σ a) := ⟨a, 1, by simp⟩

theorem exists_hom (le : ker g ≤ ker σ) (ι : Λ →+* k) {s : Set Λ} (gen : Subring.closure s = ⊤) (h : ∀ x ∈ s, ∃ y, Reg g σ (ι x) y) :
    ∃ ρ : Λ →+* R, ∀ x y, Reg g σ (ι x) y ↔ ρ x = y := by
  have add {x y x' y'} : Reg g σ (ι x) y → Reg g σ (ι x') y' → Reg g σ (ι (x + x')) (y + y') := fun ⟨a, c, n, e, f⟩ ⟨a', c', n', e', f'⟩ =>
    ⟨c' * a + c * a', c * c', by simp [n, n'], by simp only [map_add, map_mul, ← e, ← e']; ring, by simp only [map_add, map_mul, ← f, ← f']; ring⟩
  have mul {x y x' y'} : Reg g σ (ι x) y → Reg g σ (ι x') y' → Reg g σ (ι (x * x')) (y * y') := fun ⟨a, c, n, e, f⟩ ⟨a', c', n', e', f'⟩ =>
    ⟨a * a', c * c', by simp [n, n'], by simp only [map_mul, ← e, ← e']; ring, by simp only [map_mul, ← f, ← f']; ring⟩
  have zero : Reg g σ (ι 0) 0 := ⟨0, 1, by simp⟩
  have one : Reg g σ (ι 1) 1 := ⟨1, 1, by simp⟩
  have tot (x) : ∃ y, Reg g σ (ι x) y := Subring.closure_induction (p := fun x _ => ∃ y, Reg g σ (ι x) y) h ⟨_, zero⟩ ⟨_, one⟩
    (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, add a b⟩) (fun _ _ ⟨y, a, c, e⟩ => ⟨-y, -a, c, by simpa using e⟩) (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul a b⟩) (gen.ge trivial)
  choose ρ r using tot
  have un {x y} : Reg g σ (ι x) y → ρ x = y := fun ⟨a, c, n, e, f⟩ => by
    obtain ⟨a', c', n', e', f'⟩ := r x
    have : σ (c * a' - c' * a) = 0 := le (by simp only [mem_ker, map_sub, map_mul, ← e, ← e']; ring)
    simp only [map_sub, map_mul, ← f, ← f'] at this
    exact mul_left_cancel₀ (mul_ne_zero n n') (by linear_combination this)
  exact ⟨⟨⟨⟨ρ, un one⟩, fun a b => un (mul (r a) (r b))⟩, un zero, fun a b => un (add (r a) (r b))⟩, fun x y => ⟨un, fun e => e ▸ r x⟩⟩
end

def Takes (I : Ideal C) (σ : C →+* R) (a c : C) (y : R) : Prop := ∃ a' c', σ c' ≠ 0 ∧ c' * a - a' * c ∈ I ∧ σ c' * y = σ a'

structure Hull (Z : Set τ) (a c : τ → U) (π : U →+* Λ) (θ : τ → Λ) : Prop where
  fin : π.Finite
  eq : ∀ T ∈ Z, π (c T) ≠ 0 ∧ π (c T) * θ T = π (a T)
  gen : Subring.closure (Set.range π ∪ θ '' Z) = ⊤

variable {Z : Set τ} {a c : τ → U} {π : U →+* Λ} {θ : τ → Λ}

theorem exists_hull [IsCNL C] [IsDomain Λ] {q : U →+* C} (su : Surjective q) {f : C →+* Λ} (fin : f.Finite) (inj : Injective f)
    (eq : ∀ T ∈ Z, f (q (c T)) ≠ 0 ∧ f (q (c T)) * θ T = f (q (a T))) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (π : U →+* R) (θ : _), ker π = ker q ∧ Hull Z a c π θ := by
  classical
  algebraize [f]
  let R := Algebra.adjoin C (θ '' Z)
  have fi : (algebraMap C R).Finite := RingHom.finite_algebraMap.2 (.of_injective R.val.toLinearMap Subtype.val_injective)
  refine ⟨R, inferInstance, isCNL_of_finite_of_isDomain _ fi, inferInstance, (algebraMap C R).comp q, fun T => if h : T ∈ Z then ⟨θ T, Algebra.subset_adjoin ⟨T, h, rfl⟩⟩ else 0,
    RingHom.ker_comp_of_injective _ fun _ _ e => inj (congrArg Subtype.val e), fi.comp (.of_surjective _ su),
    fun T h => ⟨fun e => (eq T h).1 (congrArg Subtype.val e), by rw [dif_pos h]; exact Subtype.ext (eq T h).2⟩, top_unique ?_⟩
  rintro ⟨x, m⟩ -
  induction m using Algebra.adjoin_induction with
  | mem x h => obtain ⟨T, h, rfl⟩ := h; exact Subring.subset_closure (.inr ⟨T, h, dif_pos h⟩)
  | algebraMap r => obtain ⟨r, rfl⟩ := su r; exact Subring.subset_closure (.inl ⟨r, rfl⟩)
  | add _ _ _ _ a b => exact Subring.add_mem _ a b
  | mul _ _ _ _ a b => exact Subring.mul_mem _ a b

namespace Hull
variable (H : Hull Z a c π θ) [IsDomain R] {y : τ → R}
include H

theorem lift (I : Ideal C) [I.IsPrime] (f : U →+* C) (e : I.comap f = ker π) (σ : C →+* R) (le : I ≤ ker σ) (t : ∀ T ∈ Z, Takes I σ (f (a T)) (f (c T)) (y T)) :
    ∃ ρ : Λ →+* R, (∀ u, ρ (π u) = σ (f u)) ∧ ∀ T ∈ Z, ρ (θ T) = y T := by
  obtain ⟨k, _, g, rfl, -⟩ := exists_field I
  have ne T (h : T ∈ Z) : g (f (c T)) ≠ 0 := fun z => (H.eq T h).1 (e.le z)
  have r T (h : T ∈ Z) : Reg π (g.comp f) (θ T) (g (f (a T)) / g (f (c T))) := ⟨a T, c T, ne T h, (H.eq T h).2, mul_div_cancel₀ _ (ne T h)⟩
  obtain ⟨ι, hι⟩ := exists_hom (g := π) (σ := g.comp f) e.ge (.id _) H.gen (by rintro _ (⟨u, rfl⟩ | ⟨T, h, rfl⟩); exacts [⟨_, reg_of u⟩, ⟨_, r T h⟩])
  have r₁ u : Reg g σ (ι (π u)) (σ (f u)) := by rw [(hι (π u) _).1 (reg_of u)]; exact reg_of _
  have r₂ T (h : T ∈ Z) : Reg g σ (ι (θ T)) (y T) := by
    obtain ⟨a', c', n, m, v⟩ := t T h
    refine ⟨a', c', n, ?_, v⟩
    rwa [(hι (θ T) _).1 (r T h), ← mul_div_assoc, div_eq_iff (ne T h), ← map_mul, ← map_mul, ← RingHom.sub_mem_ker_iff]
  obtain ⟨ρ, hρ⟩ := exists_hom le ι H.gen (by rintro _ (⟨u, rfl⟩ | ⟨T, h, rfl⟩); exacts [⟨_, r₁ u⟩, ⟨_, r₂ T h⟩])
  exact ⟨ρ, fun u => (hρ _ _).1 (r₁ u), fun T h => (hρ _ _).1 (r₂ T h)⟩

theorem primes [IsDomain Λ] (σ : U →+* R) (t : ∀ T ∈ Z, Takes (ker π) σ (a T) (c T) (y T)) :
    ∃ L : Ideal U → Ideal Λ, Monotone L ∧ ∀ 𝔮 : Ideal U, 𝔮.IsPrime → ker π ≤ 𝔮 → 𝔮 ≤ ker σ → (L 𝔮).IsPrime ∧ (L 𝔮).comap π = 𝔮 := by
  refine ⟨fun 𝔮 => .span {x | ∃ a ∈ 𝔮, ∃ c, σ c ≠ 0 ∧ π c * x = π a}, fun _ _ l => Ideal.span_mono fun _ ⟨a, m, h⟩ => ⟨a, l m, h⟩, fun 𝔮 _ l l' => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_hom (l.trans l') (.id _) H.gen (by
    rintro _ (⟨u, rfl⟩ | ⟨T, h, rfl⟩); · exact ⟨_, reg_of u⟩
    obtain ⟨a', c', n, m, v⟩ := t T h
    simp only [mem_ker, map_sub, map_mul, ← (H.eq T h).2] at m
    exact ⟨_, a', c', n, mul_left_cancel₀ (H.eq T h).1 (by rw [RingHom.id_apply]; linear_combination m), v⟩)
  choose u d n e _ using fun x => (hρ x _).2 rfl
  obtain ⟨k, _, g, rfl, -⟩ := exists_field 𝔮
  obtain ⟨ι, hι⟩ := exists_hom l (.id _) H.gen fun x _ => have : g (d x) ≠ 0 := fun z => n x (l' z); ⟨_, u x, d x, this, e x, mul_div_cancel₀ _ this⟩
  have ι_π u : ι (π u) = g u := (hι _ _).1 (reg_of u)
  have key {x a c} (n : σ c ≠ 0) (e : π c * x = π a) : g a = 0 ↔ ι x = 0 := by
    rw [← ι_π, ← e, map_mul, ι_π]; exact mul_eq_zero_iff_left fun z => n (l' z)
  have : {x | ∃ a ∈ ker g, ∃ c, σ c ≠ 0 ∧ π c * x = π a} = ker ι :=
    Set.ext fun x => ⟨fun ⟨a, m, c, n, e⟩ => (key n e).1 m, fun m => ⟨u x, (key (n x) (e x)).2 m, d x, n x, e x⟩⟩
  beta_reduce
  rw [this, Ideal.span_eq]
  exact ⟨RingHom.ker_isPrime _, by ext; simp [ι_π]⟩
end Hull

variable [IsLocalRing U] [IsLocalRing Λ]

theorem local_of_finite (f : π.Finite) : IsLocalHom π := ⟨fun a u => by_contra fun n =>
  (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' π f.to_isIntegral (maximalIdeal Λ))).ge n u⟩

theorem local_over [IsLocalRing R] (f : π.Finite) (ρ : Λ →+* R) (l : ∀ u, IsUnit (ρ (π u)) → IsUnit u) : IsLocalHom ρ := ⟨fun a u => by_contra fun n =>
  (eq_maximalIdeal (isMaximal_of_map_le (P := (maximalIdeal R).comap ρ) f.to_isIntegral (Ideal.map_le_iff_le_comap.2 fun x m u => m (l x u)))).ge n u⟩

def Res (j : O →+* U) : Prop := ∀ r, ∃ c, r - j c ∈ maximalIdeal U

theorem res_iff {j : O →+* U} : Res j ↔ Surjective ((residue U).comp j) :=
  (residue_surjective.forall.trans (forall_congr' fun _ => exists_congr fun _ => eq_comm.trans Ideal.Quotient.eq)).symm

variable [IsLocalRing O] [IsAlgClosed (ResidueField O)] {j : O →+* U}

theorem Res.finite (r : Res j) (f : π.Finite) : Res (π.comp j) ∧ IsAlgClosed (ResidueField Λ) := by
  have := local_of_finite f
  have m : (ResidueField.map π).Finite := .of_comp_finite (f := residue U) ((RingHom.Finite.of_surjective (residue Λ) residue_surjective).comp f)
  obtain ⟨_, b⟩ := residue_bijective (π.comp j) (m.comp (.of_surjective _ (res_iff.1 r)))
  exact ⟨res_iff.2 (b.2.comp residue_surjective), .of_ringEquiv _ _ (RingEquiv.ofBijective _ b)⟩

theorem Res.normal {p : ℕ} [Fact p.Prime] [IsCNL C] [IsDomain C] (r : Res j) (hp : (p : U) ∈ maximalIdeal U) {q : U →+* C} (su : Surjective q) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsIntegrallyClosed R) (f : C →+* R), f.Finite ∧ Injective f := by
  have := (r.finite (.of_surjective q su)).2
  have := local_of_finite (.of_surjective q su)
  have : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast ((residue C).comp q)]; exact (residue_eq_zero_iff _).2 (map_nonunit q _ hp))
  obtain ⟨R, _, _, f, a, b, -⟩ := exists_normal_splits p C 1 Polynomial.monic_one
  exact ⟨R, _, inferInstance, inferInstance, f, b, a⟩

end ArtinAllFields.EF.MC.Mn
