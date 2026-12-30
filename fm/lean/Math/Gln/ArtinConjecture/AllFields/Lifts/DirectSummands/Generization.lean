import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt
variable (p : ℕ) [hp : Fact p.Prime] {R R' D D' κ : Type} [CommRing R] [CommRing R'] [CommRing D] [CommRing D'] [Field κ] [CharP κ p]

def Gen (s : Set R) : Prop := ∀ C : Subring R, s ⊆ C → (∀ b : R, b ^ p ∈ C) → (∀ b : R, p * b ∈ C) → ∀ a, a ∈ C

variable {p} {s t : Set R}

theorem Gen.mono (h : Gen p s) (l : s ⊆ t) : Gen p t := fun C a => h C (l.trans a)

theorem pow_sub_mem {I J : Ideal D} (m : (p : D) ∈ J) (l : I ≤ J) {a b : D} (h : a - b ∈ I) : a ^ p - b ^ p ∈ J * I := by
  rw [← geom_sum₂_mul]
  refine Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 ?_) h
  rw [RingHom.map_geom_sum₂, Ideal.Quotient.eq.2 (l h), geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem.2 m, zero_mul]

theorem Gen.ext (h : Gen p s) {f g : R →+* D} (J : Ideal D) [H : IsHausdorff J D] (m : (p : D) ∈ J) (c : ∀ a, f a - g a ∈ J) (e : Set.EqOn f g s) : f = g := by
  have (n : ℕ) : ∀ a, f a - g a ∈ J ^ (n + 1) := by
    induction n with
    | zero => simpa using c
    | succ n ih =>
      rw [pow_succ']
      refine fun a => Ideal.Quotient.eq.1 (h (((Ideal.Quotient.mk (J * J ^ (n + 1))).comp f).eqLocus ((Ideal.Quotient.mk _).comp g))
        (fun a h => congrArg (Ideal.Quotient.mk _) (e h)) (fun b => Ideal.Quotient.eq.2 ?_) (fun b => Ideal.Quotient.eq.2 ?_) a)
      · simpa only [map_pow] using pow_sub_mem m (Ideal.pow_le_self n.succ_ne_zero) (ih b)
      · simpa only [map_mul, map_natCast, mul_sub] using Ideal.mul_mem_mul m (ih b)
  exact RingHom.ext fun a => sub_eq_zero.1 (H.haus _ fun n => by simpa [SModEq.zero] using Ideal.pow_le_pow_right n.le_succ (this n a))

theorem Gen.snd (h : Gen p s) (f : R →+* DualNumber κ) (e : ∀ a ∈ s, (f a).snd = 0) (a) : (f a).snd = 0 := by
  have k (a) : a ∈ (inlHom κ κ).range.comap f ↔ (f a).snd = 0 := ⟨fun ⟨_, e⟩ => e ▸ rfl, fun e => ⟨(f a).fst, TrivSqZeroExt.ext rfl e.symm⟩⟩
  exact (k a).1 (h _ (fun a h => (k a).2 (e a h)) (fun b => (k _).2 (by simp)) (fun b => (k _).2 (by simp)) a)

variable [PerfectRing κ p]

theorem Gen.of_snd [IsCNL R] {r : R →+* κ} (su : Function.Surjective r)
    (h : ∀ f : R →+* DualNumber κ, (∀ a, (f a).fst = r a) → (∀ a ∈ s, (f a).snd = 0) → ∀ a, (f a).snd = 0) : Gen p s := by
  intro C hs pw mu
  have := PerfectRing.toPerfectField κ p
  have ff := Stalk.isFFinite p su
  have : Algebra.IsIntegral C R := ⟨fun b => .of_pow hp.out.pos (isIntegral_algebraMap (x := (⟨_, pw b⟩ : C)))⟩
  have : Algebra.FiniteType C R := ⟨ff.out.imp fun t e => top_unique fun a _ => (Subring.closure_le (t := (Algebra.adjoin C (t : Set R)).toSubring)).2
    (Set.union_subset Algebra.subset_adjoin (by rintro _ ⟨b, c, rfl⟩; exact (Algebra.adjoin C _).algebraMap_mem ⟨_, add_mem (pw b) (mu c)⟩)) (e.ge trivial)⟩
  have fin : Module.Finite C R := Algebra.IsIntegral.finite
  have on (a) : ∃ b, r (a - b ^ p) = 0 := ((surjective_frobenius κ p).comp su (r a)).imp fun b e => by rw [map_sub, map_pow, ← e]; exact sub_self _
  choose b hb using on
  let N := RingHom.ker (r.comp C.subtype)
  have ker := ker_eq_maximalIdeal r su
  have le : maximalIdeal R ≤ N.map (algebraMap C R) := by
    let _ := r.toAlgebra
    refine Stalk.maximalIdeal_le (K := κ) (y := fun a : s => a.1 - b a ^ p) p su (fun D₁ D₂ e => sub_eq_zero.1 ?_)
      (by rw [← map_natCast (algebraMap C R)]; exact Ideal.mem_map_of_mem _ (by simp [N])) fun a => (Ideal.mem_map_of_mem (algebraMap C R) (I := N) (x := ⟨_, sub_mem (hs a.2) (pw (b a))⟩) (hb a) :)
    have z (a : s) : (D₁ - D₂) (a.1 - b a ^ p) = 0 := sub_eq_zero.2 (congrFun e a)
    generalize D₁ - D₂ = D at z
    refine Derivation.ext (h (.mk' ⟨⟨fun a => (r a, D a), TrivSqZeroExt.ext r.map_one D.map_one_eq_zero⟩, fun a b => TrivSqZeroExt.ext (r.map_mul a b)
      ((D.leibniz a b).trans (congrArg _ (mul_comm (r b) (D a))))⟩ fun a b => TrivSqZeroExt.ext (r.map_add a b) (D.map_add a b)) (fun _ => rfl) fun a m => ?_)
    show D a = 0
    simpa using z ⟨a, m⟩
  have : (⊤ : Submodule C R) ≤ 1 := Submodule.le_of_le_smul_of_le_jacobson_bot (I := N) fin.fg_top
    (fun c m => Ideal.mem_jacobson_bot.2 fun d => (isUnit_map_iff (algebraMap C R) _).1 (notMem_maximalIdeal.1 (by
      rw [← ker]; show r (c * d + 1) ≠ 0; simp [show r c = 0 from m]))) fun a _ =>
    Submodule.mem_sup.2 ⟨_, Submodule.algebraMap_mem (⟨_, pw (b a)⟩ : C), a - b a ^ p, by rw [Ideal.smul_top_eq_map]; exact le (ker.le (hb a)), add_sub_cancel _ _⟩
  intro a
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (@this a trivial)
  exact c.2

theorem Gen.etale [IsCNL R'] (h : Gen p s) {g : R →+* R'} (et : PEtale p g) {r : R' →+* κ} (su : Function.Surjective r) : Gen p (g '' s) := by
  refine .of_snd su fun f a z => ?_
  have z := h.snd (f.comp g) fun a m => z _ ⟨a, m, rfl⟩
  obtain rfl : f = (inlHom κ κ).comp r := (et _ _ (fstHom κ κ κ).toRingHom fst_surjective ⟨2, kerIdeal_sq κ κ⟩ ⟨1, by ext <;> simp⟩ (f.comp g) r
    (RingHom.ext fun _ => (a _).symm)).unique ⟨rfl, RingHom.ext a⟩ ⟨RingHom.ext fun b => TrivSqZeroExt.ext (a _).symm (z b).symm, rfl⟩
  exact fun _ => rfl

theorem Gen.descend (h : Gen p s) (i : D →+* D') (inj : Function.Injective i) (nil : IsNilpotent (p : D')) (f : R →+* D') (c : ∀ a, ∃ d, (p : D') ∣ i d - f a)
    (e : ∀ a ∈ s, ∃ d, i d = f a) : ∃ g : R →+* D, i.comp g = f := by
  let J := Ideal.span {(p : D')}
  have m : (p : D') ∈ J := Ideal.mem_span_singleton_self _
  have (n : ℕ) : ∀ a, ∃ d, i d - f a ∈ J ^ (n + 1) := by
    induction n with
    | zero => simpa [J, Ideal.mem_span_singleton] using c
    | succ n ih =>
      choose d ih using ih
      rw [pow_succ']
      refine fun a => Exists.imp (fun _ => Ideal.Quotient.eq.1) (h (((Ideal.Quotient.mk (J * J ^ (n + 1))).comp i).range.comap ((Ideal.Quotient.mk _).comp f))
        (fun a h => (e a h).imp fun _ => congrArg (Ideal.Quotient.mk _)) (fun b => ⟨d b ^ p, Ideal.Quotient.eq.2 ?_⟩) (fun b => ⟨p * d b, Ideal.Quotient.eq.2 ?_⟩) a)
      · simpa only [map_pow] using pow_sub_mem m (Ideal.pow_le_self n.succ_ne_zero) (ih b)
      · simpa only [map_mul, map_natCast, mul_sub] using Ideal.mul_mem_mul m (ih b)
  obtain ⟨n, hn⟩ := nil
  have : ∀ a, ∃ d, i d = f a := by simpa only [J, Ideal.span_singleton_pow, pow_eq_zero_of_le n.le_succ hn, Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] using this n
  choose g hg using this
  exact ⟨.mk' ⟨⟨g, inj (by simp [hg])⟩, fun _ _ => inj (by simp [hg])⟩ fun _ _ => inj (by simp [hg]), RingHom.ext hg⟩

end ArtinAllFields.GaloisLifts.DirectSummands
