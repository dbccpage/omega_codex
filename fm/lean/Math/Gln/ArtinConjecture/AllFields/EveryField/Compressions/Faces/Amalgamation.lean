import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Branch
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open LocalRingUniversalProperty BranchToFlatRibbon TensorProduct IsLocalRing Function
variable {R U B L A T κ V : Type} [CommRing R] [CommRing U] [CommRing B] [CommRing L] [CommRing A] [CommRing T] [CommRing κ] [CommRing V] {m : ℕ}
  {J Y 𝔭 : Ideal U} {G G' : ℕ → Ideal U} {ψ : U →+* A}

theorem germ_local (γ : IsGerm J 𝔭 ψ) : IsLocalRing A := by
  have : Nontrivial A := ⟨0, 1, fun h => γ.unit.1 (by rw [map_zero, h]; exact isUnit_one) 𝔭.zero_mem⟩
  refine .of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨r, u, hu, e⟩ := γ.surj x
  by_cases h : r ∈ 𝔭
  · refine .inr (isUnit_of_mul_isUnit_right (x := ψ u) ?_)
    rwa [mul_sub, e, mul_one, ← map_sub, γ.unit, 𝔭.sub_mem_iff_left h]
  · exact .inl (isUnit_of_mul_isUnit_right (e ▸ γ.unit.2 h))

theorem sat_ker (q : 𝔭.IsPrime) {g : U →+* B} (k : J ≤ RingHom.ker g) (un : ∀ u ∉ 𝔭, IsUnit (g u)) : sat J 𝔭 ≤ RingHom.ker g := fun _ h =>
  have ⟨u, hu, e⟩ := (mem_sat q).1 h
  (un u hu).mul_right_eq_zero.1 ((map_mul ..).symm.trans (k e))

theorem germ_lift (γ : IsGerm J 𝔭 ψ) (g : U →+* B) (k : J ≤ RingHom.ker g) (un : ∀ u ∉ 𝔭, IsUnit (g u)) : ∃ F : A →+* B, ∀ r, F (ψ r) = g r :=
  BranchToFlatRibbon.extend ψ g (fun _ h => sat_ker γ.prime k un (γ.ker.1 h)) fun x => have ⟨a, u, hu, e⟩ := γ.surj x; ⟨u, a, un u hu, e⟩

structure Trunc (w : R) (m : ℕ) : Prop where
  pow : ∀ k, w ^ k = 0 ↔ m ≤ k
  ex : ∀ y, ∃ (k : ℕ) (u : R), IsUnit u ∧ y = w ^ k * u

theorem trunc {w} (g : IsRibbon w G Y) (γ : IsGerm (G m) Y ψ) (z : ∀ a, ψ a = 0 ↔ a ∈ G m) : Trunc (ψ w) m := by
  have pw (k) : ψ w ^ k = 0 ↔ m ≤ k := by
    rw [← map_pow, z]
    exact ⟨fun h => not_lt.1 fun l => g.prime.one_notMem (g.one ▸ (g.pow_mul k 1 1).1 (by simpa using g.anti (Nat.succ_le_of_lt l) h)), fun l => g.anti l (w_pow g k)⟩
  refine ⟨pw, fun y => by_contra fun h => ?_⟩
  have this (k) : ψ w ^ k ∣ y := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨x, rfl⟩ := ih
      obtain ⟨r, u, hu, rfl⟩ := γ.assoc x
      obtain ⟨v, hv, s, e⟩ := g.flat m r (g.one.ge (by_contra fun n => h ⟨k, _, hu.mul (γ.unit.2 n), rfl⟩))
      rw [pow_succ]
      exact mul_dvd_mul_left _ (((γ.unit.2 hv).dvd_mul_left.1 ⟨ψ s, by simpa [sub_eq_zero] using γ.zero e⟩).mul_left _)
  exact h ⟨m, 1, isUnit_one, by simpa [(pw m).2 le_rfl] using this m⟩

variable {w : R}
namespace Trunc
variable (h : Trunc w m)
include h
theorem ideal : Surjective fun k : Fin (m + 1) => Ideal.span {w ^ k.1} := fun I => by
  classical
  have z : w ^ m ∈ I := by simp [(h.pow m).2 le_rfl]
  have e : ∃ k, w ^ k ∈ I := ⟨m, z⟩
  refine ⟨⟨Nat.find e, Nat.lt_succ_of_le (Nat.find_le z)⟩, le_antisymm (I.span_singleton_le_iff_mem.2 (Nat.find_spec e)) fun y hy => ?_⟩
  obtain ⟨k, u, hu, rfl⟩ := h.ex y
  exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (Nat.find_le ((I.mul_unit_mem_iff_mem hu).1 hy))).mul_right _)

theorem artinian : IsArtinianRing R := have := Finite.of_surjective _ h.ideal; Finite.to_wellFoundedLT

theorem flat [Algebra R A] (h' : Trunc (algebraMap R A w) m) : Module.Flat R A := by
  refine Module.Flat.iff_lift_lsmul_comp_subtype_injective.2 fun I _ => (injective_iff_map_eq_zero _).2 fun z => ?_
  obtain ⟨⟨k, _⟩, e⟩ := h.ideal I
  let g : I := ⟨w ^ k, e.le (Ideal.mem_span_singleton_self _)⟩
  obtain ⟨y, rfl⟩ : z ∈ LinearMap.range (TensorProduct.mk R I A g) := by
    induction z with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | tmul a y =>
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (e.ge a.2)
      exact ⟨c • y, by rw [mk_apply, ← smul_tmul]; congr 1; exact Subtype.ext hc⟩
  obtain ⟨j, u, hu, rfl⟩ := h'.ex y
  intro (z : w ^ k • (_ * u) = 0)
  rw [Algebra.smul_def, map_pow, ← mul_assoc, hu.mul_left_eq_zero, ← pow_add, h'.pow, ← h.pow, add_comm, pow_add] at z
  rw [mk_apply, ← map_pow, ← Algebra.smul_def, ← smul_tmul, show w ^ j • g = 0 from Subtype.ext z, zero_tmul]

theorem amalgam [IsLocalRing V] {K : Type} [Field K] (f : R →+* A) (h' : Trunc (f w) m) (φ : R →+* V) (ne : ∀ k, φ w ^ k = 0 → m ≤ k) (σ : A →+* K) (ρ : V →+* K)
    (loc : ∀ v, ρ v ≠ 0 → IsUnit v) (c : ∀ r, ρ (φ r) = σ (f r)) : ∃ (Q : Type) (_ : CommRing Q) (i : A →+* Q) (j : V →+* Q) (e : Q →+* K),
    Injective i ∧ IsLocalHom e ∧ (∀ a, e (i a) = σ a) ∧ (∀ v, e (j v) = ρ v) ∧ ∀ r, j (φ r) = i (f r) := by
  let := f.toAlgebra; let := φ.toAlgebra; let := (σ.comp f).toAlgebra
  have := h.flat (A := A) h'
  let E := (Algebra.TensorProduct.productMap (⟨ρ, c⟩ : V →ₐ[R] K) (⟨σ, fun _ => rfl⟩ : A →ₐ[R] K)).toRingHom
  have := RingHom.ker_isPrime E
  let Q := Localization.AtPrime (RingHom.ker E)
  obtain ⟨e, he⟩ := germ_lift (germ_bot this) E bot_le fun _ h => Ne.isUnit h
  have ej (v) : e (algebraMap V Q v) = ρ v := by rw [IsScalarTower.algebraMap_apply V (V ⊗[R] A) Q, he]; simp [E]
  have _ : IsLocalHom (algebraMap V Q) := ⟨fun v u => loc v (ej v ▸ (u.map e).ne_zero)⟩
  have _ : Module.FaithfullyFlat V Q := .of_flat_of_isLocalHom
  let i : A →+* Q := (algebraMap (V ⊗[R] A) Q).comp Algebra.TensorProduct.includeRight.toRingHom
  have cm (r) : algebraMap V Q (φ r) = i (f r) := (IsScalarTower.algebraMap_apply V (V ⊗[R] A) Q _).trans
    (congrArg (algebraMap (V ⊗[R] A) Q) ((Algebra.TensorProduct.includeRight (R := R) (A := V) (B := A)).commutes r).symm)
  refine ⟨Q, _, i, algebraMap V Q, e, (injective_iff_map_eq_zero _).2 fun y z => ?_, ⟨fun x u => ?_⟩, fun a => (he _).trans (by simp [E]), ej, cm⟩
  · obtain ⟨k, u, hu, rfl⟩ := h'.ex y
    rw [map_mul, (hu.map i).mul_left_eq_zero, map_pow, ← cm, ← map_pow, FaithfulSMul.algebraMap_eq_zero_iff] at z
    rw [(h'.pow k).2 (ne k z), zero_mul]
  · obtain ⟨r, v, hv, rfl⟩ := (germ_bot this).assoc x
    rw [map_mul, he] at u
    exact hv.mul ((germ_bot this).unit.2 (right_ne_zero_of_mul u.ne_zero))
end Trunc

variable [Algebra R B] [Algebra R T] {I : ℕ → Ideal R} {f : R →+* U} {ρ : U →+* L} {π : B →+* L} {f₃ : T →+* U} {P : ℕ → Ideal T} {ε : L →+* κ} {φ : B ⊗[R] T →+* κ}
open Algebra.TensorProduct (includeRight)

theorem tensor_hom (F : B →+* A) (a : T →+* A) (c : ∀ r : R, F (algebraMap _ _ r) = a (algebraMap _ _ r)) :
    ∃ Φ : B ⊗[R] T →+* A, (∀ x, Φ (x ⊗ₜ 1) = F x) ∧ ∀ t, Φ (includeRight t) = a t := by
  let := (a.comp (algebraMap R T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.productMap (⟨F, c⟩ : B →ₐ[R] A) ⟨a, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
theorem tensor_ext (Φ Ψ : B ⊗[R] T →+* A) (r : ∀ t, Φ (includeRight t) = Ψ (includeRight t)) (l : ∀ x, Φ (x ⊗ₜ 1) = Ψ (x ⊗ₜ 1)) (y) : Φ y = Ψ y :=
  RingHom.congr_fun (Algebra.TensorProduct.ringHom_ext (RingHom.ext l) (RingHom.ext r)) y

theorem common_point (M : IsMeet w f 𝔭 ρ π f₃ P ε φ) (β : IsBranch w I f Y 𝔭 ρ π) (g : IsRibbon (f w) G Y) (fl : FlatAt (f w) G 𝔭) (m0 : 0 < m) (l : I m ≤ (G m).comap f)
    (g' : IsRibbon (f w) G' 𝔭) (le : G m ≤ G' m) (l' : P m ≤ (G' m).comap f₃) (γ : IsGerm (G' m) 𝔭 ψ) (z : ∀ a, ψ a = 0 ↔ a ∈ G' m)
    [IsLocalRing V] [IsDomain V] {s : U →+* ResidueField V} (ks : RingHom.ker s = 𝔭) (a : T →+* V) (ov : ∀ t, residue V (a t) = s (f₃ t))
    (w0 : a (algebraMap R T w) ≠ 0) (dv : ∀ t ∈ P m, a (algebraMap R T w) ^ m ∣ a t) (F' : B →+* V) (c' : ∀ r : R, F' (algebraMap _ _ r) = a (algebraMap _ _ r))
    (d' : ∀ x c u, ρ u * π x = ρ c → s u * residue V (F' x) = s c) : ∃ (Q : Type) (_ : CommRing Q) (i : A →+* Q) (j : V →+* Q) (e : Q →+* ResidueField V),
    Injective i ∧ IsLocalHom e ∧ (∀ u, e (i (ψ u)) = s u) ∧ (∀ v, e (j v) = residue V v) ∧ ∀ t, j (a t) = i (ψ (f₃ t)) := by
  obtain ⟨F, c, d⟩ := β.exists_hom g fl m0 l ψ (fun a h => γ.zero (le h)) fun _ => γ.unit.2
  have su (u) (h : u ∉ 𝔭) : IsUnit (s u) := Ne.isUnit fun e => h (ks.le e)
  obtain ⟨δ, hδ⟩ := germ_lift γ (ε.comp ρ) (fun a h => (M.ker a).2 (γ.le h)) fun _ h => (β.germ.unit.2 h).map ε
  obtain ⟨σ, hσ⟩ := germ_lift γ s (γ.le.trans ks.ge) su
  obtain ⟨Φ, Φ1, Φ2⟩ := tensor_hom (R := R) F (ψ.comp f₃) fun r => (c r).trans (congrArg ψ (M.comm r).symm)
  obtain ⟨Ψ, Ψ1, Ψ2⟩ := tensor_hom F' a c'
  simp only [RingHom.comp_apply] at hδ Φ2
  have red : ∀ y, δ (Φ y) = φ y := tensor_ext (δ.comp Φ) φ (fun t => by simp only [RingHom.comp_apply, Φ2, hδ, M.right]) fun x => by
    obtain ⟨a, u, hu, e⟩ := β.germ.surj (π x)
    have := map_dvd δ (d x a u e)
    simp only [map_sub, map_mul, hδ, (M.ker _).2 (w_mem g'), zero_dvd_iff, ← e, sub_eq_zero] at this
    rw [RingHom.comp_apply, Φ1, M.left, ((β.germ.unit.2 hu).map ε).mul_left_cancel this]
  have red' : ∀ y, σ (Φ y) = residue V (Ψ y) := tensor_ext (σ.comp Φ) ((residue V).comp Ψ) (fun t => by simp only [RingHom.comp_apply, Φ2, Ψ2, hσ, ov]) fun x => by
    obtain ⟨a, u, hu, e⟩ := β.germ.surj (π x)
    have := map_dvd σ (d x a u e)
    simp only [map_sub, map_mul, hσ, RingHom.mem_ker.1 (ks.ge (w_mem g')), zero_dvd_iff, ← d' x a u e, sub_eq_zero] at this
    simp only [RingHom.comp_apply, Φ1, Ψ1, (su u hu).mul_left_cancel this]
  have un (v) (hv : v ∉ RingHom.ker φ) : IsUnit (Φ v) := by
    obtain ⟨a, u, hu, e⟩ := γ.assoc (Φ v)
    exact e ▸ hu.mul (γ.unit.2 fun h => hv (by rw [RingHom.mem_ker, ← red, e, map_mul, hδ, (M.ker a).2 h, mul_zero]))
  have wm : a (algebraMap R T w) ∈ maximalIdeal V := by rw [← residue_eq_zero_iff, ov, M.comm]; exact ks.ge (w_mem g')
  let N : Ideal V := .span {a (algebraMap R T w) ^ m}
  have Nm : N ≤ maximalIdeal V := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ wm _ m0)
  let r : V ⧸ N →+* ResidueField V := Ideal.Quotient.factor Nm
  have := r.domain_nontrivial
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := N))
  have un' (v) (hv : v ∉ RingHom.ker φ) : IsUnit ((Ideal.Quotient.mk N).comp Ψ v) := (IsUnit.of_map (residue V) _ (red' v ▸ (un v hv).map σ)).map (Ideal.Quotient.mk N)
  obtain ⟨O, _, θ, γ₀, z₀⟩ := exists_gen M.ribbonData m0
  obtain ⟨x, hx⟩ := germ_lift γ₀ Φ (sat_ker γ₀.prime (Ideal.map_le_iff_le_comap.2 fun t h => (Φ2 t).trans (γ.zero (l' h))) un) un
  obtain ⟨y, hy⟩ := germ_lift γ₀ _ (sat_ker γ₀.prime (Ideal.map_le_iff_le_comap.2 fun t h => by
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ((dv t h).trans (Ψ2 t).symm.dvd)) un') un'
  obtain ⟨Q, _, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := (trunc M.ribbonData γ₀ z₀).amalgam x (by rw [hx, Φ2, M.comm]; exact trunc g' γ z) y
    (fun k h => by rwa [hy, RingHom.comp_apply, Ψ2, ← map_pow, Ideal.Quotient.eq_zero_iff_dvd, pow_dvd_pow_iff w0 wm] at h) σ r
    (Ideal.Quotient.mk_surjective.forall.2 fun v h => ((residue_ne_zero_iff_isUnit v).1 h).map _) fun o => by
      obtain ⟨a, u, hu, e⟩ := γ₀.surj o
      have k (u) : r (y (θ u)) = σ (x (θ u)) := by rw [hx, hy, red']; rfl
      have := k a
      simp only [← e, map_mul] at this
      exact (((γ₀.unit.2 hu).map x).map σ).mul_left_cancel (by rwa [k] at this)
  exact ⟨Q, _, i, j.comp (Ideal.Quotient.mk N), e, h₁, h₂, fun u => (h₃ _).trans (hσ u), fun v => h₄ _,
    fun t => by simpa only [hx, hy, RingHom.comp_apply, Φ2, Ψ2] using h₅ (θ (includeRight t))⟩

end ArtinAllFields.EF.Rat.CompressionFaces
