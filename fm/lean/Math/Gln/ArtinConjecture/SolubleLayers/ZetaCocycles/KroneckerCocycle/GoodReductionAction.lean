import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionTheta
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionPadic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f f' f₀ : (J → ℂ) → ℂ} {a x y z : J → ℂ}

theorem act_alg (R : Type) [CommRing R] [Algebra ℂ R] [h : Algebra.FiniteType ℂ R] :
    ∃ act : RingAut ℂ → (R →ₐ[ℂ] ℂ) → R →ₐ[ℂ] ℂ, ∀ G, ∀ᶠ s in Fix, ∀ z : R →ₐ[ℂ] ℂ, s (z G) = act s z G := by
  obtain ⟨n, q, hq, t, ht⟩ := (Algebra.FinitePresentation.of_finiteType.1 h).out
  let w (s : RingAut ℂ) (z : R →ₐ[ℂ] ℂ) := MvPolynomial.aeval (R := ℂ) fun i => s (z (q (.X i)))
  have k (P) : ∀ᶠ s in Fix, ∀ z : R →ₐ[ℂ] ℂ, s (z (q P)) = w s z P := by
    induction P using MvPolynomial.induction_on with
    | C c => filter_upwards [fix c] with s hs z; simpa
    | add P Q a b => filter_upwards [a, b] with s a b z; simp [a, b]
    | mul_X P i a => filter_upwards [a] with s a z; simp [a, w]
  have (s z) (H : ∀ P ∈ t, w s z P = 0) : ∃ z' : R →ₐ[ℂ] ℂ, ∀ P, z' (q P) = w s z P :=
    ⟨q.liftOfSurjective hq (w s z) (ht ▸ Ideal.span_le.2 H), fun P => by simp⟩
  choose! act e using this
  refine ⟨act, hq.forall.2 fun P => ?_⟩
  filter_upwards [k P, t.eventually_all.2 fun P _ => k P] with s a b z
  rw [a, e s z fun P hP => ?_]
  rw [← b P hP, show q P = 0 from ht.le (Ideal.subset_span hP)]; simp

theorem act_aff {U : Set (J → ℂ)} (h : IsAff L U) : ∃ act : RingAut ℂ → (J → ℂ) → J → ℂ, (∀ s, ∀ z ∈ U, act s z ∈ U) ∧
    ∀ {H f f₀}, IsPol L H → f ∈ N L H → f₀ ∈ N L H → (∀ z ∈ U, f₀ z ≠ 0) →
      ∀ᶠ s in Fix, ∀ z ∈ U, s (f z / f₀ z) = f (act s z) / f₀ (act s z) := by
  have := h.finiteType
  obtain ⟨a, ha⟩ := act_alg (regRing L U)
  have (s z) (hz : z ∈ U) := Subtype.exists.1 (h.points (a s ((Pi.evalAlgHom ℂ _ ⟨z, hz⟩).comp (regRing L U).val)))
  choose! act m e using this
  refine ⟨act, m, ?_⟩
  rintro H _ _ hH ⟨θ, m, rfl⟩ ⟨θ₀, m₀, rfl⟩ n
  filter_upwards [ha ⟨_, Algebra.subset_adjoin ⟨nv H θ / nv H θ₀,
    ⟨H, hH, θ₀, m₀, θ, m, fun z hz => ⟨mt normalizedValue_eq_zero_iff_apply.2 (n z hz), normalizedValue_div⟩⟩, rfl⟩⟩] with s hs z hz
  exact ((hs _).trans (e s z hz _) :)

theorem N_aff (h : IsPol L H) (hf : f ∈ N L H) : IsAff L {z | f z ≠ 0} := by
  obtain ⟨θ, m, rfl⟩ := hf; exact ⟨H, h, θ, m, by simp [normalizedValue_eq_zero_iff_apply]⟩

variable (L) in
structure TorsionAffineCoordinates where
  H : Matrix J J ℂ
  pol : IsPol L H
  r : ℕ
  b : Fin r → (J → ℂ) → ℂ
  b_mem : ∀ i, b i ∈ N L H
  d : (J → ℂ) → ℂ
  d_mem : d ∈ N L H
  ne : ∀ z ∈ tor L, d z ≠ 0
  sep : ∀ {x y}, d x ≠ 0 → (∀ i, b i x / d x = b i y / d y) → x - y ∈ L

theorem nonempty_co (h : IsPol L H) : Nonempty (TorsionAffineCoordinates L) := by
  have h4 := h.nsmul four_ne_zero
  obtain ⟨r, t, b, -, m, e⟩ := N_basis h4
  obtain ⟨d, md, n⟩ := N_generic h4
  refine ⟨_, h4, r, b, m, d, md, n, fun {x y} hx q => by_contra fun c => ?_⟩
  obtain ⟨θ, m, u, v⟩ := h.separate c
  have : nv (4 • H) θ x / d x = nv (4 • H) θ y / d y := by
    rw [e _ ⟨θ, m, rfl⟩ x, e _ ⟨θ, m, rfl⟩ y]; simp only [Finset.sum_div, mul_div_assoc, q]
  rw [normalisedValueMap_apply, normalizedValue_eq_zero_iff_apply.2 v] at this; simp [normalizedValue_eq_zero_iff_apply, u, hx] at this

variable (L) in
def IsAct (act : RingAut ℂ → (J → ℂ) → J → ℂ) : Prop :=
  ∀ ⦃H f f₀⦄, IsPol L H → f ∈ N L H → f₀ ∈ N L H → (∀ z ∈ tor L, f₀ z ≠ 0) →
    ∀ᶠ s in Fix, ∀ z ∈ tor L, s (f z / f₀ z) = f (act s z) / f₀ (act s z)

theorem exists_act (c : TorsionAffineCoordinates L) : ∃ act, IsAct L act := by
  have A := N_aff c.pol c.d_mem
  obtain ⟨act, m, e⟩ := act_aff A
  refine ⟨act, fun H f f₀ h hf h₀ n => ?_⟩
  obtain ⟨act', -, e'⟩ := act_aff (A.inter (N_aff h h₀))
  filter_upwards [e' h hf h₀ fun _ h => h.2, eventually_all.2 fun i => e c.pol (c.b_mem i) c.d_mem fun _ h => h,
    eventually_all.2 fun i => e' c.pol (c.b_mem i) c.d_mem fun _ h => h.1] with s u v w z hz
  have k := c.ne z hz
  rw [u z ⟨k, n z hz⟩, N_ratio h hf h₀ (c.sep (m s z k) fun i => (v i z k).symm.trans (w i z ⟨k, n z hz⟩))]

variable {act : RingAut ℂ → (J → ℂ) → J → ℂ}

theorem IsAct.riemann (A : IsAct L act) (h : IsPol L H) (hf : f ∈ N L H) (h₀ : f₀ ∈ N L H) (n : ∀ z ∈ tor L, f₀ z ≠ 0) :
    ∀ᶠ s in Fix, ∀ x ∈ tor L, ∀ y ∈ tor L, s (f (x + y) * f₀ (x - y) / (f₀ y ^ 2 * f₀ x ^ 2)) =
      f (act s x + act s y) * f₀ (act s x - act s y) / (f₀ (act s y) ^ 2 * f₀ (act s x) ^ 2) := by
  have h2 := h.nsmul two_ne_zero
  obtain ⟨r, t, b, -, m, e⟩ := N_basis h2
  have k {F} (hF : F ∈ N L (2 • H)) := A h2 hF (N_pow h₀ 2) fun z hz => pow_ne_zero 2 (n z hz)
  filter_upwards [eventually_all.2 fun i => k (m i), eventually_all.2 fun i => k (N_right hf h₀ (t i))] with s u v x hx y hy
  rw [e _ (N_left hf h₀ y) x, e _ (N_left hf h₀ (act s y)) (act s x), Finset.sum_div, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_mul_comm, mul_div_mul_comm, map_mul]; exact congr($(v i y hy) * $(u i x hx))

theorem IsAct.add (A : IsAct L act) (c : TorsionAffineCoordinates L) : ∀ᶠ s in Fix, ∀ x ∈ tor L, ∀ y ∈ tor L, act s x + act s y - act s (x + y) ∈ L := by
  filter_upwards [A.riemann c.pol c.d_mem c.d_mem c.ne, eventually_all.2 fun i => A.riemann c.pol (c.b_mem i) c.d_mem c.ne,
    eventually_all.2 fun i => A c.pol (c.b_mem i) c.d_mem c.ne] with s u v w x hx y hy
  simp only [mul_div_assoc] at u v
  have n : c.d (x + y) * (c.d (x - y) / (c.d y ^ 2 * c.d x ^ 2)) ≠ 0 := by simp [c.ne, hx, hy, add_mem, sub_mem]
  have n' := u x hx y hy ▸ s.map_ne_zero_iff.2 n
  refine c.sep (left_ne_zero_of_mul n') fun i => ?_
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul n'), ← u x hx y hy, ← v i x hx y hy, ← map_div₀,
    mul_div_mul_right _ _ (right_ne_zero_of_mul n), w i _ (add_mem hx hy)]

theorem IsAct.mulVec (A : IsAct L act) (c : TorsionAffineCoordinates L) (B : Matrix J J ℂ) (hB : ∀ a ∈ L, B *ᵥ a ∈ L) :
    ∀ᶠ s in Fix, ∀ x ∈ tor L, B *ᵥ act s x - act s (B *ᵥ x) ∈ L := by
  have t : ∀ x ∈ tor L, B *ᵥ x ∈ tor L := fun x ⟨m, a, b⟩ => ⟨m, a, by rw [← mulVec_smul]; exact hB _ b⟩
  have h : IsPol L (pullbackHermitianForm B c.H + c.H) := ⟨c.pol.lat, .posSemidef_add (c.pol.pos.posSemidef.mul_mul_conjTranspose_same _) c.pol.pos,
    fun a ha b hb => by
      obtain ⟨m, e⟩ := c.pol.even a ha b hb; obtain ⟨m', e'⟩ := c.pol.even _ (hB a ha) _ (hB b hb)
      exact ⟨m' + m, by simp [e, e', mul_add]⟩⟩
  have n (z hz) := mul_ne_zero (c.ne _ (t z hz)) (c.ne z hz)
  have k {F} (hF : F ∈ N L c.H) := A h (N_mul (N_comp hF B hB) c.d_mem) (N_mul (N_comp c.d_mem B hB) c.d_mem) n
  filter_upwards [k c.d_mem, eventually_all.2 fun i => k (c.b_mem i),
    eventually_all.2 fun i => A c.pol (c.b_mem i) c.d_mem c.ne] with s u v w x hx
  simp only [Pi.mul_apply] at u v
  have n' := (div_ne_zero_iff.1 (u x hx ▸ s.map_ne_zero_iff.2 (div_ne_zero (n x hx) (n x hx)) :)).1
  refine c.sep (left_ne_zero_of_mul n') fun i => ?_
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul n'), ← v i x hx, mul_div_mul_right _ _ (c.ne x hx), w i _ (t x hx)]

theorem mk_eq : L.mkQ x = L.mkQ y ↔ x - y ∈ L := Submodule.Quotient.eq L
theorem mk_zero : L.mkQ x = 0 ↔ x ∈ L := Submodule.Quotient.mk_eq_zero L

namespace TorsionAffineCoordinates
variable (c : TorsionAffineCoordinates L)

def g (i : Fin c.r) (x : J → ℂ) : ℂ := c.b i x / c.d x

theorem g_eq (hx : x ∈ tor L) : (∀ i, c.g i x = c.g i y) ↔ L.mkQ x = L.mkQ y :=
  ⟨fun h => mk_eq.2 (c.sep (c.ne x hx) h), fun h i => N_ratio c.pol (c.b_mem i) c.d_mem (mk_eq.1 h)⟩

structure Acts (σ : RingAut ℂ) (τ : (J → ℂ) → J → ℂ) : Prop where
  val : ∀ i, ∀ x ∈ tor L, σ (c.g i x) = c.g i (τ x)
  add : ∀ x ∈ tor L, ∀ y ∈ tor L, L.mkQ (τ (x + y)) = L.mkQ (τ x) + L.mkQ (τ y)

def FixesCoordinates (σ : RingAut ℂ) (x : J → ℂ) : Prop := ∀ i, σ (c.g i x) = c.g i x

theorem acts (A : IsAct L act) : ∀ᶠ s in Fix, c.Acts s (act s) := by
  filter_upwards [A.add c, eventually_all.2 fun i => A c.pol (c.b_mem i) c.d_mem c.ne] with s u v
  exact ⟨v, fun x hx y hy => (mk_eq.2 (u x hx y hy)).symm⟩

theorem eventually_fixes_torsion {n : ℕ} (hn : n ≠ 0) : ∀ᶠ s in Fix, ∀ x, n • x ∈ L → c.FixesCoordinates s x := by
  filter_upwards [eventually_all.2 fun i => (finite_image c.pol.lat (c.g i)
    (fun x _ a ha => N_ratio c.pol (c.b_mem i) c.d_mem (by simpa)) hn).eventually_all.2 fun z _ => fix z] with s hs x hx i
  exact hs i _ ⟨x, hx, rfl⟩

namespace Acts
variable {c} {σ σ' : RingAut ℂ} {τ τ' : (J → ℂ) → J → ℂ} (A : c.Acts σ τ)
include A

theorem zero : L.mkQ (τ 0) = 0 := by simpa only [add_zero, left_eq_add] using A.add 0 (zero_mem _) 0 (zero_mem _)

theorem nsmul (hx : x ∈ tor L) (n : ℕ) : L.mkQ (τ (n • x)) = n • L.mkQ (τ x) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, A.zero]
  | succ n ih => rw [succ_nsmul, A.add _ (nsmul_mem hx _) _ hx, ih, succ_nsmul]

theorem order {n : ℕ} (hn : n ≠ 0) (hx : n • x ∈ L) : n • τ x ∈ L := by
  rw [← mk_zero, map_nsmul, ← A.nsmul ⟨n, hn, hx⟩, ← A.zero, eq_comm, ← c.g_eq (le_tor (mk_zero.1 A.zero))]
  intro i
  rw [← A.val i _ (zero_mem _), ← A.val i _ (le_tor hx), (c.g_eq (y := 0) (le_tor hx)).2 (mk_zero.2 hx)]

theorem mem : x ∈ tor L → τ x ∈ tor L := fun ⟨n, a, b⟩ => ⟨n, a, A.order a b⟩

theorem congr (hx : x ∈ tor L) (e : L.mkQ x = L.mkQ y) : L.mkQ (τ x) = L.mkQ (τ y) :=
  (c.g_eq (A.mem hx)).1 fun i => by
    rw [← A.val i x hx, ← A.val i y (by simpa using sub_mem hx (le_tor (mk_eq.1 e))), (c.g_eq hx).2 e]

theorem mul (B : c.Acts σ' τ') : c.Acts (σ * σ') fun x => τ (τ' x) :=
  ⟨fun i x hx => by rw [aut_mul, B.val i x hx, A.val i _ (B.mem hx)], fun x hx y hy =>
    (A.congr (B.mem (add_mem hx hy)) (B.add x hx y hy)).trans (A.add _ (B.mem hx) _ (B.mem hy))⟩

theorem fx (hx : x ∈ tor L) : c.FixesCoordinates σ x ↔ L.mkQ (τ x) = L.mkQ x := by
  simp only [FixesCoordinates, A.val _ x hx, c.g_eq (A.mem hx)]

theorem fixes_nsmul_iff (hx : x ∈ tor L) (n : ℕ) : c.FixesCoordinates σ (n • x) ↔ n • (τ x - x) ∈ L := by
  rw [A.fx (nsmul_mem hx n), A.nsmul hx, ← map_nsmul, mk_eq, smul_sub]

variable (h4 : ∀ x, 4 • x ∈ L → c.FixesCoordinates σ x)
include h4

theorem fixes_sq_iff (hx : x ∈ tor L) (h : c.FixesCoordinates σ (2 • 2 • x)) : c.FixesCoordinates (σ * σ) x ↔ c.FixesCoordinates σ (2 • x) := by
  have d := sub_mem (A.mem hx) hx
  rw [smul_smul, A.fixes_nsmul_iff hx] at h
  have e := A.add _ d x hx
  rw [sub_add_cancel, (A.fx d).1 (h4 _ h)] at e
  rw [(A.mul A).fx hx, e, ← map_add, mk_eq, A.fixes_nsmul_iff hx, two_smul, add_sub_assoc]

omit h4 in
theorem fixes_two_nsmul (hx : x ∈ tor L) (h : c.FixesCoordinates σ x) : c.FixesCoordinates σ (2 • x) :=
  (A.fixes_nsmul_iff hx 2).2 (nsmul_mem (mk_eq.1 ((A.fx hx).1 h)) _)

theorem minkowski_fixes_pow_two_pow_iff (hx : x ∈ tor L) (e : ℕ) (h : c.FixesCoordinates σ (2 • 2 ^ e • x)) : c.FixesCoordinates (σ ^ 2 ^ e) x ↔ c.FixesCoordinates σ (2 ^ e • x) := by
  induction e generalizing σ τ with
  | zero => simp
  | succ e ih =>
    have m := nsmul_mem hx (2 ^ e)
    rw [pow_succ', mul_smul] at h ⊢
    rw [pow_mul, sq, ih (A.mul A) (fun x hx i => by rw [aut_mul, h4 x hx, h4 x hx])
      ((A.fixes_sq_iff h4 (nsmul_mem m 2) (A.fixes_two_nsmul (nsmul_mem (nsmul_mem m 2) 2) h)).2 h), A.fixes_sq_iff h4 m h]

end Acts
end TorsionAffineCoordinates
end ArtinSoluble.Z.K.Good
