import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.WeightOneCocycles
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.TeichmullerLift
noncomputable section
open CategoryTheory
namespace ArtinAllFields.GammaSpaceModel
namespace Witt

variable {Λ A : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A]

theorem mem_of_smul_mem [Module.Projective Λ A] {J K : Ideal Λ} {u : Λ} (h : ∀ l, u * l ∈ J → l ∈ K) {x : A}
    (hx : u • x ∈ J • (⊤ : Submodule Λ A)) : x ∈ K • (⊤ : Submodule Λ A) := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective Λ A›
  rw [← hs x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h _ (by simpa using map_mem (Finsupp.lapply i ∘ₗ s) hx)) trivial

theorem mem_span_smul {u : Λ} {x : A} : x ∈ Ideal.span {u} • (⊤ : Submodule Λ A) ↔ ∃ y, u • y = x := by
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem mem_sup_smul {I : Ideal Λ} {u : Λ} {x : A} (h : x ∈ (I ⊔ Ideal.span {u}) • (⊤ : Submodule Λ A)) :
    ∃ y ∈ I • (⊤ : Submodule Λ A), ∃ z, x = y + u • z := by
  rw [Submodule.sup_smul, Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, rfl⟩ := h
  obtain ⟨z, rfl⟩ := mem_span_smul.1 hz
  exact ⟨y, hy, z, rfl⟩

theorem exists_of_smul_eq_zero [Module.Projective Λ A] {u v : Λ} (h : ∀ l, u * l = 0 → v ∣ l) {x : A} (hx : u • x = 0) : ∃ y, v • y = x :=
  mem_span_smul.1 (mem_of_smul_mem (J := ⊥) (u := u) (fun l e => Ideal.mem_span_singleton.2 (h l e)) (hx ▸ zero_mem _))

variable {p : ℕ} [hp : Fact p.Prime]

theorem torIdem_of_perf {a : ℕ} {I : Ideal Λ} (nil : (p : Λ) * (p : Λ) ^ a = 0) (f₁ : ∀ l : Λ, p * l = 0 → (p : Λ) ^ a ∣ l)
    (f₂ : ∀ l : Λ, (p : Λ) ^ a * l = 0 → (p : Λ) ∣ l) (perf : Perf p (Ideal.span {(p : Λ)})) (rad : (I ⊔ Ideal.span {(p : Λ)}).IsRadical)
    (flat : ∀ l : Λ, p * l ∈ I → l ∈ I ⊔ Ideal.span {(p : Λ) ^ a}) : TorIdem I ∧ IsIdempotentElem I := by
  have idem : I * I = I := by
    have step (l) (hl : l ∈ I) : ∃ b ∈ I * I, ∃ c ∈ I, l = b + p * c := by
      obtain ⟨y, hy⟩ := perf.root l
      have : y ∈ I ⊔ Ideal.span {(p : Λ)} := rad ⟨p, by simpa using Ideal.sub_mem _ (Ideal.mem_sup_left hl) (Ideal.mem_sup_right hy)⟩
      rw [sup_comm, Ideal.mem_span_singleton_sup] at this
      obtain ⟨s, u, hu, e⟩ := this
      obtain ⟨t, ht⟩ := pow_dvd_pow y hp.out.two_le
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 hy
      obtain ⟨c, hc⟩ : ∃ c, l - u * (u * t) = p * c := ⟨v + t * s * (2 * u + p * s), by rw [ht, ← e] at hv; linear_combination hv⟩
      have := flat c (hc ▸ I.sub_mem hl (I.mul_mem_right _ hu))
      rw [sup_comm, Ideal.mem_span_singleton_sup] at this
      obtain ⟨r, c, hc', rfl⟩ := this
      exact ⟨u * (u * t), Ideal.mul_mem_mul hu (I.mul_mem_right _ hu), c, hc', by linear_combination hc + r * nil⟩
    refine le_antisymm Ideal.mul_le_left fun l hl => ?_
    have all (k : ℕ) : ∃ b ∈ I * I, ∃ c ∈ I, l = b + (p : Λ) ^ k * c := by
      induction k with
      | zero => exact ⟨0, zero_mem _, l, hl, by simp⟩
      | succ k ih =>
        obtain ⟨b, hb, c, hc, rfl⟩ := ih
        obtain ⟨b', hb', c', hc', rfl⟩ := step c hc
        exact ⟨b + p ^ k * b', add_mem hb (Ideal.mul_mem_left _ _ hb'), c', hc', by ring⟩
    obtain ⟨b, hb, c, -, rfl⟩ := all (a + 1)
    rwa [pow_succ', nil, zero_mul, add_zero]
  refine ⟨fun C _ K => ?_, idem⟩
  have dd (i j k x) : C.d j k (C.d i j x) = 0 := by rw [← ModuleCat.comp_apply, C.d_comp_d]; rfl
  have d0 (x) : C.d 0 (0 - 1) x = 0 := by rw [C.shape _ _ (by simp)]; rfl
  have kill (n) : ∀ u v : Λ, u * v = 0 → (∀ l, u * l = 0 → v ∣ l) → (∀ l, v * l = 0 → u ∣ l) → ∀ x y, u • y = C.d n (n - 1) x →
      ∀ b ∈ I, ∃ z t, b • x = C.d (n + 1) n z + u • t := by
    induction n with
    | zero => exact fun u _ _ _ _ x _ _ b hb => (K 0 x (d0 x) b hb).imp fun z h => ⟨0, by simp [h]⟩
    | succ n ih =>
      intro u v uv h₁ h₂ x (y : C.X n) (e : u • y = C.d (n + 1) n x) b hb
      obtain ⟨y', e'⟩ := exists_of_smul_eq_zero h₁ (x := C.d n (n - 1) y) (by rw [← map_smul, e, dd])
      rw [← idem] at hb
      refine Submodule.mul_induction_on hb (fun b hb c hc => ?_) ?_
      · obtain ⟨z, t, h⟩ := ih v u (by rwa [mul_comm]) h₂ h₁ y y' e' c hc
        obtain ⟨w, hw⟩ := K (n + 1) (c • x - u • z) (show C.d (n + 1) n _ = 0 by
          rw [map_sub, map_smul, ← e, smul_comm, h]; simp [smul_smul, uv]) b hb
        exact ⟨w, b • z, by rw [hw]; module⟩
      · rintro b c ⟨z, t, h⟩ ⟨z', t', h'⟩
        exact ⟨z + z', t + t', by rw [add_smul, h, h', map_add]; module⟩
  have kill (n) : Kills (I ⊔ Ideal.span {(p : Λ)}) (Ideal.span {(p : Λ)}) (C.d (n + 1) n).hom (C.d n (n - 1)).hom := by
    intro b hb x hx
    rw [sup_comm, Ideal.mem_span_singleton_sup] at hb
    obtain ⟨s, b, hb, rfl⟩ := hb
    obtain ⟨y, hy⟩ := mem_span_smul.1 hx
    obtain ⟨z, t, h⟩ := kill n _ _ nil f₁ f₂ x y hy b hb
    exact ⟨z, mem_span_smul.2 ⟨s • x + t, by rw [add_smul, h]; module⟩⟩
  have ac := acyc_of_kills (L := fun n => C.X n) (fun n => (C.d (n + 1) n).hom) perf rad le_sup_right (fun _ => .projective)
    (fun n => dd _ _ _) (fun b hb x _ => kill 0 b hb x ((d0 x).symm ▸ zero_mem _)) fun n => kill (n + 1)
  have ac : ∀ n, Acyc (I ⊔ Ideal.span {(p : Λ)}) (Ideal.span {(p : Λ)}) (C.d (n + 1) n).hom (C.d n (n - 1)).hom
    | 0 => fun x hx _ => ac.1 x hx (zero_mem _)
    | n + 1 => ac.2 n
  intro n x hx dx
  have all (k) (hk : k ≤ a + 1) : ∃ y ∈ I • (⊤ : Submodule Λ (C.X (n + 1))), ∃ t ∈ I • (⊤ : Submodule Λ (C.X n)),
      x = C.d (n + 1) n y + (p : Λ) ^ k • t := by
    induction k with
    | zero => exact ⟨0, zero_mem _, x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, t, ht, rfl⟩ := ih (by omega)
      rw [map_add, dd, zero_add, map_smul] at dx
      obtain ⟨z, hz₀, e⟩ := ac n t (mem_mono le_sup_left ht) (mem_span_smul.2 (exists_of_smul_eq_zero f₂ (x := C.d n (n - 1) t) (by
        rw [show a = a - k + k by omega, pow_add, mul_smul, dx, smul_zero])))
      obtain ⟨z, hz, z', rfl⟩ := mem_sup_smul hz₀
      obtain ⟨s, hs⟩ := mem_span_smul.1 e
      obtain ⟨s, hs⟩ : ∃ s, (p : Λ) • s = t - C.d (n + 1) n z := ⟨s + C.d (n + 1) n z', by rw [smul_add, hs, map_add, map_smul]; module⟩
      obtain ⟨s, hs', s', rfl⟩ := mem_sup_smul (mem_of_smul_mem flat (x := s) (hs ▸ sub_mem ht (map_mem _ hz)))
      rw [smul_add, smul_smul, nil, zero_smul, add_zero] at hs
      exact ⟨y + (p : Λ) ^ k • z, add_mem hy (Submodule.smul_mem _ _ hz), s, hs', by rw [pow_succ, mul_smul, hs, map_add, map_smul]; module⟩
  obtain ⟨y, hy, t, -, rfl⟩ := all _ le_rfl
  exact ⟨y, hy, by rw [pow_succ', nil, zero_smul, add_zero]⟩

theorem natCast_dvd_of_coeff {R M : Type} [CommRing R] [CommMonoid M] (n : ℕ) (l : MonoidAlgebra R M) (h : ∀ m, (n : R) ∣ l.coeff m) :
    (n : MonoidAlgebra R M) ∣ l := by
  rw [← MonoidAlgebra.sum_coeff_single l]
  refine Finset.dvd_sum fun m _ => ?_
  obtain ⟨c, hc⟩ := h m
  exact ⟨.single m c, by rw [hc, ← nsmul_eq_mul, ← nsmul_eq_mul, MonoidAlgebra.smul_single]⟩

theorem dvd_of_mul_eq_zero {M : Type} [CommMonoid M] {n : ℕ} (u v : ℕ) (hu : u ≠ 0) (e : n = u * v) (l : MonoidAlgebra (ZMod n) M)
    (h : u * l = 0) : (v : MonoidAlgebra (ZMod n) M) ∣ l := by
  refine natCast_dvd_of_coeff _ _ fun m => ?_
  have : u • l.coeff m = 0 := congrArg (·.coeff m) ((nsmul_eq_mul u l).trans h)
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (l.coeff m)
  rw [← hk] at this ⊢
  have : (n : ℤ) ∣ u * k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using this)
  rw [e, Nat.cast_mul, mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hu)] at this
  simpa using map_dvd (Int.castRingHom (ZMod n)) this

end Witt
open Witt
variable (p : ℕ) [hp : Fact p.Prime]

theorem torIdem_ker {a : ℕ} {M W : Type} [CommMonoid M] [CommRing W] (hM : Function.Bijective fun m : M => m ^ p)
    (φ : MonoidAlgebra (ZMod (p ^ a)) M →+* W) (hφ : Function.Surjective φ)
    (flat : ∀ x : W, p * x = 0 → (p : W) ^ (a - 1) ∣ x) (red : ∀ x : W, (p : W) ∣ x ^ p → (p : W) ∣ x) :
    TorIdem (RingHom.ker φ) ∧ IsIdempotentElem (RingHom.ker φ) := by
  have nil : (p : MonoidAlgebra (ZMod (p ^ a)) M) ^ a = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ a)) _), ZMod.natCast_self, map_zero]
  have mem (u l) : l ∈ RingHom.ker φ ⊔ Ideal.span {u} ↔ φ u ∣ φ l := by
    rw [sup_comm, ← Ideal.comap_map_of_surjective' φ hφ, Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  rcases a with _ | a
  · have := subsingleton_of_zero_eq_one (nil.symm.trans (pow_zero _))
    exact ⟨fun C _ _ n x _ _ => ⟨0, zero_mem _, (Module.subsingleton (MonoidAlgebra (ZMod (p ^ 0)) M) _).elim _ _⟩, Subsingleton.elim _ _⟩
  refine torIdem_of_perf (p := p) (a := a) (by rwa [← pow_succ']) (fun l h => ?_) (fun l h => ?_)
    ⟨?_, Ideal.mem_span_singleton_self _, fun x => ?_⟩ ?_ fun l h => ?_
  · simpa using dvd_of_mul_eq_zero p (p ^ a) hp.out.ne_zero (pow_succ' p a) l h
  · exact dvd_of_mul_eq_zero (p ^ a) p (NeZero.ne _) (pow_succ p a) l (by simpa using h)
  · simp only [Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt, Ideal.mem_span_singleton]
    rintro l ⟨c, h⟩
    have := charP_monoidAlgebra (p := p) M
    have := perfect_monoidAlgebra hM
    have z : MonoidAlgebra.mapRingHom M (ZMod.castHom (dvd_pow_self p a.succ_ne_zero) (ZMod p)) l = 0 := injective_frobenius _ p (by
      rw [map_zero, frobenius_def, ← map_pow, h, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul])
    refine natCast_dvd_of_coeff _ _ fun m => ?_
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (l.coeff m)
    have := congrArg (·.coeff m) z
    simp only [MonoidAlgebra.coeff_mapRingHom, ← hk, map_natCast] at this
    exact hk ▸ Nat.cast_dvd_cast ((ZMod.natCast_eq_zero_iff k p).1 this)
  · obtain ⟨y, z, rfl⟩ := root_monoidAlgebra ZMod.intCast_surjective hM.2 x
    exact ⟨y, Ideal.mem_span_singleton.2 ⟨z, by ring⟩⟩
  · simp only [Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt, mem, map_pow, map_natCast]
    exact fun l => red _
  · rw [mem, map_pow, map_natCast]
    exact flat _ (by simpa using h)

theorem torIdem_teichmuller (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] {a : ℕ} {W : Type} [CommRing W]
    (q : WittVector p κ →+* W) (hq : Function.Surjective q) (ker : ∀ x, q x = 0 ↔ (p : WittVector p κ) ^ a ∣ x)
    (φ : MonoidAlgebra (ZMod (p ^ a)) κˣ →+* W) (hφ : ∀ g, φ (.single g 1) = q (WittVector.teichmuller p (g : κ))) :
    Function.Surjective φ ∧ TorIdem (RingHom.ker φ) ∧ IsIdempotentElem (RingHom.ker φ) := by
  have surj : Function.Surjective φ := hq.forall.2 fun w => by
    obtain ⟨l, c, rfl⟩ := teichHom_dense a w
    rw [map_add, (ker _).2 (dvd_mul_right _ c), add_zero]
    show _ ∈ φ.range
    induction l using MonoidAlgebra.induction_on with
    | of g => exact ⟨.single g 1, by simp [hφ]⟩
    | add _ _ a b => simpa only [map_add] using add_mem a b
    | smul r _ a => simpa only [map_zsmul] using zsmul_mem a r
  refine ⟨surj, torIdem_ker p (perfect_units p κ) φ surj (hq.forall.2 fun w h => ?_) (hq.forall.2 fun w ⟨c, h⟩ => ?_)⟩
  all_goals rcases a with _ | a
  · simp
  · rw [← map_natCast q, ← map_mul, ker, pow_succ', mul_dvd_mul_iff_left (WittVector.p_nonzero p κ)] at h
    simpa using map_dvd q h
  · simp [(ker w).2 (by simp)]
  · obtain ⟨c, rfl⟩ := hq c
    have := (dvd_pow_self _ a.succ_ne_zero).trans ((ker (w ^ p - p * c)).1 (by simp [h]))
    simpa using map_dvd q ((WittVector.irreducible p).prime.dvd_of_dvd_pow ((dvd_sub_left (dvd_mul_right _ c)).1 this))

end ArtinAllFields.GammaSpaceModel
