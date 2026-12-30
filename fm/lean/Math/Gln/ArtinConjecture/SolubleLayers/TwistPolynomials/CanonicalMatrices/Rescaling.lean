import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinSoluble.G.Can.KuriharaRescaling
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime]

def IsPow (H : Subgroup (𝔾 p)) (τ τ' : 𝔾 p) (a : ℤ_[p]) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ k ∈ H, (p : ℤ_[p]) ^ n ∣ a - m ∧ τ' = τ ^ m * k ^ p ^ n

theorem isPow_tame {w : Place p} (hw : w.IsMoving) {τ τ' : 𝔾 p} (h : τ ∈ w.I) (h' : τ' ∈ w.I) (one : w.tame τ = 1)
    (ε : ∀ x ∈ w.I, eps p x = 1) : IsPow w.I τ τ' (w.tame τ') := fun n => by
  have mul : ∀ x ∈ w.I, ∀ y, w.tame (x * y) = w.tame x + w.tame y := fun x hx y => by simp [w.tame_mul, ε x hx]
  have pow : ∀ x ∈ w.I, ∀ m : ℕ, w.tame (x ^ m) = m * w.tame x := fun x hx m => by
    induction m with
    | zero => simpa using mul 1 (one_mem _) 1
    | succ m ih => rw [pow_succ', mul x hx, ih]; push_cast; ring
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (w.tame τ'))
  obtain ⟨k, hk, e⟩ : b ∈ w.tame '' w.I := PadicInt.denseRange_natCast.induction_on b
    (w.isClosed_I.isCompact.image w.continuous_tame).isClosed fun m => ⟨τ ^ m, pow_mem h m, by rw [pow τ h, one, mul_one]⟩
  refine ⟨_, k, hk, ⟨b, hb⟩, hw.tame_injOn h' (mul_mem (pow_mem h _) (pow_mem hk _)) ?_⟩
  rw [mul _ (pow_mem h _), pow τ h, pow k hk, one, e]; push_cast; linear_combination hb

theorem sq_dvd {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) {x y a : R}
    (h : ∀ n : ℕ, ∃ (m : ℕ) (k : R), k - 1 ∈ maximalIdeal R ∧ (p : R) ^ n ∣ a - m ∧ y = x ^ m * k ^ p ^ n) :
    ∃ c, y - 1 = (x - 1) * (a + (x - 1) * c) := by
  suffices (x - 1) ^ 2 ∣ y - 1 - a * (x - 1) from this.imp fun c e => by linear_combination e
  rw [← Ideal.Quotient.eq_zero_iff_dvd, ← Submodule.mem_bot R,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
  intro n
  obtain ⟨m, k, hk, hm, rfl⟩ := h n
  have mem : x ^ m * (k ^ p ^ n - 1) - (x - 1) * (a - m) ∈ maximalIdeal R ^ n :=
    sub_mem (Ideal.mul_mem_left _ _ (pow_pow_sub_one_mem hp hk n))
      (Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ hm (Ideal.pow_mem_pow hp n)))
  convert Submodule.smul_mem_smul mem (Submodule.mem_top (x := (1 : R ⧸ Ideal.span {(x - 1) ^ 2}))) using 1
  rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  convert sq_dvd_add_pow_sub_sub (x - 1) 1 m using 1
  simp only [add_sub_cancel, one_pow]; ring

theorem rescale {K : LimitField p} {A B ι : Type} [CommRing A] [CA.IsCNL A] [Algebra ℤ_[p] A] [CommRing B] [Fintype ι]
    [DecidableEq ι] (hp : (p : A) ∈ maximalIdeal A) {θ : System K.toSubgroup A} {S : Set (Place p)} {Q : ι → Marked p}
    {τ : ι → 𝔾 p} {a : ι → ℤ_[p]} {f : Iwasawa A (Cl K.toSubgroup S) →+* B} {Dn}
    (h : θ.IsKurihara S (fun i => ⟨(Q i).w, τ i, (Q i).φ⟩) f Dn) (pow : ∀ i, IsPow K (Q i).τ (τ i) (a i))
    (mem : ∀ i, (Q i).τ ∈ K) (one : ∀ i, cl K S (Q i).τ = 1) :
    θ.IsKurihara S Q f fun J => (∏ i ∈ J, f (algebraMap A _ (algebraMap _ A (a i)))) * Dn J := by
  intro T k hT hQ
  have := System.zpFinite hT
  have := PComplete.of_mem _ hp
  choose c hc using fun i => sq_dvd (p := p) (R := Iwasawa A (Cl K.toSubgroup T))
    (fun u : IsUnit _ => hp (by simpa using u.map (aug _ _))) (x := of A (cl K T (Q i).τ)) (y := of A (cl K T (τ i)))
    (a := algebraMap A _ (algebraMap _ A (a i))) fun n => by
      obtain ⟨m, g, hg, d, e⟩ := pow i n
      refine ⟨m, of A (toCl _ T ⟨g, hg⟩), fun u : IsUnit _ => by simpa using u.map (aug _ _), ?_, ?_⟩
      · simpa only [map_pow, map_sub, map_natCast] using
          map_dvd (algebraMap A (Iwasawa A (Cl K.toSubgroup T))) (map_dvd (algebraMap _ A) d)
      · rw [e, cl_of_mem (mem i), cl_of_mem (mul_mem (pow_mem (mem i) m) (pow_mem hg _))]
        simp only [← map_pow, ← map_mul]; rfl
  have e := h T k hT hQ
  simp only [hc] at e
  obtain ⟨s, d, u, e, hd⟩ := e
  refine ⟨s, fun J => d J * ∏ i ∈ J, (algebraMap A _ (algebraMap _ A (a i)) + (of A (cl K T (Q i).τ) - 1) * c i), u,
    e.trans (Finset.sum_congr rfl fun J _ => ?_), fun J => ?_⟩
  · simp only [Expansion.mono, Finset.prod_mul_distrib]; ring
  · have z : ∀ i, System.lower K.toSubgroup A k (of A (cl K T (Q i).τ)) = 1 := fun i => by
      rw [System.lower_of, one, MonoidHom.map_one]
    rw [RingHom.map_mul, hd, map_prod]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add (System.lower K.toSubgroup A k),
      map_mul (System.lower K.toSubgroup A k), map_sub, map_one, z, sub_self, zero_mul, add_zero, AlgHom.commutes, System.cofactor]
    ring

end ArtinSoluble.G.Can.KuriharaRescaling
