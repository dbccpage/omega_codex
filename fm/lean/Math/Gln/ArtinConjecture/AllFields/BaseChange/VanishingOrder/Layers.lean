import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.GeneralArc
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
noncomputable section
namespace ArtinAllFields.BaseChange₃.Probe
open ArtinSoluble Iwasawa Fld PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ φ φ₀ : F.G → ℤ_[p]} {φ' ψ' : F'.G → ℤ_[p]} {n : ℕ}

theorem le_card_fibre (h : φ ∈ S.homs ℤ_[p]) (h0 : bar φ ≠ 0) (l : IsLayer φ n φ') {v : F.Prime} (hv : v ∈ S.primes) {j : ℕ} (hj : j ≤ n)
    (d : ∀ g : F.G, ↑g ∈ v.place.D → (p : ℤ_[p]) ^ j ∣ φ g) : p ^ j ≤ {u ∈ (S.above l.le).primes | F.prime u.place = v}.card := by
  choose γ hγ using (ZMod.ringHom_surjective (PadicInt.toZModPow j)).comp (surjective h h0)
  refine (ZMod.card (p ^ j)).ge.trans (Finset.card_le_card_of_injOn (fun i => F'.prime ((γ i).1 • v.place)) (fun i _ => ?_) fun a _ b _ e => ?_)
  · refine Finset.mem_filter.2 ⟨(Lev.prime_mem_primes _).2 ((S.smul_mem_iff (γ i).2).2 (S.mem_primes.1 hv)), ?_⟩
    rw [← F'.mover_smul, F.prime_smul (l.le (F'.mover_mem _)), F.prime_smul (γ i).2, F.prime_place]
  obtain ⟨g, hg, e⟩ := F'.prime_eq_iff.1 e
  lift g to F.G using l.le hg
  have := (d ((γ a)⁻¹ * g * γ b) (Place.mem_D.2 (by simp [mul_smul, e]))).sub ((pow_dvd_pow _ hj).trans ((l.mem_iff g).1 hg))
  refine (hγ a).symm.trans (.trans (.symm ?_) (hγ b))
  rw [Function.comp, Function.comp, ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  convert this using 1
  rw [h.1, h.1, hom_inv h]; ring

theorem IsArc.dvd_layer {x : S.Λ →+* _} (a : IsArc φ x) (l : IsLayer φ n φ') {x' : (S.above l.le).Λ →+* _} (a' : IsArc φ' x') :
    x' (S.above l.le).zeta ∣ x S.zeta := by
  have := charP (p := p)
  obtain ⟨-, -, g, u, i⟩ := l.spec a.hom a.onto
  have k (g) : x (norm S l.le (of _ ((S.above l.le).toCl g))) = pw (φ (Fld.res l.le g)) := by
    rw [← a.eq]; exact congrArg x ((push_of ..).trans (congrArg _ (C.map_toCl ..)))
  have z (f f' : ℤ_[p] →+* (ZMod p)⟦X⟧) (c) : f c = f' c := RingHom.congr_fun (padicHom_unique (p_eq (p := p) ▸ zero_mem _) f f') c
  have e : x.comp (norm S l.le) = (iterateFrobenius _ p n).comp x' := by
    refine ringHom_ext' (p := p) (IsLocalRing.maximalIdeal _) (p_eq (p := p) ▸ zero_mem _) ((toCl_surjective _ _).forall.2 fun g => ?_)
      (fun c => z ((x.comp (norm S l.le)).comp (algebraMap ℤ_[p] _)) (((iterateFrobenius _ p n).comp x').comp (algebraMap ℤ_[p] _)) c) ((toCl_surjective _ _).forall.2 fun g => ?_)
    · rw [RingHom.comp_apply, k]; exact Ideal.mem_of_dvd _ (X_dvd_pw_sub_one _) X_irreducible.1
    · rw [RingHom.comp_apply, k, RingHom.comp_apply, a'.eq, iterateFrobenius_def, ← pw_natCast_mul₂, Nat.cast_pow, l.eq]
  obtain ⟨c, hc⟩ := kida (S := S) l.le g u
  have d := map_dvd x hc
  rw [map_natCast, p_eq, zero_dvd_iff, map_sub, sub_eq_zero, ← RingHom.comp_apply, e, RingHom.comp_apply, iterateFrobenius_def, i, map_mul, map_pow] at d
  rw [← IsIntegrallyClosed.pow_dvd_pow_iff (pow_ne_zero n hp.1.ne_zero), d, (c.isUnit.map x).mul_left_dvd]

theorem isProbe_above_of_isLayer (h : HasBoundedZetaOrder S φ) (l : IsLayer φ n φ') : HasBoundedZetaOrder (S.above l.le) φ' := by
  obtain ⟨h1, h2, -⟩ := l.spec h.hom h.onto
  obtain ⟨x, a⟩ := exists_arc h.hom h.onto
  obtain ⟨x', a'⟩ := exists_arc h1 h2
  obtain ⟨k, hk, c⟩ := a.exists_orders h
  refine a'.hasBoundedZetaOrder_of_not_dvd (fun u => k (F.prime u.place) - n) (fun u _ g hg => ?_)
    fun d => c ((pow_dvd_pow _ (Nat.sub_le_sub_right ?_ 1)).trans (d.trans (a.dvd_layer l a')))
  · rcases le_total (k (F.prime u.place)) n with e | e
    · simp [Nat.sub_eq_zero_of_le e]
    rw [← mul_dvd_mul_iff_left (pow_ne_zero n (NeZero.ne (p : ℤ_[p]))), l.eq, ← pow_add, Nat.add_sub_cancel' e]
    exact hk _ _ hg
  rw [← Finset.sum_fiberwise_of_maps_to' (s := (S.above l.le).primes) (t := S.primes) (g := fun u => F.prime u.place)
    (fun u hu => S.prime_mem_primes.2 ((S.above l.le).mem_primes.1 hu)) fun v => p ^ (k v - n)]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [Finset.sum_const]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_card_fibre h.hom h.onto l hv (min_le_right (k v) n) fun g hg =>
    (pow_dvd_pow _ (by simp)).trans (hk _ g hg)))
  rw [← pow_add]; exact Nat.pow_le_pow_right hp.1.pos (by omega)

theorem l2_layer (h : Lines S ψ φ₀) (h2 : S.L2) (l : IsLayer ψ n ψ') : (S.above l.le).L2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : F' = F := le_antisymm l.le fun g hg => (l.mem_iff ⟨g, hg⟩).2 (by simp)
    exact h2
  have l' : IsLayer (ψ + (p : ℤ_[p]) ^ n • φ₀) n fun g => ψ' g + φ₀ (Fld.res l.le g) :=
    ⟨l.le, fun g => (l.mem_iff g).trans (dvd_add_left (dvd_mul_right _ _)).symm, fun g => by simp [mul_add, l.eq]⟩
  refine l2_of_isProbe_of_not_van (isProbe_above_of_isLayer (isProbe_add_pow_smul_of_lines h hn) l') fun w hw c => ?_
  have k (g : F.G) (hg : ↑g ∈ w.D) (a) (e : ψ g = p ^ n * a) : PadicInt.toZMod (a + φ₀ g) = 0 := by
    have m := (l.mem_iff g).2 ⟨a, e⟩
    rw [← mul_left_cancel₀ (pow_ne_zero n (NeZero.ne (p : ℤ_[p]))) ((l.eq ⟨g, m⟩).trans e)]
    exact c ⟨g, m⟩ hg
  obtain ⟨a, b⟩ := h.split w hw fun g hg => by
    simpa [hom_pow h.hom₀, hn.ne', bar] using k (g ^ p ^ n) (w.D.pow_mem hg _) (ψ g) (by simp [hom_pow h.hom])
  exact b fun g hg => by simpa [bar] using k g hg 0 (by simp [a g hg])
end ArtinAllFields.BaseChange₃.Probe
