import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Arc
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.SelmerBound
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.BaseChange₃.Probe
open ArtinSoluble Iwasawa Fld PowerSeries Expansion
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {ψ φ φ₀ : F.G → ℤ_[p]} {n : ℕ}
  {t : F.G → ZMod p} {k : S.primes → ℕ} {l : S.primes → F.G → ZMod p}

theorem nonempty_arc (m : ℕ) (χ : F.G →* (ZMod p)⟦X⟧) (cont : IsCont (ZMod p)⟦X⟧ χ) (unr : ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → χ g = 1)
    (h1 : ∀ g, Lead 1 (χ g - 1) (t g)) (h2 : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → Lead (k v + 1) (χ g - 1) (l v g)) :
    Nonempty (Arc (m := m) (Q.mk.toMonoidHom.comp χ) t k l) := by
  have z (H : Subgroup (𝔾 p)) (e : ℕ) (c : F.G → (ZMod p)⟦X⟧) (h : ∀ g : F.G, ↑g ∈ H → χ g - 1 = X ^ e * c g) :
      (fun g => (Q.mk (c g) : Q p m)) ∈ DiscreteCohomology.Z1 (rep (Q.mk.toMonoidHom.comp χ)) H := by
    refine mem_rankOneForms_of_cocycle (fun a b ha hb => ?_) ((isCont_self_iff.1 cont (e + (m + 1)) 1).mono fun g d hg => Q.mk_eq_zero.2 ?_)
    · have : c (a * b) = c a + χ a * c b := mul_left_cancel₀ (pow_ne_zero e X_ne_zero) (by
        linear_combination h a ha + χ a * h b hb - h (a * b) (H.mul_mem ha hb) + map_mul χ a b)
      simp [this]
    · rwa [maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_one, h g hg, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero e X_ne_zero)] at d
  choose c c1 c2 using h1
  choose! d d1 d2 using h2
  refine ⟨_, _, ⟨z _ 1 c fun g _ => c1 g, fun w hw g hg => ?_⟩, fun v => z _ _ _ (d1 v), fun g => ?_, c2, fun v g hg => ?_, d2⟩
  · have : c g = 0 := by simpa [unr w hw g hg, X_ne_zero] using c1 g
    simp [this]
  · simp [sub_eq_iff_eq_add'.1 (c1 g), Q.s]
  · have : c g = X ^ k v * d v g := mul_left_cancel₀ X_ne_zero (by linear_combination d1 v g hg - c1 g)
    simp [this, Q.s]

theorem Rigid.not_dvd (r : Rigid t l) (x : S.Λ →+* (ZMod p)⟦X⟧) (h1 : ∀ g, Lead 1 (x (of _ (S.toCl g)) - 1) (t g))
    (h2 : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → Lead (k v + 1) (x (of _ (S.toCl g)) - 1) (l v g)) :
    ¬ X ^ (∑ v, (k v + 1) - 1) ∣ x S.zeta := by
  obtain ⟨χ, e⟩ : ∃ χ : F.G →* (ZMod p)⟦X⟧, ∀ g, x (of _ (S.toCl g)) = χ g := ⟨x.toMonoidHom.comp ((of ℤ_[p]).comp S.toCl.toMonoidHom), fun _ => rfl⟩
  simp only [e] at h1 h2
  have := IsLocalHom.of_surjective (constantCoeff.comp x) (ZMod.ringHom_surjective _)
  have loc := isLocalHom_of_comp x constantCoeff
  have : CA.IsCNL ℤ_[p] := {}
  have : CA.IsCNL (ZMod p)⟦X⟧ := {}
  have cont : IsCont (ZMod p)⟦X⟧ χ := (((C.isRep_universalChar ℤ_[p] (K := F.K) S.isLevel).cont () ()).localHom x).congr fun g => by simp [e]
  have unr (w) (hw : w ∉ S) (g : F.G) (hg : ↑g ∈ w.I) : χ g = 1 := by rw [← e, toCl_inertia (S := S.set) hw hg]; simp
  have mi (g) : χ g * χ g⁻¹ = 1 := by rw [← map_mul]; simp
  have inv {n g c} (h : Lead n (χ g - 1) c) : Lead n (χ g⁻¹ - 1) (-c) := by
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨d, hd, -⟩ := h1 g⁻¹
    exact ⟨-b * χ g⁻¹, by linear_combination mi g - χ g⁻¹ * hb, by simp [sub_eq_iff_eq_add.1 hd]⟩
  obtain ⟨m, hm⟩ : ∃ m, ∑ v, (k v + 1) = m := ⟨_, rfl⟩
  obtain ⟨A⟩ := nonempty_arc m χ cont unr h1 h2
  obtain ⟨A'⟩ := nonempty_arc (t := -t) (k := k) (l := -l) m ⟨⟨fun g => χ g⁻¹, by simp⟩, by simp [mul_comm]⟩ (cont.comp continuous_inv)
    (fun w hw g hg => unr w hw g⁻¹ (w.I.inv_mem hg)) (fun g => inv (h1 g)) fun v g hg => inv (h2 v g hg)
  have le := A.finrank_le A' r (isPairing Q.p_eq fun g => (map_mul Q.mk _ _).symm.trans ((congrArg _ (mi g)).trans (map_one _)))
    fun v => hm ▸ Finset.single_le_sum (f := fun v => k v + 1) (by simp) (Finset.mem_univ v)
  obtain ⟨hρ, eq⟩ := C.selIdeal_eq (R := Q p m) F.le S.isLevel x loc (ρ := MatRep.ofChar (Q.mk.toMonoidHom.comp χ).toHomUnits)
    fun g => by simp [e, Q.mk]
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square (IsBalanced.xi F.le S.isLevel)
  rw [hm] at le ⊢
  have d1 : D.det ∣ Q.s ^ (m - 2) := det_dvd_pow (k := ZMod p) ⟨_, Q.s_pow⟩ D
    (((P.equiv (Q p m)).restrictScalars (ZMod p)).finrank_eq.trans_le (Nat.le_sub_of_add_le le))
  have d2 : Q.mk (x S.zeta) ∣ D.det := Ideal.span_singleton_le_span_singleton.1 (P.symbolIdeal_eq.symm.trans eq).le
  intro c
  have := mul_dvd_mul_right (((map_dvd Q.mk c).trans d2).trans d1) (Q.s ^ 2)
  rw [map_pow, ← Q.s, ← pow_add, ← pow_add, show m - 1 + 2 = m + 1 by omega, show m - 2 + 2 = m by omega, Q.s_pow] at this
  exact Q.pow_ne (zero_dvd_iff.1 this)

open Classical in
theorem not_dvd_of_lines (h : Lines S ψ φ₀) (x : S.Λ →+* (ZMod p)⟦X⟧) (hn : n ≠ 0) (h1 : ∀ g, Lead 1 (x (of _ (S.toCl g)) - 1) (bar ψ g))
    (h2 : ∀ g, ψ g = 0 → Lead n (x (of _ (S.toCl g)) - 1) (bar φ₀ g)) :
    ¬ X ^ (∑ v ∈ S.primes, (if Van (bar ψ) v.place then n else 1) - 1) ∣ x S.zeta := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have sp (v : S.primes) := h.split _ (S.mem_primes.1 v.2)
  have va (w) : Van (bar ψ) (F.prime w).place ↔ Van (bar ψ) w := ⟨van_smul (bar_mem h.hom) (by simp), van_smul (bar_mem h.hom) (by simp)⟩
  have r : Rigid (bar ψ) fun v : S.primes => if Van (bar ψ) v.1.place then bar φ₀ else bar ψ :=
    ⟨fun v => by split_ifs with c; exacts [(sp v c).2, c], fun a ha o => h.line a ha
      (fun w hw c => onLine_of_place ha (bar_mem h.hom₀) hw (by simpa [va, c] using o ⟨_, S.prime_mem_primes.2 hw⟩))
      fun w hw c => onLine_of_place ha (bar_mem h.hom) hw (by simpa [va, c] using o ⟨_, S.prime_mem_primes.2 hw⟩)⟩
  have := r.not_dvd (k := fun v => if Van (bar ψ) v.1.place then n else 0) x h1 fun v g hg => by
    split_ifs with c; exacts [h2 g ((sp v c).1 g hg), h1 g]
  rw [← Finset.sum_coe_sort]
  simpa only [ite_add] using this

theorem isProbe_add_pow_smul_of_lines (h : Lines S ψ φ₀) (hn : 0 < n) : HasBoundedZetaOrder S (ψ + (p : ℤ_[p]) ^ n • φ₀) := by
  classical
  have e : bar (ψ + (p : ℤ_[p]) ^ n • φ₀) = bar ψ := by ext g; simp [bar, hn.ne']
  obtain ⟨x, a⟩ := exists_arc (add_mem h.hom (Submodule.smul_mem _ ((p : ℤ_[p]) ^ n) h.hom₀)) (e ▸ Function.ne_iff.2 (h.moves.imp fun _ h => h.2))
  refine a.hasBoundedZetaOrder_of_not_dvd (fun v => if Van (bar ψ) v.place then n else 0) (fun v hv g hg => ?_) ?_
  · split_ifs with c
    · simp [(h.split _ (S.mem_primes.1 hv) c).1 g hg]
    · simp
  · simp only [pow_ite, pow_zero]
    exact not_dvd_of_lines h x (pow_ne_zero n hp.1.ne_zero) (fun g => by rw [a.eq, ← e]; exact lead_pw_sub_one _)
      fun g hg => by simpa [a.eq, hg, bar] using lead_pw_pow_mul_sub_one n (φ₀ g)

theorem l2_of_isProbe_of_not_van (h : HasBoundedZetaOrder S φ) (h1 : ∀ w ∈ S, ¬ Van (bar φ) w) : S.L2 := by
  obtain ⟨x, a⟩ := exists_arc h.hom h.onto
  obtain ⟨k, hk, c⟩ := a.exists_orders h
  refine l2_of_not_dvd x (t := X) p_eq (fun g hg => by simp [a.eq, hom_tors h.hom hg]) (fun g => a.eq g ▸ X_dvd_pw_sub_one _) ?_
  have z (v) (hv : v ∈ S.primes) : k v = 0 := by_contra fun e => h1 _ (S.mem_primes.1 hv) fun g hg =>
    toZMod_eq_zero.2 ((dvd_pow_self _ e).trans (by simpa using hk _ g hg))
  rwa [Finset.sum_congr rfl (g := fun _ => 1) fun v hv => by simp [z v hv], ← Finset.card_eq_sum_ones] at c

theorem l2_of_lines (h : Lines S ψ φ₀)
    (hJ : ∀ 𝔭, IsPlain S 𝔭 → MemAt 𝔭 (Ideal.span {(p : S.Λ)} ⊔ tors ℤ_[p] S.LevelClassGroup ⊔ S.J ℤ_[p]) S.zeta) : S.L2 := by
  classical
  have p0 : (p : (ZMod p)⟦X⟧⟦X⟧) = 0 := by rw [← map_natCast PowerSeries.C, p_eq, map_zero]
  obtain ⟨β, βX⟩ : ∃ β : (ZMod p)⟦X⟧ →+* (ZMod p)⟦X⟧⟦X⟧, β X = .C X * X := ⟨(rescale X).comp (PowerSeries.map PowerSeries.C), by simp⟩
  obtain ⟨θ, θC, θX⟩ : ∃ θ : (ZMod p)⟦X⟧⟦X⟧ →+* (ZMod p)⟦X⟧, (∀ a, θ (.C a) = a) ∧ θ X = X := by
    obtain ⟨f, hf⟩ := Adic.exists_eval (A := (ZMod p)⟦X⟧) (IsLocalRing.maximalIdeal (ZMod p)⟦X⟧) (fun _ : Unit => X) fun _ => X_irreducible.1
    exact ⟨f, fun a => @AlgHom.commutes _ _ _ _ _ _ (_) _ f a, hf ()⟩
  have d1 (b : ℤ_[p]) : PowerSeries.C X * X ∣ β (pw b) - 1 := by simpa only [βX, map_sub, map_one] using map_dvd β (X_dvd_pw_sub_one b)
  have d2 (a b : ℤ_[p]) : PowerSeries.C X ∣ PowerSeries.C (pw a) * β (pw b) - 1 := by
    convert ((map_dvd PowerSeries.C (X_dvd_pw_sub_one a)).mul_right (β (pw b))).add (dvd_of_mul_right_dvd (d1 b)) using 1
    rw [map_sub, map_one]; ring
  obtain ⟨y, e⟩ : ∃ y : S.Λ →+* (ZMod p)⟦X⟧⟦X⟧, ∀ g, y (of _ (S.toCl g)) = .C (pw (ψ g)) * β (pw (φ₀ g)) := by
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h.hom
    obtain ⟨f₀, hf₀⟩ := S.mem_homs_iff.1 h.hom₀
    obtain ⟨y, -, hy⟩ := exists_ringHom (G := S.LevelClassGroup) (PowerSeries.C.comp (PowerSeries.C.comp (PadicInt.toZMod (p := p))))
      (IsLocalRing.maximalIdeal (ZMod p)⟦X⟧⟦X⟧) (p0 ▸ zero_mem _)
      (PowerSeries.C.toMonoidHom.comp (pw.toMonoidHom.comp f) * β.toMonoidHom.comp (pw.toMonoidHom.comp f₀))
      fun c => Ideal.mem_of_dvd _ (d2 (f c).toAdd (f₀ c).toAdd) (by simp [isUnit_iff_constantCoeff])
    exact ⟨y, fun g => by rw [hy, hf, hf₀]; rfl⟩
  have tor (g) (hg : IsOfFinOrder (S.toCl g)) : y (of _ (S.toCl g)) = 1 := by simp [e, hom_tors h.hom hg, hom_tors h.hom₀ hg]
  obtain ⟨s, s1, s2⟩ := hJ (RingHom.ker (constantCoeff.comp y)) ⟨RingHom.ker_isPrime _, (map_natCast _ p).trans p_eq, h.moves.imp fun g hg => ⟨hg.1, by
    obtain ⟨c, hc⟩ := d1 (φ₀ g)
    simpa [e, sub_eq_iff_eq_add.1 hc] using ne_zero_of_dvd_ne_zero (pow_ne_zero 1 X_ne_zero) (lead_dvd (lead_pw_sub_one (ψ g)) hg.2)⟩⟩
  have dv := sup_le (tors_le y p0 tor _) (J_le y (t := X) (e := fun v => if Van (bar ψ) v.place then 1 else 0) fun v hv g hg => by
    split_ifs with c
    · simpa [e, (h.split _ (S.mem_primes.1 hv) c).1 g hg] using dvd_of_mul_left_dvd (d1 (φ₀ g))
    · simp) s2
  refine l2_of_not_dvd y (t := .C X) p0 tor (fun g => e g ▸ d2 _ _) fun ⟨w, hw⟩ => ?_
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul, hw, ← mul_assoc] at dv
  obtain ⟨z, rfl⟩ := X_prime.pow_dvd_of_dvd_mul_left _ (by simpa [X_dvd_iff, X_ne_zero] using s1) dv
  have l2 (b : ℤ_[p]) : Lead 2 (θ (β (pw b)) - 1) (PadicInt.toZMod b) := by
    obtain ⟨c, c1, c2⟩ := lead_pw_sub_one b
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (PadicInt.toZMod b)
    obtain ⟨d, hd⟩ : X ∣ c - (n : (ZMod p)⟦X⟧) := X_dvd_iff.2 (by simp [c2, hn])
    exact ⟨θ (β c), by simp [sub_eq_iff_eq_add.1 c1, βX, θC, θX, sq], by simp [sub_eq_iff_eq_add.1 hd, βX, θX, hn]⟩
  refine not_dvd_of_lines h (θ.comp y) two_ne_zero (fun g => ?_) (fun g hg => by simpa [e, hg, bar] using l2 (φ₀ g)) ?_
  · obtain ⟨c, c1, c2⟩ := lead_pw_sub_one (ψ g)
    obtain ⟨d, hd, -⟩ := l2 (φ₀ g)
    exact ⟨c + X * pw (ψ g) * d, by rw [RingHom.comp_apply, e, map_mul, θC]; linear_combination c1 + pw (ψ g) * hd, by simp [c2, bar]⟩
  · rw [RingHom.comp_apply, hw, map_mul, map_mul, map_pow, map_pow, θC, θX, ← mul_assoc, ← pow_add]
    refine (pow_dvd_pow _ ?_).mul_right _
    have : ∑ v ∈ S.primes, (if Van (bar ψ) v.place then 2 else 1) = S.primes.card + ∑ v ∈ S.primes, (if Van (bar ψ) v.place then 1 else 0) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]; simp only [add_ite]
    omega
end ArtinAllFields.BaseChange₃.Probe
