import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
noncomputable section
namespace ArtinSoluble.G.MkFrame
open R
variable {p : ℕ}

theorem equivariant {β : Type} [Nonempty β] (H : Subgroup (𝔾 p)) (act : 𝔾 p → β → β) (hm : ∀ g h b, act (g * h) b = act g (act h b))
    (P : Place p → β → Prop) (hP : ∀ g ∈ H, ∀ w b, P w b → P (g • w) (act g b)) : ∃ F : Place p → β, ∀ v b, P v b →
      (∀ g ∈ H, g ∈ v.D → act g b = b) → ∀ w ∈ v.prime H, P w (F w) ∧ ∀ g ∈ H, F (g • w) = act g (F w) := by
  have one : ∀ s : Set (Place p), (∃ v b, P v b ∧ (∀ g ∈ H, g ∈ v.D → act g b = b) ∧ v.prime H = s) →
      ∃ F : Place p → β, ∀ w ∈ s, P w (F w) ∧ ∀ g ∈ H, F (g • w) = act g (F w) := by
    rintro _ ⟨v, b, h1, h2, rfl⟩
    choose! k k1 k2 using fun w (h : w ∈ v.prime H) => show ∃ g ∈ H, g • v = w from h
    have key : ∀ g ∈ H, act (k (g • v)) b = act g b := fun g hg => by
      have m : g • v ∈ v.prime H := ⟨g, hg, rfl⟩
      rw [← mul_inv_cancel_left g (k _), hm, h2 _ (mul_mem (inv_mem hg) (k1 _ m)) (Place.mem_D.2 (by rw [mul_smul, k2 _ m, inv_smul_smul]))]
    refine ⟨fun w => act (k w) b, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only [key a ha]
    exact ⟨hP a ha _ _ h1, fun g hg => by rw [← mul_smul, key _ (mul_mem hg ha), hm]⟩
  choose! F hF using one
  refine ⟨fun w => F (w.prime H) w, fun v b h1 h2 w hw => ?_⟩
  obtain ⟨a, e⟩ := hF _ ⟨v, b, h1, h2, (Place.prime_eq_of_mem hw).symm⟩ w (w.mem_prime_self H)
  exact ⟨a, fun g hg => by dsimp only; rw [Place.prime_eq_of_mem (v := g • w) ⟨g, hg, rfl⟩, e g hg]⟩

variable [hp : Fact p.Prime] (D : Setting p)

open Classical in
def actτ (g t : 𝔾 p) : 𝔾 p := g * (if g ∈ D.E.E then t else t⁻¹) * g⁻¹

theorem actτ_mul (g h t) : actτ D (g * h) t = actτ D g (actτ D h t) := by
  have e : g * h ∈ D.E.E ↔ (g ∈ D.E.E ↔ h ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
  by_cases a : g ∈ D.E.E <;> by_cases b : h ∈ D.E.E <;> simp [actτ, e, a, b, mul_assoc]

theorem actτ_K {g} (hg : g ∈ D.K) (t) : actτ D g t = g * t * g⁻¹ := by rw [actτ, if_pos (D.K_le_E hg)]

theorem exists_fixed {w : Place p} (h : Line D w) : ∃ (v : Place p) (τ φ : 𝔾 p), w ∈ v.prime D.Kc ∧ v.IsMoving ∧ τ ∈ v.I ∧ v.tame τ = 1 ∧
    v.IsFrob D.K φ ∧ ∀ g ∈ D.Kc, g ∈ v.D → actτ D g τ = τ ∧ g * φ * g⁻¹ = φ := by
  have key : ∀ {v : Place p} {τ φ g}, v.IsDeep D.K → τ ∈ v.I → v.IsFrob D.K φ → g ∈ D.K → g ∈ v.D → actτ D g τ = τ ∧ g * φ * g⁻¹ = φ :=
    fun {v _ _ _} d t f a b => ⟨(actτ_K D a _).trans (d.commute ⟨b, a⟩ ⟨v.I_le_D t, D.K_fixed _ (d.1.toAbsoluteGalois_eq_one_of_mem_inertia t)⟩).mul_inv_cancel,
      (d.commute ⟨b, a⟩ ⟨f.mem_D, f.mem⟩).mul_inv_cancel⟩
  rcases h.kind with ⟨q, k, hk, e⟩ | ⟨hg, φ, hφ, -⟩
  · have key := fun g => key (g := g) q.isDeep.deep q.isDeep.isTau.1.1 q.isDeep.isFrob
    refine ⟨q.w, q.τ, q.φ, ⟨k, D.setting_le_conjugationFixedField hk, e⟩, q.isDeep.moving, q.isDeep.isTau.1.1, q.tame_τ, q.isDeep.isFrob, fun g hg hD => ?_⟩
    refine (D.mem_Kc.1 hg).elim (key g · hD) fun hK => ?_
    obtain ⟨n, hn, e⟩ := Red.exists_c_smul q
    obtain ⟨g, rfl⟩ := mul_left_surjective (n * D.c) g
    obtain ⟨e1, e2, e3⟩ := Marked.ext_iff.1 e
    obtain ⟨a, b⟩ := key g (by simpa [mul_assoc] using mul_mem (D.conj_mem_K (inv_mem D.c_mem_F) (D.N_le_K (inv_mem hn))) hK)
      ((q.w.D.mul_mem_cancel_left (Place.mem_D.2 e1)).1 hD)
    constructor
    · rw [actτ_mul, a, actτ, if_neg fun h : n * D.c ∈ D.E.E =>
        D.c_notMem_E ((D.E.E.toSubgroup.mul_mem_cancel_left (D.K_le_E (D.N_le_K hn))).1 h), ← conj_inv, inv_eq_iff_eq_inv]
      exact e2
    · calc _ = n * D.c * (g * q.φ * g⁻¹) * (n * D.c)⁻¹ := by group
        _ = _ := by rw [b]; exact e3
  · obtain ⟨τ, t1, t2⟩ := Place.tame_surjOn hg.1 1
    exact ⟨w, τ, φ, w.mem_prime_self _, h.deep.1, t1, t2, hφ, fun g a b => key h.deep t1 hφ (hg.split ⟨b, a⟩) b⟩

theorem exists_τ : ∃ τ : Place p → 𝔾 p, ∀ w, Line D w → w.IsTau D.K (τ w) ∧ PadicInt.toZMod (w.tame (τ w)) = 1 ∧
    ∀ g ∈ D.Kc, τ (g • w) = actτ D g (τ w) := by
  let P (w : Place p) (t : 𝔾 p) := t ∈ w.I ∧ eps p t = 1 ∧ PadicInt.toZMod (w.tame t) = 1
  have hK : ∀ g ∈ D.K, ∀ w t, P w t → P (g • w) (actτ D g t) := fun g hg w t ⟨a, b, c⟩ => by
    simp [P, actτ_K D hg, a, b, c, w.tame_conj g b, D.eps_K g hg]
  have hc : ∀ w t, P w t → P (D.c • w) (actτ D D.c t) := fun w t ⟨a, b, c⟩ => by
    have h0 : w.tame 1 = 0 := by simpa using w.tame_mul 1 1
    have h1 : w.tame t⁻¹ = -w.tame t := eq_neg_of_add_eq_zero_right (by simpa [b, h0] using (w.tame_mul t t⁻¹).symm)
    simp [P, actτ, D.c_notMem_E, a, b, c, w.tame_conj (x := t⁻¹) D.c (by simp [b]), h1]
  obtain ⟨F, hF⟩ := equivariant D.Kc (actτ D) (actτ_mul D) P fun g hg w t h => (D.mem_Kc.1 hg).elim (hK g · w t h) fun k => by
    simpa only [← actτ_mul, ← mul_smul, mul_inv_cancel_left] using hc _ _ (hK _ k w t h)
  refine ⟨F, fun w h => ?_⟩
  obtain ⟨v, τ, φ, h1, h2, h3, h4, -, h5⟩ := exists_fixed D h
  obtain ⟨⟨a, -, b⟩, c⟩ := hF v τ ⟨h3, Place.eps_eq_one_of_mem_I h2.not_mem_pPlaces h3, by simp [h4]⟩ (fun g a b => (h5 g a b).1) w h1
  refine ⟨⟨⟨a, D.K_fixed _ (h.deep.1.toAbsoluteGalois_eq_one_of_mem_inertia a)⟩, fun _ _ => IsUnit.dvd ?_⟩, b, c⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, b]; exact one_ne_zero

theorem line_of_probe (q : D.Probe) : Line D q.w := ⟨q.isDeep.deep, fun h => q.not_good (D.R_good h), .inl ⟨q, q.w.mem_prime_self _⟩⟩

theorem frob_conj {w : Place p} {g φ} (hg : g ∈ D.F) (h : w.IsFrob D.K φ) : (g • w).IsFrob D.K (g * φ * g⁻¹) :=
  h.conj fun x => ⟨fun k => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) k, D.conj_mem_K hg⟩

theorem exists_φ : ∃ φ : Place p → 𝔾 p, (∀ w, Line D w → w.IsFrob D.K (φ w) ∧ ∀ g ∈ D.Kc, φ (g • w) = g * φ w * g⁻¹) ∧
    ∀ q : D.Probe, φ q.w = q.φ := by
  obtain ⟨F, hF⟩ := equivariant D.Kc (fun g t : 𝔾 p => g * t * g⁻¹) (fun _ _ _ => by group) (fun w t => w.IsFrob D.K t)
    fun g hg w t => frob_conj D (D.basicData_Kc_le_F hg)
  have H : ∀ w, Line D w → w.IsFrob D.K (F w) ∧ ∀ g ∈ D.Kc, F (g • w) = g * F w * g⁻¹ := fun w h => by
    obtain ⟨v, τ, φ, h1, -, -, -, h4, h5⟩ := exists_fixed D h
    exact hF v φ h4 (fun g a b => (h5 g a b).2) w h1
  refine ⟨F, H, fun q => inv_mul_eq_one.1 ?_⟩
  obtain ⟨a, b⟩ := H _ (line_of_probe D q)
  obtain ⟨n, hn, e⟩ := Red.exists_c_smul q
  obtain ⟨e1, -, e3⟩ := Marked.ext_iff.1 e
  simp only [Marked.smul_w, Marked.smul_φ] at e1 e3
  have hI : (F q.w)⁻¹ * q.φ ∈ q.w.I := (a.isFrob_iff.1 q.isDeep.isFrob).1
  have := q.w.tame_conj (n * D.c) (Place.eps_eq_one_of_mem_I q.notMem_pPlaces hI)
  rw [← conj_mul, ← conj_inv, ← b _ (mul_mem (D.setting_le_conjugationFixedField (D.N_le_K hn)) D.conjugation_mem_conjugationFixedField), e1, e3, map_mul, D.eps_N hn, D.eps_c] at this
  have h0 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  exact q.isDeep.moving.tame_injOn hI (one_mem _) ((self_eq_neg.1 (this.trans (by simp))).trans h0.symm)

theorem exists_log : ∃ (k : ℕ) (ℓ : 𝔾 p → ZMod p), (∀ g ∈ D.K, ∀ h ∈ D.K, ℓ (g * h) = ℓ g + ℓ h) ∧
    (∀ g ∈ D.K, (p : ℤ_[p]) ^ k ∣ eps p g - 1 ∧ (ℓ g = 0 ↔ (p : ℤ_[p]) ^ (k + 1) ∣ eps p g - 1)) ∧ ∃ g ∈ D.K1, ℓ g = 1 := by
  obtain ⟨k, hk, x, hx, ne⟩ : ∃ k : ℕ, (∀ g ∈ D.K, (p : ℤ_[p]) ^ k ∣ eps p g - 1) ∧ ∃ g ∈ D.K, ¬ (p : ℤ_[p]) ^ (k + 1) ∣ eps p g - 1 := by
    by_contra! h
    have all : ∀ k : ℕ, ∀ g ∈ D.K, (p : ℤ_[p]) ^ k ∣ eps p g - 1 := Nat.rec (by simp) h
    obtain ⟨y, hy⟩ := eps_surjective (TorusCoord.isUnit_two D.p_ne_two).unit
    obtain ⟨n, hn, -, hU⟩ := D.K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero y
    have : (eps p (y ^ n) : ℤ_[p]) = 1 := PadicInt.ext_of_toZModPow.1 fun k => by
      rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact all k _ hU
    rw [map_pow, hy, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at this
    exact (Nat.one_lt_two_pow hn.ne').ne' (by exact_mod_cast this)
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨ℓ, mul, ker⟩ : ∃ ℓ : 𝔾 p → ZMod p, (∀ g ∈ D.K, ∀ h ∈ D.K, ℓ (g * h) = ℓ g + ℓ h) ∧
      ∀ g ∈ D.K, ℓ g = 0 ↔ (p : ℤ_[p]) ^ (k + 1) ∣ eps p g - 1 := by
    choose! a ha using hk
    refine ⟨fun g => PadicInt.toZMod (a g), fun g hg h hh => ?_, fun g hg => ?_⟩
    · have e := ha _ (mul_mem hg hh)
      rw [map_mul, Units.val_mul] at e
      have : a (g * h) = a g + eps p g * a h := mul_left_cancel₀ p0 (by linear_combination -e + ha g hg + (eps p g : ℤ_[p]) * ha h hh)
      simp [this, D.eps_K g hg]
    · rw [ha g hg, pow_succ, mul_dvd_mul_iff_left p0, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; rfl
  refine ⟨k, ℓ, mul, fun g hg => ⟨hk g hg, ker g hg⟩, ?_⟩
  let f : D.GK →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (ℓ g)) fun g h => mul g g.2 h h.2
  have hf : ∀ g : D.GK, ℓ g = (f g).toAdd := fun _ => rfl
  rw [← ker x hx] at ne
  lift x to D.GK using hx
  have ha : (x : 𝔾 p) * x ∈ D.Kω := D.mem_Kω.2 ⟨(x * x).2, by simp⟩
  have hσ := D.K_le_F D.σ_mem_K
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)
  obtain ⟨y, y1, y2⟩ : ∃ y : D.GK, (y : 𝔾 p) ∈ D.K1 ∧ ℓ y ≠ 0 := by
    refine ⟨D.σK * (x * x) * D.σK⁻¹ * (x * x), D.mem_K1.2 ⟨mul_mem (D.conj_mem_Kω hσ ha) ha, ?_⟩, ?_⟩
    · simp [D.rot_mul_Kω (D.conj_mem_Kω hσ ha) (D.K_le_F (D.Kω_le_K ha)), D.rot_conj hσ ha]
    · convert mul_ne_zero two (mul_ne_zero two ne) using 1
      simp only [hf, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
  refine ⟨(y ^ (ℓ y)⁻¹.val : D.GK), pow_mem y1 _, ?_⟩
  rw [hf, map_pow, toAdd_pow, ← hf, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ y2]

end ArtinSoluble.G.MkFrame
