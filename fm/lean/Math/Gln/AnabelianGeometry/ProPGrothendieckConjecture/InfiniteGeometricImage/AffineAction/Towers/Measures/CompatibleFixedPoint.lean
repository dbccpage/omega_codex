import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical

theorem pt_orb {p : ℕ} [Fact p.Prime] {T : Type} [Fintype T] (σ : Equiv.Perm T) (f : T → ℤ_[p]) (N n : ℕ)
    (hf : ∀ t, f (σ t) = f t) (hN : ∀ t, (σ ^ p ^ N) t = t) (hn : ∀ t, (σ ^ p ^ n) t ≠ t) :
    (p : ℤ_[p]) ^ (n + 1) ∣ ∑ t, f t := by
  let S : Subgroup (Equiv.Perm T) :=
    { carrier := {g | ∀ t, f (g t) = f t}
      mul_mem' := fun {a b} ha hb t => by rw [Equiv.Perm.mul_apply, ha, hb]
      one_mem' := fun t => rfl
      inv_mem' := fun {a} ha t => by rw [← ha (a⁻¹ t)]; simp }
  have hS : Subgroup.zpowers σ ≤ S := (Subgroup.zpowers_le).2 hf
  rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) T).symm.sum_comp f, Fintype.sum_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  have hc : ∀ t : MulAction.orbit (Subgroup.zpowers σ) ω.out,
      f ((MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) T).symm ⟨ω, t⟩) = f ω.out := by
    rintro ⟨t, g, rfl⟩
    exact hS g.2 _
  rw [Finset.sum_congr rfl fun t _ => hc t, Finset.sum_const, Finset.card_univ,
    ← MulAction.minimalPeriod_eq_card, nsmul_eq_mul]
  refine Dvd.dvd.mul_right ?_ _
  have h1 : Function.minimalPeriod (σ • ·) ω.out ∣ p ^ N := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    show (σ • ·)^[p ^ N] ω.out = ω.out
    rw [smul_iterate]; exact hN _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
  have h2 : n + 1 ≤ k := by
    by_contra h
    have h3 : Function.IsPeriodicPt (σ • ·) (p ^ n) ω.out :=
      (Function.isPeriodicPt_minimalPeriod _ _).trans_dvd (hk ▸ pow_dvd_pow p (by omega))
    apply hn ω.out
    have h4 : (σ • ·)^[p ^ n] ω.out = ω.out := h3
    rwa [smul_iterate] at h4
  rw [hk]; push_cast; exact pow_dvd_pow _ h2

theorem pt_quo {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (B : Subgroup G) [Finite (G ⧸ B)] (θ : G → G)
    (F : G → ℤ_[p]) (N n : ℕ) (hθ : ∀ a b, a⁻¹ * b ∈ B → (θ a)⁻¹ * θ b ∈ B)
    (hB : ∀ a, ∀ b ∈ B, F (a * b) = F a) (hF : ∀ a, F (θ a) = F a)
    (hN : ∀ a, a⁻¹ * θ^[p ^ N] a ∈ B) (hn : ∀ a, a⁻¹ * θ^[p ^ n] a ∉ B) :
    (p : ℤ_[p]) ^ (n + 1) ∣ ∑ᶠ v : G ⧸ B, F v.out := by
  cases nonempty_fintype (G ⧸ B)
  let σ0 : G ⧸ B → G ⧸ B := fun v => (θ v.out : G ⧸ B)
  have h1 : ∀ a : G, σ0 a = (θ a : G ⧸ B) := fun a =>
    QuotientGroup.eq.2 (hθ _ _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))
  have h2 : ∀ k (a : G), σ0^[k] a = (θ^[k] a : G ⧸ B) := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, h1, iterate_succ_apply']
  have h3 : ∀ v, σ0^[p ^ N] v = v := by
    intro v
    induction v using QuotientGroup.induction_on with
    | H a => rw [h2]; exact (QuotientGroup.eq.2 (hN a)).symm
  have hp : (p ^ N - 1).succ = p ^ N := Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  let σ : Equiv.Perm (G ⧸ B) :=
    ⟨σ0, σ0^[p ^ N - 1], fun v => by rw [← iterate_succ_apply, hp, h3],
      fun v => by have h := h3 v; rw [← hp, iterate_succ_apply'] at h; exact h⟩
  have h4 : ∀ k v, (σ ^ k) v = σ0^[k] v := fun k v => by rw [← Equiv.Perm.iterate_eq_pow]; rfl
  have h5 : ∀ a : G, F (a : G ⧸ B).out = F a := by
    intro a
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B a
    rw [hb]; exact hB _ _ b.2
  rw [finsum_eq_sum_of_fintype]
  refine pt_orb σ (fun v => F v.out) N n (fun v => ?_) (fun v => by rw [h4, h3]) (fun v => ?_)
  · show F (θ v.out : G ⧸ B).out = F v.out
    rw [h5, hF]
  · rw [h4]
    induction v using QuotientGroup.induction_on with
    | H a => rw [h2]; exact fun h => hn a (QuotientGroup.eq.1 h.symm)

theorem inv_mul_iterate_mem {G : Type} [Group G] (W : Subgroup G) (g : G → G)
    (hg : ∀ a b, a⁻¹ * b ∈ W → (g a)⁻¹ * g b ∈ W) (a : G) (h : a⁻¹ * g a ∈ W) (k : ℕ) :
    a⁻¹ * g^[k] a ∈ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have h1 := W.mul_mem h (hg _ _ ih)
    rwa [mul_assoc, mul_inv_cancel_left] at h1

theorem pt_cg {G : Type} [Group G] (W : Subgroup G) (g : G → G)
    (hg : ∀ a b, a⁻¹ * b ∈ W → (g a)⁻¹ * g b ∈ W) (k : ℕ) :
    ∀ a b, a⁻¹ * b ∈ W → (g^[k] a)⁻¹ * g^[k] b ∈ W := by
  induction k with
  | zero => exact fun a b h => h
  | succ k ih =>
    intro a b h
    rw [iterate_succ_apply', iterate_succ_apply']
    exact hg _ _ (ih a b h)

theorem pt_zero {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p]) ^ (n + 1) ∣ a) : a = 0 := by
  by_contra ha
  have h1 := (PadicInt.mem_span_pow_iff_le_valuation a ha (a.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

theorem isClosed_of_mul_mem_of_isOpen_subgroup {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] (W : Subgroup O)
    (hW : IsOpen (W : Set O)) (A : Set O) (hA : ∀ w ∈ A, ∀ v ∈ W, w * v ∈ A) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  refine ⟨{u | w⁻¹ * u ∈ W}, fun u hu hu' => hw ?_, hW.preimage (continuous_const_mul w⁻¹), by simp⟩
  have h1 := hA u hu' _ (W.inv_mem hu)
  simpa using h1

theorem pt_cpt {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O]
    {V : ℕ → Subgroup O} (hA : Antitone V) (hO : ∀ i, IsOpen (V i : Set O)) (g : O → O)
    (hg : ∀ j a b, a⁻¹ * b ∈ V j → (g a)⁻¹ * g b ∈ V j) (i : ℕ) (x : O)
    (h : ∀ j ≥ i, ∃ w, x⁻¹ * w ∈ V i ∧ w⁻¹ * g w ∈ V j) :
    ∃ w, x⁻¹ * w ∈ V i ∧ w⁻¹ * g w ∈ ⨅ i, V i := by
  have hcl : ∀ l, IsClosed {w | x⁻¹ * w ∈ V i ∧ w⁻¹ * g w ∈ V (i + l)} := by
    intro l
    refine isClosed_of_mul_mem_of_isOpen_subgroup (V (i + l)) (hO _) _ ?_
    rintro w ⟨h1, h2⟩ v hv
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]; exact (V i).mul_mem h1 (hA (Nat.le_add_right i l) hv)
    · have h3 := hg (i + l) w (w * v) (by simpa using hv)
      have h4 := (V (i + l)).mul_mem ((V (i + l)).mul_mem ((V (i + l)).inv_mem hv) h2) h3
      have h5 : v⁻¹ * (w⁻¹ * g w) * ((g w)⁻¹ * g (w * v)) = (w * v)⁻¹ * g (w * v) := by group
      rwa [h5] at h4
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun l => {w | x⁻¹ * w ∈ V i ∧ w⁻¹ * g w ∈ V (i + l)})
    (fun l w hw => ⟨hw.1, hA (by omega) hw.2⟩)
    (fun l => h (i + l) (Nat.le_add_right i l)) (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hw
  refine ⟨w, (hw 0).1, Subgroup.mem_iInf.2 fun m => hA (Nat.le_add_left m i) (hw m).2⟩
end ProPGrothendieck.SO.A.B
