import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.HeightFiltration
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {H : Subgroup G} {φ τ : G}
  {Q : Type} [Group Q]

lemma pow_gal (N : Fld) (fd : FiniteDimensional ℚ N) (g : G) : ∃ D, 0 < D ∧ g ^ D ∈ Gal N := by
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  obtain ⟨D, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := Gal N)) g
  exact ⟨D, a, b⟩
lemma exists_normal_trivial_of_smooth {f : G → Q} (h : Sm H f) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    (∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) ∧ ∀ g ∈ H, g ∈ Gal N → f g = 1 := by
  obtain ⟨N, fd, h⟩ := h
  obtain ⟨N', a, b, c⟩ := exists_normal N
  exact ⟨N', a, c, fun g x y => h g x (Gal_anti b y)⟩
lemma exists_pow_eq_one_of_smooth {f : G → Q} (h : Sm H f) (hf : IsHom H f) {g : G} (hg : g ∈ H) :
    ∃ D, 0 < D ∧ f g ^ D = 1 := by
  obtain ⟨N, fd, h⟩ := h
  obtain ⟨D, a, b⟩ := pow_gal N fd g
  exact ⟨D, a, by rw [← hf.pow hg, h _ (pow_mem hg _) b]⟩
lemma smooth_mono_subgroup {f : G → Q} (h : Sm H f) {H' : Subgroup G} (e : H' ≤ H) : Sm H' f :=
  h.imp fun _ h => ⟨h.1, fun g a b => h.2 g (e a) b⟩
lemma cI {g σ : G} (hg : g ∈ loc k P) (h : σ ∈ Ine P ⊓ Gal k) : g * σ * g⁻¹ ∈ Ine P ⊓ Gal k :=
  ⟨conj_mem_inertia₅ hg.1 h.1, (Gal k).mul_mem ((Gal k).mul_mem hg.2 h.2) ((Gal k).inv_mem hg.2)⟩
lemma ile : Ine P ⊓ Gal k ≤ loc k P := fun _ => mem_loc_of_mem_inertia

lemma det_eq (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hφ : IsFrob k P φ) {f f' : G → Q}
    (h : IsHom (loc k P) f) (h' : IsHom (loc k P) f') (s : Sm (loc k P) f) (s' : Sm (loc k P) f')
    (e : f φ = f' φ) (eI : ∀ σ ∈ Ine P ⊓ Gal k, f σ = f' σ) : ∀ g ∈ loc k P, f g = f' g := by
  intro g hg
  obtain ⟨N, a, b⟩ := s
  obtain ⟨N', a', b'⟩ := s'
  obtain ⟨m, σ, u, hσ, hu, hu', rfl⟩ := exists_eq_inertia_mul_pow_mul hk hP hφ (N ⊔ N') (fd_sup a a') g hg
  have f1 := frob_loc hk hP hφ
  have f2 := pow_mem f1 m
  have f3 := mem_loc_of_mem_inertia hσ
  rw [h _ (mul_mem f3 f2) _ hu, h' _ (mul_mem f3 f2) _ hu, h _ f3 _ f2, h' _ f3 _ f2, h.pow f1,
    h'.pow f1, e, eI _ hσ, b _ hu (Gal_sup_le_left hu'), b' _ hu (Gal_sup_le_right hu')]

lemma extFin (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hφ : IsFrob k P φ) {α : G → Q}
    (h : IsHom (Ine P ⊓ Gal k) α) (s : Sm (Ine P ⊓ Gal k) α) {Φ : Q} {e : ℕ} (e0 : 0 < e)
    (he : Φ ^ e = 1) (rel : ∀ σ ∈ Ine P ⊓ Gal k, α (φ * σ * φ⁻¹) = Φ * α σ * Φ⁻¹) :
    ∃ ρ : G → Q, IsHom (loc k P) ρ ∧ Sm (loc k P) ρ ∧ ρ φ = Φ ∧ ∀ σ ∈ Ine P ⊓ Gal k, ρ σ = α σ := by
  obtain ⟨N, fN, nN, hN⟩ := exists_normal_trivial_of_smooth s
  obtain ⟨D₀, D0, hD⟩ := pow_gal N fN φ
  obtain ⟨ξ, x1, x2, x3, x4⟩ := (unr k P φ hk hP hφ).2 (D₀ * e) (by positivity)
  obtain ⟨N₂, f2, h2⟩ := x2
  have := fd_sup fN f2
  obtain ⟨M, fM, lM, nM⟩ := exists_normal (N ⊔ N₂)
  have f1 := frob_loc hk hP hφ
  have MN : Gal M ≤ Gal N := Gal_anti (le_sup_left.trans lM)
  have hξ : ∀ σ ∈ Ine P ⊓ Gal k, ∀ (m : ℕ), ∀ u ∈ loc k P, u ∈ Gal M →
      ξ (σ * φ ^ m * u) = Multiplicative.ofAdd (m : ZMod (D₀ * e)) := fun σ hσ m u hu hu' => by
    rw [x1 _ (mul_mem (mem_loc_of_mem_inertia hσ) (pow_mem f1 m)) _ hu, x1 _ (mem_loc_of_mem_inertia hσ) _ (pow_mem f1 m), x4 _ hσ,
      h2 _ hu (Gal_anti (le_sup_right.trans lM) hu'), x1.pow f1, x3, ← ofAdd_nsmul]; simp
  have key : ∀ σ ∈ Ine P ⊓ Gal k, ∀ (m : ℕ), ∀ u ∈ loc k P, u ∈ Gal M → ∀ σ' ∈ Ine P ⊓ Gal k,
      ∀ (m' : ℕ), ∀ u' ∈ loc k P, u' ∈ Gal M → σ * φ ^ m * u = σ' * φ ^ m' * u' →
      α σ * Φ ^ m = α σ' * Φ ^ m' := fun σ hσ m u hu hv σ' hσ' m' u' hu' hv' E => by
    have c := hξ σ hσ m u hu hv
    rw [E, hξ σ' hσ' m' u' hu' hv'] at c
    have c' : m' % (D₀ * e) = m % (D₀ * e) := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by simpa using c)
    have p1 : Φ ^ (D₀ * e) = 1 := by rw [mul_comm, pow_mul, he, one_pow]
    have p2 : φ ^ (D₀ * e) ∈ Gal N := by rw [pow_mul]; exact pow_mem hD _
    have p3 : ∀ m, φ ^ m = (φ ^ (D₀ * e)) ^ (m / (D₀ * e)) * φ ^ (m % (D₀ * e)) := fun m => by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have p4 : σ'⁻¹ * σ ∈ Gal N := by
      have : σ'⁻¹ * σ = φ ^ m' * (u' * u⁻¹) * (φ ^ m)⁻¹ := by
        rw [show σ = σ' * φ ^ m' * u' * u⁻¹ * (φ ^ m)⁻¹ by rw [← E]; group]; group
      rw [this, p3 m, p3 m', c', mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (u' * _),
        ← mul_assoc (φ ^ (m % _)), ← mul_assoc (φ ^ (m % _))]
      exact mul_mem (pow_mem p2 _) (mul_mem (nN _ _ (MN (mul_mem hv' (inv_mem hv))))
        (inv_mem (pow_mem p2 _)))
    have p5 := h _ hσ' _ (mul_mem (inv_mem hσ') hσ)
    rw [hN _ (mul_mem (inv_mem hσ') hσ) p4, mul_inv_cancel_left, mul_one] at p5
    rw [p5, pow_eq_pow_mod m p1, pow_eq_pow_mod m' p1, c']
  have relm : ∀ (m : ℕ), ∀ σ ∈ Ine P ⊓ Gal k,
      α (φ ^ m * σ * (φ ^ m)⁻¹) = Φ ^ m * α σ * (Φ ^ m)⁻¹ := fun m σ hσ => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := rel _ (cI (pow_mem f1 m) hσ)
      rw [ih] at this
      rw [show φ ^ (m + 1) * σ * (φ ^ (m + 1))⁻¹ = φ * (φ ^ m * σ * (φ ^ m)⁻¹) * φ⁻¹ by group, this]
      group
  choose! a s u h1 h3 h4 h5 using exists_eq_inertia_mul_pow_mul hk hP hφ M fM
  have val : ∀ σ ∈ Ine P ⊓ Gal k, ∀ (m : ℕ), ∀ v ∈ loc k P, v ∈ Gal M → ∀ g, g = σ * φ ^ m * v →
      α (s g) * Φ ^ a g = α σ * Φ ^ m := fun σ hσ m v hv hv' g e => by
    have hg : g ∈ loc k P := e ▸ mul_mem (mul_mem (mem_loc_of_mem_inertia hσ) (pow_mem f1 m)) hv
    exact key _ (h1 g hg) _ _ (h3 g hg) (h4 g hg) _ hσ _ _ hv hv' ((h5 g hg).symm.trans e)
  refine ⟨fun g => α (s g) * Φ ^ a g, fun g hg g' hg' => ?_, ⟨M, fM, fun g hg hg' => ?_⟩, ?_,
    fun σ hσ => ?_⟩
  · have c1 := cI (h3 g hg) (h1 g' hg')
    have c2 := cI (pow_mem f1 (a g)) c1
    have c3 : α (u g * s g' * (u g)⁻¹) = α (s g') := by
      have m := mul_mem (inv_mem (h1 g' hg')) c1
      have := h _ (h1 g' hg') _ m
      rw [hN _ m, mul_inv_cancel_left, mul_one] at this
      · exact this
      · have := mul_mem (nN (s g')⁻¹ _ (MN (h4 g hg))) (inv_mem (MN (h4 g hg)))
        simpa [mul_assoc] using this
    have := val _ (mul_mem (h1 g hg) c2) (a g + a g')
      ((φ ^ a g')⁻¹ * u g * (φ ^ a g')⁻¹⁻¹ * u g')
      (mul_mem (mul_mem (mul_mem (inv_mem (pow_mem f1 _)) (h3 g hg)) (inv_mem (inv_mem (pow_mem f1 _))))
        (h3 g' hg')) (mul_mem (nM _ _ (h4 g hg)) (h4 g' hg')) (g * g')
      (by conv_lhs => rw [h5 g hg, h5 g' hg']
          group)
    rw [h _ (h1 g hg) _ c2, relm _ _ c1, c3] at this
    simp only [this]; group
  · simpa [AutomorphyLiftingStatement.IsHom.one h] using val 1 (one_mem _) 0 g hg hg' g (by simp)
  · simpa [AutomorphyLiftingStatement.IsHom.one h] using val 1 (one_mem _) 1 1 (one_mem _) (one_mem _) φ (by simp)
  · simpa using val σ hσ 0 1 (one_mem _) (one_mem _) σ (by simp)

lemma cop_one {x : Q} {p j b : ℕ} (c : l.Coprime p) (h : x ^ p ^ j = 1) (h' : x ^ l ^ b = 1) : x = 1 := by
  have := pow_gcd_eq_one.2 ⟨h, h'⟩
  rwa [(Nat.Coprime.pow j b c.symm).gcd_eq_one, pow_one] at this

lemma trel (A : Away l k P) {f : G → Q} (h : IsHom (Ine P ⊓ Gal k) f) (s : Sm (Ine P ⊓ Gal k) f)
    {g σ : G} {a : ℕ} (hg : g ∈ loc k P) (ha : ∀ x : Zb, g • x - x ^ a ∈ P) (hσ : σ ∈ Ine P ⊓ Gal k)
    (t : ∃ b : ℕ, (f (g * σ * g⁻¹) * (f σ ^ a)⁻¹) ^ l ^ b = 1) : f (g * σ * g⁻¹) = f σ ^ a := by
  have := A.2.1
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨N, fN, hN⟩ := s
  obtain ⟨j, hj⟩ := (tm p P N hp A.2.1 hpP fN).1 g a hg.1 ha σ hσ.1
  obtain ⟨b, hb⟩ := t
  have m1 := cI hg hσ
  have m2 := inv_mem (pow_mem hσ a)
  have := hN _ (pow_mem (mul_mem m1 m2) _) hj
  rw [h.pow (mul_mem m1 m2), h _ m1 _ m2, AutomorphyLiftingStatement.IsHom.inv h (pow_mem hσ a), h.pow hσ] at this
  exact mul_inv_eq_one.1 (cop_one (cop_l A.2.2 hp hpP) this hb)

lemma tm2 (A : Away l k P) (N : Fld) (fN : FiniteDimensional ℚ N) : ∃ τ₀ ∈ Ine P ⊓ Gal k,
    ∀ g ∈ Ine P ⊓ Gal k, ∃ i : ℕ, ∀ (Q : Type) [Group Q] (f : G → Q), IsHom (Ine P ⊓ Gal k) f →
      (∀ g ∈ Ine P ⊓ Gal k, g ∈ Gal N → f g = 1) → (∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f g ^ l ^ b = 1) →
      f g = f τ₀ ^ i := by
  have := A.2.1
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨τ₀, h0, h⟩ := (tm p P N hp A.2.1 hpP fN).2 k
  refine ⟨τ₀, h0, fun g hg => ?_⟩
  obtain ⟨i, j, hj⟩ := h g hg
  refine ⟨i, fun Q _ f hf hN t => ?_⟩
  have m := mul_mem hg (inv_mem (pow_mem h0 i))
  obtain ⟨b, hb⟩ := t _ m
  have := hN _ (pow_mem m _) hj
  rw [hf.pow m] at this
  have := cop_one (cop_l A.2.2 hp hpP) this hb
  rw [hf _ hg _ (inv_mem (pow_mem h0 i)), AutomorphyLiftingStatement.IsHom.inv hf (pow_mem h0 i), hf.pow h0] at this
  exact mul_inv_eq_one.1 this

def ball (l : ℕ) [Fact l.Prime] (ε : ℝ) : AddSubgroup (Ql l) where
  carrier := {x | ‖x‖ ≤ max ε 0}
  add_mem' := fun a b => add_le a b
  zero_mem' := by simp
  neg_mem' := by simp
noncomputable def kb (κ : G → Ql l) (ε : ℝ) (g : G) : Multiplicative (Ql l ⧸ ball l ε) :=
  Multiplicative.ofAdd (QuotientAddGroup.mk (κ g))
lemma quotientClass_eq_zpow_iff_norm_le {κ : G → Ql l} {ε : ℝ} (e : 0 < ε) {g g' : G} {i : ℤ} :
    kb κ ε g = kb κ ε g' ^ i ↔ ‖κ g - i * κ g'‖ ≤ ε := by
  rw [kb, kb, ← ofAdd_zsmul, ← QuotientAddGroup.mk_zsmul, Multiplicative.ofAdd.injective.eq_iff,
    QuotientAddGroup.eq_iff_sub_mem, zsmul_eq_mul]
  simp [ball, e.le]

lemma kap (A : Away l k P) : ∃ κ : G → Ql l, (∃ σ ∈ Ine P ⊓ Gal k, κ σ ≠ 0) ∧ ∀ ε > 0,
    IsHom (Ine P ⊓ Gal k) (kb κ ε) ∧ Sm (Ine P ⊓ Gal k) (kb κ ε) ∧
      ∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, kb κ ε g ^ l ^ b = 1 := by
  have := A.2.1
  have := A.1
  have := nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨κ, h⟩ := exists_kap (l := l) WeilDeligneTheory.kummer A.1 A.2.1 A.2.2 hφ
  refine ⟨κ, h.ne, fun ε e => ⟨fun a ha b hb => ?_, ?_, fun g _ => ?_⟩⟩
  · rw [kb, h.coc a (mem_loc_of_mem_inertia ha) b (mem_loc_of_mem_inertia hb), cyclotomicChar_eq_one_of_mem_inertia A.2.1 A.2.2 ha.1, one_mul]; rfl
  · obtain ⟨N, a, b⟩ := small h.cont e
    have z : κ 1 = 0 := by simpa [eps_one] using h.coc 1 (one_mem _) 1 (one_mem _)
    refine ⟨N, a, fun g x y => ?_⟩
    simpa using (quotientClass_eq_zpow_iff_norm_le (g' := g) (i := 0) e).2 (by simpa [z] using b g (mem_loc_of_mem_inertia x) y)
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l).mul_const ‖κ g‖
    rw [zero_mul] at this
    obtain ⟨b, hb⟩ := (this.eventually (ge_mem_nhds e)).exists
    refine ⟨b, ?_⟩
    rw [kb, ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
    simpa [ball, e.le] using hb

lemma norm_intCast_le_iff_pow_dvd {a : ℤ} {b : ℕ} : ‖(a : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ b ↔ (l : ℤ) ^ b ∣ a := by
  rw [← map_intCast (algebraMap ℚ_[l] (Ql l)), ← map_natCast (algebraMap ℚ_[l] (Ql l)),
    norm_algebraMap', norm_algebraMap', ← Padic.norm_int_le_pow_iff_dvd, Padic.norm_p]
  simp

lemma exists_inertia_generator (A : Away l k P) : ∃ τ, GeneratesProLInertia l k P τ := by
  obtain ⟨κ, ⟨σ, hσ, s0⟩, h⟩ := kap A
  have e : 0 < ‖κ σ‖ / 2 := by positivity
  obtain ⟨h1, ⟨N₀, f0, h2⟩, h3⟩ := h _ e
  obtain ⟨τ, hτ, t⟩ := tm2 A N₀ f0
  have ni : ∀ i : ℤ, ‖(i : Ql l)‖ ≤ 1 := fun i => by simpa using (norm_intCast_le_iff_pow_dvd (l := l) (a := i) (b := 0)).2 (by simp)
  have big : ‖κ σ‖ / 2 < ‖κ τ‖ := by
    obtain ⟨i, hi⟩ := t σ hσ
    have := (quotientClass_eq_zpow_iff_norm_le e).1 ((hi _ _ h1 h2 h3).trans (zpow_natCast _ _).symm)
    by_contra c
    have h4 : ‖((i : ℤ) : Ql l) * κ τ‖ ≤ ‖κ σ‖ / 2 := by
      rw [norm_mul]; nlinarith [ni i, norm_nonneg (κ τ), norm_nonneg ((i : ℤ) : Ql l)]
    have := add_le this h4
    rw [sub_add_cancel] at this; linarith
  refine ⟨τ, hτ, fun Q _ f hf ⟨N, fN, hN⟩ tf g hg => ?_⟩
  obtain ⟨τ₁, h₁, t₁⟩ := tm2 A (N ⊔ N₀) (fd_sup fN f0)
  obtain ⟨i, hi⟩ := t₁ τ hτ
  obtain ⟨j, hj⟩ := t τ₁ h₁
  obtain ⟨m, hm⟩ := t₁ g hg
  have a1 := hi _ _ h1 (fun g a b => h2 g a (Gal_sup_le_right b)) h3
  rw [hj _ _ h1 h2 h3, ← pow_mul] at a1
  have a2 := (quotientClass_eq_zpow_iff_norm_le e).1 (a1.trans (zpow_natCast _ _).symm)
  have a3 : l.Coprime i := by
    rw [(Fact.out : l.Prime).coprime_iff_not_dvd]
    intro d
    have : ‖(((j * i : ℕ) : ℤ) : Ql l)‖ < ‖(1 : Ql l)‖ := by
      rw [norm_one]
      refine lt_of_le_of_lt ((norm_intCast_le_iff_pow_dvd (b := 1)).2 ?_) (by simpa using norm_l)
      rw [pow_one]; exact_mod_cast d.mul_left j
    rw [← one_sub_mul, norm_mul, sub_eq_add_neg, norm_one_add (by rwa [norm_neg])] at a2
    simp at a2; linarith
  have hN' := fun g a b => hN g a (Gal_sup_le_left (k' := N₀) b)
  rw [hm _ _ hf hN' tf, hi _ _ hf hN' tf]
  refine pow_mem (mem_zpowers_pow_iff.2 ?_) _
  obtain ⟨b, hb⟩ := tf τ₁ h₁
  exact ((a3.symm.pow_right b).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hb)).gcd_eq_one

lemma eq_on_inertia_of_eq_at_generator (hτ : GeneratesProLInertia l k P τ) {f f' : G → Q} (h : IsHom (Ine P ⊓ Gal k) f)
    (h' : IsHom (Ine P ⊓ Gal k) f') (s : Sm (Ine P ⊓ Gal k) f) (s' : Sm (Ine P ⊓ Gal k) f')
    (t : ∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f g ^ l ^ b = 1)
    (t' : ∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f' g ^ l ^ b = 1) (e : f τ = f' τ) :
    ∀ g ∈ Ine P ⊓ Gal k, f g = f' g := fun g hg => by
  obtain ⟨N, a, b⟩ := s
  obtain ⟨N', a', b'⟩ := s'
  obtain ⟨i, hi⟩ := hτ.2 (Q × Q) (fun g => (f g, f' g))
    (fun x hx y hy => Prod.ext (h x hx y hy) (h' x hx y hy))
    ⟨N ⊔ N', fd_sup a a', fun g x y => Prod.ext (b g x (Gal_sup_le_left y)) (b' g x (Gal_sup_le_right y))⟩
    (fun g hg => by
      obtain ⟨b, hb⟩ := t g hg
      obtain ⟨c, hc⟩ := t' g hg
      refine ⟨b + c, Prod.ext ?_ ?_⟩
      · simp [pow_add, pow_mul, hb]
      · simp [add_comm b, pow_add, pow_mul, hc]) g hg
  simp only [Prod.pow_mk, Prod.mk.injEq] at hi
  rw [← hi.1, ← hi.2, e]

lemma chr_ex (A : Away l k P) (hτ : GeneratesProLInertia l k P τ) (b : ℕ) : ∃ a : G → ℤ, ∀ (Q : Type) [Group Q] (s : Q),
    s ^ l ^ b = 1 → IsHom (Ine P ⊓ Gal k) (fun g => s ^ a g) ∧ Sm (Ine P ⊓ Gal k) (fun g => s ^ a g) ∧
      s ^ a τ = s := by
  obtain ⟨κ, ⟨σ, hσ, s0⟩, h⟩ := kap A
  have t0 : κ τ ≠ 0 := fun z => by
    have e : 0 < ‖κ σ‖ / 2 := by positivity
    obtain ⟨i, hi⟩ := hτ.2 _ _ (h _ e).1 (h _ e).2.1 (h _ e).2.2 σ hσ
    have := (quotientClass_eq_zpow_iff_norm_le e).1 hi.symm
    simp only [z, mul_zero, sub_zero] at this
    linarith
  have e : 0 < ‖(l : Ql l)‖ ^ b * ‖κ τ‖ := by have := l_ne (l := l); positivity
  obtain ⟨h1, ⟨N, fN, h2⟩, h3⟩ := h _ e
  choose! a ha using hτ.2 _ _ h1 ⟨N, fN, h2⟩ h3
  refine ⟨a, fun Q _ s hs => ?_⟩
  have key : ∀ i j : ℤ, kb κ (‖(l : Ql l)‖ ^ b * ‖κ τ‖) τ ^ i = kb κ _ τ ^ j → s ^ i = s ^ j := by
    intro i j c
    have c' : kb κ (‖(l : Ql l)‖ ^ b * ‖κ τ‖) τ = kb κ _ τ ^ (1 + j - i) := by
      rw [zpow_sub, zpow_add, ← c]; simp
    have := (quotientClass_eq_zpow_iff_norm_le e).1 c'
    rw [← one_sub_mul, norm_mul, mul_le_mul_iff_left₀ (by positivity)] at this
    obtain ⟨d, hd⟩ := (norm_intCast_le_iff_pow_dvd (l := l) (a := i - j) (b := b)).1 
      (by rw [show ((i - j : ℤ) : Ql l) = 1 - ((1 + j - i : ℤ) : Ql l) by push_cast; ring]; exact this)
    rw [show i = j + (l ^ b : ℕ) * d by push_cast; linarith, zpow_add, zpow_mul, zpow_natCast, hs]; simp
  refine ⟨fun x hx y hy => ?_, ⟨N, fN, fun g x y => ?_⟩, ?_⟩
  · simp only [← zpow_add]
    refine key _ _ ?_
    rw [zpow_add]
    exact (ha _ (mul_mem hx hy)).trans ((h1 x hx y hy).trans (by rw [← ha x hx, ← ha y hy]))
  · simpa using key _ 0 ((ha g x).trans (by simpa using h2 g x y))
  · simpa using key _ 1 ((ha τ hτ.1).trans (by simp))
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k : Fld} {P : Ideal Zb} {H : Subgroup G} {φ τ : G}
  {ρb : Rep n (kl l)}

noncomputable abbrev md (A : CompleteNoetherianLocalAlgebra E) (N : ℕ) : A.R →+* A.R ⧸ maximalIdeal A.R ^ N := Ideal.Quotient.mk _

lemma continuous_iff_smooth_mod_pow {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R} :
    Cont H (maximalIdeal A.R) ρ ↔ ∀ N, Sm H (push (md A N) ρ) := by
  refine forall_congr' fun N => ⟨fun ⟨U, hU, h⟩ => ?_, fun ⟨K, fd, h⟩ => ?_⟩
  · obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
    refine ⟨K, fd, fun g a b => ?_⟩
    have : Cong (maximalIdeal A.R ^ N) (ρ g) 1 := h g (hK b) a
    simpa [push] using cong_mk.1 this
  · refine ⟨Gal K, (isOpen_Gal K).mem_nhds (Gal K).one_mem, fun g a b => ?_⟩
    exact (cong_mk (u := ρ g) (v := 1)).2 (by simpa [push] using h g b a)
lemma rep_continuous_mono {A : Type} [CommRing A] {I : Ideal A} {ρ : Rep n A} (h : Cont H I ρ) {H' : Subgroup G}
    (e : H' ≤ H) : Cont H' I ρ := fun N => (h N).imp fun _ h => ⟨h.1, fun g a b => h.2 g a (e b)⟩
lemma congr_iff_map_residue_eq {A : CompleteNoetherianLocalAlgebra E} {u v : GL (Fin n) A.R} :
    Cong (maximalIdeal A.R) u v ↔ map (rr A) u = map (rr A) v := by rw [← cong_iff, ker_residueMap]
lemma smooth_residue_of_continuous {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R} (h : Cont H (maximalIdeal A.R) ρ) : Sm H (push (rr A) ρ) :=
  (continuous_iff_smooth_mod_pow.1 h 1).imp fun _ h => ⟨h.1, fun g a b => by
    have := (cong_mk (u := ρ g) (v := 1)).2 (by simpa [push] using h.2 g a b)
    rw [pow_one, congr_iff_map_residue_eq] at this
    simpa [push] using this⟩
lemma lift_iff {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R} : IsLift E H ρb (maximalIdeal A.R) ρ ↔
    IsHom H ρ ∧ Cont H (maximalIdeal A.R) ρ ∧ ∀ g ∈ H, map (rr A) (ρ g) = ρb g :=
  ⟨fun h => ⟨h.1, h.2, fun g hg => (LocalLiftingRing.A.red_iff _ _ _).1 (h.3 g hg)⟩,
    fun h => ⟨h.1, h.2.1, fun g hg => (LocalLiftingRing.A.red_iff _ _ _).2 (h.2.2 g hg)⟩⟩
lemma over_of {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R} (h : IsLift E H ρb (maximalIdeal A.R) ρ) : Over E H ρb := by
  obtain ⟨a, b, c⟩ := lift_iff.1 h
  refine ⟨fun x hx y hy => by rw [← c _ (mul_mem hx hy), a x hx y hy, map_mul, c x hx, c y hy],
    (smooth_residue_of_continuous b).imp fun _ h => ⟨h.1, fun g x y => (c g x).symm.trans (h.2 g x y)⟩, fun g hg i j => ?_⟩
  obtain ⟨o, -, e⟩ := h.3 g hg i j
  exact ⟨o, e⟩
lemma lp {A : CompleteNoetherianLocalAlgebra E} {u : GL (Fin n) A.R} (h : map (rr A) u = 1) (N : ℕ) :
    ∃ b : ℕ, map (md A N) u ^ l ^ b = 1 :=
  lpow' (l_mem A) (congr_iff_map_residue_eq.2 (by simpa using h)) _ (k := N) (by simp)

lemma GL_surj (A : CompleteNoetherianLocalAlgebra E) (N : ℕ) (v : GL (Fin n) (A.R ⧸ maximalIdeal A.R ^ (N + 1))) :
    ∃ u : GL (Fin n) A.R, map (md A (N + 1)) u = v := by
  choose m hm using fun i j => Ideal.Quotient.mk_surjective (v.val i j)
  have : IsLocalHom (md A (N + 1)) := isLocalHom_of_le_jacobson_bot _
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]; exact Ideal.pow_le_self (by simp))
  have e : (md A (N + 1)).mapMatrix (Matrix.of m) = v.val := by ext i j; exact hm i j
  have u : IsUnit (Matrix.of m) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (md A (N + 1)), RingHom.map_det, e]
    exact (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit
  exact ⟨u.unit, Units.ext e⟩

lemma lim (A : CompleteNoetherianLocalAlgebra E) (t : ℕ → Rep n A.R) (h1 : ∀ N, IsHom H (push (md A (N + 1)) (t N)))
    (h2 : ∀ N, Sm H (push (md A (N + 1)) (t N)))
    (h3 : ∀ N, ∀ g ∈ H, Cong (maximalIdeal A.R ^ (N + 1)) (t N g) (t (N + 1) g)) :
    ∃ ρ : Rep n A.R, IsHom H ρ ∧ Cont H (maximalIdeal A.R) ρ ∧
      ∀ N, ∀ g ∈ H, map (md A (N + 1)) (ρ g) = map (md A (N + 1)) (t N g) := by
  choose! ρ hρ using fun g (hg : g ∈ H) => GL_lim A (fun N => t N g) fun N => h3 N g hg
  have e := fun N g hg => cong_mk.1 (hρ g hg N)
  refine ⟨ρ, fun a ha b hb => cong_haus A fun N => cong_mk.2 ?_, continuous_iff_smooth_mod_pow.2 fun N => ?_, e⟩
  · rw [map_mul, e N _ ha, e N _ hb, e N _ (mul_mem ha hb)]; exact h1 N a ha b hb
  · obtain ⟨K, fd, h⟩ := h2 N
    refine ⟨K, fd, fun g a b => ?_⟩
    have := ((cong_mk (u := ρ g) (v := 1)).2 (by rw [e N g a]; simpa [push] using h g a b)).mono
      (Ideal.pow_le_pow_right (Nat.le_succ N))
    simpa [push] using cong_mk.1 this

lemma smooth_push_of_smooth {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) {ρ : Rep n B} (h : Sm H ρ) :
    Sm H (push f ρ) := h.imp fun _ h => ⟨h.1, fun g a b => by simp [push, h.2 g a b]⟩
lemma map_fac {A : CompleteNoetherianLocalAlgebra E} (N : ℕ) (u : GL (Fin n) A.R) :
    map (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ N))) (map (md A (N + 1)) u) =
      map (md A N) u := by ext i j; rfl

lemma eq_of_eq_frobenius_of_eq_on_inertia (K : Away l k P) (hφ : IsFrob k P φ) {A : CompleteNoetherianLocalAlgebra E} {ρ ρ' : Rep n A.R}
    (h : IsHom (loc k P) ρ) (h' : IsHom (loc k P) ρ') (c : Cont (loc k P) (maximalIdeal A.R) ρ)
    (c' : Cont (loc k P) (maximalIdeal A.R) ρ') (e : ρ φ = ρ' φ)
    (eI : ∀ σ ∈ Ine P ⊓ Gal k, ρ σ = ρ' σ) : ∀ g ∈ loc k P, ρ g = ρ' g := fun g hg =>
  cong_haus A fun N => cong_mk.2 (det_eq K.1 K.2.1 hφ (IsHom.push _ h) (IsHom.push _ h')
    (continuous_iff_smooth_mod_pow.1 c _) (continuous_iff_smooth_mod_pow.1 c' _) (by simp [push, e]) (fun σ hσ => by simp [push, eI σ hσ]) g hg)

lemma ext_lift (K : Away l k P) (hφ : IsFrob k P φ) (o : Over E (loc k P) ρb) (A : CompleteNoetherianLocalAlgebra E)
    {α : Rep n A.R} (h : IsHom (Ine P ⊓ Gal k) α) (c : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α)
    {Φ : GL (Fin n) A.R} (rel : ∀ σ ∈ Ine P ⊓ Gal k, α (φ * σ * φ⁻¹) = Φ * α σ * Φ⁻¹)
    (r1 : ∀ σ ∈ Ine P ⊓ Gal k, map (rr A) (α σ) = ρb σ) (r2 : map (rr A) Φ = ρb φ) :
    ∃ ρ, IsLift E (loc k P) ρb (maximalIdeal A.R) ρ ∧ ρ φ = Φ ∧ ∀ σ ∈ Ine P ⊓ Gal k, ρ σ = α σ := by
  have f1 := frob_loc K.1 K.2.1 hφ
  obtain ⟨e, e0, he⟩ := exists_pow_eq_one_of_smooth o.2.1 o.1 f1
  have : ∀ N, ∃ r : Rep n (A.R ⧸ maximalIdeal A.R ^ N), IsHom (loc k P) r ∧ Sm (loc k P) r ∧
      r φ = map (md A N) Φ ∧ ∀ σ ∈ Ine P ⊓ Gal k, r σ = push (md A N) α σ := fun N => by
    obtain ⟨b, hb⟩ := lp (u := Φ ^ e) (by rw [map_pow, r2, he]) N
    rw [map_pow, ← pow_mul] at hb
    exact extFin K.1 K.2.1 hφ (IsHom.push _ h) (continuous_iff_smooth_mod_pow.1 c N)
      (mul_pos e0 (pow_pos (Fact.out : l.Prime).pos b)) hb fun σ hσ => by simp [push, rel σ hσ]
  choose r a1 a2 a3 a4 using this
  choose t ht using fun N g => GL_surj A N (r (N + 1) g)
  have ht' : ∀ N, push (md A (N + 1)) (t N) = r (N + 1) := fun N => funext (ht N)
  obtain ⟨ρ, b1, b2, b3⟩ := lim (H := loc k P) A t (fun N => ht' N ▸ a1 _) (fun N => ht' N ▸ a2 _)
    fun N g hg => cong_mk.2 (by
      rw [ht, ← map_fac (N + 1), ht]
      exact det_eq K.1 K.2.1 hφ (a1 _) (IsHom.push _ (a1 _)) (a2 _) (smooth_push_of_smooth _ (a2 _))
        (by rw [push, a3, a3, map_fac]) (fun σ hσ => by rw [push, a4 _ _ hσ, a4 _ _ hσ, push, push, map_fac]) g hg)
  have c1 : ρ φ = Φ := cong_haus A fun N => cong_mk.2 (by rw [b3 N _ f1, ht, a3])
  have c2 : ∀ σ ∈ Ine P ⊓ Gal k, ρ σ = α σ := fun σ hσ => cong_haus A fun N =>
    cong_mk.2 (by rw [b3 N _ (mem_loc_of_mem_inertia hσ), ht, a4 _ _ hσ, push])
  exact ⟨ρ, lift_iff.2 ⟨b1, b2, det_eq K.1 K.2.1 hφ (IsHom.push _ b1) o.1 (smooth_residue_of_continuous b2) o.2.1
    (by simp only [push, c1, r2]) fun σ hσ => by simp only [push, c2 σ hσ, r1 σ hσ]⟩, c1, c2⟩

lemma conj_eq_pow_of_map_rr_conj_eq_pow (K : Away l k P) {A : CompleteNoetherianLocalAlgebra E} {α : Rep n A.R} (h : IsHom (Ine P ⊓ Gal k) α)
    (c : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α) {g σ : G} {a : ℕ} (hg : g ∈ loc k P)
    (ha : ∀ x : Zb, g • x - x ^ a ∈ P) (hσ : σ ∈ Ine P ⊓ Gal k)
    (t : map (rr A) (α (g * σ * g⁻¹)) = map (rr A) (α σ) ^ a) : α (g * σ * g⁻¹) = α σ ^ a :=
  cong_haus A fun N => cong_mk.2 (by
    rw [map_pow]
    refine trel K (IsHom.push _ h) (continuous_iff_smooth_mod_pow.1 c _) hg ha hσ ?_
    simpa [push] using lp (u := α (g * σ * g⁻¹) * (α σ ^ a)⁻¹) (by simp [t]) (N + 1))
lemma eq_on_inertia_of_eq_at_tau (hτ : GeneratesProLInertia l k P τ) {A : CompleteNoetherianLocalAlgebra E} {α α' : Rep n A.R} (h : IsHom (Ine P ⊓ Gal k) α)
    (h' : IsHom (Ine P ⊓ Gal k) α') (c : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α)
    (c' : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α')
    (r : ∀ g ∈ Ine P ⊓ Gal k, map (rr A) (α g) = 1) (r' : ∀ g ∈ Ine P ⊓ Gal k, map (rr A) (α' g) = 1)
    (e : α τ = α' τ) : ∀ g ∈ Ine P ⊓ Gal k, α g = α' g := fun g hg =>
  cong_haus A fun N => cong_mk.2 (eq_on_inertia_of_eq_at_generator hτ (IsHom.push _ h) (IsHom.push _ h') (continuous_iff_smooth_mod_pow.1 c _)
    (continuous_iff_smooth_mod_pow.1 c' _) (fun g hg => lp (r g hg) _) (fun g hg => lp (r' g hg) _) (by simp [push, e]) g hg)

lemma exists_inertia_hom_of_generator (K : Away l k P) (hτ : GeneratesProLInertia l k P τ) (A : CompleteNoetherianLocalAlgebra E) {s : GL (Fin n) A.R}
    (hs : map (rr A) s = 1) : ∃ α : Rep n A.R, IsHom (Ine P ⊓ Gal k) α ∧
      Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α ∧ α τ = s ∧
      ∀ g ∈ Ine P ⊓ Gal k, map (rr A) (α g) = 1 := by
  choose a ha using chr_ex K hτ
  choose b hb using fun N => lp hs (N + 1)
  have e : ∀ N M, push (md A N) (fun g => s ^ a M g) = fun g => map (md A N) s ^ a M g :=
    fun N M => funext fun g => by simp [push]
  have tz : ∀ N (i : ℤ), ∃ c : ℕ, (map (md A (N + 1)) s ^ i) ^ l ^ c = 1 := fun N i =>
    ⟨b N, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb, one_zpow]⟩
  obtain ⟨α, h1, h2, h3⟩ := lim (H := Ine P ⊓ Gal k) A (fun N g => s ^ a (b N) g)
    (fun N => e _ _ ▸ (ha _ _ _ (hb N)).1) (fun N => e _ _ ▸ (ha _ _ _ (hb N)).2.1) fun N g hg => by
      have q : map (md A (N + 1)) s ^ l ^ b (N + 1) = 1 := by
        rw [← map_fac, ← map_pow, hb, map_one]
      rw [cong_mk, map_zpow, map_zpow]
      exact eq_on_inertia_of_eq_at_generator hτ (ha _ _ _ (hb N)).1 (ha _ _ _ q).1 (ha _ _ _ (hb N)).2.1 (ha _ _ _ q).2.1
        (fun _ _ => tz _ _) (fun _ _ => tz _ _) ((ha _ _ _ (hb N)).2.2.trans (ha _ _ _ q).2.2.symm) g hg
  refine ⟨α, h1, h2, cong_haus A fun N => cong_mk.2 ?_, fun g hg => ?_⟩
  · rw [h3 N _ hτ.1, map_zpow]; exact (ha _ _ _ (hb N)).2.2
  · have := cong_mk.2 (h3 0 g hg)
    rw [zero_add, pow_one, congr_iff_map_residue_eq] at this
    rw [this, map_zpow, hs, one_zpow]

lemma map_residue_eq_one_iff {A : CompleteNoetherianLocalAlgebra E} {u : GL (Fin n) A.R} :
    map (rr A) u = 1 ↔ ∀ i j, (u.val - 1) i j ∈ maximalIdeal A.R := by
  rw [← map_one (map (rr A)), ← congr_iff_map_residue_eq]; rfl

theorem _root_.TameTaylorWilesSystems.tameGal : T.TameGal := by
  intro l n _ E k P K fd
  refine ⟨exists_inertia_generator K, fun φ τ hφ hτ ρb Φ₀ o u h0 A => ⟨fun ρ h => ?_, fun Φ σ rel h1 h2 => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := lift_iff.1 h
    have f1 := frob_loc K.1 K.2.1 hφ
    have t1 := mem_loc_of_mem_inertia hτ.1
    have cI' : ∀ g ∈ Ine P ⊓ Gal k, map (rr A) (ρ g) = 1 := fun g hg => by rw [c g (mem_loc_of_mem_inertia hg), u g hg]
    refine ⟨?_, fun i j => ?_, map_residue_eq_one_iff.1 (cI' _ hτ.1), fun ρ' h' e1 e2 => ?_⟩
    · have := conj_eq_pow_of_map_rr_conj_eq_pow K (a.mono ile) (rep_continuous_mono b ile) f1 hφ.2 hτ.1
        (by rw [cI' _ (cI f1 hτ.1), cI' _ hτ.1, one_pow])
      rw [a _ (mul_mem f1 t1) _ (inv_mem f1), a _ f1 _ t1, AutomorphyLiftingStatement.IsHom.inv a f1,
        mul_inv_eq_iff_eq_mul] at this
      simpa [residueFieldCard₃] using congrArg Units.val this
    · rw [← residueMap_eq_iff_sub_mem_maximalIdeal]
      exact (congrArg (fun u => u.val i j) (c φ f1)).trans (congrFun₂ h0 i j).symm
    · obtain ⟨a', b', c'⟩ := lift_iff.1 h'
      exact eq_of_eq_frobenius_of_eq_on_inertia K hφ a a' b b' e1 (eq_on_inertia_of_eq_at_tau hτ (a.mono ile) (a'.mono ile) (rep_continuous_mono b ile)
        (rep_continuous_mono b' ile) cI' (fun g hg => by rw [c' g (mem_loc_of_mem_inertia hg), u g hg]) e2)
  · have f1 := frob_loc K.1 K.2.1 hφ
    have r2 : ∀ i j, rr A (Φ i j) = (ρb φ).val i j := fun i j =>
      ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 (h1 i j)).trans (congrFun₂ h0 i j)
    obtain ⟨F, rfl⟩ := GL_lift A Φ _ r2
    obtain ⟨s, rfl⟩ := GL_lift A σ 1 fun i j => by
      have := h2 i j
      rw [← ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at this
      rw [this]; simp [Matrix.one_apply, apply_ite]
    obtain ⟨α, a1, a2, a3, a4⟩ := exists_inertia_hom_of_generator K hτ A (map_residue_eq_one_iff.2 h2)
    have rel' : F * s * F⁻¹ = s ^ residueFieldCard₃ k P := mul_inv_eq_iff_eq_mul.2 (Units.ext (by simpa using rel))
    obtain ⟨ρ, b1, b2, b3⟩ := ext_lift K hφ o A a1 a2 (Φ := F) (fun σ hσ => by
      rw [conj_eq_pow_of_map_rr_conj_eq_pow K a1 a2 f1 hφ.2 hσ (by rw [a4 _ (cI f1 hσ), a4 _ hσ, one_pow])]
      refine cong_haus A fun N => cong_mk.2 ?_
      obtain ⟨i, hi⟩ := hτ.2 _ _ (IsHom.push (md A (N + 1)) a1) (continuous_iff_smooth_mod_pow.1 a2 _)
        (fun g hg => lp (a4 g hg) _) σ hσ
      simp only [push, a3] at hi
      rw [map_pow, map_mul, map_mul, map_inv, ← hi, ← conj_zpow, ← map_inv, ← map_mul, ← map_mul, rel',
        map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]; rfl)
      (fun σ hσ => by rw [a4 _ hσ, u _ hσ]) (Units.ext (by ext i j; exact r2 i j))
    exact ⟨ρ, b1, by rw [b2], by rw [b3 _ hτ.1, a3]⟩

theorem _root_.TameTaylorWilesSystems.tameUniv (K : Away l k P) (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (U : IsUniv E (loc k P) ρb R ρ) (u : Unram k P ρb) {z : OE E}
    (hz : (ρb φ).val = Matrix.scalar (Fin n) (rs E z)) (hφ : IsFrob k P φ) (hτ : GeneratesProLInertia l k P τ) :
    IsUniversalTameLiftingPair (residueFieldCard₃ k P) z R (ρ φ).val (ρ τ).val := by
  have T := (tameGal l n E k P K fd).2 φ τ hφ hτ ρb (Matrix.scalar (Fin n) z) (over_of U.1) u
    (by rw [hz]; ext i j; by_cases h : i = j <;> simp [h])
  have sc : ∀ (A : CompleteNoetherianLocalAlgebra E) i j, algebraMap _ A.R (Matrix.scalar (Fin n) z i j) =
      Matrix.scalar (Fin n) (algebraMap _ A.R z) i j := fun A i j => by
    by_cases h : i = j <;> simp [h]
  obtain ⟨a, b, c, -⟩ := (T R).1 ρ U.1
  refine ⟨⟨fun i j => sc R i j ▸ b i j, c, a⟩, fun A Φ σ h => ?_⟩
  obtain ⟨ρ', d1, d2, d3⟩ := (T A).2 Φ σ h.rel (fun i j => sc A i j ▸ h.hΦ i j) h.hσ
  obtain ⟨f, hf, uf⟩ := U.2 A ρ' d1
  refine ⟨f, ⟨d2 ▸ congrArg Units.val (hf φ (frob_loc K.1 K.2.1 hφ)),
    d3 ▸ congrArg Units.val (hf τ (mem_loc_of_mem_inertia hτ.1))⟩, fun f' hf' => uf f' ?_⟩
  exact ((T A).1 _ (lift_push U.1 f' fun r hr => map_max f' hr)).2.2.2 ρ' d1
    (Units.ext (hf'.1.trans d2.symm)) (Units.ext (hf'.2.trans d3.symm))
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries Filter
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
section
variable {σ O B : Type} [Finite σ] [CommRing O] [CommRing B] [Algebra O B]
lemma xx_eq_span_range_X : xx σ O = Ideal.span (Set.range X) := by
  rw [xx, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 2; funext i; exact MvPolynomial.coe_X i
lemma xx_le_iff_X_mem {I : Ideal (MvPowerSeries σ O)} : xx σ O ≤ I ↔ ∀ i, X i ∈ I := by
  rw [xx_eq_span_range_X, Ideal.span_le, Set.range_subset_iff]; rfl
lemma X_mem_variablesIdeal₂ (i : σ) : X i ∈ xx σ O := xx_le_iff_X_mem.1 le_rfl i
lemma mem_variablesIdeal_iff_constantCoeff {g : MvPowerSeries σ O} : g ∈ xx σ O ↔ constantCoeff g = 0 := by
  rw [← pow_one (xx σ O), mem_xx']
  simp [Finsupp.degree_eq_zero_iff]
lemma ps_ext (I : Ideal B) [IsHausdorff I B] {f f' : MvPowerSeries σ O →ₐ[O] B} (m : ∀ i, f (X i) ∈ I)
    (h : ∀ i, f (X i) = f' (X i)) : f = f' := by
  refine AlgHom.ext fun r => haus_eq (I := I) fun N => ?_
  have h1 := tail r N
  let ι := IsScalarTower.toAlgHom O (MvPolynomial σ O) (MvPowerSeries σ O)
  have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
    have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
    exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
  have h3 := Ideal.le_comap_pow f N (Ideal.pow_right_mono (J := I.comap f) (xx_le_iff_X_mem.2 m) N h1)
  have h4 := Ideal.le_comap_pow f' N
    (Ideal.pow_right_mono (J := I.comap f') (xx_le_iff_X_mem.2 fun i => show f' _ ∈ I from h i ▸ m i) N h1)
  have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
  have h6 : f (algebraMap (MvPolynomial σ O) (MvPowerSeries σ O) (truncTotal N r)) =
    f' (algebraMap (MvPolynomial σ O) (MvPowerSeries σ O) (truncTotal N r)) := AlgHom.congr_fun h2 _
  rw [map_sub f, map_sub f', h6] at h5
  simpa using h5
lemma ps_ex (I : Ideal B) [IsAdicComplete I B] (a : σ → B) (ha : ∀ i, a i ∈ I) :
    ∃ f : MvPowerSeries σ O →ₐ[O] B, ∀ i, f (X i) = a i := by
  have hle : ∀ N, MvPolynomial.idealOfVars σ O ^ N ≤ (I ^ N).comap (MvPolynomial.aeval (R := O) a) :=
    fun N => le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N) (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries σ O →ₐ[O] B ⧸ I ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ O N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := I) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom σ O N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ O N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]
lemma X_max (fd : FiniteDimensional ℚ_[l] E) (i : σ) : (X i : MvPowerSeries σ (OE E)) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd σ).R :=
  variableIdeal_le_maximalIdeal (X_mem_variablesIdeal₂ i)
lemma exists_mvPowerSeries_algHom_X_eq (σ : Type) [Finite σ] (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R) (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : MvPowerSeries σ (OE E) →ₐ[OE E] A.R, ∀ i, f (X i) = a i :=
  have := A.complete; ps_ex _ a ha
lemma mvPowerSeries_algHom_ext_completeLocal (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) {f f' : MvPowerSeries σ (OE E) →ₐ[OE E] A.R}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  have := A.complete; ps_ext _ (fun i => map_max (R := mvPowerSeriesCompleteLocal fd σ) f (X_max fd i)) h

lemma fac (S : CompleteNoetherianLocalAlgebra E) {B : Type} [CommRing B] [Nontrivial B] [Algebra (OE E) B] (φ : S.R →ₐ[OE E] B) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (π : S.R →ₐ[OE E] A.R) (j : A.R →ₐ[OE E] B), Function.Injective j ∧
      Function.Surjective π ∧ ∀ s, j (π s) = φ s :=
  ⟨quotientCompleteLocal S (RingHom.ker φ) (le_maximalIdeal (RingHom.ker_ne_top _)), Ideal.Quotient.mkₐ _ _,
    Ideal.kerLiftAlg φ, Ideal.kerLiftAlg_injective φ, Ideal.Quotient.mkₐ_surjective _ _, fun _ => rfl⟩

lemma pt_ex (fd : FiniteDimensional ℚ_[l] E) (a : σ → Ql l) (ha : ∀ i, ‖a i‖ < 1) :
    ∃ x : MvPowerSeries σ (OE E) →ₐ[OE E] Ql l, ∀ i, x (X i) = a i := by
  let E' : Cf l := E ⊔ IntermediateField.adjoin ℚ_[l] (Set.range a)
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range a)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have fd' : FiniteDimensional ℚ_[l] E' := IntermediateField.finiteDimensional_sup _ _
  have le : OE E ≤ OE E' := fun x hx => ⟨(le_sup_left : E ≤ E') hx.1, hx.2⟩
  let _ : Algebra (OE E) (OE E') := (Subring.inclusion le).toAlgebra
  have := complO' fd'
  obtain ⟨f, hf⟩ := ps_ex (O := OE E) (maximalIdeal (OE E')) (fun i => ⟨a i, mem_coefficientRing_iff.2
    ⟨(le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), (ha i).le⟩⟩)
    fun i => mem_lam.2 (ha i)
  exact ⟨AlgHom.comp ⟨(OE E').subtype, fun _ => rfl⟩ f, fun i => congrArg Subtype.val (hf i)⟩

lemma analytic_mvPowerSeries_of_analytic_X (fd : FiniteDimensional ℚ_[l] E) (y : Ol l → MvPowerSeries σ (OE E) →ₐ[OE E] Ql l) {c : ℝ}
    (c0 : 0 ≤ c) (c1 : c < 1) (h : ∀ s i, ‖y s (X i)‖ ≤ c)
    (a : ∀ i, IsUniformLimitOfPolynomials fun s => ((y s (X i) : Ql l) : ℂ_[l])) (g) : IsUniformLimitOfPolynomials fun s => ((y s g : Ql l) : ℂ_[l]) := by
  let I : ℕ → Ideal (MvPowerSeries σ (OE E)) := fun N =>
    { carrier := {g | ∀ s, ‖y s g‖ ≤ c ^ N}
      add_mem' := fun a b s => by rw [map_add]; exact add_le (a s) (b s)
      zero_mem' := fun s => by simpa using pow_nonneg c0 N
      smul_mem' := fun r g a s => by
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le (mvPowerSeriesCompleteLocal fd σ) (y s) r)).trans (a s) }
  have hI : ∀ N, xx σ (OE E) ^ N ≤ I N := fun N => by
    induction N with
    | zero => exact fun g _ s => by rw [pow_zero]; exact pt_le (mvPowerSeriesCompleteLocal fd σ) (y s) g
    | succ N ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun r hr t ht s => ?_
      have := (xx_le_iff_X_mem (I := I 1)).2 (fun i s => by simpa using h s i) ht s
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih hr s) (by simpa using this) (norm_nonneg _) (pow_nonneg c0 N)
  have hp : ∀ p : MvPolynomial σ (OE E),
      (fun s => ((y s (algebraMap _ _ p) : Ql l) : ℂ_[l])) ∈ AnalyticFunctionAlgebra l := fun p => by
    induction p using MvPolynomial.induction_on with
    | C o =>
      convert (AnalyticFunctionAlgebra l).algebraMap_mem (o : Ql l) using 1
      funext s
      rw [alg_eq, MvPolynomial.coe_C, show (C o : MvPowerSeries σ (OE E)) = algebraMap (OE E) _ o by
        simp [MvPowerSeries.algebraMap_apply], (y s).commutes]; rfl
    | add p q hp hq =>
      convert add_mem hp hq using 1; funext s; simp [cC]
    | mul_X p i hp =>
      convert mul_mem hp (show _ ∈ AnalyticFunctionAlgebra l from a i) using 1; funext s
      simp only [map_mul, alg_eq, MvPolynomial.coe_X, Pi.mul_apply, cC]
  refine IsUniformLimitOfPolynomials₂.lim fun ε e => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e c1
  refine ⟨_, hp (truncTotal N g), fun s => ?_⟩
  have := hI N (tail g N) s
  rw [cC, cC, ← map_sub, nC, ← map_sub]
  exact this.trans hN.le

lemma analytic_baseChange_point {R : CompleteNoetherianLocalAlgebra E} (x : Ol l → PolarisedDeformation.Pt R) (h : ∀ r, IsUniformLimitOfPolynomials fun s => ((x s r : Ql l) : ℂ_[l]))
    (d : Ql l ⊗[OE E] R.R) : IsUniformLimitOfPolynomials fun s => ((bar (x s) d : Ql l) : ℂ_[l]) := by
  change _ ∈ AnalyticFunctionAlgebra l
  induction d using TensorProduct.induction_on with
  | zero => convert zero_mem (AnalyticFunctionAlgebra l) using 1; funext s; simp
  | tmul a r =>
    have := mul_mem ((AnalyticFunctionAlgebra l).algebraMap_mem a) (show _ ∈ AnalyticFunctionAlgebra l from h r)
    convert this using 2 with s
    simp [bar, cC]
  | add a b ha hb => convert add_mem ha hb using 1; funext s; simp [cC]

lemma card_le_height_variablesIdeal (fd : FiniteDimensional ℚ_[l] E) : (Nat.card σ : ℕ∞) ≤ (xx σ (OE E)).height := by
  classical
  have := Fintype.ofFinite σ
  choose f' hf using fun T : Finset σ => exists_mvPowerSeries_algHom_X_eq σ (mvPowerSeriesCompleteLocal fd σ) (fun i => if i ∈ T then (0 : (mvPowerSeriesCompleteLocal fd σ).R) else (X i : (mvPowerSeriesCompleteLocal fd σ).R))
    fun i => by
      rcases em (i ∈ T) with h | h
      · simp [h]
      · show (if i ∈ T then (0 : MvPowerSeries σ (OE E)) else X i) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd σ).R
        rw [if_neg h]; exact X_max fd i
  let f : Finset σ → MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E) := f'
  replace hf : ∀ T i, f T (X i) = (if i ∈ T then 0 else X i : MvPowerSeries σ (OE E)) := hf
  have : IsDomain (MvPowerSeries σ (OE E)) := NoZeroDivisors.to_isDomain _
  have pr : ∀ T, (RingHom.ker (f T)).IsPrime := fun T => RingHom.ker_isPrime _
  have : ∀ T : Finset σ, (T.card : ℕ∞) ≤ (RingHom.ker (f T)).height := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      have e0 := mvPowerSeries_algHom_ext_completeLocal fd (mvPowerSeriesCompleteLocal fd σ) (f := (f' (insert i T)).comp (f T)) (f' := f' (insert i T)) fun j => by
        change f (insert i T) (f T (X j)) = f (insert i T) (X j)
        rw [hf T]
        split_ifs with h
        · rw [hf, if_pos (Finset.mem_insert_of_mem h)]; exact map_zero _
        · rfl
      have e : ∀ g, f (insert i T) (f T g) = f (insert i T) g := fun g => congrArg (fun F => F g) e0
      have lt : RingHom.ker (f T) < RingHom.ker (f (insert i T)) := by
        refine lt_of_le_of_ne (fun g hg => ?_) fun c => ?_
        · rw [RingHom.mem_ker, ← e, RingHom.mem_ker.1 hg]; exact map_zero _
        · have : X i ∈ RingHom.ker (f (insert i T)) := by rw [RingHom.mem_ker, hf]; simp
          rw [← c, RingHom.mem_ker, hf, if_neg hi] at this
          have := congrArg (coeff (Finsupp.single i 1)) this
          simp [coeff_X] at this
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  rw [Nat.card_eq_fintype_card]
  refine (this Finset.univ).trans (Ideal.height_mono fun g hg => mem_variablesIdeal_iff_constantCoeff.2 ?_)
  have h1 : xx σ (OE E) ≤ RingHom.ker (f Finset.univ) := xx_le_iff_X_mem.2 fun i => by
    rw [RingHom.mem_ker, hf]; simp
  have h2 := sub_mem hg (h1 (sub_constantCoeff_mem_variableIdeal g))
  rw [sub_sub_cancel, RingHom.mem_ker] at h2
  have h3 := ((f Finset.univ).commutes (constantCoeff g)).symm.trans h2
  exact C_injective (h3.trans (map_zero _).symm)

lemma card_add_one_le_krullDim (fd : FiniteDimensional ℚ_[l] E) (R : CompleteNoetherianLocalAlgebra E) (f : R.R →ₐ[OE E] MvPowerSeries σ (OE E))
    {I : Ideal R.R} (hI : I ≤ RingHom.ker f) (h : ∀ Q : Ideal (MvPowerSeries σ (OE E)), Q.IsPrime →
      Q ≤ xx σ _ → (∀ r, f r ∈ xx σ _ → f r ∈ Q) → xx σ _ ≤ Q) :
    (Nat.card σ + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R I := by
  have := noethO fd
  let A := quotientCompleteLocal R I (hI.trans (le_maximalIdeal (RingHom.ker_ne_top _)))
  let F : A.R →ₐ[OE E] MvPowerSeries σ (OE E) := Ideal.Quotient.liftₐ I f hI
  let _ : Algebra A.R (MvPowerSeries σ (OE E)) := F.toRingHom.toAlgebra
  have e : xx σ (OE E) = RingHom.ker (constantCoeff (σ := σ) (R := OE E)) := by
    ext g; exact mem_variablesIdeal_iff_constantCoeff
  have : (xx σ (OE E)).IsPrime := e ▸ RingHom.ker_isPrime _
  let p := (xx σ (OE E)).under A.R
  have h1 := Ideal.height_le_height_add_of_liesOver p (xx σ (OE E))
  have le : p.map (algebraMap A.R (MvPowerSeries σ (OE E))) ≤ xx σ _ := Ideal.map_le_iff_le_comap.2 le_rfl
  have pr' := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk (p.map (algebraMap A.R _)))
    (I := xx σ (OE E)) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le)
  have h2 : ((xx σ (OE E)).map (Ideal.Quotient.mk (p.map (algebraMap A.R _)))).height = 0 := by
    refine Ideal.height_eq_zero_iff.2 ⟨⟨pr', bot_le⟩, fun Q ⟨hQ, _⟩ c => Ideal.map_le_iff_le_comap.2 ?_⟩
    refine h _ (Ideal.comap_isPrime _ _) ((Ideal.comap_mono c).trans ?_) fun r hr => ?_
    · rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      exact sup_le le_rfl (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact le)
    · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2]
      · exact zero_mem _
      · exact Ideal.mem_map_of_mem (algebraMap A.R _) (x := Ideal.Quotient.mk I r) hr
  rw [h2, add_zero] at h1
  have lt : p < maximalIdeal A.R := lt_of_le_of_ne (le_maximalIdeal Ideal.IsPrime.ne_top') fun c => by
    have : (l : A.R) ∈ p := c ▸ l_mem A
    rw [Ideal.mem_under, map_natCast, mem_variablesIdeal_iff_constantCoeff, map_natCast] at this
    exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.1 this)
  have h3 := (add_le_add_left ((card_le_height_variablesIdeal fd).trans h1) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  change _ ≤ ringKrullDim A.R
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h3
end TameTaylorWilesSystems.TameRingComponents
end
section

open Matrix Polynomial Module.End
open TameTaylorWilesSystems

namespace TameTaylorWilesSystems.TameRingComponents
variable {K : Type} [Field K] {a s : ℕ}

noncomputable def e0 (n : Fin s → ℕ) (hn : ∑ j, n j = a) : Fin a ≃ Σ j, Fin (n j) :=
  (Fintype.equivFinOfCardEq (by simp [hn])).symm
noncomputable def BlockScalarDiagonal₂ (n : Fin s → ℕ) (hn : ∑ j, n j = a) (c : Fin s → K) : Matrix (Fin a) (Fin a) K :=
  diagonal fun i => c (e0 n hn i).1

lemma card_fib (n : Fin s → ℕ) (hn : ∑ j, n j = a) (j : Fin s) :
    (Finset.univ.filter fun i => (e0 n hn i).1 = j).card = n j := by
  rw [← Fintype.card_subtype, Fintype.card_congr ((e0 n hn).subtypeEquiv
    (p := fun i => (e0 n hn i).1 = j) (q := fun x => x.1 = j) fun i => Iff.rfl),
    Fintype.card_congr (Equiv.sigmaSubtype j), Fintype.card_fin]

lemma prod_fib (n : Fin s → ℕ) (hn : ∑ j, n j = a) {M : Type} [CommMonoid M] (f : Fin s → M) :
    ∏ i, f (e0 n hn i).1 = ∏ j, f j ^ n j := by
  rw [← Finset.prod_fiberwise Finset.univ (fun i => (e0 n hn i).1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.1 hi).2, Finset.prod_const,
    card_fib]

lemma aeval_conj (h : GL (Fin a) K) (M : Matrix (Fin a) (Fin a) K) (p : K[X]) :
    aeval (h.val * M * h⁻¹.val) p = h.val * aeval M p * h⁻¹.val := by
  have := aeval_algHom_apply (ResidualImage.matrixConjAlgHom₂ h) M p
  rwa [ResidualImage.matrixConjAlgHom_apply, ResidualImage.matrixConjAlgHom_apply] at this
lemma aeval_diag (d : Fin a → K) (p : K[X]) : aeval (diagonal d) p = diagonal fun i => p.eval (d i) := by
  have := aeval_algHom_apply (diagonalAlgHom K : (Fin a → K) →ₐ[K] Matrix (Fin a) (Fin a) K) d p
  rw [diagonalAlgHom_apply] at this
  rw [this, diagonalAlgHom_apply]; congr 1; funext i
  have e := aeval_algHom_apply (Pi.evalAlgHom K (fun _ : Fin a => K) i) d p
  rw [Pi.evalAlgHom_apply, coe_aeval_eq_eval] at e
  exact e.symm

lemma jordanTypeEquations_conj₃ (n : Fin s → ℕ) (hn : ∑ j, n j = a) {c : Fin s → K} (hc : Function.Injective c)
    (h : GL (Fin a) K) : JordanTypeEquations n c (h.val * BlockScalarDiagonal₂ n hn c * h⁻¹.val) := by
  classical
  refine ⟨?_, fun I f g => ?_⟩
  · rw [Matrix.coe_units_inv h, charpoly_units_conj, BlockScalarDiagonal₂,
      charpoly_diagonal, prod_fib n hn (fun j => X - C (c j))]
  · rw [aeval_conj, BlockScalarDiagonal₂, aeval_diag, Matrix.submatrix_mul _ _ f id g Function.bijective_id,
      Matrix.submatrix_mul _ _ f id id Function.bijective_id]
    by_contra d
    have u := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit d)
    have r1 := Matrix.rank_of_isUnit _ u
    set A := h.val.submatrix f id
    set Δ := (diagonal fun i => ((∏ j ∈ I, (X - C (c j))).eval (c (e0 n hn i).1))).submatrix
      (id : Fin a → Fin a) id
    set B := h⁻¹.val.submatrix id g
    have r2 : (A * Δ * B).rank ≤ Δ.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [r1, Fintype.card_fin] at r2
    simp only [Δ, submatrix_id_id, rank_diagonal] at r2
    have e : ∀ i, (∏ j ∈ I, (X - C (c j))).eval (c (e0 n hn i).1) ≠ 0 ↔ (e0 n hn i).1 ∉ I := fun i => by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact ⟨fun h m => h _ m rfl, fun h j m e => h (hc e ▸ m)⟩
    have c1 : Fintype.card {i // (∏ j ∈ I, (X - C (c j))).eval (c (e0 n hn i).1) ≠ 0} =
        (Finset.univ.filter fun i => (e0 n hn i).1 ∉ I).card := by
      rw [Fintype.card_subtype]; congr 1; ext i; simp [e i]
    have c2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin a => (e0 n hn i).1 ∈ I)
    have c3 : (Finset.univ.filter fun i => (e0 n hn i).1 ∈ I).card = ∑ j ∈ I, n j := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun i => (e0 n hn i).1 ∈ I)
        (f := fun i => (e0 n hn i).1) (t := I) fun i hi => (Finset.mem_filter.1 hi).2]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← card_fib n hn j]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
    rw [Finset.card_univ, Fintype.card_fin] at c2
    omega

open Classical in
lemma roots_count {c : Fin s → K} (hc : Function.Injective c) (m : Fin s → ℕ) (j : Fin s) :
    (∏ i, (X - C (c i)) ^ m i).roots.count (c j) = m j := by
  classical
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)),
    Multiset.count_bind]
  simp only [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  change ∑ i, _ = _
  rw [Finset.sum_eq_single j (fun i _ h => by simp [hc.ne h.symm]) (by simp)]
  simp

lemma exists_conj_diagonal_of_jordanTypeEquations [IsAlgClosed K] (n : Fin s → ℕ) (hn : ∑ j, n j = a) {c : Fin s → K}
    (hc : Function.Injective c) {σ : Matrix (Fin a) (Fin a) K} (h : JordanTypeEquations n c σ) :
    ∃ g : GL (Fin a) K, σ = g.val * BlockScalarDiagonal₂ n hn c * g⁻¹.val := by
  classical
  have z : aeval σ (∏ j, (X - C (c j))) = 0 := by
    ext i i'
    have := h.2 Finset.univ (fun _ => i) (fun _ => i')
    rw [hn, Nat.sub_self] at this
    simpa [Matrix.det_fin_one] using this
  let f : Module.End K (Fin a → K) := toLin' σ
  have zf : aeval f (∏ j, (X - C (c j))) = 0 := by
    have := aeval_algHom_apply (toLinAlgEquiv' : Matrix (Fin a) (Fin a) K ≃ₐ[K] _) σ (∏ j, (X - C (c j)))
    rw [z, map_zero] at this
    rw [show f = toLinAlgEquiv' σ from rfl]; exact this
  have ss : f.IsSemisimple := ResidualImage.Good.semisimple ⟨Finset.univ.image c, by
    rwa [Finset.prod_image fun x _ y _ e => hc e]⟩
  let V : Fin s → Submodule K (Fin a → K) := fun j => eigenspace f (c j)
  have top : iSup V = ⊤ := by
    refine eq_top_iff.2 (ss.iSup_eigenspace_eq_top.symm.le.trans (iSup_le fun μ => ?_))
    by_cases hμ : ∃ j, c j = μ
    · obtain ⟨j, rfl⟩ := hμ; exact le_iSup V j
    · intro v hv
      by_contra v0
      have ev : f.HasEigenvector μ v := ⟨hv, fun e => v0 (by rw [e]; exact zero_mem _)⟩
      have := aeval_apply_of_hasEigenvector ev (p := ∏ j, (X - C (c j)))
      rw [zf, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
      refine this.elim (fun e => ?_) ev.2
      rw [eval_prod, Finset.prod_eq_zero_iff] at e
      obtain ⟨j, -, e⟩ := e
      exact hμ ⟨j, (sub_eq_zero.1 (by simpa using e)).symm⟩
  have ind : iSupIndep V := (eigenspaces_iSupIndep f).comp hc
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind top
  let b := hI.collectedBasis fun j => Module.finBasis K (V j)
  have hb : ∀ x, f (b x) = c x.1 • b x := fun x => mem_eigenspace_iff.1 (hI.collectedBasis_mem _ x)
  have dm : LinearMap.toMatrix b b f = diagonal fun x => c x.1 := by
    ext x y
    rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      diagonal_apply, Finsupp.single_apply]
    by_cases e : x = y
    · subst e; simp
    · simp [e, Ne.symm e]
  have cp : σ.charpoly = ∏ j, (X - C (c j)) ^ Module.finrank K (V j) := by
    rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix f b, dm, charpoly_diagonal,
      Fintype.prod_sigma]
    simp
  have hd : ∀ j, Module.finrank K (V j) = n j := fun j => by
    rw [← roots_count hc (fun j => Module.finrank K (V j)) j, ← cp, h.1, roots_count hc]
  let b2 := b.reindex ((Equiv.sigmaCongrRight fun j => finCongr (hd j)).trans (e0 n hn).symm)
  have hb2 : ∀ k, f (b2 k) = c (e0 n hn k).1 • b2 k := fun k => by
    rw [Module.Basis.reindex_apply, hb]; rfl
  let P := Pi.basisFun K (Fin a)
  let g : GL (Fin a) K := ⟨P.toMatrix b2, b2.toMatrix P, P.toMatrix_mul_toMatrix_flip b2,
    b2.toMatrix_mul_toMatrix_flip P⟩
  refine ⟨g, ?_⟩
  have e : σ * g.val = g.val * BlockScalarDiagonal₂ n hn c := by
    ext i k
    have := congrFun (hb2 k) i
    simp only [f, Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [BlockScalarDiagonal₂, Matrix.mul_diagonal, mul_comm]
    simpa [g, P, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using this
  calc σ = σ * g.val * g⁻¹.val := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = _ := by rw [e]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a q : ℕ} {z : OE E}

lemma isTameLiftingPair_map {R A : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (h : IsTameLiftingPair q z R Φ σ)
    (f : R.R →ₐ[OE E] A.R) : IsTameLiftingPair q z A (Φ.map f) (σ.map f) where
  hΦ i j := by
    have := map_max f (h.hΦ i j)
    by_cases e : i = j
    · subst e; simpa using this
    · simpa [e] using this
  hσ i j := by
    have := map_max f (h.hσ i j)
    by_cases e : i = j
    · subst e; simpa using this
    · simpa [e] using this
  rel := by
    have := congrArg (AlgHom.mapMatrix f (m := Fin a)) h.rel
    rwa [map_mul, map_mul, map_pow] at this

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R}

lemma uq (U : IsUniversalTameLiftingPair q z R Φ σ) {A : CompleteNoetherianLocalAlgebra E} {f f' : R.R →ₐ[OE E] A.R} (h : Φ.map f = Φ.map f')
    (h' : σ.map f = σ.map f') : f = f' := by
  obtain ⟨g, -, hg⟩ := U.2 A _ _ (isTameLiftingPair_map U.1 f)
  exact (hg f ⟨rfl, rfl⟩).trans (hg f' ⟨h.symm, h'.symm⟩).symm

noncomputable def ent (z : OE E) (Φ σ : Matrix (Fin a) (Fin a) R.R) : (Fin a × Fin a) ⊕ (Fin a × Fin a) → R.R :=
  Sum.elim (fun p => (Φ - Matrix.scalar (Fin a) (algebraMap _ R.R z)) p.1 p.2) fun p => (σ - 1) p.1 p.2
lemma ent_max (h : IsTameLiftingPair q z R Φ σ) (i) : ent z Φ σ i ∈ maximalIdeal R.R := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · exact h.hΦ i j
  · exact h.hσ i j

lemma tamePoint_of_entries {A : CompleteNoetherianLocalAlgebra E} {B : Type} [CommRing B] [Algebra (OE E) B] (j : A.R →ₐ[OE E] B)
    (hj : Function.Injective j) (e : (Fin a × Fin a) ⊕ (Fin a × Fin a) → A.R)
    (he : ∀ i, e i ∈ maximalIdeal A.R) {Φ' σ' : Matrix (Fin a) (Fin a) B}
    (h1 : ∀ i k, j (e (.inl (i, k))) = (Φ' - Matrix.scalar (Fin a) (algebraMap _ B z)) i k)
    (h2 : ∀ i k, j (e (.inr (i, k))) = (σ' - 1) i k) (rel : Φ' * σ' = σ' ^ q * Φ') :
    IsTameLiftingPair q z A (Matrix.scalar (Fin a) (algebraMap _ A.R z) + Matrix.of fun i k => e (.inl (i, k)))
      (1 + Matrix.of fun i k => e (.inr (i, k))) ∧
    (Matrix.scalar (Fin a) (algebraMap _ A.R z) + Matrix.of fun i k => e (.inl (i, k))).map j = Φ' ∧
    (1 + Matrix.of fun i k => e (.inr (i, k))).map j = σ' := by
  have m1 : (Matrix.scalar (Fin a) (algebraMap _ A.R z) + Matrix.of fun i k => e (.inl (i, k))).map j
      = Φ' := by
    ext i k; have := h1 i k
    by_cases h : i = k
    · subst h; simp at this ⊢; rw [this]; ring
    · simp [h] at this ⊢; exact this
  have m2 : (1 + Matrix.of fun i k => e (.inr (i, k))).map j = σ' := by
    ext i k; have := h2 i k
    by_cases h : i = k
    · subst h; simp at this ⊢; rw [this]; ring
    · simp [h] at this ⊢; exact this
  refine ⟨⟨fun i k => by simpa using he (.inl (i, k)), fun i k => by simpa using he (.inr (i, k)), ?_⟩,
    m1, m2⟩
  have inj : Function.Injective (AlgHom.mapMatrix j (m := Fin a)) := Matrix.map_injective hj
  refine inj ?_
  rw [map_mul, map_mul, map_pow]
  simp only [AlgHom.mapMatrix_apply, m1, m2]; exact rel

variable (fd : FiniteDimensional ℚ_[l] E)
include fd

lemma phi_ex (U : IsUniversalTameLiftingPair q z R Φ σ) : ∃ φ : MvPowerSeries ((Fin a × Fin a) ⊕ (Fin a × Fin a)) (OE E) →ₐ[OE E] R.R,
    (∀ i, φ (X i) = ent z Φ σ i) ∧ Function.Surjective φ := by
  obtain ⟨φ, hφ⟩ := exists_mvPowerSeries_algHom_X_eq _ R (ent z Φ σ) (ent_max U.1)
  refine ⟨φ, hφ, ?_⟩
  have : Nontrivial R.R := inferInstance
  obtain ⟨A, π, j, hj, sπ, e⟩ := fac (mvPowerSeriesCompleteLocal fd _) φ
  obtain ⟨T, m1, m2⟩ := tamePoint_of_entries j hj (fun i => π (X i : (mvPowerSeriesCompleteLocal fd _).R))
    (fun i => map_max (R := mvPowerSeriesCompleteLocal fd _) π (X_max fd i))
    (Φ' := Φ) (σ' := σ) (fun i k => (e _).trans (hφ _)) (fun i k => (e _).trans (hφ _)) U.1.rel
  obtain ⟨f, hf, -⟩ := U.2 A _ _ T
  have : j.comp f = AlgHom.id _ _ := uq U (by rw [AlgHom.coe_comp, ← Matrix.map_map, hf.1, m1]; simp)
    (by rw [AlgHom.coe_comp, ← Matrix.map_map, hf.2, m2]; simp)
  intro r
  obtain ⟨g, hg⟩ := sπ (f r)
  exact ⟨g, (e g).symm.trans ((congrArg j hg).trans (congrArg (fun F => F r) this))⟩

lemma mkPt (U : IsUniversalTameLiftingPair q z R Φ σ) {Φ' σ' : Matrix (Fin a) (Fin a) (Ql l)}
    (h1 : ∀ i k, ‖(Φ' - Matrix.scalar (Fin a) (z : Ql l)) i k‖ < 1) (h2 : ∀ i k, ‖(σ' - 1) i k‖ < 1)
    (rel : Φ' * σ' = σ' ^ q * Φ') : ∃ x : PolarisedDeformation.Pt R, Φ.map x = Φ' ∧ σ.map x = σ' := by
  obtain ⟨y, hy⟩ := pt_ex fd (σ := (Fin a × Fin a) ⊕ (Fin a × Fin a))
    (Sum.elim (fun p : Fin a × Fin a => (Φ' - Matrix.scalar (Fin a) (z : Ql l)) p.1 p.2)
      fun p : Fin a × Fin a => (σ' - 1) p.1 p.2)
    fun i => by rcases i with ⟨i, k⟩ | ⟨i, k⟩; exacts [h1 i k, h2 i k]
  obtain ⟨A, π, j, hj, -, e⟩ := fac (mvPowerSeriesCompleteLocal fd _) y
  obtain ⟨T, m1, m2⟩ := tamePoint_of_entries j hj (fun i => π (X i : (mvPowerSeriesCompleteLocal fd _).R))
    (fun i => map_max (R := mvPowerSeriesCompleteLocal fd _) π (X_max fd i))
    (Φ' := Φ') (σ' := σ') (fun i k => (e _).trans (hy _)) (fun i k => (e _).trans (hy _)) rel
  obtain ⟨f, hf, -⟩ := U.2 A _ _ T
  exact ⟨j.comp f, by rw [AlgHom.coe_comp, ← Matrix.map_map, hf.1, m1],
    by rw [AlgHom.coe_comp, ← Matrix.map_map, hf.2, m2]⟩

lemma ps_bd {ι : Type} [Finite ι] (y : MvPowerSeries ι (OE E) →ₐ[OE E] Ql l) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ i, ‖y (X i)‖ ≤ c) (N : ℕ) : ∀ g ∈ xx ι (OE E) ^ N, ‖y g‖ ≤ c ^ N := by
  let I : ℕ → Ideal (MvPowerSeries ι (OE E)) := fun N =>
    { carrier := {g | ‖y g‖ ≤ c ^ N}
      add_mem' := fun a b => by rw [Set.mem_ofPred_eq, map_add]; exact add_le a b
      zero_mem' := by simpa using pow_nonneg c0 N
      smul_mem' := fun r g a => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le (mvPowerSeriesCompleteLocal fd ι) y r)).trans a }
  suffices xx ι (OE E) ^ N ≤ I N from fun g hg => this hg
  induction N with
  | zero =>
    intro g _
    change ‖y g‖ ≤ c ^ 0
    rw [pow_zero]; exact pt_le (mvPowerSeriesCompleteLocal fd ι) y g
  | succ N ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun r hr t ht => ?_
    have := (xx_le_iff_X_mem (I := I 1)).2 (fun i => by
      change ‖y (X i)‖ ≤ c ^ 1; rw [pow_one]; exact h i) ht
    change ‖y (r * t)‖ ≤ c ^ (N + 1)
    change ‖y t‖ ≤ c ^ 1 at this
    rw [map_mul, norm_mul, pow_succ]
    exact mul_le_mul (ih hr) (by simpa using this) (norm_nonneg _) (pow_nonneg c0 N)

lemma mvPowerSeries_point_ext {ι : Type} [Finite ι] {y y' : MvPowerSeries ι (OE E) →ₐ[OE E] Ql l}
    (h : ∀ i, y (X i) = y' (X i)) : y = y' := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, c0, c1, hc⟩ : ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ i, ‖y (X i)‖ ≤ c := by
    rcases isEmpty_or_nonempty ι with e | e
    · exact ⟨0, le_rfl, one_pos, fun i => e.elim i⟩
    · obtain ⟨i₀, -, hi⟩ := Finset.univ.exists_max_image (fun i => ‖y (X i)‖) Finset.univ_nonempty
      exact ⟨_, norm_nonneg _, pt_lt y (X_max fd i₀), fun i => hi i (Finset.mem_univ _)⟩
  have hc' : ∀ i, ‖y' (X i)‖ ≤ c := fun i => h i ▸ hc i
  let ι' := IsScalarTower.toAlgHom (OE E) (MvPolynomial ι (OE E)) (MvPowerSeries ι (OE E))
  have h2 : AlgHom.comp y ι' = AlgHom.comp y' ι' := MvPolynomial.algHom_ext fun i => by
    have : ι' (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
    exact (congrArg y this).trans ((h i).trans (congrArg y' this).symm)
  refine AlgHom.ext fun g => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => ?_))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e c1
  have t := tail g N
  have a1 := ps_bd fd y c0 hc N _ t
  have a2 := ps_bd fd y' c0 hc' N _ t
  have h6 : y (algebraMap (MvPolynomial ι (OE E)) (MvPowerSeries ι (OE E)) (truncTotal N g)) =
    y' (algebraMap (MvPolynomial ι (OE E)) (MvPowerSeries ι (OE E)) (truncTotal N g)) := AlgHom.congr_fun h2 _
  rw [map_sub, h6] at a1
  rw [map_sub] at a2
  have := sub_le a1 a2
  rw [sub_sub_sub_cancel_right] at this
  linarith

lemma tame_point_ext (U : IsUniversalTameLiftingPair q z R Φ σ) {x x' : PolarisedDeformation.Pt R} (h1 : Φ.map x = Φ.map x') (h2 : σ.map x = σ.map x') :
    x = x' := by
  obtain ⟨φ, hφ, sφ⟩ := phi_ex fd U
  have := mvPowerSeries_point_ext fd (y := x.comp φ) (y' := x'.comp φ) fun i => by
    simp only [AlgHom.comp_apply, hφ]
    rcases i with ⟨i, k⟩ | ⟨i, k⟩
    · have := congrFun₂ h1 i k
      by_cases e : i = k
      · subst e; simpa [ent] using this
      · simpa [ent, e] using this
    · have := congrFun₂ h2 i k
      by_cases e : i = k
      · subst e; simpa [ent] using this
      · simpa [ent, e] using this
  refine AlgHom.ext fun r => ?_
  obtain ⟨g, rfl⟩ := sφ r
  exact AlgHom.congr_fun this g

lemma curve (U : IsUniversalTameLiftingPair q z R Φ σ) (Φ' σ' : Ol l → Matrix (Fin a) (Fin a) (Ql l)) {c : ℝ} (c1 : c < 1)
    (b1 : ∀ s, EntrywiseNormLe c (Φ' s - Matrix.scalar (Fin a) (z : Ql l))) (b2 : ∀ s, EntrywiseNormLe c (σ' s - 1))
    (rel : ∀ s, Φ' s * σ' s = σ' s ^ q * Φ' s) (a1 : HasAnalyticEntries Φ') (a2 : HasAnalyticEntries σ') :
    ∃ x : Ol l → PolarisedDeformation.Pt R, (∀ s, Φ.map (x s) = Φ' s ∧ σ.map (x s) = σ' s) ∧
      ∀ d, IsUniformLimitOfPolynomials fun s => ((bar (x s) d : Ql l) : ℂ_[l]) := by
  replace b1 : ∀ s, EntrywiseNormLe (max c 0) (Φ' s - Matrix.scalar (Fin a) (z : Ql l)) :=
    fun s i k => (b1 s i k).trans (le_max_left _ _)
  replace b2 : ∀ s, EntrywiseNormLe (max c 0) (σ' s - 1) := fun s i k => (b2 s i k).trans (le_max_left _ _)
  have c0 : 0 ≤ max c 0 := le_max_right _ _
  replace c1 : max c 0 < 1 := max_lt c1 one_pos
  choose x hx using fun s => mkPt fd U (fun i k => lt_of_le_of_lt (b1 s i k) c1)
    (fun i k => lt_of_le_of_lt (b2 s i k) c1) (rel s)
  refine ⟨x, hx, analytic_baseChange_point x fun r => ?_⟩
  obtain ⟨φ, hφ, sφ⟩ := phi_ex fd U
  obtain ⟨g, rfl⟩ := sφ r
  have key : ∀ s i, (x s).comp φ (X i) = Sum.elim (fun p : Fin a × Fin a =>
      (Φ' s - Matrix.scalar (Fin a) (z : Ql l)) p.1 p.2) (fun p : Fin a × Fin a => (σ' s - 1) p.1 p.2) i :=
    fun s i => by
      rw [AlgHom.comp_apply, hφ]
      rcases i with ⟨i, k⟩ | ⟨i, k⟩
      · rw [← (hx s).1]; by_cases e : i = k
        · subst e; simp [ent]; rfl
        · simp [ent, e]
      · rw [← (hx s).2]; by_cases e : i = k
        · subst e; simp [ent]
        · simp [ent, e]
  have := analytic_mvPowerSeries_of_analytic_X fd (fun s => (x s).comp φ) c0 c1 (fun s i => by
      rw [key]; rcases i with ⟨i, k⟩ | ⟨i, k⟩; exacts [b1 s i k, b2 s i k])
    (fun i => by
      simp only [key]
      rcases i with ⟨i, k⟩ | ⟨i, k⟩
      · have := (AnS l a).sub_mem a1 (HasAnalyticEntries.const (Matrix.scalar (Fin a) (z : Ql l)))
        exact this i k
      · have := (AnS l a).sub_mem a2 (HasAnalyticEntries.const 1)
        exact this i k) g
  exact this
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Polynomial
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
section
variable {A B : Type} [CommRing A] [CommRing B] {a s : ℕ}

lemma map_aeval (f : A →+* B) (σ : Matrix (Fin a) (Fin a) A) (p : A[X]) :
    (aeval σ p).map f = aeval (σ.map f) (p.map f) := by
  change f.mapMatrix _ = _
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext r i k
  by_cases h : i = k <;> simp [h, Matrix.algebraMap_eq_diagonal]

lemma typeIdeal_le_ker_iff (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (f : A →+* B) :
    tyI n c σ ≤ RingHom.ker f ↔ JordanTypeEquations n (fun j => f (c j)) (σ.map f) := by
  have e1 : (σ.charpoly - ∏ j, (X - C (c j)) ^ n j).map f =
      (σ.map f).charpoly - ∏ j, (X - C (f (c j))) ^ n j := by
    rw [Polynomial.map_sub, Matrix.charpoly_map, Polynomial.map_prod]
    simp [Polynomial.map_pow, Polynomial.map_sub]
  have e2 : ∀ I : Finset (Fin s), (aeval σ (∏ j ∈ I, (X - C (c j)))).map f =
      aeval (σ.map f) (∏ j ∈ I, (X - C (f (c j)))) := fun I => by
    rw [map_aeval, Polynomial.map_prod]
    simp [Polynomial.map_sub]
  rw [tyI, Ideal.span_le, Set.union_subset_iff]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h I g g' => ?_, fun h => ?_⟩
  · rw [← sub_eq_zero, ← e1]; ext i
    rw [coeff_map]; exact h ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    change f _ = 0
    rw [← coeff_map, e1, h, sub_self, coeff_zero]
  · have := h ⟨I, g, g', rfl⟩
    change f _ = 0 at this
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, e2] at this
    exact this
  · rintro _ ⟨I, g, g', rfl⟩
    change f _ = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, e2]
    exact h I g g'

lemma conj_pow {P P' M : Matrix (Fin a) (Fin a) A} (h : P' * P = 1) (k : ℕ) :
    (P * M * P') ^ k = P * M ^ k * P' := by
  induction k with
  | zero => simp [mul_eq_one_comm.1 h]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * M ^ k * P' * (P * M * P') = P * M ^ k * (P' * P) * M * P' := by noncomm_ring
      _ = _ := by rw [h, mul_one]; noncomm_ring
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n a s : ℕ}

lemma inV {R : CompleteNoetherianLocalAlgebra E} {σ : Matrix (Fin a) (Fin a) R.R} (m : Fin s → ℕ) (c : Fin s → OE E) (x : PolarisedDeformation.Pt R) :
    x ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ) ↔ JordanTypeEquations m (fun j => (c j : Ql l)) (σ.map x) := by
  change tyI m _ σ ≤ RingHom.ker (x : R.R →+* Ql l) ↔ _
  rw [typeIdeal_le_ker_iff]
  exact Iff.of_eq (congrArg₂ _ (funext fun j => x.commutes (c j)) rfl)

lemma analyticMatrix_scale (U : Mx l n) : HasAnalyticEntries fun s : Ol l => sc (s : Ql l) U := fun i j => by
  have : (fun y : Ol l => ((sc (y : Ql l) U i j : Ql l) : ℂ_[l])) =
      fun y : Ol l => ((((C (U i j) * X ^ (j.val - i.val) : (Ql l)[X])).eval (y : Ql l) : Ql l) : ℂ_[l]) :=
    funext fun y => by
      rw [eval_mul, eval_C, eval_pow, eval_X]
      simp only [sc, Matrix.of_apply]
      rw [mul_comm]
  rw [this]; exact IsUniformLimitOfPolynomials₂.poly _
lemma analyticMatrix_mul {U V : Ol l → Mx l n} (h : HasAnalyticEntries U) (h' : HasAnalyticEntries V) : HasAnalyticEntries fun s => U s * V s :=
  (AnS l n).mul_mem h h'
lemma analyticMatrix_add {U V : Ol l → Mx l n} (h : HasAnalyticEntries U) (h' : HasAnalyticEntries V) : HasAnalyticEntries fun s => U s + V s :=
  (AnS l n).add_mem h h'
lemma analyticMatrix_sub {U V : Ol l → Mx l n} (h : HasAnalyticEntries U) (h' : HasAnalyticEntries V) : HasAnalyticEntries fun s => U s - V s :=
  (AnS l n).sub_mem h h'
lemma analyticMatrix_pow {U : Ol l → Mx l n} (h : HasAnalyticEntries U) (k : ℕ) : HasAnalyticEntries fun s => U s ^ k :=
  (AnS l n).pow_mem h k
lemma analyticMatrix_smul {U : Ol l → Mx l n} (h : HasAnalyticEntries U) : HasAnalyticEntries fun s => (s : Ql l) • U s := by
  have := analyticMatrix_mul (HasAnalyticEntries.lin (1 : Mx l n)) h
  simpa using this
lemma anM_uinv_of_anM {U : Ol l → Mx l n} (h : HasAnalyticEntries U) : HasAnalyticEntries fun s => uinv (U s) := by
  have : ∀ t : Finset ℕ, HasAnalyticEntries fun s => ∑ i ∈ t, (1 - U s) ^ i := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using HasAnalyticEntries.const (0 : Mx l n)
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact analyticMatrix_add (analyticMatrix_pow (analyticMatrix_sub (HasAnalyticEntries.const 1) h) i) ih
  exact this _
lemma le_one_uinv_of_le_one {U : Mx l n} (h : EntrywiseNormLe 1 U) : EntrywiseNormLe 1 (uinv U) := by
  have h1 : EntrywiseNormLe 1 (1 - U) := EntrywiseNormLe.one.sub h
  have : ∀ t : Finset ℕ, EntrywiseNormLe 1 (∑ i ∈ t, (1 - U) ^ i) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using EntrywiseNormLe.zero (l := l) (n := n) zero_le_one
    | insert i t hi ih => rw [Finset.sum_insert hi]; exact (h1.pow i).add ih
  exact this _
lemma exists_entry_bound_ge_one (U : Mx l n) : ∃ C, 1 ≤ C ∧ EntrywiseNormLe C U := by
  classical
  have h0 : 0 ≤ ∑ i, ∑ j, ‖U i j‖ := by positivity
  refine ⟨1 + ∑ i, ∑ j, ‖U i j‖, by linarith, fun i j => ?_⟩
  have a : ∑ j, ‖U i j‖ ≤ ∑ i, ∑ j, ‖U i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖U i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have b : ‖U i j‖ ≤ ∑ j, ‖U i j‖ :=
    Finset.single_le_sum (f := fun j => ‖U i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  linarith
lemma inv_uniq {U V V' : Mx l n} (h : U * V = 1) (h' : U * V' = 1) : V = V' := by
  have := congrArg (V * ·) h'
  simp only [← mul_assoc, mul_eq_one_comm.1 h, one_mul, mul_one] at this
  exact this.symm
lemma le_small {U : Mx l n} (h : ∀ i j, ‖U i j‖ < 1) : ∃ d < 1, EntrywiseNormLe d U := by
  classical
  obtain ⟨d, d0, d1, h⟩ := exists_lt (X := U) h
  exact ⟨d, d1, h⟩
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Polynomial Filter
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n a s q : ℕ} {z : OE E}

lemma sc_diag (y : Ql l) (d : Fin n → Ql l) : sc y (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j; by_cases h : i = j
  · subst h; simp [sc]
  · simp [sc, h]
lemma sc_J1 {y : Ql l} {U : Mx l n} (h : J 1 (U - 1)) : J 1 (sc y U - 1) := by
  rw [← sc_id y, ← sc_sub]
  intro i j x
  simp only [sc, Matrix.of_apply]; rw [h i j x, mul_zero]
lemma J0_of {U : Mx l n} (h : J 1 (U - 1)) : J 0 U := by
  intro i j x
  have := h i j (by omega)
  have e : (1 : Mx l n) i j = 0 := Matrix.one_apply_ne (fun e => by subst e; omega)
  simpa [e] using this
lemma sc_int {U : Mx l n} (h : J 1 (U - 1)) : ∀ᶠ m : ℕ in atTop, EntrywiseNormLe 1 (sc ((l : Ql l) ^ m) U) := by
  obtain ⟨B, B1, hB⟩ := exists_entry_bound_ge_one U
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l).mul_const B
  rw [zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds one_pos)] with m hm i j
  simp only [sc, Matrix.of_apply, norm_mul, norm_pow]
  by_cases e : i = j
  · subst e; have := h i i (by omega); simp at this; simp [sub_eq_zero.1 this]
  by_cases x : j.val < i.val
  · simp [J0_of h i j x]
  have k1 : 1 ≤ j.val - i.val := by
    have : i.val ≠ j.val := fun c => e (Fin.ext c)
    omega
  have p1 : (‖(l : Ql l)‖ ^ m) ^ (j.val - i.val) ≤ ‖(l : Ql l)‖ ^ m :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) norm_l.le) (by omega)
  calc (‖(l : Ql l)‖ ^ m) ^ (j.val - i.val) * ‖U i j‖ ≤ ‖(l : Ql l)‖ ^ m * B :=
        mul_le_mul p1 (hB i j) (norm_nonneg _) (by positivity)
    _ ≤ 1 := hm

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (fd : FiniteDimensional ℚ_[l] E)
  (U : IsUniversalTameLiftingPair q z R Φ σ) (m : Fin s → ℕ) (hn : ∑ j, m j = a) (c : Fin s → OE E) (hc : IsRegularTameRootsOfUnity q c)
include fd U hc

lemma cv (P P' W : Ol l → Mx l a) (hP : ∀ t, P t * P' t = 1) (aP : HasAnalyticEntries P) (aP' : HasAnalyticEntries P') (aW : HasAnalyticEntries W)
    (comm : ∀ t, W t * BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) = BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) * W t)
    {e : ℝ} (e1 : e < 1) (b1 : ∀ t, EntrywiseNormLe e (P t * W t * P' t))
    (b2 : ∀ t, EntrywiseNormLe e (P t * BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) * P' t - 1)) :
    ∃ x : Ol l → PolarisedDeformation.Pt R, (∀ t, x t ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ) ∧
      Φ.map (x t) = Matrix.scalar (Fin a) (z : Ql l) + P t * W t * P' t ∧
      σ.map (x t) = P t * BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) * P' t) ∧
      ∀ d, IsUniformLimitOfPolynomials fun t => ((bar (x t) d : Ql l) : ℂ_[l]) := by
  set D := BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l))
  have hP' : ∀ t, P' t * P t = 1 := fun t => mul_eq_one_comm.1 (hP t)
  have Dq : D ^ q = D := by
    simp only [D, BlockScalarDiagonal₂, Matrix.diagonal_pow]
    congr 1; funext i
    exact congrArg Subtype.val (hc.2 _).1
  have sc_c : ∀ (M : Mx l a), Matrix.scalar (Fin a) (z : Ql l) * M = M * Matrix.scalar (Fin a) (z : Ql l) :=
    fun M => (Matrix.scalar_commute _ (fun _ => Commute.all _ _) M)
  obtain ⟨x, hx, an⟩ := curve fd U (fun t => Matrix.scalar (Fin a) (z : Ql l) + P t * W t * P' t)
    (fun t => P t * D * P' t) e1 (fun t => by simpa using b1 t) b2 (fun t => by
      rw [conj_pow (hP' t), Dq]
      have e1 : P t * W t * P' t * (P t * D * P' t) = P t * D * P' t * (P t * W t * P' t) := by
        calc _ = P t * W t * (P' t * P t) * D * P' t := by noncomm_ring
          _ = P t * (W t * D) * P' t := by rw [hP', mul_one]; noncomm_ring
          _ = P t * (D * W t) * P' t := by rw [comm t]
          _ = P t * D * (P' t * P t) * W t * P' t := by rw [hP', mul_one]; noncomm_ring
          _ = _ := by noncomm_ring
      rw [add_mul, mul_add, sc_c, e1])
    (analyticMatrix_add (HasAnalyticEntries.const _) (analyticMatrix_mul (analyticMatrix_mul aP aW) aP')) (analyticMatrix_mul (analyticMatrix_mul aP (HasAnalyticEntries.const _)) aP')
  refine ⟨x, fun t => ⟨?_, hx t⟩, an⟩
  rw [inV, (hx t).2]
  exact jordanTypeEquations_conj₃ m hn (fun i j e => hc.1 (Subtype.ext e))
    ⟨P t, P' t, hP t, hP' t⟩
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma J1_of {U : Mx l n} (h : J 0 U) (d : ∀ i, U i i = 1) : J 1 (U - 1) := by
  intro i j x
  rcases Nat.lt_or_ge j.val i.val with y | y
  · have e : (1 : Mx l n) i j = 0 := Matrix.one_apply_ne (fun e => by subst e; omega)
    simp [h i j (by omega), e]
  · have : i = j := Fin.ext (by omega)
    subst this; simp [d]

lemma exists_iwasawa_decomposition₉ (h : GL (Fin n) (Ql l)) : ∃ G G' u u' : Mx l n, ∃ t : Fin n → Ql l, EntrywiseNormLe 1 G ∧ EntrywiseNormLe 1 G' ∧
    G * G' = 1 ∧ J 1 (u - 1) ∧ J 1 (u' - 1) ∧ u * u' = 1 ∧ (∀ i, t i ≠ 0) ∧
    h.val = G * u * Matrix.diagonal t ∧ h⁻¹.val = Matrix.diagonal (fun i => (t i)⁻¹) * u' * G' := by
  obtain ⟨g₀, hg⟩ := LiftingRingComputation.iwasawa (O := Ol l) h
  set M := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) g₀
  have eG : (gen (fun _ => g₀) 1).val = M.val := rfl
  have eG' : (gen (fun _ => g₀⁻¹) 1).val = M⁻¹.val := by
    simp only [gen, M, map_inv]
  set b := M⁻¹ * h
  have hb : J 0 b.val := fun i j x => hg i j x
  have det : b.val.det ≠ 0 := b.isUnit.map Matrix.detMonoidHom |>.ne_zero
  rw [Matrix.det_of_isUpperTriangular (fun i j x => hb i j x)] at det
  have t0 : ∀ i, b.val i i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 det i (Finset.mem_univ i)
  set u := b.val * Matrix.diagonal fun i => (b.val i i)⁻¹
  have hu : J 0 u := by simpa using hb.mul (J.diag _)
  have du : ∀ i, u i i = 1 := fun i => by
    show (b.val * Matrix.diagonal fun i => (b.val i i)⁻¹ : Mx l n) i i = 1
    rw [Matrix.mul_diagonal, mul_inv_cancel₀ (t0 i)]
  obtain ⟨s1, s2, s3⟩ := mul_uinv_and_uinv_mul_and_bound (J1_of hu du)
  have du' : ∀ i, uinv u i i = 1 := fun i => by
    have := congrFun₂ s1 i i
    rw [J.mul_diag hu s3, du, one_mul] at this; simpa using this
  have TT : Matrix.diagonal (fun i => (b.val i i)⁻¹) * Matrix.diagonal (fun i => b.val i i) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; simp [t0]
  have TT' : Matrix.diagonal (fun i => b.val i i) * Matrix.diagonal (fun i => (b.val i i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; simp [t0]
  have eh : h.val = M.val * u * Matrix.diagonal fun i => b.val i i := by
    simp only [u, Matrix.mul_assoc, TT, Matrix.mul_one]
    simp [b]
  refine ⟨M.val, M⁻¹.val, u, uinv u, fun i => b.val i i, eG ▸ le_gen _ 1, eG' ▸ le_gen _ 1,
    by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], J1_of hu du, J1_of s3 du', s1, t0, eh, ?_⟩
  refine inv_uniq (U := h.val) (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) ?_
  rw [eh]
  calc M.val * u * Matrix.diagonal (fun i => b.val i i) *
      (Matrix.diagonal (fun i => (b.val i i)⁻¹) * uinv u * M⁻¹.val)
      = M.val * u * (Matrix.diagonal (fun i => b.val i i) * Matrix.diagonal (fun i => (b.val i i)⁻¹))
        * uinv u * M⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [TT', Matrix.mul_one, Matrix.mul_assoc M.val, s1, Matrix.mul_one, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Polynomial Filter
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s q : ℕ} {z : OE E}
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (fd : FiniteDimensional ℚ_[l] E)
  (U : IsUniversalTameLiftingPair q z R Φ σ) (m : Fin s → ℕ) (hn : ∑ j, m j = a) (c : Fin s → OE E) (hc : IsRegularTameRootsOfUnity q c)
include fd U hc

lemma ent_lt (x : PolarisedDeformation.Pt R) : ∃ e < 1, EntrywiseNormLe e (Φ.map x - Matrix.scalar (Fin a) (z : Ql l)) ∧
    EntrywiseNormLe e (σ.map x - 1) := by
  have a1 : ∀ i k, ‖(Φ.map x - Matrix.scalar (Fin a) (z : Ql l)) i k‖ < 1 := fun i k => by
    have := pt_lt x (U.1.hΦ i k)
    by_cases e : i = k
    · subst e; simp at this ⊢; exact this
    · simpa [e] using this
  have a2 : ∀ i k, ‖(σ.map x - 1) i k‖ < 1 := fun i k => by
    have := pt_lt x (U.1.hσ i k)
    by_cases e : i = k
    · subst e; simp at this ⊢; exact this
    · simpa [e] using this
  obtain ⟨e, e1, h⟩ := le_small a1
  obtain ⟨e', e1', h'⟩ := le_small a2
  exact ⟨max e e', max_lt e1 e1', fun i k => (h i k).trans (le_max_left _ _),
    fun i k => (h' i k).trans (le_max_right _ _)⟩

lemma move (x : PolarisedDeformation.Pt R) (hx : x ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ)) (d : Ql l ⊗[OE E] R.R) (hd : bar x d ≠ 0) :
    ∃ G G' v v' W : Mx l a, EntrywiseNormLe 1 G ∧ EntrywiseNormLe 1 G' ∧ G * G' = 1 ∧ EntrywiseNormLe 1 v ∧ EntrywiseNormLe 1 v' ∧ J 1 (v - 1) ∧
      v * v' = 1 ∧ W * BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) = BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) * W ∧
      (∃ e < 1, EntrywiseNormLe e W) ∧ ∃ y ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ),
        Φ.map y = Matrix.scalar (Fin a) (z : Ql l) + G * v * W * v' * G' ∧
        σ.map y = G * v * BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) * v' * G' ∧ bar y d ≠ 0 := by
  set D := BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) with hD
  have hc' : Function.Injective fun j => (c j : Ql l) := fun i j e => hc.1 (Subtype.ext e)
  have Trel : Φ.map x * σ.map x = σ.map x ^ q * Φ.map x := by
    have := congrArg (AlgHom.mapMatrix x (m := Fin a)) U.1.rel
    rwa [map_mul, map_mul, map_pow] at this
  obtain ⟨h, hh⟩ := exists_conj_diagonal_of_jordanTypeEquations m hn hc' ((inV m c x).1 hx)
  set Φx := Φ.map x with hΦx
  set σx := σ.map x with hσx
  set Z := Matrix.scalar (Fin a) (z : Ql l)
  have Dq : D ^ q = D := by
    simp only [D, BlockScalarDiagonal₂, Matrix.diagonal_pow]
    congr 1; funext i
    exact congrArg Subtype.val (hc.2 _).1
  have h1 : h.val * h⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : h⁻¹.val * h.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have σq : σx ^ q = σx := by rw [hh, conj_pow h2, Dq]
  have eZ : ∀ M : Mx l a, Z * M = M * Z := fun M => Matrix.scalar_commute _ (fun _ => Commute.all _ _) M
  have comm0 : (Φx - Z) * σx = σx * (Φx - Z) := by
    have := Trel; rw [σq] at this
    rw [sub_mul, mul_sub, eZ, this]
  set W0 := h⁻¹.val * (Φx - Z) * h.val with hW0
  have eW0 : h.val * W0 * h⁻¹.val = Φx - Z := by
    simp only [W0, ← Matrix.mul_assoc, h1, Matrix.one_mul]; rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have eD : h⁻¹.val * σx * h.val = D := by
    rw [hh]; simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]; rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have cW0 : W0 * D = D * W0 := by
    rw [← eD]
    calc W0 * (h⁻¹.val * σx * h.val) = h⁻¹.val * ((Φx - Z) * σx) * h.val := by
          simp only [W0, Matrix.mul_assoc]; rw [← Matrix.mul_assoc h.val, h1, Matrix.one_mul]
      _ = h⁻¹.val * (σx * (Φx - Z)) * h.val := by rw [comm0]
      _ = _ := by simp only [W0, Matrix.mul_assoc]; rw [← Matrix.mul_assoc h.val h⁻¹.val, h1, Matrix.one_mul]
  obtain ⟨e, e1, he1, he2⟩ := ent_lt fd U c hc x
  have s1c : ∀ t : Ol l, (t : Ql l) • W0 * D = D * ((t : Ql l) • W0) := fun t => by
    rw [smul_mul_assoc, cW0, mul_smul_comm]
  have s1b1 : ∀ t : Ol l, EntrywiseNormLe e (h.val * ((t : Ql l) • W0) * h⁻¹.val) := fun t => by
    rw [Matrix.mul_smul, Matrix.smul_mul, eW0]
    have := he1.smul (a := (t : Ql l)) (LocalLiftingRing.B.nle t)
    rwa [one_mul] at this
  have s1b2 : ∀ _t : Ol l, EntrywiseNormLe e (h.val * D * h⁻¹.val - 1) := fun _ => by
    rw [← hh]; exact he2
  obtain ⟨x1, hx1, an1⟩ := cv fd U m hn c hc (fun _ => h.val) (fun _ => h⁻¹.val) (fun t => (t : Ql l) • W0)
    (fun _ => h1) (HasAnalyticEntries.const _) (HasAnalyticEntries.const _) (HasAnalyticEntries.lin W0) s1c e1 s1b1 s1b2
  have lk : ∀ k : ℕ, (((l : Ol l) ^ k : Ol l) : Ql l) = (l : Ql l) ^ k := fun k => by push_cast; rfl
  have x11 : x1 1 = x := tame_point_ext fd U (by
      rw [(hx1 1).2.1]; simp only [OneMemClass.coe_one, one_smul]; rw [eW0]; abel)
    (by rw [(hx1 1).2.2, ← hh])
  have ev1 := eventually_ne_zero_at_prime_pow_of_an (f := fun t => bar (x1 t) d) (an1 d) (y := 1) (by rw [x11]; exact hd)
  obtain ⟨G, G', u, u', tt, G1, G1', GG, ju, ju', uu, t0, eh, eh'⟩ := exists_iwasawa_decomposition₉ h
  have GG' : G' * G = 1 := mul_eq_one_comm.1 GG
  set Tm := Matrix.diagonal tt
  set Tm' := Matrix.diagonal fun i => (tt i)⁻¹
  have TT : Tm * Tm' = 1 := by simp only [Tm, Tm', Matrix.diagonal_mul_diagonal]; simp [t0]
  have TD : Tm * D = D * Tm := by simp only [Tm, D, BlockScalarDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm]
  have TD' : Tm' * D = D * Tm' := by simp only [Tm', D, BlockScalarDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm]
  set W1 := Tm * W0 * Tm'
  have cW1 : W1 * D = D * W1 := by
    simp only [W1, Matrix.mul_assoc]; rw [TD', ← Matrix.mul_assoc W0, cW0, Matrix.mul_assoc D,
      ← Matrix.mul_assoc Tm, TD, Matrix.mul_assoc]
  have eσ : σx = G * u * D * u' * G' := by
    rw [hh, eh, eh']
    calc G * u * Tm * D * (Tm' * u' * G') = G * u * (Tm * D * Tm') * u' * G' := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [TD, Matrix.mul_assoc D, TT, Matrix.mul_one]
  have eΦ : h.val * W0 * h⁻¹.val = G * u * W1 * u' * G' := by
    rw [eh, eh']; simp only [W1, Matrix.mul_assoc]
  obtain ⟨Bu, Bu1, hBu⟩ := exists_entry_bound_ge_one u
  obtain ⟨Bu', Bu1', hBu'⟩ := exists_entry_bound_ge_one u'
  obtain ⟨BW, BW1, hBW⟩ := exists_entry_bound_ge_one W1
  have tl := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l
  have ev2 : ∀ᶠ k : ℕ in atTop, ‖(l : Ql l)‖ ^ k * (Bu * BW * Bu') < 1 ∧ ‖(l : Ql l)‖ ^ k * BW < 1 := by
    have a1 := (tl.mul_const (Bu * BW * Bu')).eventually (gt_mem_nhds (by rw [zero_mul]; exact one_pos))
    have a2 := (tl.mul_const BW).eventually (gt_mem_nhds (by rw [zero_mul]; exact one_pos))
    exact a1.and a2
  obtain ⟨k, hk1, hk2, hk3⟩ := (ev1.and ev2).exists
  have J0u := J0_of ju
  have J0u' := J0_of ju'
  have scuu : ∀ y : Ql l, sc y u * sc y u' = 1 := fun y => by rw [← sc_mul y J0u J0u', uu, sc_id]
  have hP : ∀ t : Ol l, G * sc (t : Ql l) u * (sc (t : Ql l) u' * G') = 1 := fun t => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sc _ u), scuu, Matrix.one_mul, GG]
  have s2c : ∀ _t : Ol l, (l : Ql l) ^ k • W1 * D = D * ((l : Ql l) ^ k • W1) := fun _ => by
    rw [smul_mul_assoc, cW1, mul_smul_comm]
  have lW : EntrywiseNormLe (‖(l : Ql l)‖ ^ k * BW) ((l : Ql l) ^ k • W1) := by
    have := hBW.smul (a := (l : Ql l) ^ k) (d := ‖(l : Ql l)‖ ^ k) (by rw [norm_pow])
    exact this
  have s2b1 : ∀ t : Ol l, EntrywiseNormLe (‖(l : Ql l)‖ ^ k * (Bu * BW * Bu'))
      (G * sc (t : Ql l) u * ((l : Ql l) ^ k • W1) * (sc (t : Ql l) u' * G')) := fun t => by
    have := (((G1.mul (sc_le t hBu)).mul lW).mul ((sc_le t hBu').mul G1'))
    refine this.mono (le_of_eq ?_); ring
  have uDu : u * D * u' - 1 = G' * (σx - 1) * G := by
    rw [eσ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, GG']
    simp only [← Matrix.mul_assoc, GG', Matrix.one_mul]; rw [Matrix.mul_assoc _ G' G, GG', Matrix.mul_one]
  have s2b2 : ∀ t : Ol l, EntrywiseNormLe e (G * sc (t : Ql l) u * D * (sc (t : Ql l) u' * G') - 1) := fun t => by
    have e3 : G * sc (t : Ql l) u * D * (sc (t : Ql l) u' * G') - 1 =
        G * sc (t : Ql l) (u * D * u' - 1) * G' := by
      have JD : J 0 D := J.diag _
      have scD : sc (t : Ql l) D = D := sc_diag _ _
      rw [sc_sub, sc_id, sc_mul _ (J0u.mul JD) J0u', sc_mul _ J0u JD, scD]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, GG]; simp only [Matrix.mul_assoc]
    rw [e3, uDu]
    exact (G1.mul_l (sc_le t ((G1'.mul_l he2).mul_r G1))).mul_r G1'
  obtain ⟨x2, hx2, an2⟩ := cv fd U m hn c hc (fun t => G * sc (t : Ql l) u) (fun t => sc (t : Ql l) u' * G')
    (fun _ => (l : Ql l) ^ k • W1) hP (analyticMatrix_mul (HasAnalyticEntries.const G) (analyticMatrix_scale u)) (analyticMatrix_mul (analyticMatrix_scale u') (HasAnalyticEntries.const G'))
    (HasAnalyticEntries.const _) s2c (max_lt e1 hk2) (fun t => (s2b1 t).mono (le_max_right _ _))
    (fun t => (s2b2 t).mono (le_max_left _ _))
  have x21 : x2 1 = x1 ((l : Ol l) ^ k) := tame_point_ext fd U (by
      rw [(hx2 1).2.1, (hx1 _).2.1, lk]
      simp only [OneMemClass.coe_one, sc_one, Matrix.mul_smul, Matrix.smul_mul]
      rw [eΦ]; simp only [Matrix.mul_assoc])
    (by rw [(hx2 1).2.2, (hx1 _).2.2]; simp only [OneMemClass.coe_one, sc_one]
        rw [← hh, eσ]; simp only [Matrix.mul_assoc]; rfl)
  have ev3 := eventually_ne_zero_at_prime_pow_of_an (f := fun t => bar (x2 t) d) (an2 d) (y := 1) (by rw [x21]; exact hk1)
  obtain ⟨m0, hm1, hm2, hm3⟩ := (ev3.and ((sc_int ju).and (sc_int ju'))).exists
  rw [← lk] at hm2 hm3
  refine ⟨G, G', sc (((l : Ol l) ^ m0 : Ol l) : Ql l) u, sc (((l : Ol l) ^ m0 : Ol l) : Ql l) u',
    (l : Ql l) ^ k • W1, G1, G1', GG, hm2, hm3, sc_J1 ju, scuu _, s2c 0,
    ⟨_, hk3, lW⟩, x2 _, (hx2 _).1, ?_, ?_, hm1⟩
  · rw [(hx2 _).2.1]; simp only [Matrix.mul_assoc]; rfl
  · rw [(hx2 _).2.2]; simp only [Matrix.mul_assoc]; rfl
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Polynomial Filter
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n a s q : ℕ} {z : OE E}

lemma J1_conj {dd : Fin n → Ql l} {U : Mx l n} (h : J 1 (U - 1))
    (hd : Matrix.diagonal dd * Matrix.diagonal (fun i => (dd i)⁻¹) = 1) :
    J 1 (Matrix.diagonal dd * U * Matrix.diagonal (fun i => (dd i)⁻¹) - 1) := by
  have : Matrix.diagonal dd * U * Matrix.diagonal (fun i => (dd i)⁻¹) - 1 =
      Matrix.diagonal dd * (U - 1) * Matrix.diagonal (fun i => (dd i)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hd]
  rw [this]
  simpa using ((J.diag dd).mul h).mul (J.diag _)
lemma entry_bound_diagonal_of_norm_one {dd : Fin n → Ql l} (h : ∀ i, ‖dd i‖ = 1) : EntrywiseNormLe 1 (Matrix.diagonal dd) := fun i j => by
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (fd : FiniteDimensional ℚ_[l] E)
  (U : IsUniversalTameLiftingPair q z R Φ σ) (m : Fin s → ℕ) (hn : ∑ j, m j = a) (c : Fin s → OE E) (hc : IsRegularTameRootsOfUnity q c)
include fd U hn hc

lemma D_lt : ∃ e < 1, EntrywiseNormLe e (BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) - 1) := by
  refine le_small fun i k => ?_
  by_cases h : i = k
  · subst h; simp only [BlockScalarDiagonal₂, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have := LocalLiftingRing.mem_lam.1 (hc.2 ((e0 m hn i).1)).2
    push_cast at this; exact this
  · simp [BlockScalarDiagonal₂, h]

lemma nonempty : (PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ)).Nonempty := by
  obtain ⟨e, e1, he⟩ := D_lt fd U m hn c hc
  obtain ⟨x, hx, -⟩ := cv fd U m hn c hc (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => by simp)
    (HasAnalyticEntries.const _) (HasAnalyticEntries.const _) (HasAnalyticEntries.const _) (fun _ => by simp) (max_lt e1 one_pos)
    (fun _ => by simpa using EntrywiseNormLe.zero (l := l) (n := a) (le_max_right e 0))
    (fun _ => by simpa using he.mono (le_max_left e 0))
  exact ⟨x 0, (hx 0).1⟩

omit fd U hn hc in
def StdAt (z : OE E) (D : Mx l a) (Φ σ : Matrix (Fin a) (Fin a) R.R) (y : PolarisedDeformation.Pt R) : Prop :=
  ∃ G G' v v' W : Mx l a, EntrywiseNormLe 1 G ∧ EntrywiseNormLe 1 G' ∧ G * G' = 1 ∧ EntrywiseNormLe 1 v ∧ EntrywiseNormLe 1 v' ∧ J 1 (v - 1) ∧
    v * v' = 1 ∧ W * D = D * W ∧ (∃ e < 1, EntrywiseNormLe e W) ∧
    Φ.map y = Matrix.scalar (Fin a) (z : Ql l) + G * v * W * v' * G' ∧ σ.map y = G * v * D * v' * G'

lemma join {y1 y2 : PolarisedDeformation.Pt R} (s1 : StdAt z (BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l))) Φ σ y1)
    (s2 : StdAt z (BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l))) Φ σ y2) {d1 d2 : Ql l ⊗[OE E] R.R}
    (n1 : bar y1 d1 ≠ 0) (n2 : bar y2 d2 ≠ 0) :
    ∃ y ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ), bar y d1 ≠ 0 ∧ bar y d2 ≠ 0 := by
  set D := BlockScalarDiagonal₂ m hn (fun j => (c j : Ql l)) with hD
  obtain ⟨G1, G1', v1, v1', W1, a1, a2, a3, a4, a5, a6, a7, a8, ⟨f1, f1l, f1W⟩, a10, a11⟩ := s1
  obtain ⟨G2, G2', v2, v2', W2, b1, b2, b3, b4, b5, b6, b7, b8, ⟨f2, f2l, f2W⟩, b10, b11⟩ := s2
  have a3' : G1' * G1 = 1 := mul_eq_one_comm.1 a3
  have b3' : G2' * G2 = 1 := mul_eq_one_comm.1 b3
  set X := G1' * G2
  set X' := G2' * G1
  have XX : X * X' = 1 := by
    simp only [X, X', Matrix.mul_assoc]; rw [← Matrix.mul_assoc G2, b3, Matrix.one_mul, a3']
  obtain ⟨γ, γ', dd, pth, γ0, hdd, hX⟩ := Q.all (X := X) (X' := X') (a2.mul_l b1) (b2.mul_l a1) XX
  have dd0 : ∀ i, dd i ≠ 0 := fun i e => by simpa [e] using hdd i
  set Dd := Matrix.diagonal dd
  set Dd' := Matrix.diagonal fun i => (dd i)⁻¹
  have DD : Dd * Dd' = 1 := by simp only [Dd, Dd', Matrix.diagonal_mul_diagonal]; simp [dd0]
  have DD' : Dd' * Dd = 1 := by simp only [Dd, Dd', Matrix.diagonal_mul_diagonal]; simp [dd0]
  have LD : EntrywiseNormLe 1 Dd := entry_bound_diagonal_of_norm_one hdd
  have LD' : EntrywiseNormLe 1 Dd' := entry_bound_diagonal_of_norm_one fun i => by simp [hdd i]
  have DdD : Dd * D = D * Dd := by simp only [Dd, D, BlockScalarDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm]
  have Dd'D : Dd' * D = D * Dd' := by simp only [Dd', D, BlockScalarDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm]
  set v2o := Dd * v2 * Dd'
  set W2o := Dd * W2 * Dd'
  set Vf : Ol l → Mx l a := fun t => v1 + (t : Ql l) • (v2o - v1)
  set Wf : Ol l → Mx l a := fun t => W1 + (t : Ql l) • (W2o - W1)
  have JV : ∀ t, J 1 (Vf t - 1) := fun t => by
    have : Vf t - 1 = (v1 - 1) + (t : Ql l) • ((v2o - 1) - (v1 - 1)) := by simp only [Vf]; abel_nf
    rw [this]; exact a6.add ((J.sub (J1_conj b6 DD) a6).smul _)
  have VV : ∀ t, Vf t * uinv (Vf t) = 1 := fun t => (mul_uinv_and_uinv_mul_and_bound (JV t)).1
  have Lv2o : EntrywiseNormLe 1 v2o := (LD.mul_l b4).mul_r LD'
  have LV : ∀ t, EntrywiseNormLe 1 (Vf t) := fun t => a4.add (by simpa using (Lv2o.sub a4).smul (a := (t : Ql l)) (LocalLiftingRing.B.nle t))
  have LW2o : EntrywiseNormLe f2 W2o := (LD.mul_l f2W).mul_r LD'
  have LWf : ∀ t, EntrywiseNormLe (max f1 f2) (Wf t) := fun t => (f1W.mono (le_max_left _ _)).add (by
    simpa using ((LW2o.mono (le_max_right _ _)).sub (f1W.mono (le_max_left _ _))).smul
      (a := (t : Ql l)) (LocalLiftingRing.B.nle t))
  have cWf : ∀ t, Wf t * D = D * Wf t := fun t => by
    have : W2o * D = D * W2o := by
      simp only [W2o, Matrix.mul_assoc]; rw [Dd'D, ← Matrix.mul_assoc W2, b8, Matrix.mul_assoc D,
        ← Matrix.mul_assoc Dd, DdD, Matrix.mul_assoc]
    simp only [Wf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a8, this]
  have hP : ∀ t, G1 * γ t * Vf t * (uinv (Vf t) * γ' t * G1') = 1 := fun t => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Vf t), VV, Matrix.one_mul, ← Matrix.mul_assoc (γ t), pth.inv, Matrix.one_mul, a3]
  obtain ⟨eD, eD1, heD⟩ := D_lt fd U m hn c hc
  obtain ⟨x, hx, an⟩ := cv fd U m hn c hc (fun t => G1 * γ t * Vf t) (fun t => uinv (Vf t) * γ' t * G1') Wf hP
    (analyticMatrix_mul (analyticMatrix_mul (HasAnalyticEntries.const _) pth.an) (analyticMatrix_add (HasAnalyticEntries.const _) (HasAnalyticEntries.lin _)))
    (analyticMatrix_mul (analyticMatrix_mul (anM_uinv_of_anM (analyticMatrix_add (HasAnalyticEntries.const _) (HasAnalyticEntries.lin _))) pth.an') (HasAnalyticEntries.const _))
    (analyticMatrix_add (HasAnalyticEntries.const _) (HasAnalyticEntries.lin _)) cWf (max_lt (max_lt f1l f2l) eD1)
    (fun t => ((((a1.mul_l (pth.le t)).mul_l (LV t)).mul_l (LWf t)).mul_r
      (((le_one_uinv_of_le_one (LV t)).mul_l (pth.le' t)).mul_l a2)).mono (le_max_left _ _))
    (fun t => by
      rw [show G1 * γ t * Vf t * D * (uinv (Vf t) * γ' t * G1') - 1 =
          G1 * γ t * Vf t * (D - 1) * (uinv (Vf t) * γ' t * G1') by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP]]
      exact ((((a1.mul_l (pth.le t)).mul_l (LV t)).mul_l heD).mul_r
        (((le_one_uinv_of_le_one (LV t)).mul_l (pth.le' t)).mul_l a2)).mono (le_max_right _ _))
  have V0 : Vf 0 = v1 := by simp [Vf]
  have U0 : uinv (Vf 0) = v1' := inv_uniq (VV 0) (V0 ▸ a7)
  have γ'0 : γ' 0 = 1 := by have := pth.inv 0; rwa [γ0, Matrix.one_mul] at this
  have W0 : Wf 0 = W1 := by simp [Wf]
  have x0 : x 0 = y1 := tame_point_ext fd U (by
      rw [(hx 0).2.1, a10, U0, V0, W0, γ0, γ'0]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc])
    (by rw [(hx 0).2.2, a11, U0, V0, γ0, γ'0]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; rfl)
  have V1 : Vf 1 = v2o := by simp [Vf]
  have U1 : uinv (Vf 1) = Dd * v2' * Dd' := inv_uniq (VV 1) (by
    rw [V1]; simp only [v2o, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul, ← Matrix.mul_assoc v2, b7, Matrix.one_mul, DD])
  have W1' : Wf 1 = W2o := by simp [Wf]
  have γ1 : γ 1 = X * Dd' := by rw [hX, Matrix.mul_assoc, DD, Matrix.mul_one]
  have γ'1 : γ' 1 = Dd * X' := inv_uniq (pth.inv 1) (by
    rw [γ1, Matrix.mul_assoc, ← Matrix.mul_assoc Dd', DD', Matrix.one_mul, XX])
  have P1 : G1 * γ 1 * Vf 1 = G2 * v2 * Dd' := by
    rw [γ1, V1]; simp only [X, v2o, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G1, a3, Matrix.one_mul, ← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul]
  have P1' : uinv (Vf 1) * γ' 1 * G1' = Dd * v2' * G2' := by
    rw [U1, γ'1]; simp only [X', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul, a3, Matrix.mul_one]
  have x1 : x 1 = y2 := tame_point_ext fd U (by
      rw [(hx 1).2.1, b10, P1, P1', W1']; simp only [W2o, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul, ← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul])
    (by rw [(hx 1).2.2, b11, P1, P1']; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Dd', Dd'D, Matrix.mul_assoc D, ← Matrix.mul_assoc Dd' Dd, DD', Matrix.one_mul])
  have e1 := eventually_ne_zero_at_prime_pow_of_an (f := fun t => bar (x t) d1) (an d1) (y := 0) (by rw [x0]; exact n1)
  have e2 := eventually_ne_zero_at_prime_pow_of_an (f := fun t => bar (x t) d2) (an d2) (y := 1) (by rw [x1]; exact n2)
  obtain ⟨k, k1, k2⟩ := (e1.and e2).exists
  exact ⟨x _, (hx _).1, k1, k2⟩

theorem irr : PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ)) := by
  refine ⟨nonempty fd U m hn c hc, fun d1 d2 h => ?_⟩
  by_contra! C
  obtain ⟨⟨x1, m1, n1⟩, ⟨x2, m2, n2⟩⟩ := C
  obtain ⟨G, G', v, v', W, q1, q2, q3, q4, q5, q6, q7, q8, q9, y1, hy1, r1, r2, r3⟩ := move fd U m hn c hc x1 m1 d1 n1
  obtain ⟨H, H', w, w', W', p1, p2, p3, p4, p5, p6, p7, p8, p9, y2, hy2, s1, s2, s3⟩ := move fd U m hn c hc x2 m2 d2 n2
  obtain ⟨y, hy, t1, t2⟩ := join fd U m hn c hc ⟨G, G', v, v', W, q1, q2, q3, q4, q5, q6, q7, q8, q9, r1, r2⟩
    ⟨H, H', w, w', W', p1, p2, p3, p4, p5, p6, p7, p8, p9, s1, s2⟩ r3 s3
  exact mul_ne_zero t1 t2 (h y hy)
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B Polynomial

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma scale_fin {α : Type} [Finite α] (x : α → Ql l) : ∃ N : ℕ, ∀ a, ‖(l : Ql l) ^ N * x a‖ ≤ 1 := by
  classical
  have := Fintype.ofFinite α
  choose N hN using fun a => exists_scale (x a)
  refine ⟨∑ a, N a, fun a => ?_⟩
  have h1 : N a ≤ ∑ b, N b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  rw [hd, pow_add, mul_comm ((l : Ql l) ^ N a), mul_assoc, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) norm_natCast_lt_one_and_ne_zero.1.le) (norm_nonneg _) (hN a)

lemma exists_pow_mul_mem_integers₃ {α : Type} [Finite α] (x : α → Ql l) (hx : ∀ a, x a ∈ E) :
    ∃ N : ℕ, ∀ a, (l : Ql l) ^ N * x a ∈ OE E :=
  let ⟨N, h⟩ := scale_fin x
  ⟨N, fun a => mem_coefficientRing_iff.2 ⟨E.mul_mem (pow_mem (natCast_mem E l) N) (hx a), h a⟩⟩

omit [Fact l.Prime] in
lemma eq_zero_of_pow_mul_eq_zero_of_torsionFree {D : Type} [CommRing D] (tf : ∀ d : D, (l : D) * d = 0 → d = 0) :
    ∀ (N : ℕ) (d : D), (l : D) ^ N * d = 0 → d = 0 := by
  intro N
  induction N with
  | zero => intro d h; simpa using h
  | succ N ih => intro d h; exact tf d (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

lemma eq_zero_of_linearIndependent_sum_eq_zero {ι M D : Type} [Fintype ι] [Fintype M] [CommRing D] [Algebra (OE E) D]
    (tf : ∀ d : D, (l : D) * d = 0 → d = 0) (c : ι → M → OE E)
    (hc : LinearIndependent E (fun j m => (⟨(c j m : Ql l), (c j m).2.1⟩ : E)))
    (u : ι → D) (h : ∀ m, ∑ j, algebraMap (OE E) D (c j m) * u j = 0) : ∀ j, u j = 0 := by
  classical
  set c' : ι → M → E := fun j m => ⟨(c j m : Ql l), (c j m).2.1⟩ with hc'
  let L : (ι → E) →ₗ[E] (M → E) :=
    { toFun := fun v m => ∑ j, v j * c' j m
      map_add' := fun v w => by ext m; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by ext m; simp [Finset.mul_sum, mul_assoc] }
  have inj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    funext j
    refine Fintype.linearIndependent_iff.1 hc v (funext fun m => ?_) j
    simpa [L, Finset.sum_apply] using congrFun hv m
  obtain ⟨L', hL'⟩ := LinearMap.exists_leftInverse_of_injective L inj
  let B : ι → M → E := fun j m => L' (Pi.single m 1) j
  have key : ∀ j k, ∑ m, B j m * c' k m = if j = k then 1 else 0 := fun j k => by
    have e1 : L (Pi.single k 1) = c' k := by
      ext m; simp [L, Pi.single_apply]
    have e2 : c' k = ∑ m, c' k m • (Pi.single m 1 : M → E) := by
      ext m'; simp [Finset.sum_apply, Pi.single_apply]
    have e3 : L' (c' k) = Pi.single k 1 := by
      rw [← e1]; exact LinearMap.congr_fun hL' _
    have := congrFun e3 j
    rw [e2, map_sum] at this
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.single_apply] at this
    simpa [B, mul_comm] using this
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_integers₃ (E := E) (fun p : ι × M => ((B p.1 p.2 : E) : Ql l)) fun p => (B p.1 p.2).2
  let B' : ι → M → OE E := fun j m => ⟨_, hN (j, m)⟩
  have key' : ∀ j k, ∑ m, B' j m * c k m = if j = k then (l : OE E) ^ N else 0 := fun j k => by
    apply Subtype.val_injective
    calc (OE E).subtype (∑ m, B' j m * c k m)
        = ∑ m, (l : Ql l) ^ N * algebraMap E (Ql l) (B j m) * algebraMap E (Ql l) (c' k m) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ => rfl
      _ = (l : Ql l) ^ N * algebraMap E (Ql l) (∑ m, B j m * c' k m) := by
          rw [map_sum, Finset.mul_sum]; simp only [map_mul, mul_assoc]
      _ = (OE E).subtype (if j = k then (l : OE E) ^ N else 0) := by
          rw [key]; split_ifs <;> simp
  intro j
  refine eq_zero_of_pow_mul_eq_zero_of_torsionFree tf N _ ?_
  calc (l : D) ^ N * u j = ∑ k, algebraMap (OE E) D (∑ m, B' j m * c k m) * u k := by
        simp only [key', apply_ite (algebraMap (OE E) D), map_pow, map_natCast, map_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ m, algebraMap (OE E) D (B' j m) * ∑ k, algebraMap (OE E) D (c k m) * u k := by
        simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [h]

lemma exists_finite_subfamily_centralizer {K α : Type} [Field K] {n : ℕ} (s : α → Matrix (Fin n) (Fin n) K) (S : Set α) :
    ∃ F : Finset α, (∀ g ∈ F, g ∈ S) ∧ ∀ z : Matrix (Fin n) (Fin n) K,
      (∀ g ∈ F, z * s g = s g * z) → ∀ g ∈ S, z * s g = s g * z := by
  classical
  let cen : Finset α → Submodule K (Matrix (Fin n) (Fin n) K) := fun F =>
    { carrier := {z | ∀ g ∈ F, z * s g = s g * z}
      add_mem' := fun ha hb g hg => by rw [add_mul, mul_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c z hz g hg => by rw [smul_mul_assoc, mul_smul_comm, hz g hg] }
  have ex : ∃ d, ∃ F : Finset α, (∀ g ∈ F, g ∈ S) ∧ Module.finrank K (cen F) = d :=
    ⟨_, ∅, by simp, rfl⟩
  obtain ⟨F, hF, hd⟩ := Nat.find_spec ex
  refine ⟨F, hF, fun z hz g hg => ?_⟩
  have le : cen (insert g F) ≤ cen F := fun z hz g' hg' => hz g' (Finset.mem_insert_of_mem hg')
  have eq : cen (insert g F) = cen F := Submodule.eq_of_le_of_finrank_le le (by
    rw [hd]
    exact Nat.find_min' ex ⟨insert g F, fun g' hg' => (Finset.mem_insert.1 hg').elim
      (fun e => by rw [e]; exact hg) (hF g'), rfl⟩)
  have : z ∈ cen (insert g F) := eq ▸ (hz : z ∈ cen F)
  exact this g (Finset.mem_insert_self _ _)

lemma sep_poly (s : Ql l) : ∃ p : Polynomial (OE E), (p.map (OE E).subtype).eval s = 0 ∧
    (p.derivative.map (OE E).subtype).eval s ≠ 0 := by
  classical
  have hi : IsIntegral ℚ_[l] s := Algebra.IsIntegral.isIntegral s
  set q := (minpoly ℚ_[l] s).map (algebraMap ℚ_[l] (Ql l)) with hq
  have hE : ∀ i, q.coeff i ∈ E := fun i => by rw [hq, coeff_map]; exact E.algebraMap_mem _
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_integers₃ (E := E) (fun i : Fin (q.natDegree + 1) => q.coeff i) fun i => hE i
  have hl : C ((l : Ql l) ^ N) * q ∈ lifts (OE E).subtype := lifts_iff_coeff_lifts _ |>.2 fun i => by
    rw [coeff_C_mul]
    by_cases hi : i ≤ q.natDegree
    · exact ⟨⟨_, hN ⟨i, Nat.lt_succ_of_le hi⟩⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero]; exact ⟨0, rfl⟩
  obtain ⟨p, hp⟩ := mem_lifts _ |>.1 hl
  have sep : (minpoly ℚ_[l] s).Separable := Algebra.IsSeparable.isSeparable ℚ_[l] s
  refine ⟨p, ?_, ?_⟩
  · rw [hp, eval_mul, eval_C, hq, eval_map_algebraMap, minpoly.aeval, mul_zero]
  · rw [← derivative_map, hp, derivative_C_mul, eval_mul, eval_C, hq, derivative_map,
      eval_map_algebraMap]
    exact mul_ne_zero (pow_ne_zero _ l_ne) (sep.aeval_derivative_ne_zero (minpoly.aeval _ _))
end TameTaylorWilesSystems.Kw
end
