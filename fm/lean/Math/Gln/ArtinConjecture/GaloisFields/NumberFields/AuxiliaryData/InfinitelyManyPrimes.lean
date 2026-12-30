import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes

set_option autoImplicit false

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ArtinGaloisProofs.b1_i3inf

open ArtinGalois.Data (sqrtF)

lemma sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

lemma apply_sqrt_eq_or_eq_neg (g : G) (a : ℚ) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, sq_sq]
  exact g.commutes a

lemma mem_gal_sqrtField_iff₂ {g : G} {a : ℚ} : g ∈ Gal (sqrtF a) ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  refine ⟨fun h => mem_Gal.1 h _ (IntermediateField.subset_adjoin _ _ rfl), fun h => ?_⟩
  have : sqrtF a ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [sqrtF, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer G (ArtinGalois.Data.sq a))).2 h hf
  exact mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) g
    (Subgroup.mem_zpowers g)

lemma normal_sqrtField (a : ℚ) : IsGaloisOverRat₂ (sqrtF a) := fun g h hh => mem_gal_sqrtField_iff₂.2 <| by
  have e := mem_gal_sqrtField_iff₂.1 hh
  have e2 : h (g⁻¹ (ArtinGalois.Data.sq a)) = g⁻¹ (ArtinGalois.Data.sq a) := by
    rcases apply_sqrt_eq_or_eq_neg g⁻¹ a with c | c <;> rw [c]
    · exact e
    · rw [map_neg, e]
  change g (h (g⁻¹ (ArtinGalois.Data.sq a))) = ArtinGalois.Data.sq a
  rw [e2]
  exact g.apply_symm_apply _

lemma step (H : Subgroup G) (b c : Qb) (hb : ∀ g ∈ H, g b = b ∨ g b = -b)
    (hc : ∀ g ∈ H, g c = c ∨ g c = -c) (h : ∀ g ∈ H, g b = b → g c = c) :
    (∀ g ∈ H, g c = c) ∨ ∀ g ∈ H, g (b * c) = b * c := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨g, gH, gc⟩, s, sH, sbc⟩ := hn
  have gc' := (hc g gH).resolve_left gc
  have gb' : g b = -b := (hb g gH).resolve_left fun e => gc (h g gH e)
  have sb' : s b = -b := (hb s sH).resolve_left fun e => sbc (by rw [map_mul, e, h s sH e])
  have sc' : s c = c := (hc s sH).resolve_right fun e => sbc (by rw [map_mul, sb', e, neg_mul_neg])
  apply gc
  have e := h (g * s) (mul_mem gH sH) (by
    show g (s b) = b
    rw [sb', map_neg, gb', neg_neg])
  change g (s c) = c at e
  rwa [sc'] at e

lemma map_mul_eq_or_eq_neg {g : G} {x y : Qb} (hx : g x = x ∨ g x = -x) (hy : g y = y ∨ g y = -y) :
    g (x * y) = x * y ∨ g (x * y) = -(x * y) := by
  rcases hx with a | a <;> rcases hy with b | b <;> simp [map_mul, a, b]

lemma isSquare_of_fixed {x : Qb} {r : ℚ} (h : ∀ g : G, g x = x) (e : x ^ 2 = algebraMap ℚ Qb r) :
    IsSquare r := by
  have hx : x ∈ (⊥ : Fld) := mem_of_fixed fun g _ => h g
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
  rw [← map_pow] at e
  exact ⟨y, by rw [← (algebraMap ℚ Qb).injective e, pow_two]⟩

lemma exists_g (a b c : ℚ) (h0 : ¬ IsSquare c) (h1 : ¬ IsSquare (b * c)) (h2 : ¬ IsSquare (a * c))
    (h3 : ¬ IsSquare (a * (b * c))) : ∃ g : G, g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∧ g (ArtinGalois.Data.sq b) = ArtinGalois.Data.sq b ∧ g (ArtinGalois.Data.sq c) = -ArtinGalois.Data.sq c := by
  by_contra hn
  push Not at hn
  have hA := step (Gal (sqrtF a)) (ArtinGalois.Data.sq b) (ArtinGalois.Data.sq c) (fun g _ => apply_sqrt_eq_or_eq_neg g b) (fun g _ => apply_sqrt_eq_or_eq_neg g c)
    (fun g hg e => (apply_sqrt_eq_or_eq_neg g c).resolve_right (hn g (mem_gal_sqrtField_iff₂.1 hg) e))
  rcases hA with hA | hA
  · rcases step ⊤ (ArtinGalois.Data.sq a) (ArtinGalois.Data.sq c) (fun g _ => apply_sqrt_eq_or_eq_neg g a) (fun g _ => apply_sqrt_eq_or_eq_neg g c)
      (fun g _ e => hA g (mem_gal_sqrtField_iff₂.2 e)) with h | h
    · exact h0 (isSquare_of_fixed (fun g => h g trivial) (sq_sq c))
    · exact h2 (isSquare_of_fixed (fun g => h g trivial) (by rw [mul_pow, sq_sq, sq_sq, map_mul]))
  · rcases step ⊤ (ArtinGalois.Data.sq a) (ArtinGalois.Data.sq b * ArtinGalois.Data.sq c) (fun g _ => apply_sqrt_eq_or_eq_neg g a) (fun g _ => map_mul_eq_or_eq_neg (apply_sqrt_eq_or_eq_neg g b) (apply_sqrt_eq_or_eq_neg g c))
      (fun g _ e => hA g (mem_gal_sqrtField_iff₂.2 e)) with h | h
    · exact h1 (isSquare_of_fixed (fun g => h g trivial) (by rw [mul_pow, sq_sq, sq_sq, map_mul]))
    · exact h3 (isSquare_of_fixed (fun g => h g trivial)
        (by rw [mul_pow, mul_pow, sq_sq, sq_sq, sq_sq, map_mul, map_mul]))

lemma not_sq_prime_mul {l r : ℕ} (hl : l.Prime) (hr : ¬ l ∣ r) : ¬ IsSquare (l * r) := by
  rintro ⟨m, e⟩
  obtain ⟨k, rfl⟩ : l ∣ m := (hl.dvd_mul.1 (e ▸ dvd_mul_right l r)).elim id id
  exact hr ⟨k * k, mul_left_cancel₀ hl.ne_zero (by rw [e]; ring)⟩

lemma exists_galois_fix_sqrt_neg_sqrt_mul {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : ∃ g : G,
    g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∧ g (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) = ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∧
    g (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = -ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) := by
  obtain ⟨hq1, hq2, hl1, hl2⟩ := d2.prime
  have hd := d2.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  have n1 : ¬ d2.l1 ∣ d2.l2 := fun h => absurd ((Nat.prime_dvd_prime_iff_eq hl1 hl2).1 h) (by tauto)
  have n2 : ¬ d2.l1 ∣ d2.q1 := fun h => absurd ((Nat.prime_dvd_prime_iff_eq hl1 hq1).1 h).symm (by tauto)
  have n3 : ¬ d2.l1 ∣ d2.q2 := fun h => absurd ((Nat.prime_dvd_prime_iff_eq hl1 hq2).1 h).symm (by tauto)
  have p1 : (0 : ℚ) < d2.q1 := by exact_mod_cast hq1.pos
  have p2 : (0 : ℚ) < d2.q2 := by exact_mod_cast hq2.pos
  have p3 : (0 : ℚ) < d2.l1 := by exact_mod_cast hl1.pos
  have p4 : (0 : ℚ) < d2.l2 := by exact_mod_cast hl2.pos
  refine exists_g _ _ _ ?_ (fun h => ?_) (fun h => ?_) ?_
  · rw [← Nat.cast_mul, Rat.isSquare_natCast_iff]
    exact not_sq_prime_mul hl1 n1
  · have := h.nonneg
    nlinarith [mul_pos p2 (mul_pos p3 p4)]
  · have := h.nonneg
    nlinarith [mul_pos p1 (mul_pos p3 p4)]
  · have e : -(d2.q1 : ℚ) * (-(d2.q2 : ℚ) * ((d2.l1 : ℚ) * d2.l2)) =
        ((d2.l1 * (d2.l2 * (d2.q1 * d2.q2)) : ℕ) : ℚ) := by push_cast; ring
    rw [e, Rat.isSquare_natCast_iff]
    refine not_sq_prime_mul hl1 fun h => ?_
    rcases hl1.dvd_mul.1 h with h | h
    · exact n1 h
    · exact (hl1.dvd_mul.1 h).elim n2 n3

lemma fix_conj {N F : Fld} (hn : IsGaloisOverRat₂ N) (hF : F ≤ N) {g : G} (hg : g ∈ Gal N) (σ : G) {x : Qb}
    (hx : x ∈ F) : g (σ x) = σ x := by
  have e : σ⁻¹ (g (σ⁻¹⁻¹ x)) = x := mem_Gal.1 (hn σ⁻¹ g hg) x (hF hx)
  rw [inv_inv] at e
  conv_rhs => rw [← e]
  exact (σ.apply_symm_apply _).symm

end ArtinGaloisProofs.b1_i3inf

open ArtinGaloisProofs.b1_i3inf ArtinGalois.Data in
theorem ArtinGalois.BNodes2.infinitelyManyPrimes_holds : ArtinGalois.BNodes2.InfinitelyManyPrimesOfChebotarev := by
  intro hC d1 d2 M
  have := d1.fdL
  have := nf ⊥
  obtain ⟨N, fN, hle, nN, -⟩ := exists_normal' (N := d1.L ⊔ d2.k') inferInstance
  set Z : Fld := d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) with hZ
  set C : Fld := sqrtF ((d2.l1 : ℚ) * d2.l2) with hCdef
  have hk : d2.k ≤ N := le_trans le_sup_left (le_trans le_sup_right hle)
  have hZN : Z ≤ N := le_trans le_sup_left hk
  have hCN : C ≤ N := le_trans le_sup_right hk
  obtain ⟨g, g1, g2, g3⟩ := exists_galois_fix_sqrt_neg_sqrt_mul d2
  obtain ⟨P, hP, o, tu, φ, f1, f2⟩ := hC ⊥ N fN (nN.over bot_le) g (AutomorphyLiftingStatement.Gal_bot _)
    ((Finset.range (max (max M 7) (Module.finrank ℚ d1.L) + 1)).filter Nat.Prime) (by simp)
  obtain ⟨p, tp, tP⟩ := exists_prime_under P
  have hp : max (max M 7) (Module.finrank ℚ d1.L) < p :=
    by_contra fun c => o p (by simp [tp]; omega) tP
  have hI : Ine P ≤ Gal N := fun x hx => tu ⟨hx, AutomorphyLiftingStatement.Gal_bot x⟩
  have hI' : ∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → Ine P' ≤ Gal N := by
    intro P' hP' h' x hx
    obtain ⟨t, rfl⟩ := same_bot tp hP hP' tP h'
    simpa [mul_assoc] using nN t _ (hI (mem_Ine_smul.1 hx))
  have hrk : 0 < Module.finrank ℚ d1.L := Module.finrank_pos
  refine ⟨p, by omega, tp, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun P' hP' h' x hx σ y hy => fix_conj nN hle (hI' P' hP' h' hx) σ hy
  · exact tp.coprime_iff_not_dvd.2 fun c => by have := Nat.le_of_dvd hrk c; omega
  · have hgZ : g ∈ Gal Z := mem_Gal_sup.2 ⟨mem_gal_sqrtField_iff₂.2 g1, mem_gal_sqrtField_iff₂.2 g2⟩
    have hφ : φ ∈ Gal Z := by
      simpa using inv_mem (mul_mem (Gal_anti hZN f2) (inv_mem hgZ))
    have nZ : IsGaloisOverRat₂ Z := fun t x hx => mem_Gal_sup.2
      ⟨normal_sqrtField _ t x (mem_Gal_sup.1 hx).1, normal_sqrtField _ t x (mem_Gal_sup.1 hx).2⟩
    have fZ : FiniteDimensional ℚ Z := inferInstance
    have hd : Dec P ≤ Gal Z := dec_le fZ hP (hI.trans (Gal_anti hZN)) f1 hφ
    exact fun P' hP' h' x hx σ y hy => fix_conj nZ le_rfl (dec_all nZ tp hP tP hd P' hP' h' hx) σ hy
  · exact fun P' hP' h' x hx σ y hy => fix_conj nN hCN (hI' P' hP' h' hx) σ hy
  · intro P' hP' h' σ
    rcases apply_sqrt_eq_or_eq_neg σ ((d2.l1 : ℚ) * d2.l2) with hs | hs
    · exact ⟨1, one_mem _, fun x hx => (mem_Gal.1 (mem_gal_sqrtField_iff₂.2 hs) x hx).symm⟩
    · obtain ⟨t, ht, htc⟩ : ∃ t ∈ Dec P', t (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = -ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) := by
        by_contra hc
        push Not at hc
        have hd : Dec P' ≤ Gal C := fun t ht =>
          mem_gal_sqrtField_iff₂.2 ((apply_sqrt_eq_or_eq_neg t _).resolve_right (hc t ht))
        have hφ : φ ∈ Gal C := dec_all (normal_sqrtField _) tp hP' h' hd P hP tP (frob_Dec f1)
        have hgC : g ∈ Gal C := by simpa using mul_mem hφ (Gal_anti hCN f2)
        have e := g3.symm.trans (mem_gal_sqrtField_iff₂.1 hgC)
        have hs0 : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ≠ 0 := fun z => by
          have := sq_sq ((d2.l1 : ℚ) * d2.l2)
          rw [z, zero_pow two_ne_zero] at this
          obtain ⟨-, -, hl1, hl2⟩ := d2.prime
          simpa [hl1.ne_zero, hl2.ne_zero] using this.symm
        exact hs0 (neg_eq_self.1 e)
      refine ⟨t, ht, fun x hx => ?_⟩
      have hm : t⁻¹ * σ ∈ Gal C := mem_gal_sqrtField_iff₂.2 (by
        show t⁻¹ (σ (ArtinGalois.Data.sq _)) = ArtinGalois.Data.sq _
        rw [hs, ← htc]
        exact t.symm_apply_apply _)
      have e := congrArg t (mem_Gal.1 hm x hx)
      exact e.symm.trans (t.apply_symm_apply _)
