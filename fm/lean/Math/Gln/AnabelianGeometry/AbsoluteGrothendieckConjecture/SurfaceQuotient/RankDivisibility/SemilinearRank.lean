import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.ChainStep

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Module
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem relIndex_mul_finrank_coinvariants_le_of_chain {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] {G : Type} [Group G]
    (ρ : G →* Module.End (ZMod p) V) (Z : Subgroup G) {e : ℕ} (he : ∀ g : G, ρ (g ^ p ^ e) = 1)
    (hZ : ∀ z ∈ Z, ρ z = 1) (hi : Z.index ≠ 0) {B : Subgroup G} (hB : IndexPCharacterChain p Z ⊤ B) :
    Z ≤ B ∧ (Z.relIndex B * finrank (ZMod p) (V ⧸ coinvariantsKer ρ B) ≤ finrank (ZMod p) V →
      Z.relIndex ⊤ * finrank (ZMod p) (V ⧸ coinvariantsKer ρ ⊤) ≤ finrank (ZMod p) V) := by
  induction hB with
  | refl h => exact ⟨h, id⟩
  | step B B' lam _ hs hk hle h ih =>
    refine ⟨fun z hz => (h ⟨z, ih.1 hz⟩).2 ?_, fun hn => ih.2 (relIndex_mul_finrank_coinvariants_le_step ρ Z B B' he hZ hi ih.1 lam hs hk hle h hn)⟩
    rw [hk ⟨z, ih.1 hz⟩ hz]
    exact dvd_zero _

theorem card_quotient_smul_top_eq_pow_finrank {S : Type} [CommRing S] [Nontrivial S] (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [Module.Free S M] (I : Ideal S) :
    Nat.card (M ⧸ (I • ⊤ : Submodule S M)) = Nat.card (S ⧸ I) ^ finrank S M := by
  rw [← Nat.card_congr (TensorProduct.quotTensorEquivQuotSMul M I).toEquiv,
    Nat.card_congr ((Module.finBasis S M).baseChange (S ⧸ I)).equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card
      (α := Fin _), Fintype.card_fin]

variable {G : Type} [Group G] {S : Type} [CommRing S] {W : Subgroup G} {θ : G →* (S ≃+* S)} {κ : W →* Sˣ}
  {M : Type} [AddCommGroup M] [Module S M] {τ : G →* AddMonoid.End M}

def semilinearActionMap (hτ : IsSemilinearAction₂ W θ κ τ) (y : G) : M →ₛₗ[((θ y : S ≃+* S) : S →+* S)] M where
  toFun := τ y
  map_add' := map_add (τ y)
  map_smul' := hτ.1 y

def semilinearActionModIdeal (hτ : IsSemilinearAction₂ W θ κ τ) (I : Ideal S) (hI : ∀ y : G, ∀ a ∈ I, θ y a ∈ I)
    [Module (ZMod p) (M ⧸ (I • ⊤ : Submodule S M))] : G →* Module.End (ZMod p) (M ⧸ (I • ⊤ : Submodule S M)) where
  toFun y := AddMonoidHom.toZModLinearMap p (Submodule.mapQ (I • ⊤ : Submodule S M) (I • ⊤ : Submodule S M)
    (semilinearActionMap hτ y) fun x hx => Submodule.smul_induction_on hx (fun a ha m _ => by
      rw [Submodule.mem_comap, map_smulₛₗ]
      exact Submodule.smul_mem_smul (hI y a ha) Submodule.mem_top)
      fun _ _ ha hb => add_mem ha hb).toAddMonoidHom
  map_one' := LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change Submodule.Quotient.mk (τ 1 x) = Submodule.Quotient.mk x
    rw [map_one]
    rfl
  map_mul' a b := LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change Submodule.Quotient.mk (τ (a * b) x) = Submodule.Quotient.mk (τ a (τ b x))
    rw [map_mul]
    rfl

theorem semilinearActionModIdeal_mk (hτ : IsSemilinearAction₂ W θ κ τ) (I : Ideal S) (hI : ∀ y : G, ∀ a ∈ I, θ y a ∈ I)
    [Module (ZMod p) (M ⧸ (I • ⊤ : Submodule S M))] (y : G) (x : M) :
    semilinearActionModIdeal (p := p) hτ I hI y (Submodule.Quotient.mk x) = Submodule.Quotient.mk (τ y x) := rfl

theorem index_dvd_finrank_of_card_quotient [Nontrivial S] [Module.Finite S M] [Module.Free S M] {Z : Subgroup G} (hc : Cro W θ κ)
    (hτ : IsSemilinearAction₂ W θ κ τ) (hn : Z.Normal) (hZW : Z ≤ W) {k : ℕ} (hk : Z.index = p ^ k) (hch : IndexPCharacterChain p Z ⊤ W)
    (h1 : Nat.card (S ⧸ Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1})) = p)
    (h2 : Nat.card (S ⧸ Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : S) - 1})) =
      p ^ Z.relIndex W) : W.index ∣ finrank S M := by
  have hp : p.Prime := Fact.out
  have hs1 : ∀ (a : S) (x : M), (a - 1) • x = a • x - x := fun a x => by rw [sub_smul, one_smul]
  generalize hI : Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : S) - 1}) = I at h2
  have hpI : (p : S) ∈ I := hI ▸ Ideal.subset_span (Or.inl rfl)
  have hzI : ∀ w : W, (w : G) ∈ Z → (κ w : S) - 1 ∈ I := fun w hw => hI ▸ Ideal.subset_span (Or.inr ⟨w, hw, rfl⟩)
  have hst : ∀ y : G, ∀ a ∈ I, θ y a ∈ I := by
    intro y
    have : I ≤ I.comap (θ y) := by
      conv_lhs => rw [← hI]
      rw [Ideal.span_le]
      rintro _ (rfl | ⟨w, hw, rfl⟩)
      · change θ y (p : S) ∈ I
        rwa [map_natCast]
      · change θ y ((κ w : S) - 1) ∈ I
        rw [map_sub, map_one, hc.2.2 y w ⟨_, hc.1.conj_mem _ w.2 y⟩ rfl]
        exact hzI _ (hn.conj_mem _ hw y)
    exact fun a ha => this ha
  have hp0 : ∀ x : M, (Submodule.Quotient.mk ((p : S) • x) : M ⧸ (I • ⊤ : Submodule S M)) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hpI Submodule.mem_top)
  have hp1 : ∀ v : M ⧸ (I • ⊤ : Submodule S M), p • v = 0 := fun v => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [← Nat.cast_smul_eq_nsmul S, ← Submodule.Quotient.mk_smul, hp0]
  obtain ⟨inst⟩ : Nonempty (Module (ZMod p) (M ⧸ (I • ⊤ : Submodule S M))) := ⟨AddCommGroup.zmodModule hp1⟩
  have c1 := card_quotient_smul_top_eq_pow_finrank M I
  rw [h2, ← pow_mul] at c1
  haveI : Finite (M ⧸ (I • ⊤ : Submodule S M)) := Nat.finite_of_card_ne_zero (c1 ▸ pow_ne_zero _ hp.ne_zero)
  haveI : Module.Finite (ZMod p) (M ⧸ (I • ⊤ : Submodule S M)) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := M ⧸ (I • ⊤ : Submodule S M)), Nat.card_zmod] at c1
  have d1 := Nat.pow_right_injective hp.two_le c1
  let ρ := semilinearActionModIdeal (p := p) hτ I hst
  have hZ : ∀ z ∈ Z, ρ z = 1 := fun z hz => LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change Submodule.Quotient.mk (τ (⟨z, hZW hz⟩ : W) x) = Submodule.Quotient.mk x
    rw [hτ.2, Submodule.Quotient.eq, ← hs1]
    exact Submodule.smul_mem_smul (hzI _ hz) Submodule.mem_top
  have he : ∀ g : G, ρ (g ^ p ^ k) = 1 := fun g => hZ _ (hk ▸ Z.pow_index_mem g)
  have hi : Z.index ≠ 0 := hk ▸ pow_ne_zero _ hp.ne_zero
  have d2 : finrank (ZMod p) ((M ⧸ (I • ⊤ : Submodule S M)) ⧸ coinvariantsKer ρ W) ≤ finrank S M := by
    have c2 := card_quotient_smul_top_eq_pow_finrank M (Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}))
    rw [h1] at c2
    let φ : M →+ (M ⧸ (I • ⊤ : Submodule S M)) ⧸ coinvariantsKer ρ W :=
      (coinvariantsKer ρ W).mkQ.toAddMonoidHom.comp (I • ⊤ : Submodule S M).mkQ.toAddMonoidHom
    have hφ : ∀ a ∈ Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}), ∀ x : M, φ (a • x) = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        intro x
        rcases ha with rfl | ⟨w, rfl⟩
        · exact (congrArg (coinvariantsKer ρ W).mkQ (hp0 x)).trans (map_zero _)
        · refine (Submodule.Quotient.mk_eq_zero (coinvariantsKer ρ W)).2 ?_
          have h3 := sub_mem_coinvariantsKer ρ w.2 (Submodule.Quotient.mk x)
          rw [semilinearActionModIdeal_mk, hτ.2, ← Submodule.Quotient.mk_sub, ← hs1] at h3
          exact h3
      | zero => intro x; rw [zero_smul, map_zero]
      | add a b _ _ ha hb => intro x; rw [add_smul, map_add, ha, hb, add_zero]
      | smul c a _ ha => intro x; rw [smul_eq_mul, mul_comm, mul_smul, ha]
    let ψ := QuotientAddGroup.lift (Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}) • ⊤ :
      Submodule S M).toAddSubgroup φ fun x hx => Submodule.smul_induction_on hx (fun a ha m _ => hφ a ha m)
        fun _ _ ha hb => add_mem ha hb
    have hψ : Function.Surjective ψ := fun v => by
      obtain ⟨u, rfl⟩ := (coinvariantsKer ρ W).mkQ_surjective v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    have c3 : Nat.card (M ⧸ (Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}) • ⊤ :
      Submodule S M).toAddSubgroup) = p ^ finrank S M := c2
    haveI := Nat.finite_of_card_ne_zero (c3 ▸ pow_ne_zero _ hp.ne_zero)
    have c4 := Nat.card_le_card_of_surjective ψ hψ
    rw [c3, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at c4
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 c4
  have d3 := (relIndex_mul_finrank_coinvariants_le_of_chain ρ Z he hZ hi hch).2 (d1 ▸ Nat.mul_le_mul_left _ d2)
  have d4 := finrank_le_relIndex_mul_finrank_coinvariants ρ Z ⊤ he hZ (by rwa [Subgroup.relIndex_top_right])
  have d5 := le_antisymm d4 d3
  have i1 := Subgroup.relIndex_mul_index hZW
  rw [d1, Subgroup.relIndex_top_right, ← i1, mul_assoc] at d5
  exact ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => hi (by rw [← i1, h0, zero_mul])) d5⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
