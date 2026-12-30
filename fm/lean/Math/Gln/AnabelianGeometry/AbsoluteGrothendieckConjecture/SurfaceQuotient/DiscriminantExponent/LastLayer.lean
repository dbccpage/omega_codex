import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Action

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G : Type} [Group G] {S : Type} [CommRing S] {J : Type} [AddCommGroup J] [Module S J]

def semilinearActionOnQuotient (θ : G →* (S ≃+* S)) (T : ∀ g : G, J →ₛₗ[(θ g : S →+* S)] J) (h1 : ∀ x, T 1 x = x)
    (hm : ∀ g h x, T (g * h) x = T g (T h x)) (Q : Submodule S J) (hQ : ∀ g, Q ≤ Q.comap (T g)) :
    G →* AddMonoid.End (J ⧸ Q) where
  toFun g := (Submodule.mapQ Q Q (T g) (hQ g)).toAddMonoidHom
  map_one' := AddMonoidHom.ext fun x => by
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Q x
    exact congrArg Submodule.Quotient.mk (h1 l)
  map_mul' g h := AddMonoidHom.ext fun x => by
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Q x
    exact congrArg Submodule.Quotient.mk (hm g h l)

theorem exists_independent_of_lastLayer (p : ℕ) [Fact p.Prime] [IsDomain S] {W : Subgroup G} {θ : G →* (S ≃+* S)} {κ : W →* Sˣ}
    {ι : S ≃+* S} {τ : G →* AddMonoid.End J} (hπ : Prime (p : S)) (hC : Cro W θ κ) (hD : DvP p W θ κ)
    (hS : IsSemilinearAction₂ W θ κ τ) (hθι : ∀ (g : G) (a : S), θ g (ι a) = ι (θ g a))
    (hικ : ∀ w : W, ι (κ w : S) = ((κ w)⁻¹ : Sˣ)) [Module.Finite S (semilinearFormsSubmodule (J := J) ι)]
    (B : Submodule S (J → S)) (hB : ∀ g, ∀ l ∈ B, semilinearFormAction θ τ g l ∈ B) (k : ℕ)
    (hk : semilinearFormsSubmodule ι ≤ saturationAwayFromPrime hπ B (k + 1)) (hn : ¬ semilinearFormsSubmodule ι ≤ saturationAwayFromPrime hπ B k) :
    ∃ l : Fin W.index → J → S, (∀ i, l i ∈ semilinearFormsSubmodule ι) ∧
      ∀ c : Fin W.index → S, ∑ i, c i • l i ∈ saturationAwayFromPrime hπ B k → ∀ i, (p : S) ∣ c i := by
  let T : ∀ g : G, semilinearFormsSubmodule (J := J) ι →ₛₗ[(θ g : S →+* S)] semilinearFormsSubmodule (J := J) ι := fun g =>
    { toFun := fun l => ⟨semilinearFormAction θ τ g l, formAction_mem_semilinearForms θ τ hS.1 hθι g l.2⟩
      map_add' := fun l l' => Subtype.ext (formAction_add θ τ g l l')
      map_smul' := fun c l => Subtype.ext (formAction_smul θ τ g c l) }
  let Q : Submodule S (semilinearFormsSubmodule (J := J) ι) := (saturationAwayFromPrime hπ B k).comap (semilinearFormsSubmodule ι).subtype
  have hQ : ∀ g, Q ≤ Q.comap (T g) := by
    rintro g l ⟨a, ha, h⟩
    refine ⟨θ g a, fun hd => ha ?_, ?_⟩
    · have := map_dvd (θ g).symm hd
      rwa [map_natCast, RingEquiv.symm_apply_apply] at this
    · have := hB g _ h
      rw [formAction_smul, formAction_smul, map_pow, map_natCast] at this
      exact this
  let τM := semilinearActionOnQuotient θ T (fun l => Subtype.ext (formAction_one θ τ l))
    (fun g h l => Subtype.ext (formAction_mul θ τ g h l)) Q hQ
  have hSem : IsSemilinearAction₂ W θ κ τM := by
    refine ⟨fun y a m => (Submodule.mapQ Q Q (T y) (hQ y)).map_smulₛₗ a m, fun w m => ?_⟩
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Q m
    rw [← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun x => ?_))
    have e := hS.2 w⁻¹ x
    rw [Subgroup.coe_inv] at e
    show θ w (l.1 (τ (w : G)⁻¹ x)) = (κ w : S) * l.1 x
    rw [hC.2.1 w w.2, e, semilinearForm_map_smul l.2, hικ, map_inv, inv_inv]
    rfl
  obtain ⟨x, hx⟩ := hD (semilinearFormsSubmodule (J := J) ι ⧸ Q) τM hSem (by
    intro m
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Q m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨a, ha, h⟩ := hk l.2
    refine ⟨a, ha, ?_⟩
    rw [pow_succ, mul_smul] at h
    exact h) (by
    obtain ⟨l, hl, hl'⟩ := SetLike.not_le_iff_exists.mp hn
    refine ⟨Submodule.Quotient.mk ⟨l, hl⟩, fun a ha => ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨a', ha', h⟩ := ha
    by_contra hpa
    refine hl' ⟨a' * a, fun hd => (hπ.dvd_or_dvd hd).elim ha' hpa, ?_⟩
    have e : (a' * a) • (p : S) ^ k • l = a' • (p : S) ^ k • a • l := by module
    rw [e]; exact h)
  choose l hl using fun i => Submodule.Quotient.mk_surjective Q (x i)
  refine ⟨fun i => (l i).1, fun i => (l i).2, fun c hc => hx c ?_⟩
  have e : ∑ i, c i • x i = Q.mkQ (∑ i, c i • l i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hl i]; rfl
  rw [e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show ((∑ i, c i • l i : semilinearFormsSubmodule (J := J) ι) : J → S) ∈ saturationAwayFromPrime hπ B k
  rw [Submodule.coe_sum]
  exact hc

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
