import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Character

namespace ArtinSoluble.MatRep
open SelmerDeterminantNonvanishing Lines Iwasawa

variable {p : ℕ} [Fact p.Prime] {F Γ : Type} [Field F] [CharP F p] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [IsMulTorsionFree Γ] {K : LimitField p} {E : ImagQuad p} {S X : Set (Place p)}

theorem exists_not_isNilpotent_Xi (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hX : (Place.char '' X).Finite)
    (ω : K.toSubgroup →* Fˣ) (hω : IsLocallyConstant ω) (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ω g = 1)
    (π : Cl K.toSubgroup S →ₜ* Γ) (hloc : ∀ v ∈ S, ∃ g ∈ v.D ⊓ K, π (cl K S g) ≠ 1)
    (hsurj : ∀ γ, ∃ g : K.toSubgroup, eps p g = 1 ∧ ω g = 1 ∧ π (cl K S g) = γ)
    (hrank : ∀ a : Γ →ₜ* Multiplicative ℤ_[p], ∃ γ ≠ 1, a γ = 1) :
    ∃ T : Set (Place p), IsLevel K T ∧ S ⊆ T ∧
      (∀ w ∈ T \ S, w.IsDeep K ∧ (∀ g : 𝔾 p, g • w ∉ X) ∧ ∀ φ, w.IsFrob K φ → π (cl K S φ) ≠ 1) ∧
      ¬ IsNilpotent ((ofChar ((Iwasawa.univChar F _).comp (toCl K.toSubgroup T).toMonoidHom *
        (Units.map (algebraMap F (Iwasawa F (Cl K.toSubgroup T))).toMonoidHom).comp ω)).SelmerDeterminant
          (Iwasawa F (Cl K.toSubgroup T)) E T) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Γ →ₜ* Multiplicative ℤ_[p], ∀ v ∈ S, ∃ z : K.toSubgroup, ↑z ∈ v.D ∧ a₀ (π (toCl _ S z)) ≠ 1 := by
    obtain ⟨m, v, hv⟩ := hS.toIsPrimeSet.exists_reps
    choose g hg h using fun i => hloc _ (hv.mem i)
    obtain ⟨a₀, ha⟩ := exists_form (p := p) _ h
    refine ⟨a₀, fun w hw => ?_⟩
    obtain ⟨i, k, hk, rfl⟩ := hv.surj w hw
    refine ⟨⟨k, hk⟩ * ⟨g i, (hg i).2⟩ * ⟨k, hk⟩⁻¹, Place.conj_mem_D_smul.2 (hg i).1, ?_⟩
    rw [map_mul, map_mul (toCl _ S), map_inv, mul_inv_cancel_comm, ← cl_of_mem]; exact ha i
  let a := (a₀.comp π).comp (toCl K.toSubgroup S)
  have : CA.IsCNL (Iwasawa F (Multiplicative ℤ_[p])) := {}
  have hρ := isRep_U hω hu (a₀.comp π)
  simp only [cl_coe] at hsurj
  obtain ⟨γ, hγ, haγ⟩ := hrank a₀
  obtain ⟨g, hgε, hgω, rfl⟩ := hsurj γ
  obtain ⟨H, hH⟩ : ∃ H : Subgroup K.toSubgroup, ∀ x, x ∈ H ↔ toCl _ S x = 1 ∧ ω x = 1 ∧ eps p x = 1 :=
    ⟨(toCl _ S).toMonoidHom.ker ⊓ (ω.ker ⊓ (epsKer p).subgroupOf _), fun _ => .rfl⟩
  obtain ⟨n, Q, hQ, hL, h0⟩ := exists_lines (H := H) (g := g) hp hK hS hX
    (hρ.base (FractionRing (Iwasawa F (Multiplicative ℤ_[p]))))
    ⟨fun x hx => (hH x).2 ⟨(cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer hx),
      mem_of_mem_ramKer hS.stable (H := ω.ker) (hω.isClosed_fiber 1) hu hx,
      (ramKer_le_iff hS.stable (L := epsKer p) (isClosed_singleton.preimage (eps p).continuous)).2
        (fun w hw _ h => Place.eps_eq_one_of_mem_I (fun e => hw (hS.pPlaces_subset e)) h.1) hx⟩,
      fun x hx => ((hH x).1 hx).2.2, hgε⟩ (fun x y => (hH _).2 (by simp))
    (fun x hx => by simp [(hH x).1 hx]) (by simp [haγ, hgω])
    fun v hv => (ha₀ v hv).imp fun z h => ⟨h.1, ne_one (a := a) h.2⟩
  have hPQ : IsPrimeSet K.toSubgroup (primes K.toSubgroup Q) := by
    convert isPrimeSet_primesOf K.toSubgroup ((Set.finite_range fun i => (Q i).w).image _)
    ext w; simp [primesOf, Place.prime]
  obtain ⟨Q₁, hA, hd, hO⟩ := Aux.exists_onto hp (E.complex.mono hK) ((hS.union hPQ).union (isPrimeSet_primesOf _ hX))
    (Aux.Generates.compl (M := a.toMonoidHom.ker.map (Subgroup.subtype _)) fun h => by
      obtain ⟨z, -, hz⟩ := ha₀ _ (hS.pPlaces_subset E.v_mem)
      obtain ⟨y, h1, -, h2⟩ := hsurj (π (toCl _ S z))
      obtain ⟨x, hx, e⟩ := h ⟨y.2, h1⟩
      obtain rfl : x = y := Subtype.ext e
      exact hz (h2 ▸ hx))
  have hfr : ∀ w ∈ Q₁, ∀ φ, w.IsFrob K φ → a₀ (π (cl K S φ)) ≠ 1 := fun w hw φ hφ e => by
    obtain ⟨x, hx, hxK, h⟩ := hA.cl_frob hw hφ
    rw [h S fun _ h => .inl (.inl h), cl_of_mem hxK] at e
    exact hx ⟨⟨x, hxK⟩, e, rfl⟩
  obtain ⟨hL', h0'⟩ := add_primes hL h0 hA.primeSet (fun w hw e => hA.avoid w hw 1 (.inl (by rwa [one_smul])))
    fun w hw φ hφ => (ne_one (a := a) (by simpa [a] using hfr w hw φ hφ)).1
  have hT := (hS.union hA.primeSet).union hPQ
  have hST : S ⊆ S ∪ Q₁ ∪ primes K.toSubgroup Q := fun _ h => .inl (.inl h)
  refine ⟨_, hT, hST, ?_, ?_⟩
  · rintro w ⟨(hw | hw) | hw, hn⟩
    · exact (hn hw).elim
    · exact ⟨hd w hw, fun k e => hA.avoid w hw k (.inr ⟨_, e, 1, one_mem _, one_smul _ _⟩),
        fun φ hφ e => hfr w hw φ hφ (by rw [e, map_one])⟩
    obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.1 hw
    refine ⟨(hL.new.deep i).deep.smul hk, fun x => mul_smul x k (Q i).w ▸ (hQ i).2 _, fun φ hφ => ?_⟩
    obtain ⟨x, hx, e⟩ := (hQ i).1
    have h := cl_eq_one_of_mem_I (K := K.toSubgroup) hn (hφ.isFrob_iff.1 ((hL.new.deep i).isFrob.smul hk)).1
    rw [e] at h
    lift k to K.toSubgroup using hk
    lift φ to K.toSubgroup using hφ.1
    have h := (cl_coe (φ⁻¹ * (k * (x * g) * k⁻¹))).symm.trans h
    simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one, ((hH x).1 hx).1, one_mul] at h
    rwa [cl_coe, h]
  obtain ⟨b, hb⟩ := hO.free Q hL.new.deep (fun i => .inl (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)))
    hL.new.inj hT.stable (fun _ h => .inl (.inr h)) fun i => .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)
  obtain ⟨c, hc1, hc2⟩ : ∃ c : Cl K.toSubgroup (S ∪ Q₁ ∪ primes K.toSubgroup Q) →ₜ* Multiplicative ℤ_[p] × Multiplicative ℤ_[p],
      (∀ x, (c (toCl _ _ x)).1 = a₀ (π (toCl _ S x))) ∧ ∀ x, (c x).2 = .ofAdd (∑ i, (b x).toAdd (.inl i)) :=
    ⟨((a₀.comp π).comp (Cl.map le_rfl hST)).prod ⟨.mk' (fun x => .ofAdd (∑ i, (b x).toAdd (.inl i)))
      (by simp only [map_mul, toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, ofAdd_add, implies_true]),
      continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_toAdd.comp b.continuous))⟩,
      fun x => congrArg (fun y => a₀ (π y)) (by simpa using Cl.map_cl le_rfl hST x.2), fun _ => rfl⟩
  have : CA.IsCNL (Iwasawa F (Multiplicative ℤ_[p] × Multiplicative ℤ_[p])) := {}
  have hu' := fun g hg => hu g (inertiaOff_anti hST hg)
  have hne := Xi_ne_zero hL' h0' (isRep_U hω hu' c)
    (RingHomClass.toRingHom (push F (ContinuousMonoidHom.fst (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p]))))
    (by ext x i j; simp [hc1]) (fun i => by
      rw [U_apply]
      refine of_mul_ne_one (fun e => ?_) _
      have := (hc2 (toCl _ _ (inK K.toSubgroup (Q i).τ))).symm.trans (congrArg Prod.snd e)
      rw [inK_of_mem (hL.new.deep i).isTau.1.2, ← cl_of_mem, (hb i).1] at this
      simp [Pi.single_apply] at this) fun i => by
      obtain ⟨x, hx, e⟩ := (hQ i).1
      have : c (toCl _ _ (x * g)) = 1 := Prod.ext (by rw [hc1]; simp [(hH x).1 hx, haγ]) (by
        rw [hc2, ← cl_coe, ← e, (hb i).2]; simp)
      rw [U_apply, e, inK_coe, ContinuousMonoidHom.comp_toFun, this]
      simp [(hH x).1 hx, hgω]
  have : IsFiniteZpModule p (Cl K.toSubgroup (S ∪ Q₁ ∪ primes K.toSubgroup Q)) :=
    ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
      (Cl.fg hT.toIsPrimeSet).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩
  have h := (isRep_U hω hu' (.id _)).selmerDetGenerator_localHom (.xi hK hT) (RingHomClass.toRingHom (push F c))
  rw [U_map] at h
  exact fun hn => hne (h.eq_zero_iff.2 (hn.map _).eq_zero)

end ArtinSoluble.MatRep
