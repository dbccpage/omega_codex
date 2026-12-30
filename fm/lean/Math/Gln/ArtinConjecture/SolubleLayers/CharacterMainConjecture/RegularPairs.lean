import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant

noncomputable section
namespace ArtinSoluble.C
open Iwasawa IsLocalRing

def RegPair {R : Type} [CommRing R] (a b : R) : Prop := a ∈ nonZeroDivisors R ∧ ∀ x, a ∣ b * x → a ∣ x

theorem dvd_of_primes {R : Type} [CommRing R] [IsNoetherianRing R] {ξ θ : R} (hξ : ξ ∈ nonZeroDivisors R)
    (h : ∀ P : Ideal R, P.IsPrime → (∀ a ∈ P, ∀ b ∈ P, ¬ RegPair a b) → ∃ s ∉ P, ξ ∣ s * θ) : ξ ∣ θ := by
  by_contra n
  have z : ∀ s y : R, s • Ideal.Quotient.mk (Ideal.span {ξ}) y = 0 ↔ ξ ∣ s * y := fun s y => Ideal.Quotient.eq_zero_iff_dvd ξ (s * y)
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (Ideal.Quotient.mk (Ideal.span {ξ}) θ)
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_dvd])
  obtain ⟨pr, y, e⟩ := isAssociatedPrime_iff.1 hP
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have m : ∀ s, s ∈ P ↔ ξ ∣ s * y := fun s => by simp [e, z]
  obtain ⟨s, hs, d⟩ := h P pr fun a ha b hb r => by
    obtain ⟨u, hu⟩ := (m a).1 ha
    obtain ⟨v, hv⟩ := (m b).1 hb
    obtain ⟨t, rfl⟩ := r.2 u ⟨v, (mul_cancel_left_mem_nonZeroDivisors hξ).1 (by linear_combination a * hv - b * hu)⟩
    exact pr.one_notMem ((m 1).2 ⟨t, (mul_cancel_left_mem_nonZeroDivisors r.1).1 (by linear_combination hu)⟩)
  exact hs (le (by simpa [z]))

theorem RegPair.map {R : Type} [CommRing R] {a b : R} (h : RegPair a b) (e : R ≃+* R) : RegPair (e a) (e b) :=
  ⟨mem_nonZeroDivisors_of_injective e.symm.injective (by simpa using h.1), e.surjective.forall.2 fun x => by
    rw [← map_mul, map_dvd_iff, map_dvd_iff]; exact h.2 x⟩

theorem cancel_assoc {R : Type} [CommRing R] {e a b : R} (he : e ∈ nonZeroDivisors R) (h : Associated (e * a) (e * b)) : Associated a b :=
  h.imp fun _ hu => (mul_cancel_left_mem_nonZeroDivisors he).1 (by rw [← hu, mul_assoc])

variable {p : ℕ} [Fact p.Prime] {W G H : Type} [CommRing W] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p G] [IsFiniteZpModule p H] {g h : G} {a b : ℤ_[p]}

theorem padicInt_continuousHom_ext {f f' : Multiplicative ℤ_[p] →ₜ* G} (h : f (.ofAdd 1) = f' (.ofAdd 1)) (a : ℤ_[p]) : f (.ofAdd a) = f' (.ofAdd a) :=
  PadicInt.denseRange_natCast.induction_on a (isClosed_eq (f.continuous.comp continuous_ofAdd) (f'.continuous.comp continuous_ofAdd))
    fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, h]

variable (G) in
theorem exists_padicPow_hom (a : ℤ_[p]) : ∃ σ : G →ₜ* G, ∀ f : Multiplicative ℤ_[p] →ₜ* G, σ (f (.ofAdd 1)) = f (.ofAdd a) := by
  choose F hF using fun g : G => IsFiniteZpModule.exists_zpow (p := p) g
  exact ⟨⟨_, IsFiniteZpModule.continuous (.mk' (fun g => F g (.ofAdd a)) fun g h => padicInt_continuousHom_ext (f' := F g * F h) (by simp [hF]) a)⟩, fun f => padicInt_continuousHom_ext (hF _) a⟩

variable (G) in
omit [IsFiniteZpModule p G] in
def pw (a : ℤ_[p]) : G →ₜ* G := Classical.epsilon fun σ => ∀ f : Multiplicative ℤ_[p] →ₜ* G, σ (f (.ofAdd 1)) = f (.ofAdd a)

theorem padicPower_apply_one (f : Multiplicative ℤ_[p] →ₜ* G) : pw G a (f (.ofAdd 1)) = f (.ofAdd a) := Classical.epsilon_spec (exists_padicPow_hom G a) f

theorem map_padicPow₂ (φ : G →ₜ* H) : φ (pw G a g) = pw H a (φ g) := by
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g
  rw [padicPower_apply_one]; exact (padicPower_apply_one (φ.comp f)).symm

theorem padicPower_ofAdd (x : ℤ_[p]) : pw (Multiplicative ℤ_[p]) a (.ofAdd x) = .ofAdd (a * x) := by
  have : pw (Multiplicative ℤ_[p]) a (.ofAdd (1 * x)) = .ofAdd (a * x) := padicPower_apply_one ⟨_, IsFiniteZpModule.continuous (AddMonoidHom.mulRight x).toMultiplicative⟩
  simpa using this

theorem padicPow_mul₂ : pw G (a * b) g = pw G a (pw G b g) := by
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g
  rw [padicPower_apply_one, padicPower_apply_one, ← map_padicPow₂, padicPower_ofAdd]

theorem padicPow_add₂ : pw G (a + b) g = pw G a g * pw G b g := by
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g
  simp [padicPower_apply_one]

theorem padicPow_natCast₃ (n : ℕ) : pw G (n : ℤ_[p]) g = g ^ n := by
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g
  rw [padicPower_apply_one, ← nsmul_one, ofAdd_nsmul, map_pow]

theorem padicPow_one₂ : pw G (1 : ℤ_[p]) g = g := by simpa using padicPow_natCast₃ (g := g) (p := p) 1

theorem push_padicPow_comm (φ : G →ₜ* H) (x) : push W φ (push W (pw G a) x) = push W (pw H a) (push W φ x) := by
  rw [push_push, push_push]; congr 2; ext; exact map_padicPow₂ φ

variable [CA.IsCNL W] [PComplete p W]

variable (W) in
theorem isPrimitive_euler {l : Dir p G} (hl : l g ≠ 1) : IsPrimitive (1 - of W g) := by
  have := isPrimitive_aeval (A := W) (g := g) (fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one') (P := 1 - Polynomial.X)
    fun e => by simpa using congrArg (Polynomial.eval 0) e
  rwa [map_sub, map_one, Polynomial.aeval_X] at this

variable (W) in
theorem euler_one_sub_dvd_one_sub_padicPow (a : ℤ_[p]) (g : G) : 1 - of W g ∣ 1 - of W (pw G a g) := by
  let N := (Subgroup.closure {g}).topologicalClosure
  have : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let φ : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have e : φ g = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  have : of W (pw G a g) - 1 ∈ augIdeal W (N : Set G) :=
    Ideal.subset_span ⟨_, (QuotientGroup.eq_one_iff _).1 ((map_padicPow₂ φ).trans (by rw [e, map_one])), rfl⟩
  rwa [augIdeal_topologicalClosure, augIdeal, Set.image_singleton, Ideal.mem_span_singleton, ← neg_dvd, neg_sub, dvd_sub_comm] at this

variable (W) in
theorem euler_associated_one_sub_padicPow (a : ℤ_[p]ˣ) (g : G) : Associated (1 - of W (pw G (a : ℤ_[p]) g)) (1 - of W g) := by
  have := euler_one_sub_dvd_one_sub_padicPow W ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) (pw G (a : ℤ_[p]) g)
  rw [← padicPow_mul₂, Units.inv_mul, padicPow_one₂] at this
  exact Fitting.associated_of_span_eq (le_antisymm (Ideal.span_singleton_le_span_singleton.2 (euler_one_sub_dvd_one_sub_padicPow W _ g))
    (Ideal.span_singleton_le_span_singleton.2 this))

include p in
theorem endo_eq (f : Iwasawa W G →ₐ[W] Iwasawa W G) (h : ∀ g, f (of W g) = of W g) (x) : f x = x :=
  have : RingHom.id _ = f.toRingHom := ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) of_sub_one_mem (by simp) (by simp [h])
  (DFunLike.congr_fun this x).symm

theorem push_padicPow_inv_cancel (a : ℤ_[p]ˣ) (x) : push W (pw G ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) (push W (pw G (a : ℤ_[p])) x) = x :=
  by rw [push_push]; exact endo_eq (p := p) _ (fun g => by simp [← padicPow_mul₂, padicPow_one₂]) x

theorem regPair_of {l : Dir p G} (hl : l g ≠ 1) {b : Iwasawa W G}
    (hb : ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (φ : G →ₜ* H),
      (∀ m : Dir p G, m g = 1 → ∃ m' : Dir p H, ∀ x, m' (φ x) = m x) → push W φ b ∈ nonZeroDivisors _) : RegPair (1 - of W g) b := by
  let N := (Subgroup.closure {g}).topologicalClosure
  have : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let φ : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have k : ∀ x, push W φ x = 0 ↔ 1 - of W g ∣ x := fun x => by
    rw [← RingHom.mem_ker, ker_push, show {g | φ g = 1} = (N : Set G) from Set.ext fun _ => QuotientGroup.eq_one_iff _,
      augIdeal_topologicalClosure, augIdeal, Set.image_singleton, Ideal.mem_span_singleton, ← neg_dvd, neg_sub]
  refine ⟨(isPrimitive_euler W hl).mem_nonZeroDivisors, fun x => ?_⟩
  rw [← k, ← k, map_mul]
  refine (hb _ φ fun m hm => ⟨⟨_, IsFiniteZpModule.continuous (QuotientGroup.lift N m.toMonoidHom ?_)⟩, fun _ => rfl⟩).1 _
  exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 hm)) (isClosed_eq m.continuous continuous_const)

variable (W) in
theorem Indep.regPair (i : Indep p g h) : RegPair (1 - of W g) (1 - of W h) := by
  obtain ⟨l, m, a, b, c⟩ := i
  refine regPair_of a fun H _ _ _ φ k => ?_
  obtain ⟨m', e⟩ := k m b
  simpa using (isPrimitive_euler W (l := m') (g := φ h) (by rwa [e])).mem_nonZeroDivisors

theorem regPair_const [IsDomain W] {l : Dir p G} (hl : l g ≠ 1) {c : W} (hc : c ≠ 0) : RegPair (1 - of W g) (algebraMap W _ c) :=
  regPair_of hl fun H _ _ _ φ _ => by simpa using algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)

variable {K : LimitField p} {T : Set (Place p)}

theorem exists_epsCl (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (hT : IsLevel K T) :
    ∃ e : Cl K.toSubgroup T →* ℤ_[p]ˣ, ∀ g, e (toCl _ T g) = eps p g := by
  refine ⟨QuotientGroup.lift (clKer K.toSubgroup T) ((eps p).toMonoidHom.comp K.toSubgroup.subtype) fun g hg => ?_, fun _ => rfl⟩
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have m : ∀ g : K.toSubgroup, g ∈ ((Aux.epsMod p n).comp K.toSubgroup.subtype).toHomUnits.ker ↔ (p : ℤ_[p]) ^ n ∣ eps p g - 1 := fun g => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; simp [Aux.epsMod, sub_eq_zero]
  have := Subgroup.mem_sInf.1 hg ((Aux.epsMod p n).comp K.toSubgroup.subtype).toHomUnits.ker ⟨?_, Abelianization.commutator_subset_ker _,
    ⟨n, fun g => (m _).2 ?_⟩, fun w hw g hg => (m _).2 ?_⟩
  · simpa [Aux.epsMod] using this
  · rw [Set.ext (a := (SetLike.coe _)) (b := {g : K.toSubgroup | _}) m]
    exact (IsFiniteZpModule.isClopen_dvd n).2.preimage (f := fun g : K.toSubgroup => (eps p g : ℤ_[p]) - 1) 
      ((Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)).sub continuous_const)
  · simpa using (pow_dvd_pow _ n.le_succ).trans (dvd_sub_pow_of_dvd_sub (mu g g.2) n)
  · simp [Place.eps_eq_one_of_mem_I (g := g) (fun h => hw (hT.pPlaces_subset h)) hg]

def IsDagger [Algebra ℤ_[p] W] (d : Iwasawa W (Cl K.toSubgroup T) ≃ₐ[W] Iwasawa W (Cl K.toSubgroup T)) : Prop :=
  ∀ g, d (of W (toCl _ T g)) = algebraMap W _ (algebraMap ℤ_[p] W (eps p g)) * of W (toCl _ T g)⁻¹

variable (W) in
theorem exists_dagger [Algebra ℤ_[p] W] (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (hT : IsLevel K T) :
    ∃ d, IsDagger (W := W) (K := K) (T := T) d := by
  have := System.zpFinite hT
  obtain ⟨e, he⟩ := exists_epsCl mu hT
  let χ : Cl K.toSubgroup T →* Iwasawa W (Cl K.toSubgroup T) := ⟨⟨fun g => algebraMap W _ (algebraMap ℤ_[p] W (e g)) * of W g⁻¹, by simp⟩,
    fun a b => by simp; ring⟩
  have hc : AdicCont (maximalIdeal _) χ.toHomUnits := .of_sub_one_mem (PComplete.mem_maximalIdeal p _) ((toCl_surjective _ _).forall.2 fun g => by
    have := Ideal.mem_of_dvd _ (map_natCast (algebraMap ℤ_[p] W) p ▸ map_dvd (algebraMap ℤ_[p] W) (mu g g.2)) (PComplete.mem_maximalIdeal p W)
    simpa [Iwasawa.isUnit_iff, χ, he] using this)
  obtain ⟨d, hd⟩ : ∃ d : _ →ₐ[W] _, ∀ g, d (of W g) = χ g := ⟨⟨Iwasawa.eval (algebraMap W _) _ _ hc, eval_algebraMap _ _ _ _⟩, eval_of _ _ _ _⟩
  have : Function.Involutive d := endo_eq (p := p) (d.comp d) fun g => by
    simp only [AlgHom.comp_apply, hd, χ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, AlgHom.commutes]
    simp [← mul_assoc, ← map_mul]
  exact ⟨.ofBijective d this.bijective, fun g => by simp [hd, χ, he]⟩

end ArtinSoluble.C
