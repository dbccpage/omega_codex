import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.FamilyComparisonAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
namespace ArtinSoluble.L.Multivectors.Germ
open Iwasawa IsLocalRing TensorProduct Polynomial
variable {p : ℕ} [Fact p.Prime] {S S₂ A A₂ T T₁ T₂ R k : Type} [CommRing S] [CommRing S₂] [CommRing A] [CommRing A₂] [CommRing T] [CommRing T₁]
  [CommRing T₂] [CommRing R] [Field k]

section
variable [Algebra S T] [Algebra S T₁] [Algebra S₂ T₂]

structure IsChart (σ : S →+* S₂) (q : T →+* T₂) (h : T) : Prop where
  comm : ∀ s, q (algebraMap _ _ s) = algebraMap _ _ (σ s)
  frac : ∀ b, ∃ a, q a = q h * b
  vanishesOnFibreAway₂ : ∀ t, q t = 0 → VanishesOnFibreAway (RingHom.ker σ) h t

variable {σ : S →+* S₂} {q : T →+* T₂} {h h' : T}

theorem IsChart.mono (c : IsChart σ q h) (d : h ∣ h') : IsChart σ q h' :=
  ⟨c.comm, fun b => d.elim fun a e => by simpa [e, mul_assoc] using c.frac (q a * b),
    fun t z R _ g le u => c.vanishesOnFibreAway₂ t z R g le (isUnit_of_dvd_unit (map_dvd g d) u)⟩

theorem IsChart.move (c : IsChart σ q h) {f : T →+* T₁} (bij : Function.Bijective f) (lin : ∀ s : S, f (algebraMap _ _ s) = algebraMap _ _ s) :
    ∃ r : T₁ →+* T₂, r.comp f = q ∧ IsChart σ r (f h) := by
  obtain ⟨r, rfl⟩ : ∃ r : T₁ →+* T₂, r.comp f = q := ⟨q.comp (RingEquiv.ofBijective f bij).symm.toRingHom,
    RingHom.ext fun a => congrArg q ((RingEquiv.ofBijective f bij).symm_apply_apply a)⟩
  exact ⟨r, rfl, fun s => lin s ▸ c.comm s, fun b => (c.frac b).elim fun _ e => ⟨_, e⟩,
    bij.2.forall.2 fun t z R _ g le => c.vanishesOnFibreAway₂ t z R (g.comp f) fun s m => by simpa [lin] using le m⟩

theorem IsChart.poly (c : IsChart σ q h) (P : T₂[X]) : ∃ Q : T[X], Q.map q = q h • P :=
  (lifts_iff_coeff_lifts _).2 fun _ => by simpa using c.frac _

theorem exists_chart [Algebra S A] [Algebra S₂ A₂] [IsDomain A] [IsDomain A₂] (_ : IsNoetherianRing S) (_ : Module.Finite S A)
    (_ : Module.Finite S (integralClosure A (FractionRing A))) (_ : Module.Finite S₂ (integralClosure A₂ (FractionRing A₂)))
    (sur : Function.Surjective σ) {q : A →+* A₂} (onto : Function.Surjective q) (comm : ∀ s, q (algebraMap _ _ s) = algebraMap _ _ (σ s))
    {x : A →+* k} {y : A₂ →+* k} (e : y.comp q = x)
    (et : ∃ a, x a ≠ 0 ∧ Algebra.Etale S (Localization.Away a) ∧ Function.Bijective (Localization.awayMap (algebraMap A (integralClosure A (FractionRing A))) a))
    (et₂ : ∃ a, y a ≠ 0 ∧ Algebra.Etale S₂ (Localization.Away a) ∧ Function.Bijective (Localization.awayMap (algebraMap A₂ (integralClosure A₂ (FractionRing A₂))) a))
    {d} (nd : y d ≠ 0) : ∃ (f : integralClosure A (FractionRing A) →+* integralClosure A₂ (FractionRing A₂)) (h : A), x h ≠ 0 ∧ d ∣ q h ∧
      (∀ a, f (algebraMap _ _ a) = algebraMap _ _ (q a)) ∧ IsChart σ f (algebraMap _ _ h) := by
  subst e
  obtain ⟨a, n, et, bij⟩ := et
  obtain ⟨a₂, n₂, et₂, bij₂⟩ := et₂
  have := IsNoetherianRing.of_finite S A
  obtain ⟨c, nc, fr⟩ := exists_conductor (.of_restrictScalars_finite S _ _) _ n bij.2
  obtain ⟨c₂, nc₂, fr₂⟩ := onto.exists.1 (exists_conductor (.of_restrictScalars_finite S₂ _ _) _ n₂ bij₂.2)
  obtain ⟨d, rfl⟩ := onto d
  obtain ⟨h, nh, dies⟩ := exists_dies_forall_of_fg (y.comp q) (IsNoetherian.noetherian (RingHom.ker q)) fun t => exists_dies_ker_of_etale sur comm y n n₂ et et₂
  obtain ⟨f, hf⟩ := exists_normal (fun _ _ e => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val e)) q (ne_zero_of_map (f := y) nc) fr
  refine ⟨f, c * h * c₂ * d, by simpa using ⟨⟨⟨nc, nh⟩, nc₂⟩, nd⟩, by simp, hf, fun s => ?_, fun b => ?_, fun t z R _ g le u => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S A, hf, comm]; rfl
  · obtain ⟨r, e⟩ := onto.exists.1 (fr₂ b)
    exact ⟨algebraMap _ _ (c * h * d * r), by simp only [hf, map_mul, e]; ring⟩
  obtain ⟨r, e⟩ := fr t
  simp only [map_mul, IsUnit.mul_iff] at u
  rw [← u.1.1.1.mul_right_eq_zero, ← map_mul, ← e]
  have k := hf r
  rw [e, map_mul, z, mul_zero] at k
  exact dies r ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing A₂)).1 (congrArg Subtype.val k.symm)) R (g.comp (algebraMap _ _)) le u.1.1.2
end

theorem isLocalHom_of_finite [IsLocalRing T] [IsLocalRing T₂] {q : T →+* T₂} (fin : q.Finite) : IsLocalHom q :=
  ⟨fun _ u => by_contra fun n => (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' q fin.to_isIntegral (maximalIdeal _))).ge n u⟩

theorem isPoint_of_finite {A : Type} [NormedCommRing A] [IsLocalRing T] [IsLocalRing T₂] [IsNoetherianRing T₂] {q : T →+* T₂} (fin : q.Finite)
    {ι : T₂ →+* A} (h : IsPoint (ι.comp q)) : IsPoint ι := by
  obtain ⟨M, ρ, ρ0, ρ1, h⟩ := h
  have M0 : 0 ≤ M := by simpa using h 0 0 (zero_mem _)
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal T₂) (J := (maximalIdeal T).map q) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, pr⟩ => (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' q fin.to_isIntegral P ?_)).ge
    rw [← (maximalIdeal.isMaximal T).eq_of_le (pr.comap q).ne_top (Ideal.map_le_iff_le_comap.1 le)]; infer_instance) (IsNoetherian.noetherian _)
  obtain ⟨r, r1, r0, hr⟩ := ((lt_mem_nhds one_pos).and (((continuous_pow (e + 1)).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le ρ1)).exists_lt
  algebraize [q]
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := T) (M := T₂)
  refine ⟨∑ i, M / r ^ (e + 1) * ‖ι (b i)‖, r, r0.le, r1, fun k a m => ?_⟩
  have : a ∈ maximalIdeal T ^ (k / (e + 1)) • Submodule.span T (.range b) := by
    rw [hb, Ideal.smul_top_eq_map, Ideal.map_pow]
    refine Ideal.pow_right_mono ((Ideal.pow_le_pow_right e.le_succ).trans le) _ ?_
    rw [← pow_mul]; exact Ideal.pow_le_pow_right (Nat.mul_div_le ..) m
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 this
  rw [Finsupp.sum_fintype _ _ (by simp), Finset.sum_mul, map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, mul_right_comm]
  refine norm_mul_le_of_le ((h _ _ (hc i)).trans ?_) le_rfl
  grw [hr]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0.le r1.le (Nat.lt_mul_div_succ k e.succ_pos).le) M0

variable {O W G H U : Type} [CommRing O] [PComplete p O] [CommRing W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [Field U]

variable (p) in
include p in
theorem ker_le {ν : G →ₜ* H} {f : Iwasawa O G →+* R} (h : ∀ g, ν g = 1 → f (of O g) = 1) : RingHom.ker (push O ν).toRingHom ≤ RingHom.ker f :=
  (ker_push (p := p) ν).trans_le (augIdeal_le.2 fun g m => by simp [h g m])

theorem exists_point [IsAlgClosed k] [Algebra (Iwasawa O G) T] (_ : Module.Finite (Iwasawa O G) T) {m} (b : G ≃ₜ* Multiplicative (Fin m → ℤ_[p]))
    (i : k →+* U) (y : T →+* U) (lin : ∀ o : O, y (algebraMap (Iwasawa O G) _ (algebraMap _ _ o)) ∈ i.range)
    (h : ∀ j, ∃ n : ℕ, y (algebraMap _ _ (of O (b.symm (.ofAdd (Pi.single j 1))))) ^ p ^ n = 1) :
    ∃ x : T →+* k, (∀ t, y t = i (x t)) ∧ ∀ j, ∃ n : ℕ, x (algebraMap _ _ (of O (b.symm (.ofAdd (Pi.single j 1))))) ^ p ^ n = 1 := by
  let _ := i.toAlgebra
  have lift {T : Type} [CommRing T] (y : T →+* U) (h : ∀ t, IsIntegral k (y t)) : ∃ x, i.comp x = y := by
    choose x (e : ∀ t, i (x t) = y t) using fun t => minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (h t)))
    refine ⟨.mk' ⟨⟨x, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, RingHom.ext e⟩ <;> exact i.injective (by simp [e])
  let f := y.comp (algebraMap (Iwasawa O G) _)
  choose n hn using h
  obtain ⟨N, hN⟩ := Finite.exists_le n
  obtain ⟨F, F1, F2⟩ : ∃ F : Iwasawa O G →+* U, (∀ a, F (algebraMap O _ a) = f (algebraMap O _ a)) ∧ ∀ g, F (of O g) = f (of O g) ^ p ^ N :=
    ⟨f.comp (push O ⟨powMonoidHom (p ^ N), continuous_pow _⟩).toRingHom, by simp, fun g => (congrArg f (push_of _ g)).trans (by rw [← map_pow, ← map_pow]; rfl)⟩
  have one (j) : F (of O (b.symm (.ofAdd (Pi.single j 1)))) = 1 := by rw [F2, ← pow_mul_pow_sub p (hN j), pow_mul, RingHom.comp_apply, hn, one_pow]
  have e := ringHom_ext_basis b ⊥ (F := F) (F' := f.comp ((algebraMap O _).comp (aug O _).toRingHom)) (fun j => sub_eq_zero.2 (one j)) (by simp [F1]) (by simp [one])
  have e (g) : f (of O g) ^ p ^ N = 1 := by simp [← F2, e]
  obtain ⟨s, hs⟩ := lift f fun t => by
    let V : OpenSubgroup G := ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) (G := G) N⟩
    obtain ⟨z, ez, int⟩ : ∃ z, proj V z = proj V t ∧ IsIntegral k (f z) := by
      induction proj V t using MonoidAlgebra.induction_on with
      | of g => exact ⟨of O g.out, by simp, .of_pow (NeZero.pos (p ^ N)) (by rw [e]; exact isIntegral_one)⟩
      | add _ _ a b => obtain ⟨a, rfl, x⟩ := a; obtain ⟨b, rfl, y⟩ := b; exact ⟨a + b, by simp, by simpa using x.add y⟩
      | smul o _ a =>
        obtain ⟨a, rfl, x⟩ := a
        obtain ⟨c, (hc : _ = f _)⟩ := lin o
        exact ⟨o • a, by simp, by rw [Algebra.smul_def, map_mul, ← hc]; exact isIntegral_algebraMap.mul x⟩
    refine (RingHom.sub_mem_ker_iff f).1 ((ker_proj (p := p) V).trans_le (Ideal.span_le.2 ?_) ((RingHom.sub_mem_ker_iff _).2 ez)) ▸ int
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; simp [e]
  obtain ⟨x, hx⟩ := lift y fun t => (IsIntegral.of_finite (Iwasawa O G) t).map_of_comp_eq s y hs
  exact ⟨x, RingHom.congr_fun hx.symm, fun j => ⟨n j, i.injective (by rw [map_pow, map_one, ← hn j, ← hx]; rfl)⟩⟩

theorem exists_chart_over_wittVectors {V V₂ : Type} [CommRing V] [CommRing V₂] [Algebra S T] [Algebra S₂ T₂] [Algebra S V] [Algebra S₂ V₂] (_ : Module.Finite S₂ T₂)
    {σ : S →+* S₂} {q : T →+* T₂} {h} (c : IsChart σ q h) (τ : V →+* V₂) (sσ : Function.Surjective σ) (sτ : Function.Surjective τ)
    (comm : ∀ s, τ (algebraMap _ _ s) = algebraMap _ _ (σ s)) : (Algebra.TensorProduct.includeRight (R := S₂) (A := T₂) (B := V₂)).toRingHom.Finite ∧
    ∃ j : T ⊗[S] V →+* T₂ ⊗[S₂] V₂, j.Finite ∧ (∀ t, j (t ⊗ₜ 1) = q t ⊗ₜ 1) ∧ (∀ v, j (1 ⊗ₜ v) = 1 ⊗ₜ τ v) ∧
      ∀ (R : Type) [CommRing R] (κ : T ⊗[S] V →+* R) (g : T₂ →+* R), (∀ t, κ (t ⊗ₜ 1) = g (q t)) → (∀ v, τ v = 0 → κ (1 ⊗ₜ v) = 0) →
        ∃ ι : T₂ ⊗[S₂] V₂ →+* R, ι.comp j = κ ∧ ∀ t, ι (t ⊗ₜ 1) = g t := by
  let r := (Algebra.TensorProduct.includeRight (R := S₂) (A := T₂) (B := V₂)).toRingHom
  have fin : r.Finite := (Algebra.TensorProduct.comm S₂ V₂ T₂).toRingEquiv.finite.comp (f := algebraMap V₂ _) (RingHom.finite_algebraMap.2 inferInstance)
  obtain ⟨j, a, b⟩ := tensor_lift (S := S) (Algebra.TensorProduct.includeLeftRingHom.comp q) (r.comp τ) fun s => by simp [r, comm, c.comm]
  refine ⟨fin, j, .of_comp_finite (f := Algebra.TensorProduct.includeRight.toRingHom) ?_, a, b, fun R _ κ g e z => ?_⟩
  · convert fin.comp (.of_surjective τ sτ); exact RingHom.ext b
  obtain ⟨w, hw⟩ : ∃ w : V₂ →+* R, ∀ v, w (τ v) = κ (1 ⊗ₜ v) :=
    ⟨τ.liftOfSurjective sτ ⟨κ.comp Algebra.TensorProduct.includeRight.toRingHom, z⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  obtain ⟨ι, x, y⟩ := tensor_lift (S := S₂) g w (sσ.forall.2 fun s => by rw [← comm, ← c.comm, hw, ← e, Algebra.TensorProduct.tmul_one_eq_one_tmul])
  exact ⟨ι, by ext <;> simp [a, b, x, y, e, hw, r], x⟩

end ArtinSoluble.L.Multivectors.Germ
