import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Function MvPolynomial

variable {ι ρ B R K K' I : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [CommRing R] [Field K] [Field K'] {β : ρ → B}

theorem map_aeval_int {σ S : Type} [CommRing S] (f : R →+* S) (a : σ → R) (P : MvPolynomial σ ℤ) : f (P.aeval a) = P.aeval fun k => f (a k) :=
  comp_aeval_apply (φ := f.toIntAlgHom) (f := a) P

section
variable {F : I → Type} [∀ i, Field (F i)] {l : Filter I} (ψ : (∀ i, F i) →+* K) (hψ : ∀ x y, (∀ᶠ i in l, x i = y i) → ψ x = ψ y)

theorem aeval_pi {σ : Type} (a : σ → ∀ i, F i) (P : MvPolynomial σ ℤ) : (P.aeval fun k => ψ (a k)) = ψ fun i => P.aeval fun k => a k i :=
  (map_aeval_int ψ a P).symm.trans (congrArg ψ (_root_.funext fun i => map_aeval_int (Pi.evalRingHom F i) a P))

include hψ
variable {z : Finset ι → (ρ → ρ ⊕ ρ) → ∀ i, F i}

theorem IsGauss.limit (h : ∀ᶠ i in l, IsGauss β fun J a => z J a i) : IsGauss β fun J a => ψ (z J a) := fun P hP =>
  (aeval_pi ψ _ P).trans ((hψ _ 0 (h.mono fun _ h => h P hP)).trans ψ.map_zero)

omit [Fintype ι] [DecidableEq ι] in
theorem Cuts.limit {δ : ∀ i, F i} {A : Bool → Finset ι → ∀ i, F i} (h : ∀ᶠ i in l, Cuts β (fun J a => z J a i) (δ i) fun t J => A t J i) :
    Cuts β (fun J a => ψ (z J a)) (ψ δ) fun t J => ψ (A t J) := by
  obtain ⟨H, h⟩ := Filter.skolem.1 h
  let M (t) : Matrix ρ (ρ ⊕ ρ) (∀ i, F i) := .of fun a b i => H i t a b
  refine ⟨fun t => (M t).map ψ, fun t a b n => (hψ _ 0 (h.mono fun i h => h.1 t a b n)).trans ψ.map_zero, ?_, fun t J => ?_⟩
  · rw [← Matrix.fromRows_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, ← ψ.map_one]
    refine hψ _ _ (h.mono fun i h => (congrArg (δ i * ·) (((Pi.evalRingHom F i).map_det _).trans ?_)).trans h.2.1)
    rw [RingHom.mapMatrix_apply, Matrix.fromRows_map]; rfl
  · simp only [Matrix.map_apply, ← map_prod, ← map_mul, ← map_sum]
    exact hψ _ _ (h.mono fun i h => by simpa [M] using h.2.2 t J)
end

def IsVal (ℋ : Subring K) : Prop := ∀ x ∈ ℋ, ∀ y ∈ ℋ, ∃ c ∈ ℋ, x * c = y ∨ y * c = x

theorem IsVal.closed {ℋ : Subring K} (h : IsVal ℋ) : IsIntegrallyClosed ℋ :=
  have : ValuationRing ℋ := { cond' x y := let ⟨c, m, e⟩ := h x x.2 y y.2; ⟨⟨c, m⟩, e.imp Subtype.ext Subtype.ext⟩ }
  (fun (A : Type) [CommRing A] [IsDomain A] [ValuationRing A] => (inferInstance : IsIntegrallyClosed A)) ℋ

def Framed (ℋ : Subring K) (P : K) (r : ℕ) (A : Bool → Finset ι → K) : Prop :=
  P ∈ ℋ ∧ ∃ (β : Fin r → Fin r) (z : _) (δ : K), ∃ e ∈ ℋ, δ * e = 1 ∧ (∀ J a, z J a ∈ ℋ) ∧ IsGauss β z ∧ Cuts β z (P * δ) A

theorem exists_amalgam {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] (f : R →+* A) (g : R →+* B) (h : ∀ x, g x = 0 ↔ f x = 0) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (i : A →+* K) (j : B →+* K), Injective i ∧ Injective j ∧ ∀ x, i (f x) = j (g x) := by
  obtain ⟨S, _, π, f', g', hf, hg, rfl, rfl⟩ : ∃ (S : Type) (_ : CommRing S) (π : R →+* S) (f' : S →+* A) (g' : S →+* B),
      Injective f' ∧ Injective g' ∧ f = f'.comp π ∧ g = g'.comp π :=
    ⟨_, _, Ideal.Quotient.mk (RingHom.ker f), f.kerLift, Ideal.Quotient.lift _ g fun x => (h x).2, f.kerLift_injective,
      RingHom.lift_injective_of_ker_le_ideal _ _ fun x => (h x).1, rfl, rfl⟩
  let := f'.toAlgebra
  let := g'.toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S (FractionRing A) (FractionRing B)
    ((IsFractionRing.injective A (FractionRing A)).comp hf) ((IsFractionRing.injective B (FractionRing B)).comp hg)
  have pt (T : Type) [CommRing T] [Nontrivial T] : ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ Nonempty (T →+* K) :=
    let ⟨m, _⟩ := Ideal.exists_maximal T; ⟨AlgebraicClosure m.ResidueField, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  obtain ⟨K, _, c, ⟨q⟩⟩ := pt (TensorProduct S (FractionRing A) (FractionRing B))
  let i := q.comp Algebra.TensorProduct.includeLeftRingHom
  let j := q.comp Algebra.TensorProduct.includeRight.toRingHom
  exact ⟨K, _, c, i.comp (algebraMap _ _), j.comp (algebraMap _ _), i.injective.comp (IsFractionRing.injective A _), j.injective.comp (IsFractionRing.injective B _),
    fun x => congrArg q (RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (π x))⟩

variable {μ 𝔸 : Type} {κ : μ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)] [CommRing 𝔸]

variable (κ) in
abbrev FormCoefficientIndex : Type := Σ m, Bool × Finset (κ m)

def Forced (r : μ → ℕ) (m₀ : μ) (A : FormCoefficientIndex κ → 𝔸) (k : ℕ) (y b : MvPolynomial (FormCoefficientIndex κ) ℤ) (s : Finset (MvPolynomial (FormCoefficientIndex κ) ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (ℋ : Subring K) (a : FormCoefficientIndex κ → K) (P : μ → K), IsVal ℋ → (∀ f ∈ s, f.aeval a = 0 ↔ f.aeval A = 0) →
    (∀ m, Framed ℋ (P m) (r m) fun t J => a ⟨m, t, J⟩) → ∃ h ∈ ℋ, P m₀ ^ k * y.aeval a = h * b.aeval a

theorem exists_of_not_forced [IsDomain 𝔸] {r m₀} {A : FormCoefficientIndex κ → 𝔸} {k y b} (h : ∀ s, ¬ Forced r m₀ A k y b s) {x} (hx : y.aeval A = x * b.aeval A) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : 𝔸 →+* K) (ℋ : Subring K) (P : μ → K), Injective j ∧ IsVal ℋ ∧ P m₀ ^ k * j x ∉ ℋ ∧
      ∀ m, Framed ℋ (P m) (r m) fun t J => j (A ⟨m, t, J⟩) := by
  classical
  simp only [Forced, not_forall] at h
  choose F _ ℋ a P val eq fr no using h
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (MvPolynomial (FormCoefficientIndex κ) ℤ)))
  let 𝔭 : Ideal (∀ s, F s) := ⟨⟨⟨{x | ∀ᶠ s in 𝒰, x s = 0}, fun a b => (Eventually.and a b).mono fun _ h => by simp [h.1, h.2]⟩,
    Eventually.of_forall fun _ => rfl⟩, fun c _ a => Eventually.mono a fun _ h => mul_eq_zero_of_right _ h⟩
  have : 𝔭.IsPrime := ⟨𝔭.ne_top_iff_one.2 fun h => (Eventually.exists h).elim fun _ => one_ne_zero,
    fun h => Ultrafilter.eventually_or.1 (Eventually.mono h fun _ => mul_eq_zero.1)⟩
  obtain ⟨K, _, c, j, i, hj, hi, e⟩ := exists_amalgam (aeval (R := ℤ) A).toRingHom
    ((Ideal.Quotient.mk 𝔭).comp (RingHom.pi fun s => (aeval (R := ℤ) (a s)).toRingHom)) fun f => Ideal.Quotient.eq_zero_iff_mem.trans
      ((eventually_congr (((eventually_ge_atTop {f}).filter_mono le).mono fun s m => eq s f (Finset.singleton_subset_iff.1 m))).trans eventually_const)
  obtain ⟨ψ, hψ, e⟩ : ∃ ψ : (∀ s, F s) →+* K, (∀ x y, ψ x = ψ y ↔ ∀ᶠ s in 𝒰, x s = y s) ∧ ∀ f : MvPolynomial _ ℤ, j (f.aeval A) = ψ fun s => f.aeval (a s) :=
    ⟨i.comp (Ideal.Quotient.mk 𝔭), fun x y => hi.eq_iff.trans (Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))), e⟩
  obtain ⟨H, mem⟩ : ∃ H : Subring K, ∀ x, x ∈ H ↔ ∃ z, (∀ s, z s ∈ ℋ s) ∧ ψ z = x := ⟨(⨅ s, (ℋ s).comap (Pi.evalRingHom F s)).map ψ, by simp [Subring.mem_iInf]⟩
  have put {z : ∀ s, F s} (h : ∀ s, z s ∈ ℋ s) : ψ z ∈ H := (mem _).2 ⟨z, h, rfl⟩
  refine ⟨K, _, c, j, H, fun m => ψ (P · m), hj, fun u hu v hv => ?_, fun h => ?_, fun m => ?_⟩
  · obtain ⟨u, mu, rfl⟩ := (mem _).1 hu
    obtain ⟨v, mv, rfl⟩ := (mem _).1 hv
    choose c m h using fun s => val s _ (mu s) _ (mv s)
    exact ⟨ψ c, put m, by simp only [← map_mul, hψ]; exact Ultrafilter.eventually_or.1 (.of_forall h)⟩
  · obtain ⟨u, mu, h⟩ := (mem _).1 h
    have := congr($h * j (b.aeval A)).symm
    rw [mul_assoc, ← map_mul j, ← hx, e, e, ← map_pow, ← map_mul, ← map_mul, hψ] at this
    exact this.exists.elim fun s h => no s ⟨_, mu s, h⟩
  choose mP β z δ u mu inv mz g cut using (fr · m)
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ᶠ s in 𝒰, β s = γ := Ultrafilter.eventually_exists_iff.1 (.of_forall fun _ => ⟨_, rfl⟩)
  refine ⟨put mP, γ, fun J a => ψ (z · J a), ψ δ, ψ u, put mu, by rw [← map_mul, show δ * u = 1 from _root_.funext inv, map_one], fun J a => put (mz · J a),
    .limit ψ (fun x y => (hψ x y).2) (hγ.mono fun s e => e ▸ g s), ?_⟩
  have e (k) := e (X k)
  simp only [aeval_X] at e
  simp only [e, ← map_mul]
  exact .limit ψ (fun x y => (hψ x y).2) (hγ.mono fun s e => e ▸ cut s)

theorem mem_range_of_primes [IsDomain R] [UniqueFactorizationMonoid R] {φ : R →+* K} (hφ : Injective φ) {x : K}
    (h : ∀ π : R, π = 0 ∨ Prime π → ∀ ℋ : Subring K, IsVal ℋ → (∀ a, φ a ∈ ℋ) → (∀ d, ¬ π ∣ d → ∃ e ∈ ℋ, φ d * e = 1) → x ∈ ℋ) : ∃ a, φ a = x := by
  have key (π : R) (hπ : π = 0 ∨ Prime π) : ∃ d n, ¬ π ∣ d ∧ x * φ d = φ n := by
    have : (Ideal.span {π}).IsPrime := hπ.elim (fun e => by simpa [e] using Ideal.isPrime_bot) fun h => (Ideal.span_singleton_prime h.1).2 h
    let A := Localization.AtPrime (Ideal.span {π})
    have un {d} (n : ¬ π ∣ d) : IsUnit (algebraMap R A d) := IsLocalization.map_units (M := (Ideal.span {π}).primeCompl) A ⟨d, mt Ideal.mem_span_singleton.1 n⟩
    let f : A →+* K := IsLocalization.lift (M := (Ideal.span {π}).primeCompl) fun s => ((map_ne_zero_iff φ hφ).2 fun e : s.1 = 0 => s.2 (by simp [e])).isUnit
    have hf (a) : f (algebraMap R A a) = φ a := IsLocalization.lift_eq _ a
    have pw (a : A) : a = 0 ∨ ∃ k, Associated a (algebraMap R A π ^ (k : ℕ)) := by
      obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (Ideal.span {π}).primeCompl a
      have u := IsLocalization.map_units A d
      by_cases z : n = 0
      · exact .inl (u.mul_left_eq_zero.1 (e.trans (by simp [z])))
      obtain ⟨k, c, nd, rfl⟩ : ∃ (k : ℕ) (c : R), ¬ π ∣ c ∧ n = π ^ k * c :=
        hπ.elim (fun e => ⟨0, n, by simpa [e], by simp⟩) fun h => WfDvdMonoid.max_power_factor z h.irreducible
      exact .inr ⟨k, Associated.trans ⟨u.unit, e⟩ (by simpa using associated_mul_unit_left _ _ (un nd))⟩
    obtain ⟨a, rfl⟩ := h π hπ f.range (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ : a ∣ b ∨ b ∣ a := by
        obtain rfl | ⟨k, ha⟩ := pw a; simp
        obtain rfl | ⟨l, hb⟩ := pw b; simp
        exact (le_total k l).imp (fun h => ha.dvd.trans ((pow_dvd_pow _ h).trans hb.symm.dvd)) fun h => hb.dvd.trans ((pow_dvd_pow _ h).trans ha.symm.dvd)
      all_goals exact ⟨f c, ⟨c, rfl⟩, by simp⟩) (fun a => ⟨_, hf a⟩) fun d n =>
        (un n).exists_right_inv.elim fun e h => ⟨f e, ⟨e, rfl⟩, by rw [← hf, ← map_mul, h, map_one]⟩
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (Ideal.span {π}).primeCompl a
    exact ⟨d, n, mt Ideal.mem_span_singleton.2 d.2, by rw [← hf, ← hf, ← map_mul]; exact congrArg f e⟩
  obtain ⟨d, n, nz, e⟩ := key 0 (.inl rfl)
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing n with
  | h₁ => simp at nz
  | h₂ d u => exact u.exists_right_inv.elim fun v hv => ⟨n * v, by rw [map_mul, ← e, mul_assoc, ← map_mul, hv]; simp⟩
  | h₃ d π d0 hπ ih =>
    obtain ⟨d', n', nd, e'⟩ := key π (.inr hπ)
    obtain ⟨m, rfl⟩ := (hπ.dvd_or_dvd (a := n) (b := d') ⟨d * n', hφ (by simp only [map_mul, ← e, ← e']; ring)⟩).resolve_right nd
    exact ih m (by simpa) (mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 hπ.1) (by simpa only [map_mul, mul_left_comm] using e))

end ArtinSoluble.L.LagrangianBundles
