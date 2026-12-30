import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim.PatchingPoints
open ArtinSoluble Iwasawa IsLocalRing Function
open ArtinAllFields.Pat (Qt pw)
open MonoidAlgebra (single mapRingHom)
variable (p j : ℕ) [hp : Fact p.Prime] {ι B R D k κ : Type} {A : ι → Type} [∀ i, CommRing (A i)] [CommRing B] [CommRing R] [CommGroup D] [Field k] [Field κ]

theorem coeff_nat (n : ℕ) (x : MonoidAlgebra B D) (g) : (n * x).coeff g = n * x.coeff g := by simp only [← nsmul_eq_mul]; rfl

theorem dvd_iff {n : ℕ} {x : MonoidAlgebra B D} : ↑n ∣ x ↔ ∀ g, ↑n ∣ x.coeff g := by
  refine ⟨fun ⟨y, e⟩ g => ⟨_, e ▸ coeff_nat n y g⟩, fun h => ?_⟩
  rw [← MonoidAlgebra.sum_coeff_single x]
  exact Finset.dvd_sum fun g _ => (h g).elim fun y e => ⟨single g y, by simp [e, MonoidAlgebra.natCast_def]⟩

theorem map_zero_iff (f : B →+* R) {n : ℕ} (h : ∀ a, f a = 0 ↔ ↑n ∣ a) (x) : mapRingHom D f x = 0 ↔ ↑n ∣ x := by
  simp [dvd_iff, MonoidAlgebra.ext_iff, Finsupp.ext_iff, h, -MonoidAlgebra.coeff_eq_zero, -MonoidAlgebra.coeff_inj]

theorem map_surj {f : B →+* R} (h : Surjective f) : Surjective (mapRingHom D f) := fun x => by
  rw [← MonoidAlgebra.sum_coeff_single x]
  exact (mapRingHom D f).range.sum_mem fun g _ => (h (x.coeff g)).elim fun y e => ⟨single g y, by simp [e]⟩

variable (D) in
theorem exists_piAlg [Finite D] (φ : (∀ i, A i) →+* B) : ∃ ξ : (∀ i, MonoidAlgebra (A i) D) →+* MonoidAlgebra B D,
    (∀ x g, (ξ x).coeff g = φ fun i => (x i).coeff g) ∧ ∀ t (x : ∀ i, A i), ξ (fun i => single t (x i)) = single t (φ x) := by
  obtain ⟨e, h⟩ : ∃ e : MonoidAlgebra (∀ i, A i) D ≃+* ∀ i, MonoidAlgebra (A i) D, ∀ x i, e x i = mapRingHom D (Pi.evalRingHom A i) x :=
    ⟨.ofBijective (RingHom.pi fun i => mapRingHom D (Pi.evalRingHom A i)) ⟨fun x y h => by ext g i; simpa using congr(($h i).coeff g),
      fun x => ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun g i => (x i).coeff g), by ext; simp⟩⟩, fun _ _ => rfl⟩
  refine ⟨(mapRingHom D φ).comp e.symm, e.surjective.forall.2 (by simp [h]), fun t x => ?_⟩
  simp [show (fun i => single t (x i)) = e (single t x) from funext (by simp [h])]

theorem mk_surj : Surjective (TruncatedWittQuotient.mk p j B) := Ideal.Quotient.mk_surjective
theorem mk_zero (x) : TruncatedWittQuotient.mk p j B x = 0 ↔ ((p ^ j : ℕ) : WittVector p B) ∣ x := by rw [Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_dvd _ _
theorem red_mk [NeZero j] [CharP B p] (x) : TruncatedWittQuotient.red p j B (TruncatedWittQuotient.mk p j B x) = x.coeff 0 := rfl

theorem exists_piWitt [NeZero j] [CharP B p] (φ : (∀ i, A i) →+* B) {T T' : ι → Type} [∀ i, CommRing (T i)] [∀ i, CommRing (T' i)]
    (m : ∀ i, T i →+* WittVector p (A i)) (q : ∀ i, T i →+* T' i) (r : ∀ i, T' i →+* A i) (su : ∀ i, Surjective (q i))
    (ker : ∀ i x, q i x = 0 ↔ ((p ^ j : ℕ) : T i) ∣ x) (hr : ∀ i, WittVector.constantCoeff.comp (m i) = (r i).comp (q i)) :
    ∃ ξ : (∀ i, T' i) →+* TruncatedWittQuotient p j B, (∀ x, TruncatedWittQuotient.red p j B (ξ x) = φ fun i => r i (x i)) ∧ ∀ (x : ∀ i, T i) (a : ∀ i, A i),
      (∀ i, m i (x i) = .teichmuller p (a i)) → ξ (fun i => q i (x i)) = TruncatedWittQuotient.mk p j B (.teichmuller p (φ a)) := by
  let e : WittVector p (∀ i, A i) ≃+* ∀ i, WittVector p (A i) :=
    { RingHom.pi fun i => WittVector.map (p := p) (Pi.evalRingHom A i) with
      invFun x := .mk p fun n i => (x i).coeff n, left_inv _ := rfl, right_inv _ := rfl }
  replace su : Surjective (RingHom.pi fun i => (q i).comp (Pi.evalRingHom T i)) := .piMap su
  obtain ⟨ξ, h⟩ := AdicCompletionLimits.exists_factor su (g := ((TruncatedWittQuotient.mk p j B).comp (WittVector.map φ)).comp
    (e.symm.toRingHom.comp (RingHom.pi fun i => (m i).comp (Pi.evalRingHom T i)))) fun x z => by
      obtain ⟨y, rfl⟩ : ((p ^ j : ℕ) : ∀ i, T i) ∣ x := pi_dvd_iff.2 fun i => (ker i _).1 (congrFun z i)
      rw [RingHom.mem_ker, map_mul, map_natCast, Nat.cast_pow, TruncatedWittQuotient.p_pow, zero_mul]
  replace h (x : ∀ i, T i) : ξ (fun i => q i (x i)) = TruncatedWittQuotient.mk p j B (.map φ (e.symm fun i => m i (x i))) := by
    first | exact (RingHom.congr_fun h x).symm | exact RingHom.congr_fun h x
  refine ⟨ξ, su.forall.2 fun x => (congrArg _ (h x)).trans (congrArg φ (funext fun i => RingHom.congr_fun (hr i) (x i))), fun x a H => ?_⟩
  rw [h, ← WittVector.map_teichmuller, (e.symm_apply_eq (y := .teichmuller p a)).2]
  exact funext fun i => (H i).trans (WittVector.map_teichmuller p (Pi.evalRingHom A i) a).symm

section
variable (O : Type) [CommRing O] [IsCoef p O]
omit hp in
theorem res_zero (a : O) : (p : O) ∣ a ↔ residue O a = 0 := by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
theorem charP : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((res_zero p O p).1 dvd_rfl)
theorem etale : PEtale p (Int.castRingHom O) :=
  have := charP p O
  have h := RelPerf.Perf.of_hom _ residue_surjective (res_zero p O)
  .of_perfect (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)) h.inj h.surj
end

theorem exists_extend (f : R →+* B) (y : R →+* κ) (r : B →+ κ) (one : r 1 = 1) (h : ∀ a b, r (f a * b) = y a * r b) :
    ∃ (K : Type) (_ : Field K) (i : κ →+* K) (x : B →+* K), ∀ a, x (f a) = i (y a) := by
  let _ := f.toAlgebra; let _ := y.toAlgebra
  have : Nontrivial (TensorProduct R κ B) :=
    ⟨1 ⊗ₜ 1, 0, ne_zero_of_map (f := (⟨r.toAddHom, h⟩ : B →ₗ[R] κ).liftBaseChange κ) (by simp [one])⟩
  obtain ⟨M, _⟩ := Ideal.exists_maximal (TensorProduct R κ B)
  exact ⟨_, Ideal.Quotient.field M, (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom, fun a => congrArg (Ideal.Quotient.mk M) (AlgHom.commutes _ a)⟩

variable (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem quotient_pow_prime_pow_eq_one (i) (g : Qt Γ i) : g ^ p ^ (i + 1) = 1 := g.induction_on fun g => (QuotientGroup.eq_one_iff (g ^ _)).2 ⟨g, rfl⟩

theorem exists_gens : ∃ (s : ℕ) (t : Fin s → ∀ i, Qt Γ i), ∀ i, Subgroup.closure (.range (t · i)) = ⊤ := by
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin (Qt Γ 0)
  refine ⟨s, fun a _ => (e.symm a).out, fun i => eq_top_iff.2 fun g _ => Subgroup.mem_closure.2 fun H le => ?_⟩
  have K (n) : ∃ a ∈ H, ∃ b, g = a * b ^ p ^ n := by
    induction n with
    | zero => exact ⟨1, H.one_mem, g, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, b, rfl⟩ := ih
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      obtain ⟨⟨_, c, rfl⟩, h⟩ := QuotientGroup.mk_out_eq_mul (pw Γ 0).toSubgroup b
      exact ⟨_, H.mul_mem ha (H.pow_mem (le ⟨e b, rfl⟩) (p ^ n)), (↑c)⁻¹, by simp [h, mul_pow, pow_succ' p, pow_mul, mul_assoc]⟩
  simpa [quotient_pow_prime_pow_eq_one p] using K (i + 1)

variable (k) in
theorem exists_limit : ∃ L : (ℕ → Iwasawa k Γ) →ₗ[Iwasawa k Γ] Iwasawa k Γ, L 1 = 1 ∧ ∀ μ, (∀ i, proj (pw Γ i) (μ i) = 0) → L μ = 0 := by
  obtain ⟨l, h1⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero' (Filter.Germ (.atTop : Filter ℕ) k))
  have hl (a : k) : l ↑(fun _ : ℕ => a) = a := by
    rw [show (fun _ : ℕ => a) = a • 1 by ext; simp, Filter.Germ.coe_smul, map_smul, Filter.Germ.coe_one, h1, smul_eq_mul, mul_one]
  have K (μ : ℕ → Iwasawa k Γ) (U) : ∃ x, ∀ φ : Module.Dual k (Iwasawa.Level k U), φ x = l ↑fun i => φ (proj U (μ i)) :=
    ⟨_, fun φ => Module.apply_evalEquiv_symm_apply k _ φ (l ∘ₗ ⟨⟨fun φ => ↑fun i => φ (proj U (μ i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩)⟩
  choose x hx using K
  have ex {U : OpenSubgroup Γ} {a b : Iwasawa.Level k U} (h : ∀ φ : Module.Dual k _, φ a = φ b) : a = b := Module.eval_apply_injective k (LinearMap.ext h)
  obtain ⟨L, hL⟩ : ∃ L : _ → Iwasawa k Γ, ∀ μ U, proj U (L μ) = x μ U :=
    ⟨fun μ => .mk (x μ) fun U V h => ex fun φ => by simpa [hx μ V] using hx μ U (φ ∘ₗ (transition k h).toLinearMap), fun _ _ => rfl⟩
  refine ⟨⟨⟨L, fun μ ν => ?_⟩, fun a μ => ?_⟩, ?_, fun μ z => ?_⟩ <;> refine Iwasawa.ext fun U => ex fun φ => ?_
  · simp only [map_add, hL, hx, Pi.add_apply]; rw [← l.map_add]; rfl
  · simpa [hL, hx _ U φ] using (hx μ U (φ ∘ₗ .mulLeft k (proj U a))).symm
  · simpa [hL, hx] using hl _
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hL, hx, map_zero]
  refine (congrArg l (Filter.Germ.coe_eq.2 ((Filter.eventually_ge_atTop n).mono fun i h => ?_))).trans (hl 0)
  have le : pw Γ i ≤ U := by
    rintro _ ⟨g, rfl⟩
    rw [powMonoidHom_apply, ← pow_sub_mul_pow p (h.trans i.le_succ), pow_mul]; exact hn _
  simp only [← transition_proj le, z, map_zero]

theorem exists_point (y : (ℕ → Iwasawa k Γ) →+* κ) : ∃ (K : Type) (_ : Field K) (b : κ →+* K) (x : (∀ i : ℕ × ℕ, MonoidAlgebra k (Qt Γ i.2)) →+* K),
    ∀ f, x (fun i => proj (pw Γ i.2) (f i.1)) = b (y f) := by
  obtain ⟨L, one, z⟩ := exists_limit p k Γ
  let q : (ℕ × ℕ → Iwasawa k Γ) →+* ∀ i : ℕ × ℕ, MonoidAlgebra k (Qt Γ i.2) := .pi fun i => (proj (pw Γ i.2)).toRingHom.comp (Pi.evalRingHom _ i)
  have su : Surjective q := .piMap fun i : ℕ × ℕ => proj_surjective (pw Γ i.2)
  obtain ⟨r, hr⟩ : ∃ r : _ →+ κ, ∀ μ, r (q μ) = y fun n => L fun i => μ (n, i) :=
    ⟨_, q.toAddMonoidHom.liftOfRightInverse_comp_apply _ (rightInverse_surjInv su)
      ⟨y.toAddMonoidHom.comp (.mk' (fun μ n => L fun i => μ (n, i)) fun _ _ => funext fun _ => L.map_add _ _),
        fun μ h => (congrArg y (funext fun n => z _ fun i => congrFun h (n, i))).trans y.map_zero⟩⟩
  refine exists_extend (q.comp (.pi fun i => Pi.evalRingHom _ i.1)) y r ?_ fun a => su.forall.2 fun μ => ?_
  · rw [← q.map_one, hr, ← y.map_one]; exact congrArg y (funext fun _ => one)
  · rw [q.comp_apply, ← q.map_mul, hr, hr, ← y.map_mul]; exact congrArg y (funext fun n => L.map_smul (a n) _)

end ArtinAllFields.SphereSpectrum.Lim.PatchingPoints
