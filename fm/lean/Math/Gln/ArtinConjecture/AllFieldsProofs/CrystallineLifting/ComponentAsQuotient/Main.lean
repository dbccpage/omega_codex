import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComponentAsKisinQuotient
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath IsLocalRing

theorem isLocalHom_of_finite {R X : Type} [CommRing R] [IsLocalRing R] [CommRing X] [IsLocalRing X]
    [Finite (ResidueField X)] (φ : R →+* X) : IsLocalHom φ := by
  let g : R →+* ResidueField X := (residue X).comp φ
  have : Finite (R ⧸ RingHom.ker g) := Finite.of_injective _ (RingHom.kerLift_injective g)
  have := RingHom.ker_isPrime g
  have hm : (RingHom.ker g).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ RingHom.ker g))
  have e := eq_maximalIdeal hm
  refine ⟨fun a ha => by_contra fun h => ?_⟩
  have h1 : a ∈ RingHom.ker g := e ▸ (mem_maximalIdeal a).2 h
  exact (ha.map (residue X)).ne_zero h1

theorem surjective_of_approx {R X : Type} [CommRing R] [CA.IsCNL R] [CommRing X] [CA.IsCNL X] (φ : R →+* X)
    [IsLocalHom φ] (h : ∀ (a : X) (k : ℕ), ∃ r, a - φ r ∈ maximalIdeal X ^ k) : Function.Surjective φ := by
  have hmap : (maximalIdeal R).map φ = maximalIdeal X := by
    refine le_antisymm (map_maximalIdeal_le φ) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal X) (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson _) fun a ha => ?_
    obtain ⟨r, hr⟩ := h a 2
    have hφr : φ r ∈ maximalIdeal X := by
      have := Ideal.sub_mem _ ha (Ideal.pow_le_self two_ne_zero hr)
      simpa using this
    have hr' : r ∈ maximalIdeal R := (mem_maximalIdeal r).2 fun u => (mem_maximalIdeal _).1 hφr (u.map φ)
    refine Submodule.mem_sup.2 ⟨φ r, Ideal.mem_map_of_mem φ hr', a - φ r, ?_, by ring⟩
    simpa [pow_two] using hr
  have step : ∀ (k : ℕ), ∀ y ∈ maximalIdeal X ^ k, ∃ r ∈ maximalIdeal R ^ k, y - φ r ∈ maximalIdeal X ^ (k + 1) := by
    intro k y hy
    have hy' : y ∈ Ideal.span (φ '' (↑(maximalIdeal R ^ k) : Set R)) := by
      have e : (maximalIdeal R ^ k).map φ = maximalIdeal X ^ k := by rw [Ideal.map_pow, hmap]
      rw [← e] at hy; exact hy
    induction hy' using Submodule.span_induction with
    | mem y h => obtain ⟨r, hr, rfl⟩ := h; exact ⟨r, hr, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add u v hu hv ihu ihv =>
      have e : (maximalIdeal R ^ k).map φ = maximalIdeal X ^ k := by rw [Ideal.map_pow, hmap]
      obtain ⟨r, hr, h1⟩ := ihu (e ▸ hu)
      obtain ⟨s, hs, h2⟩ := ihv (e ▸ hv)
      exact ⟨r + s, add_mem hr hs, by rw [map_add, add_sub_add_comm]; exact add_mem h1 h2⟩
    | smul c u hu ihu =>
      have e : (maximalIdeal R ^ k).map φ = maximalIdeal X ^ k := by rw [Ideal.map_pow, hmap]
      obtain ⟨r, hr, h1⟩ := ihu (e ▸ hu)
      obtain ⟨s, hs⟩ := h c 1
      refine ⟨s * r, Ideal.mul_mem_left _ s hr, ?_⟩
      have : c • u - φ (s * r) = c * (u - φ r) + (c - φ s) * φ r := by simp only [map_mul, smul_eq_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ c h1) ?_
      rw [pow_succ']
      refine Ideal.mul_mem_mul (by simpa using hs) ?_
      rw [← e]; exact Ideal.mem_map_of_mem φ hr
  choose! nx hnx hnx' using step
  intro a
  let seq : ℕ → R := fun k => Nat.rec 0 (fun k r => r + nx k (a - φ r)) k
  have hseq : ∀ k, a - φ (seq k) ∈ maximalIdeal X ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      show a - φ (seq k + nx k (a - φ (seq k))) ∈ _
      rw [map_add, ← sub_sub]; exact hnx' k _ ih
  have hcau : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD maximalIdeal R ^ m • (⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hs : seq (n + 1) = seq n + nx n (a - φ (seq n)) := rfl
      rw [hs, ← sub_sub]
      exact sub_mem ih (Ideal.pow_le_pow_right hmn (hnx n _ (hseq n)))
  obtain ⟨r, hr⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R) hcau
  refine ⟨r, (sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal X) X) (a - φ r) fun k => ?_)).symm⟩
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have h1 := hr k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have h2 : φ (seq k - r) ∈ maximalIdeal X ^ k := by
    rw [← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ h1
  simpa [map_sub] using add_mem (hseq k) h2

variable {p : ℕ} [Fact p.Prime]

theorem small_pow {R : Type} [CommRing R] [CA.IsCNL R] (g : R →+* PadicAlgCl p) (le : ∀ a, ‖g a‖ ≤ 1)
    (lt : ∀ a, ¬ IsUnit a → ‖g a‖ < 1) {ε : ℝ} (pos : 0 < ε) : ∃ k : ℕ, ∀ a ∈ maximalIdeal R ^ k, ‖g a‖ < ε := by
  let I : Ideal R := ⟨⟨⟨{a | ‖g a‖ < ε}, fun {x y} hx hy => by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx.out hy.out)⟩, by simpa⟩,
    fun c a m => by simpa using (mul_le_of_le_one_left (norm_nonneg (g a)) (le c)).trans_lt m⟩
  obtain ⟨j, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal R) (J := I)
    (fun a m => (exists_pow_lt_of_lt_one pos (lt a m)).imp fun j h => show ‖_‖ < ε by simpa) (IsNoetherian.noetherian _)
  exact ⟨j, fun a ha => h ha⟩

variable {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem eq_of_entries (kr : KisinCrystallineLiftingRing 𝒦 n m E) (g g' : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p)
    (le : ∀ a, ‖g a‖ ≤ 1) (lt : ∀ a, ¬ IsUnit a → ‖g a‖ < 1)
    (le' : ∀ a, ‖g' a‖ ≤ 1) (lt' : ∀ a, ¬ IsUnit a → ‖g' a‖ < 1)
    (h : ∀ s, (kr.ρ s).map g = (kr.ρ s).map g') : g = g' := by
  refine AlgHom.ext fun a => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε pos => ?_))
  obtain ⟨k, hk⟩ := small_pow g.toRingHom le lt pos
  obtain ⟨k', hk'⟩ := small_pow g'.toRingHom le' lt' pos
  obtain ⟨q, hq, hd⟩ := kr.gen a (max k k')
  have e : g q = g' q := AlgHom.eqOn_adjoin_iff.2 (by
    rintro c ⟨s, i, j, rfl⟩; exact congrFun (congrFun (h s) i) j) hq
  have e' : g a - g' a = g (a - q) - g' (a - q) := by rw [map_sub, map_sub, e]; ring
  rw [zero_add, e']
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hk _ (Ideal.pow_le_pow_right (le_max_left _ _) hd)) ?_)
  rw [norm_neg]; exact hk' _ (Ideal.pow_le_pow_right (le_max_right _ _) hd)

theorem comp_eq_quot (kr : KisinCrystallineLiftingRing 𝒦 n m E) (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat n X) (hX : IsComp 𝒦 m X ρ) :
    ∃ φ : kr.R →ₐ[IntegerSubring₂ E] X, Function.Surjective φ ∧ ∀ x : X.Pt, ∀ 𝔮 ∈ minimalPrimes kr.R,
      𝔮 ≤ RingHom.ker φ → RingHom.ker φ ≤ 𝔮 := by
  have := X.fd
  obtain ⟨f, hlin, hρ⟩ := kr.univ E le_rfl X ρ hX.lift hX.crys
  let φ : kr.R →ₐ[IntegerSubring₂ E] X := ⟨f, fun a => hlin a a rfl⟩
  have hφρ : ∀ s, (kr.ρ s).map φ = ρ s := hρ
  have : IsLocalHom f := isLocalHom_of_finite f
  have hsurj : Function.Surjective φ := by
    refine surjective_of_approx f fun a k => ?_
    obtain ⟨q, hq, hd⟩ := hX.gen a k
    have : q ∈ φ.range := by
      refine Algebra.adjoin_le ?_ hq
      rintro c ⟨s, i, j, rfl⟩
      exact ⟨kr.ρ s i j, congrFun (congrFun (hφρ s) i) j⟩
    obtain ⟨r, rfl⟩ := this
    exact ⟨r, hd⟩
  refine ⟨φ, hsurj, fun x 𝔮 h𝔮 hle a ha => ?_⟩
  have := h𝔮.1.1
  have hs := Ideal.Quotient.mk_surjective (I := 𝔮)
  have := CA.isCNL_of_surjective_of_nontrivial _ hs
  have := IsLocalHom.of_surjective _ hs
  have := DomainFamilyAlgebra.finite_res _ (.of_surjective _ hs)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (kr.R ⧸ 𝔮)) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk 𝔮) (algebraMap (IntegerSubring₂ E) kr.R)
  have hp : (p : kr.R ⧸ 𝔮) ≠ 0 := fun z => by
    rw [← map_natCast (Ideal.Quotient.mk 𝔮), Ideal.Quotient.eq_zero_iff_mem] at z
    have : φ (p : kr.R) = 0 := hle z
    rw [map_natCast] at this
    exact NeZero.ne (p : X) this
  have : CharZero (kr.R ⧸ 𝔮) := charZero_of_injective_ringHom (IntegerSubring₂.injective (algebraMap (IntegerSubring₂ E) _) hp)
  let B : Dom E := { R := kr.R ⧸ 𝔮 }
  let mk : kr.R →+* B := Ideal.Quotient.mk 𝔮
  let gB : B.Pt → (kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) := fun b => ⟨b.f.comp mk, fun c => b.lin c⟩
  have hpt : ∀ b : B.Pt, pt (fun s => (kr.ρ s).map mk) b = fun s => (kr.ρ s).map (gB b) :=
    fun b => funext fun s => Matrix.map_map
  obtain ⟨b₀, hb₀⟩ := B.exists_pt (Ideal.Quotient.lift 𝔮 ((ptAlg x).comp φ).toRingHom fun c hc => by
      show x.f (φ c) = 0
      rw [show φ c = 0 from hle hc, map_zero]) fun c => by
    show x.f (φ (algebraMap (IntegerSubring₂ E) kr.R c)) = _
    rw [φ.commutes]; exact x.lin c
  have hmeet : pt (fun s => (kr.ρ s).map mk) b₀ = pt ρ x := by
    funext s; ext i j
    show b₀.f (mk (kr.ρ s i j)) = x.f (ρ s i j)
    rw [← hφρ, hb₀]; rfl
  have hmax := hX.max E le_rfl B (fun s => (kr.ρ s).map mk) (kr.lift.map mk inferInstance)
    (fun b => by rw [hpt]; exact kr.crys (gB b)) ⟨b₀, x, hmeet⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 (B.dense (mk a) fun b _ => ?_)
  obtain ⟨x', hx'⟩ := hmax b
  have e : gB b = (ptAlg x').comp φ := eq_of_entries kr _ _ (fun c => b.le _)
    (fun c hc => b.lt _ fun u => hc (IsLocalHom.map_nonunit c u)) (fun c => x'.le _)
    (fun c hc => x'.lt _ fun u => hc (IsLocalHom.map_nonunit (f := f) c u)) fun s => by
      ext i j
      have := congrFun (congrFun (congrFun hx' s) i) j
      show b.f (mk (kr.ρ s i j)) = x'.f (φ (kr.ρ s i j))
      rw [show φ (kr.ρ s i j) = ρ s i j from congrFun (congrFun (hφρ s) i) j]
      exact this
  show gB b a = 0
  rw [e]
  show x'.f (φ a) = 0
  rw [show φ a = 0 from ha, map_zero]

end ArtinAllFieldsProofs.ComponentAsKisinQuotient
