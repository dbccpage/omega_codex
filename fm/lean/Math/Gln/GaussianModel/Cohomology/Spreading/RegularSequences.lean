import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

namespace GaussianCohomology.Spread

open Finset TensorProduct

variable {S M N σ : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] {m : S} {t : σ → S} {n : ℕ}

variable (m) in
def sat (U : Submodule S M) : Submodule S M where
  carrier := {x | ∃ n : ℕ, m ^ n • x ∈ U}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by convert add_mem (U.smul_mem (m ^ b) p) (U.smul_mem (m ^ a) q) using 1; module⟩
  smul_mem' c _ := Exists.imp fun _ p => smul_comm c (_ : S) (_ : M) ▸ U.smul_mem c p

variable {U V : Submodule S M} {x : M}

theorem le_sat : U ≤ sat m U := fun _ h => ⟨0, by simpa⟩

theorem mem_sat_of_pow (h : m ^ n • x ∈ sat m U) : x ∈ sat m U :=
  have ⟨a, h⟩ := h
  ⟨a + n, by rwa [pow_add, mul_smul]⟩

theorem sat_le (h : U ≤ sat m V) : sat m U ≤ sat m V := fun _ ⟨_, p⟩ => mem_sat_of_pow (h p)

theorem sat_mono (h : U ≤ V) : sat m U ≤ sat m V := sat_le (h.trans le_sat)

variable (t M) in
def multiples (E : Finset σ) : Submodule S M := Ideal.span (t '' E) • ⊤

theorem mem_multiples {E : Finset σ} : x ∈ multiples M t E ↔ ∃ y : σ → M, ∑ i ∈ E, t i • y i = x := by
  refine ⟨fun h => Submodule.smul_induction_on (p := fun x => ∃ y : σ → M, ∑ i ∈ E, t i • y i = x) h (fun a ha y _ => ?a) ?b, ?c⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' S).1 ha
    exact ⟨fun i => c i • y, by simp [sum_smul, smul_smul, mul_comm]⟩
  · rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, by simp [sum_add_distrib]⟩
  · rintro ⟨y, rfl⟩
    exact sum_mem fun i hi => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, hi, rfl⟩) trivial

theorem map_multiples (f : M →ₗ[S] N) {E : Finset σ} (h : x ∈ multiples M t E) : f x ∈ multiples N t E := Submodule.smul_top_le_comap_smul_top _ f h

variable (M m t) in
def Depth : Prop := ∀ E : Finset σ, ∀ i ∉ E, ∀ x : M, t i • x ∈ multiples M t E → x ∈ sat m (multiples M t E)

theorem exists_denominator {ι : Type} [Finite ι] {f : M →ₗ[S] N} (onto : ∀ y, y ∈ sat m f.range) (y : ι → N) : ∃ (n : ℕ) (x : ι → M), f ∘ x = m ^ n • y := by
  choose n x e using fun i => onto (y i)
  obtain ⟨r, l⟩ := Finite.exists_le n
  exact ⟨r, fun i => m ^ (r - n i) • x i, funext fun i => by simp [e, smul_smul, ← pow_add, l i]⟩

theorem Depth.tensor {A T : Type} [CommRing A] [Algebra A S] [AddCommGroup T] [Module A T] {a : A} [Module.Flat A (LocalizedModule (.powers a) T)]
    (h : Depth S (algebraMap A S a) t) : Depth (S ⊗[A] T) (algebraMap A S a) t := fun E i hi x hx => by
  let J := (sat (algebraMap A S a) (multiples S t E)).restrictScalars A
  let μ := J.mapQ J (LinearMap.mulLeft A (t i)) fun y hy => Ideal.mul_mem_left (sat (algebraMap A S a) (multiples S t E)) (t i) hy
  have inj : Function.Injective μ := (injective_iff_map_eq_zero μ).2 <| J.mkQ_surjective.forall.2 fun y e => by
    obtain ⟨b, p⟩ := (Submodule.Quotient.mk_eq_zero J).1 e
    exact (Submodule.Quotient.mk_eq_zero J).2 (mem_sat_of_pow (n := b) (h E i hi _ (by rwa [smul_comm])))
  have eq : multiples S t E = Ideal.span (t '' E) := Ideal.mul_top _
  have kill : μ.rTensor T (J.mkQ.rTensor T x) = 0 := by
    rw [show μ.rTensor T (J.mkQ.rTensor T x) = J.mkQ.rTensor T (t i • x) from
      x.inductionOn (fun _ _ => rfl) fun _ _ p q => by simp only [map_add, smul_add, p, q]]
    refine Submodule.smul_induction_on hx (fun c hc y _ => y.inductionOn (fun s y => ?_) (by simp +contextual)) (by simp +contextual)
    exact (congrArg (· ⊗ₜ y) ((Submodule.Quotient.mk_eq_zero J).2 (le_sat (eq.ge (Ideal.mul_mem_right s _ hc))))).trans (zero_tmul ..)
  let φ := LocalizedModule.mkLinearMap (.powers a) T
  have z : φ.lTensor _ (J.mkQ.rTensor T x) = 0 := Module.Flat.rTensor_preserves_injective_linearMap μ inj <| by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, kill, map_zero, map_zero]
  obtain ⟨⟨_, b, rfl⟩, p⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) (AlgebraTensorModule.rTensor A (S ⧸ J) φ)
    (m := TensorProduct.comm A _ _ (J.mkQ.rTensor T x))).1 (by simp [LinearMap.rTensor_comm, z])
  obtain ⟨y, e⟩ := (rTensor_mkQ T J).le (show a ^ b • x ∈ _ from (TensorProduct.comm A _ _).injective (by simpa [Submonoid.smul_def] using p))
  refine mem_sat_of_pow (n := b) ?_
  rw [← map_pow, algebraMap_smul, ← e]
  refine y.inductionOn (fun s y => Exists.imp (fun c hc => ?_) s.2) fun _ _ p q => by simpa using add_mem p q
  simpa [smul_tmul', multiples] using Submodule.smul_mem_smul (eq.le hc) (Submodule.mem_top (R := S) (x := (1 : S) ⊗ₜ[A] y))

open MvPolynomial in
theorem depth_of_solve {A κ : Type} [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype σ] (π : MvPolynomial σ A →+* S) (onto : Function.Surjective π)
    (z : Matrix κ σ A) (ker : RingHom.ker π = Ideal.span (.range fun a => ∑ i, C (z a i) * X i)) (L : κ → σ) {D : Finset σ} (hD : ∀ b, L b ∈ D)
    {m : A} (dvd : (z.submatrix id L).det ∣ m) :
    Depth S (π (C m)) (fun i : {i // i ∉ D} => π (X i)) := by
  classical
  let A' := Localization.Away m
  let loc := algebraMap S (Localization.Away (π (C m)))
  let z' := z.map (algebraMap A A')
  obtain ⟨B, hB⟩ : ∃ B, z'.submatrix id L * B = 1 := ⟨_, Matrix.mul_nonsing_inv _ <| by
    rw [show (z'.submatrix id L).det = _ from ((algebraMap A A').map_det (z.submatrix id L)).symm]
    exact IsLocalization.Away.isUnit_of_dvd m dvd⟩
  let s a : MvPolynomial σ A := ∑ i, C (z a i) * X i
  let up := MvPolynomial.map (σ := σ) (algebraMap A A')
  let ρ : MvPolynomial σ A →+* MvPolynomial σ A' := eval₂Hom (up.comp C) fun i => X i - ∑ b, if L b = i then ∑ c, C (B b c) * up (s c) else 0
  let ev : MvPolynomial σ A' →+* _ := eval₂Hom (IsLocalization.Away.lift m (g := loc.comp (π.comp C)) (IsLocalization.Away.algebraMap_isUnit (π (C m))))
    fun i => loc (π (X i))
  have ev_up (p) : ev (up p) = loc (π p) := congr($(show ev.comp up = loc.comp π by ext <;> simp [ev, up]) p)
  have ev_ρ (p) : ev (ρ p) = loc (π p) := by
    have (c : κ) : π (s c) = 0 := RingHom.mem_ker.1 <| ker.ge (Ideal.subset_span ⟨c, rfl⟩)
    refine congr($(show ev.comp ρ = loc.comp π from ringHom_ext (by simp [ρ, ev_up]) fun i => ?_) p)
    simp [ρ, apply_ite ev, ev_up, this]
    simp [ev]
  have ρ_X (i : {i // i ∉ D}) : ρ (X i) = X i.1 := by simp [ρ, show ∀ b, L b ≠ i from fun b e => i.2 (e ▸ hD b)]
  have ρ_ker : RingHom.ker π ≤ RingHom.ker ρ := ker.trans_le <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun a => by
    have : ∑ b, C (z' a (L b)) * ∑ c, C (B b c) * up (s c) = up (s a) := by
      have e (c) : ∑ b, z' a (L b) * B b c = if a = c then 1 else 0 := congr($hB a c)
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, ← map_mul, ← map_sum, e]
      simp [apply_ite C]
    change ρ _ = 0
    simp only [map_sum, map_mul, ρ, eval₂Hom_C, eval₂Hom_X', mul_sub, sum_sub_distrib, sub_eq_zero]
    conv_rhs => enter [2, i]; rw [mul_sum]
    rw [sum_comm]
    simpa [s, up, z'] using this.symm
  intro E i hi x hx
  obtain ⟨x, rfl⟩ := onto x
  obtain ⟨y, e⟩ := mem_multiples.1 hx
  choose y hy using fun j => onto (y j)
  have : X i.1 * ρ x ∈ Ideal.span (X '' (Subtype.val '' (E : Set {i // i ∉ D}))) := by
    have := ρ_ker (x := X i.1 * x - ∑ j ∈ E, X j.1 * y j) (by simpa [sub_eq_zero, hy] using e.symm)
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, ρ_X, sub_eq_zero] at this
    exact this ▸ sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, ⟨j, hj, rfl⟩, rfl⟩)
  replace : ρ x ∈ Ideal.span (X '' (Subtype.val '' (E : Set {i // i ∉ D}))) := by
    rw [mem_ideal_span_X_image] at this ⊢
    intro d hd
    obtain ⟨_, ⟨j, hj, rfl⟩, ne⟩ := this (Finsupp.single i.1 1 + d) (by simpa using hd)
    exact ⟨j, ⟨j, hj, rfl⟩, by simpa [show i.1 ≠ j.1 from fun e => hi (Subtype.ext e ▸ hj)] using ne⟩
  replace : loc (π x) ∈ Ideal.map loc (multiples S (fun i : {i // i ∉ D} => π (X i)) E) := by
    rw [← ev_ρ, ← Ideal.mem_comap]
    refine Ideal.span_le.2 ?_ this
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    simpa [ev, multiples] using Ideal.mem_map_of_mem loc (Ideal.subset_span (Set.mem_image_of_mem (fun i : {i // i ∉ D} => π (X i)) hj))
  obtain ⟨_, ⟨b, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers (π (C m))) _ _ _).1 this
  exact ⟨b, h⟩

theorem det_mul_mem {κ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] (z : Matrix κ σ S) (eq : ∀ a, ∑ i, z a i * t i = 0) (L : κ → σ) {I : Ideal S}
    (h : ∀ i ∉ Set.range L, t i ∈ I) (i : σ) : (z.submatrix id L).det * t i ∈ I := by
  by_cases inj : L.Injective
  swap
  · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 inj
    simp [Matrix.det_zero_of_column_eq (M := z.submatrix id L) ne (by simp [e])]
  obtain hi | ⟨b, rfl⟩ := em' (i ∈ Set.range L)
  · exact I.mul_mem_left _ (h i hi)
  have mem (a) : (z.submatrix id L).mulVec (t ∘ L) a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_zero (Ideal.Quotient.mk I), ← eq a, Matrix.mulVec, dotProduct, map_sum, map_sum]
    exact Fintype.sum_of_injective L inj _ _ (fun i hi => Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_left _ (h i hi))) fun _ => rfl
  have : (z.submatrix id L).adjugate.mulVec ((z.submatrix id L).mulVec (t ∘ L)) b ∈ I := I.sum_mem fun a _ => I.mul_mem_left _ (mem a)
  simpa [Matrix.adjugate_mul, Matrix.smul_mulVec] using this

end GaussianCohomology.Spread
