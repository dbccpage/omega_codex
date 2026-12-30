import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open Filter Matrix Family

section germs
variable {G k k' : Type} [Field k] [Field k'] {r : ℕ} {F F' : Filter G} {ρ ρ' ρ'' : G → Mat r k}

theorem IsLinked.of_eventuallyEq (h : ρ =ᶠ[F] ρ') : IsLinked F ρ ρ' :=
  ⟨.refl _ _, h.mono fun σ h X => by simp [h]⟩

theorem IsLinked.refl (F : Filter G) (ρ : G → Mat r k) : IsLinked F ρ ρ := .of_eventuallyEq .rfl

theorem IsLinked.symm (h : IsLinked F ρ ρ') : IsLinked F ρ' ρ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, hf.mono fun σ h X => f.injective (by simp [h])⟩

theorem IsLinked.trans (h : IsLinked F ρ ρ') (h' : IsLinked F ρ' ρ'') : IsLinked F ρ ρ'' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact ⟨f.trans f', (hf.and hf').mono fun σ h X => by simp [h.1, h.2]⟩

theorem IsLinked.mono (h : IsLinked F ρ ρ') (hF : F' ≤ F) : IsLinked F' ρ ρ' :=
  h.imp fun _ h => h.filter_mono hF

theorem IsFull.mono (h : IsFull F ρ) (hF : F ≤ F') : IsFull F' ρ :=
  fun U hU h' => h U hU (h'.filter_mono hF)

namespace Germs

@[simps] def adjoint {u : Mat r k} (hu : IsUnit u) : Mat r k ≃ₗ[k] Mat r k where
  toFun X := u * X * u⁻¹
  invFun X := u⁻¹ * X * u
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by simp
  left_inv X := by have := hu.invertible; simp [mul_assoc]
  right_inv X := by have := hu.invertible; simp [mul_assoc]

lemma adjoint_mul (u v X : Mat r k) : u * (v * X * v⁻¹) * u⁻¹ = u * v * X * (u * v)⁻¹ := by
  simp only [Matrix.mul_inv_rev, mul_assoc]

lemma trace_adjoint (u : Mat r k) {X : Mat r k} (h : X.trace = 0) : (u * X * u⁻¹).trace = 0 := by
  by_cases hu : IsUnit u.det
  · rw [trace_mul_cycle, nonsing_inv_mul _ hu, one_mul, h]
  · simp [nonsing_inv_apply_not_isUnit _ hu]

lemma map_adjoint (φ : k ≃+* k') (u X : Mat r k) :
    (u * X * u⁻¹).map φ = u.map φ * X.map φ * (u.map φ)⁻¹ := by
  have h₁ : φ u.det = (u.map φ).det := φ.map_det u
  have h₂ : u.adjugate.map φ = (u.map φ).adjugate := (φ : k →+* k').map_adjugate u
  rw [Matrix.map_mul, Matrix.map_mul, inv_def, inv_def, ← h₁, ← h₂]
  congr 1
  ext; simp

end Germs

open Germs

theorem IsLinked.of_isUnit {u : Mat r k} (hu : IsUnit u) (h : ∀ᶠ σ in F, u * ρ σ = ρ' σ * u) :
    IsLinked F ρ ρ' :=
  ⟨adjoint hu, h.mono fun σ h X => by simp only [adjoint_apply, adjoint_mul, h]⟩

theorem IsFull.trace_map (h : IsFull F ρ) {f : Mat r k →ₗ[k] Mat r k}
    (hf : ∀ᶠ σ in F, ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ' σ * f X * (ρ' σ)⁻¹) {X : Mat r k}
    (hX : X.trace = 0) : (f X).trace = 0 := by
  let t := traceLinearMap (Fin r) k k
  rcases h (LinearMap.ker t ⊓ LinearMap.ker (t ∘ₗ f)) (fun X hX => hX.1) (hf.mono fun σ h X hX =>
    ⟨trace_adjoint _ hX.1, (congrArg trace (h X)).trans (trace_adjoint _ hX.2)⟩) with h | h
  · rw [← LinearMap.ker_prod, LinearMap.ker_eq_bot] at h
    have hr : r * r ≤ 2 := by
      simpa [Module.finrank_matrix] using LinearMap.finrank_le_finrank_of_injective h
    have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 (by nlinarith)
    obtain rfl : X = 0 := by
      ext x y
      rw [trace, Fintype.sum_subsingleton _ x] at hX
      rwa [Subsingleton.elim y x]
    simp
  · exact (h X hX).2

theorem IsFull.trace_map_iff (h : IsFull F ρ) {f : Mat r k ≃ₗ[k] Mat r k}
    (hf : ∀ᶠ σ in F, ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ' σ * f X * (ρ' σ)⁻¹) {X : Mat r k} :
    (f X).trace = 0 ↔ X.trace = 0 := by
  refine ⟨fun hX => ?_, h.trace_map (f := f.toLinearMap) hf⟩
  let U := LinearMap.ker (traceLinearMap (Fin r) k k)
  have hU : U.map f.toLinearMap = U := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.2 fun X hX => h.trace_map (f := f.toLinearMap) hf hX)
    (f.finrank_map_eq U)
  obtain ⟨Y, hY, e⟩ := hU.ge (show f X ∈ U from hX)
  exact f.injective e ▸ hY

theorem IsLinked.isFull (h : IsLinked F ρ ρ') (hρ : IsFull F ρ) : IsFull F ρ' := by
  obtain ⟨f, hf⟩ := h
  intro U hU hs
  refine (hρ (U.comap f.toLinearMap) (fun X hX => (hρ.trace_map_iff hf).1 (hU _ hX))
    ((hf.and hs).mono fun σ h X hX => ?_)).imp (fun h => ?_) fun h => ?_
  · simpa [h.1] using h.2 _ hX
  · rw [← Submodule.map_comap_eq_of_surjective (f := f.toLinearMap) f.surjective U, h,
      Submodule.map_bot]
  · exact f.surjective.forall.2 fun X hX => h X ((hρ.trace_map_iff hf).1 hX)

theorem IsFull.congr (hρ : IsFull F ρ) (h : ρ =ᶠ[F] ρ') : IsFull F ρ' :=
  (IsLinked.of_eventuallyEq h).isFull hρ

theorem IsLinked.map (h : IsLinked F ρ ρ') (φ : k ≃+* k') :
    IsLinked F (fun σ => (ρ σ).map φ) fun σ => (ρ' σ).map φ := by
  obtain ⟨f, hf⟩ := h
  let e : Mat r k ≃+ Mat r k' := φ.mapMatrix.toAddEquiv
  have he (c : k) (X : Mat r k) : φ c • e X = e (c • X) := by ext; simp [e]
  have he' (u X : Mat r k) : u.map φ * e X * (u.map φ)⁻¹ = e (u * X * u⁻¹) := (map_adjoint φ u X).symm
  clear_value e
  exact ⟨(e.symm.trans (f.toAddEquiv.trans e)).toLinearEquiv
    (φ.surjective.forall.2 fun c => e.surjective.forall.2 fun X => by simp [he]),
    hf.mono fun σ h => e.surjective.forall.2 fun X => by simp [he', h]⟩

theorem IsFull.map (h : IsFull F ρ) (φ : k ≃+* k') : IsFull F fun σ => (ρ σ).map φ := by
  let e : Mat r k →ₛₗ[(φ : k →+* k')] Mat r k' :=
    ⟨⟨(Matrix.map · φ), fun X Y => by ext; simp⟩, fun c X => by ext; simp⟩
  have he : Function.Surjective e := φ.mapMatrix.surjective
  have ht (X : Mat r k) : (e X).trace = 0 ↔ X.trace = 0 := by
    simp [e, trace, ← map_sum]
  intro U hU hs
  refine (h (U.comap e) (fun X hX => (ht X).1 (hU _ hX)) (hs.mono fun σ h X hX => ?_)).imp
    (fun h => ?_) fun h => he.forall.2 fun X hX => h X ((ht X).1 hX)
  · exact (congrArg (· ∈ U) (map_adjoint φ (ρ σ) X)).mpr (h _ hX)
  · rw [Submodule.eq_bot_iff] at h ⊢
    exact he.forall.2 fun X hX => by rw [h X hX, map_zero]

variable [Group G] {α : Type} {τ : G}

@[simp] lemma shift_zero (τ : G) (ρ : G → α) : shift τ 0 ρ = ρ := by
  ext; simp [shift]

lemma shift_shift (τ : G) (i j : ℕ) (ρ : G → α) : shift τ j (shift τ i ρ) = shift τ (i + j) ρ := by
  ext; simp [shift, add_comm i, pow_add, mul_assoc]

lemma shift_pow_one (τ : G) (i : ℕ) (ρ : G → α) : shift (τ ^ i) 1 ρ = shift τ i ρ := by
  ext; simp [shift]

def Normalises (τ : G) (F : Filter G) : Prop := F.map (fun σ => τ⁻¹ * σ * τ) = F

namespace Normalises

lemma of_tendsto (h : Tendsto (fun σ => τ⁻¹ * σ * τ) F F) (h' : Tendsto (fun σ => τ⁻¹⁻¹ * σ * τ⁻¹) F F) :
    Normalises τ F :=
  map_eq_of_inverse _ (by ext; simp [mul_assoc]) h h'

lemma pow (h : Normalises τ F) (i : ℕ) : Normalises (τ ^ i) F := by
  induction i with
  | zero => simp [Normalises]
  | succ i ih =>
    unfold Normalises at *
    conv_rhs => rw [← h, ← ih, Filter.map_map]
    simp [Function.comp_def, pow_succ, mul_assoc]

lemma tendsto (h : Normalises τ F) (i : ℕ) : Tendsto (fun σ => (τ ^ i)⁻¹ * σ * τ ^ i) F F :=
  Eq.le (h.pow i)

theorem isFull_shift (h : Normalises τ F) (i : ℕ) : IsFull F (shift τ i ρ) ↔ IsFull F ρ := by
  conv_rhs => rw [← h.pow i]
  rfl

theorem isLinked_shift (h : Normalises τ F) (i : ℕ) :
    IsLinked F (shift τ i ρ) (shift τ i ρ') ↔ IsLinked F ρ ρ' := by
  conv_rhs => rw [← h.pow i]
  rfl

theorem isLinked_shift_add (h : Normalises τ F) {i j : ℕ} (n : ℕ) :
    IsLinked F (shift τ (i + n) ρ) (shift τ (j + n) ρ') ↔ IsLinked F (shift τ i ρ) (shift τ j ρ') := by
  rw [← shift_shift, ← shift_shift, h.isLinked_shift]

theorem isLinked_shift_sub (h : Normalises τ F) {i j : ℕ} (hij : i ≤ j) :
    IsLinked F (shift τ i ρ) (shift τ j ρ') ↔ IsLinked F ρ (shift τ (j - i) ρ') := by
  rw [← h.isLinked_shift (ρ := ρ) i, shift_shift, Nat.sub_add_cancel hij]

end Normalises
end germs

section galois
variable {S T : Set ℂ} {U : Set (ℂ ≃+* ℂ)} {τ σ : ℂ ≃+* ℂ} {c : ℂ}

lemma tendsto_fixing {α : Type} {F : Filter α} {φ : α → ℂ ≃+* ℂ} :
    Tendsto φ F (fixing S) ↔ ∀ c ∈ S, ∀ᶠ x in F, φ x c = c := by
  simp [fixing, tendsto_iInf]

lemma eventually_fixes (h : c ∈ S) : ∀ᶠ σ in fixing S, σ c = c := tendsto_fixing.1 tendsto_id c h

lemma fixing_anti (h : S ⊆ T) : fixing T ≤ fixing S := biInf_mono h

lemma pure_one_le_fixing (S : Set ℂ) : pure 1 ≤ fixing S := by simp [fixing]

lemma exists_subgroup_subset (h : U ∈ fixing S) :
    ∃ H : Subgroup (ℂ ≃+* ℂ), (H : Set (ℂ ≃+* ℂ)) ∈ fixing S ∧ (H : Set (ℂ ≃+* ℂ)) ⊆ U := by
  obtain ⟨T, hT, hS, hU⟩ := mem_biInf_principal.1 h
  refine ⟨fixingSubgroup (ℂ ≃+* ℂ) T, ?_, fun σ h => hU (Set.mem_iInter₂.2 fun c hc => h ⟨c, hc⟩)⟩
  exact (hT.eventually_all.2 fun c hc => eventually_fixes (hS c hc)).mono fun σ h c => h c c.2

lemma tendsto_conj_fixing (h : Set.MapsTo τ S S) :
    Tendsto (fun σ => τ⁻¹ * σ * τ) (fixing S) (fixing S) :=
  tendsto_fixing.2 fun _ hc => (eventually_fixes (h hc)).mono fun _ h => τ.symm_apply_eq.2 h

theorem normalises_numberGalois (τ : ℂ ≃+* ℂ) : Normalises τ numberGalois :=
  have h (τ : ℂ ≃+* ℂ) : Tendsto (fun σ => τ⁻¹ * σ * τ) numberGalois numberGalois :=
    tendsto_conj_fixing fun _ hc => IsAlgebraic.algHom (τ : ℂ →+* ℂ).toRatAlgHom hc
  .of_tendsto (h _) (h _)

lemma algebraicOver_mono (h : S ⊆ T) : algebraicOver S ⊆ algebraicOver T := fun _ hc =>
  IsAlgebraic.ringHom_of_comp_eq (IntermediateField.inclusion (IntermediateField.adjoin.mono ℚ S T h))
    (RingHom.id ℂ) hc (IntermediateField.inclusion_injective _) rfl

lemma algebraicOver_empty : algebraicOver ∅ = {c | IsAlgebraic ℚ c} := by
  have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)
  ext c
  exact (Algebra.IsAlgebraic.isAlgebraic_iff ℚ (IntermediateField.adjoin ℚ (∅ : Set ℂ))).symm

lemma fixing_algebraicOver_empty : fixing (algebraicOver ∅) = numberGalois :=
  congrArg fixing algebraicOver_empty

lemma IsVarietyOver.mono {g : ℕ} {Ω : Mat g ℂ} (hΩ : IsVarietyOver S Ω) (h : S ⊆ T) :
    IsVarietyOver T Ω :=
  ⟨hΩ.1, fun β β' => algebraicOver_mono h (hΩ.2 β β')⟩

lemma finite_range_apply (h : IsAlgebraic ℚ c) : (Set.range fun σ : ℂ ≃+* ℂ => σ c).Finite := by
  obtain ⟨P, hP, h⟩ := h
  refine (P.rootSet_finite ℂ).subset (Set.range_subset_iff.2 fun σ => ?_)
  exact Polynomial.rootSet_mapsTo (σ : ℂ →+* ℂ).toRatAlgHom (Polynomial.mem_rootSet.2 ⟨hP, h⟩)

lemma exists_pow_mem (h : U ∈ numberGalois) (τ : ℂ ≃+* ℂ) : ∃ n, 0 < n ∧ τ ^ n ∈ U := by
  suffices ht : Tendsto (fun n : ℕ => τ ^ n.factorial) atTop numberGalois by
    obtain ⟨n, hn⟩ := (ht.eventually_mem h).exists
    exact ⟨_, n.factorial_pos, hn⟩
  refine tendsto_fixing.2 fun c hc => ?_
  obtain ⟨i, j, hij, e⟩ := (finite_range_apply hc).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (τ ^ n) c) fun n => by exact ⟨τ ^ n, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  rw [pow_add] at e
  have hm : τ ^ m ∈ MulAction.stabilizer (ℂ ≃+* ℂ) c := (τ ^ i).injective e.symm
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega) hn
  rw [hk, pow_mul]
  exact pow_mem hm k

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

lemma IsLocal.mul (h : IsLocal ι σ) (h' : IsLocal ι τ) : IsLocal ι (σ * τ) :=
  fun z => (h _).trans (h' z)

lemma IsLocal.inv (h : IsLocal ι σ) : IsLocal ι σ⁻¹ :=
  fun z => (h (σ.symm z)).symm.trans (by simp)

lemma IsLocal.commutes (h : IsLocal ι σ) (x : ℚ_[p]) :
    ι (σ (ι.symm (algebraMap ℚ_[p] ℂ_[p] x))) = algebraMap ℚ_[p] ℂ_[p] x := by
  have hc : Continuous (ι.symm.trans (σ.trans ι)) :=
    (AddMonoidHomClass.isometry_of_norm _ fun z => by simpa using h (ι.symm z)).continuous
  have ha := continuous_algebraMap ℚ_[p] ℂ_[p]
  exact congrFun ((Padic.denseRange_ratCast p).equalizer (hc.comp ha) ha (by ext; simp)) x

lemma IsLocal.isAlgebraic (h : IsLocal ι σ) (hc : IsAlgebraic ℚ_[p] (ι c)) :
    IsAlgebraic ℚ_[p] (ι (σ c)) := by
  simpa using hc.algHom (⟨(ι.symm.trans (σ.trans ι)).toRingHom, h.commutes⟩ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p])

theorem IsLocal.normalises (h : IsLocal ι τ) : Normalises τ (decomposition ι) :=
  have ht {τ} (h : IsLocal ι τ) : Tendsto (fun σ => τ⁻¹ * σ * τ) (decomposition ι) (decomposition ι) :=
    (tendsto_principal_principal.2 fun _ hσ => (h.inv.mul hσ).mul h).inf
      (tendsto_conj_fixing fun _ => h.isAlgebraic)
  .of_tendsto (ht h) (ht h.inv)

lemma isAlgebraic_of_mem_algebraicOver (hS : ∀ s ∈ S, IsAlgebraic ℚ_[p] (ι s))
    (hc : c ∈ algebraicOver S) : IsAlgebraic ℚ_[p] (ι c) := by
  let L := algebraicClosure ℚ_[p] ℂ_[p]
  have hL : (IntermediateField.adjoin ℚ S).toSubfield ≤ L.toSubfield.comap (ι : ℂ →+* ℂ_[p]) :=
    IntermediateField.adjoin_le_subfield _ _
      (Set.range_subset_iff.2 fun q => SubfieldClass.ratCast_mem _ q)
      fun s hs => mem_algebraicClosure_iff.2 (hS s hs)
  let φ : IntermediateField.adjoin ℚ S →+* L := (ι : ℂ →+* ℂ_[p]).restrict _ _ fun _ hx => hL hx
  have : Algebra.IsAlgebraic ℚ_[p] L := algebraicClosure.isAlgebraic _ _
  exact (IsAlgebraic.ringHom_of_comp_eq φ (ι : ℂ →+* ℂ_[p]) hc φ.injective rfl).restrictScalars ℚ_[p]

theorem decomposition_le_fixing (hS : ∀ s ∈ S, IsAlgebraic ℚ_[p] (ι s)) :
    decomposition ι ≤ fixing (algebraicOver S) :=
  inf_le_right.trans (fixing_anti fun _ => isAlgebraic_of_mem_algebraicOver hS)

theorem decomposition_le_numberGalois (ι : ℂ ≃+* ℂ_[p]) : decomposition ι ≤ numberGalois :=
  fixing_algebraicOver_empty ▸ decomposition_le_fixing (by simp)

theorem IsInertial.fixes_root (h : IsInertial ι τ) (hp : p ≠ 2) (n : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ n = 1) :
    τ ζ = ζ := by
  induction n generalizing ζ with
  | zero => simp_all
  | succ n ih =>
    have h₁ : ‖ι ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (n := 2 ^ (n + 1)) (norm_nonneg _)
      (by positivity)).1 (by rw [← norm_pow, ← map_pow, hζ, map_one, norm_one])
    have h₂ : ‖((2 : ℕ) : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes Fact.out Nat.prime_two).2 hp
    have hs := ih (ζ ^ 2) (by rwa [← pow_mul, ← pow_succ'])
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hs
    refine hs.resolve_right fun e => (h.2 ζ h₁.le).ne ?_
    rw [e, map_neg, show -ι ζ - ι ζ = -((2 : ℕ) * ι ζ) by push_cast; ring, norm_neg, norm_mul, h₁, h₂,
      mul_one]

end galois

namespace Summand
variable {g a r l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ} {S : Set ℂ} (R : Summand Ω r)
  (κ : ℂ ≃+* ℂ_[l])

@[ext] lemma ext {R R' : Summand Ω r} (h : R.incl = R'.incl) (h' : R.proj = R'.proj) : R = R' := by
  cases R; cases R'; congr

lemma conj_conj (c c' : ℂ ≃+* ℂ) : (R.conj c).conj c' = R.conj (c' * c) := rfl

@[simp] lemma conj_one : R.conj 1 = R := rfl

lemma rep_conj (c : ℂ ≃+* ℂ) : (R.conj c).rep κ = R.rep (c.trans κ) := rfl

lemma conj_push (R : Summand A r) {φ ψ} (hφ : IsHom A Ω φ) (hψ : IsHom Ω A ψ) (h : ψ * φ = 1)
    (c : ℂ ≃+* ℂ) : (R.push hφ hψ h).conj c = (R.conj c).push hφ hψ h := by
  ext <;> simp [Matrix.mul_apply]

lemma dimension_pos (R : Summand Ω r) (hr : 0 < r) : 0 < g := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  simpa [Matrix.mul_apply] using congrFun₂ R.proj_mul_incl ⟨0, hr⟩ ⟨0, hr⟩

theorem finite_range_conj : (Set.range R.conj).Finite := by
  refine Set.Finite.of_finite_image (f := fun R => (of.symm R.incl, of.symm R.proj)) ?_
    fun _ _ _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ((Set.Finite.pi' fun x => Set.Finite.pi' fun y =>
    finite_range_apply (R.isAlgebraic_incl x y)).prod (Set.Finite.pi' fun x => Set.Finite.pi' fun y =>
    finite_range_apply (R.isAlgebraic_proj x y))).subset ?_
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  exact ⟨fun _ _ => ⟨c, rfl⟩, fun _ _ => ⟨c, rfl⟩⟩

lemma HasBothWeights.conj {R : Summand Ω r} (h : R.HasBothWeights) (c : ℂ ≃+* ℂ) :
    (R.conj c).HasBothWeights := fun c' => h (c' * c)

lemma HasBothWeights.push {R : Summand A r} (hR : R.HasBothWeights) {φ ψ} (hφ : IsHom A Ω φ)
    (hψ : IsHom Ω A ψ) (h : ψ * φ = 1) : (R.push hφ hψ h).HasBothWeights := by
  intro c hc
  rw [← conj_incl, conj_push, push_incl, conj_incl] at hc
  obtain ⟨L, hL⟩ := hψ
  have := congrArg (L * ·) hc
  simp only [← Matrix.mul_assoc, ← hL] at this
  rw [Matrix.mul_assoc (periods A), ← map_intCast_mul, h] at this
  exact hR c (by simpa using this)

lemma rep_conj_eq_map {c : ℂ ≃+* ℂ}
    (hc : ∀ x : ℚ_[l], c (κ.symm (algebraMap ℚ_[l] ℂ_[l] x)) = κ.symm (algebraMap ℚ_[l] ℂ_[l] x)) :
    (R.conj c).rep κ = fun σ => (R.rep κ σ).map (κ.symm.trans (c.trans κ)) := by
  ext σ : 1
  rw [rep, rep, block, block, Matrix.map_mul, Matrix.map_mul]
  simp only [conj_incl, conj_proj, Matrix.map_map, Function.comp_def, RingEquiv.trans_apply, hc,
    RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

lemma map_proj_mul_map_incl : R.proj.map κ * R.incl.map κ = 1 := by
  rw [← Matrix.map_mul, R.proj_mul_incl]
  simp

theorem isLinked_of_idempotent_eq {R R' : Summand Ω r} (h : R.incl * R.proj = R'.incl * R'.proj)
    (κ : ℂ ≃+* ℂ_[l]) (F : Filter (ℂ ≃+* ℂ)) : IsLinked F (R.rep κ) (R'.rep κ) := by
  replace h := congrArg (Matrix.map · κ) h
  simp only [Matrix.map_mul] at h
  have h₁ : R'.proj.map κ * R.incl.map κ * R.proj.map κ = R'.proj.map κ := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, map_proj_mul_map_incl, Matrix.one_mul]
  have h₂ : R'.incl.map κ * (R'.proj.map κ * R.incl.map κ) = R.incl.map κ := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, map_proj_mul_map_incl, Matrix.mul_one]
  refine .of_isUnit (u := R'.proj.map κ * R.incl.map κ)
    (.of_mul_eq_one (R.proj.map κ * R'.incl.map κ) ?_) (.of_forall fun σ => ?_)
  · rw [← Matrix.mul_assoc, h₁, map_proj_mul_map_incl]
  · rw [rep, rep, block, block, Matrix.mul_assoc _ (R'.incl.map κ), h₂]
    simp only [← Matrix.mul_assoc, h₁]

private lemma map_padic_mul {m n o : Type} [Fintype n] (X : Matrix m n ℤ_[l]) (Y : Matrix n o ℤ_[l]) :
    (X * Y).map (fun x : ℤ_[l] => algebraMap ℚ_[l] ℂ_[l] x) =
      X.map (fun x : ℤ_[l] => algebraMap ℚ_[l] ℂ_[l] x) *
        Y.map fun x : ℤ_[l] => algebraMap ℚ_[l] ℂ_[l] x :=
  Matrix.map_mul (f := (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom)

private lemma map_padic_intCast {m n : Type} (φ : Matrix m n ℤ) :
    (φ.map (Int.cast : ℤ → ℤ_[l])).map (fun x : ℤ_[l] => algebraMap ℚ_[l] ℂ_[l] x) =
      (φ.map (Int.cast : ℤ → ℂ)).map κ := by
  ext; simp

@[simp] lemma block_one : R.block κ 1 = 1 := by
  rw [block, Matrix.map_one _ (by simp) (by simp), Matrix.mul_one, map_proj_mul_map_incl]

lemma block_push (R : Summand A r) {φ ψ} (hφ : IsHom A Ω φ) (hψ : IsHom Ω A ψ) (h : ψ * φ = 1)
    (γ : Mat (g + g) ℤ_[l]) : (R.push hφ hψ h).block κ γ =
      R.block κ (ψ.map (Int.cast : ℤ → ℤ_[l]) * γ * φ.map (Int.cast : ℤ → ℤ_[l])) := by
  simp only [block, push_incl, push_proj, map_padic_mul, map_padic_intCast κ, Matrix.map_mul,
    Matrix.mul_assoc]

theorem eventually_block_mul {α : Type} {F : Filter α} {s : α → Set (Mat (g + g) ℤ_[l])}
    (h : ∀ φ, IsHom Ω Ω φ → ∀ᶠ j in F, ∀ γ ∈ s j, Commute γ (φ.map (Int.cast : ℤ → ℤ_[l]))) :
    ∀ᶠ j in F, ∀ γ ∈ s j, ∀ γ', R.block κ (γ * γ') = R.block κ γ * R.block κ γ' := by
  refine Eventually.mono (Submodule.span_induction (p := fun (X : Mat (g + g) ℂ) _ => ∀ᶠ j in F,
      ∀ γ ∈ s j, Commute (γ.map fun x : ℤ_[l] => algebraMap ℚ_[l] ℂ_[l] x) (X.map κ))
    ?_ (by simp) (fun X Y _ _ hX hY => ?_) (fun z X _ hX => ?_) R.mem_span) fun j hj γ hγ γ' => ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    filter_upwards [h φ hφ] with j hj γ hγ
    rw [commute_iff_eq, ← map_padic_intCast, ← map_padic_mul, ← map_padic_mul, (hj γ hγ).eq]
  · filter_upwards [hX, hY] with j hX hY γ hγ
    convert (hX γ hγ).add_right (hY γ hγ) using 1
    ext; simp
  · filter_upwards [hX] with j hX γ hγ
    convert (hX γ hγ).smul_right (κ z) using 1
    ext; simp
  · have e := congrArg (R.proj.map κ * ·) (hj γ hγ).eq
    simp only [Matrix.map_mul, ← Matrix.mul_assoc, map_proj_mul_map_incl, Matrix.one_mul] at e
    simp only [block, map_padic_mul, ← Matrix.mul_assoc, e]

variable (hT : TateFacts) (hl : l ≠ 2)
include hT hl

theorem rep_push (R : Summand A r) (hA : IsVarietyOver S A) (hΩ : IsVarietyOver S Ω) {φ ψ}
    (hφ : IsHom A Ω φ) (hψ : IsHom Ω A ψ) (h : ψ * φ = 1) :
    (R.push hφ hψ h).rep κ =ᶠ[fixing (algebraicOver S)] R.rep κ := by
  filter_upwards [(hT l g Ω S hl hΩ).2.2 a A φ hA hφ] with σ hσ
  rw [rep, block_push, Matrix.mul_assoc, hσ, ← Matrix.mul_assoc, ← map_intCast_mul, h]
  simp [rep]

theorem exists_monoidHom (hΩ : IsVarietyOver S Ω) :
    ∃ H : Subgroup (ℂ ≃+* ℂ), (H : Set (ℂ ≃+* ℂ)) ∈ fixing (algebraicOver S) ∧
      ∃ ρ : H →* Mat r ℂ_[l], ∀ σ, ρ σ = R.rep κ σ := by
  obtain ⟨⟨U, hU, hmul⟩, hone, hnat⟩ := hT l g Ω S hl hΩ
  have h₁ : tate l Ω 1 = 1 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (hone.mono_left (pure_one_le_fixing _))
  have hb := R.eventually_block_mul κ (s := fun σ => {tate l Ω σ})
    fun φ hφ => (hnat g Ω φ hΩ hφ).mono fun σ h => by rintro _ rfl; exact h
  obtain ⟨H, hH, hs⟩ := exists_subgroup_subset (inter_mem hU hb)
  refine ⟨H, hH, ⟨⟨fun σ => R.rep κ σ, by simp [rep, h₁]⟩, fun σ σ' => ?_⟩, fun _ => rfl⟩
  exact (congrArg (R.block κ) ((hmul _ (hs σ.2).1).2 _ (hs σ'.2).1)).trans ((hs σ.2).2 _ rfl _)

theorem eventually_isUnit_rep (hΩ : IsVarietyOver S Ω) :
    ∀ᶠ σ in fixing (algebraicOver S), IsUnit (R.rep κ σ) := by
  obtain ⟨H, hH, ρ, hρ⟩ := R.exists_monoidHom κ hT hl hΩ
  filter_upwards [hH] with σ hσ
  rw [← hρ ⟨σ, hσ⟩]
  exact (Group.isUnit (⟨σ, hσ⟩ : H)).map ρ

theorem exists_isLinked_shift (hΩ : IsVarietyOver ∅ Ω) (τ : ℂ ≃+* ℂ) :
    ∃ n, 0 < n ∧ IsLinked numberGalois (shift τ n (R.rep κ)) (R.rep κ) := by
  obtain ⟨H, hH, ρ, hρ⟩ := R.exists_monoidHom κ hT hl hΩ
  rw [fixing_algebraicOver_empty] at hH
  obtain ⟨n, hn, hτ⟩ := exists_pow_mem hH τ
  obtain ⟨t, ht⟩ : ∃ t : H, t.val = τ ^ n := ⟨⟨_, hτ⟩, rfl⟩
  refine ⟨n, hn, .of_isUnit ((Group.isUnit t).map ρ) ?_⟩
  filter_upwards [hH] with σ hσ
  lift σ to H using hσ
  rw [shift, ← ht, ← H.coe_inv, ← H.coe_mul, ← H.coe_mul, ← hρ, ← hρ, ← ρ.map_mul, ← ρ.map_mul, mul_assoc,
    mul_inv_cancel_left]

end Summand
end MainClauses.AnabelianReciprocity.ProP.Count
