import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Main
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LinearFormCutsDescent
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.BaseChange₃.CutAux
variable {p : ℕ} [Fact p.Prime] {Γ Δ K : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] [Field K] [CharP K p]

theorem exists_cuts_of_radical {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A} {m : ℕ}
    (h : Fin m → A) (hh : ∀ i, h i ∈ maximalIdeal A)
    (hr : maximalIdeal A ≤ (I ⊔ Ideal.span (Set.range h)).radical) : ∃ R, Cuts I m R := by
  obtain ⟨R, hR⟩ := exists_coheight_le hr
  exact ⟨R, cuts_iff.2 ⟨h, hh, hR⟩⟩

theorem radical_of_cuts {A : Type} [CommRing A] [IsLocalRing A] {I : Ideal A} {m R : ℕ} (h : Cuts I m R) :
    ∃ f : Fin m → A, (∀ i, f i ∈ maximalIdeal A) ∧ maximalIdeal A ≤ (I ⊔ Ideal.span (Set.range f)).radical := by
  obtain ⟨f, hf, hR⟩ := cuts_iff.1 h
  exact ⟨f, hf, fun a ha => ⟨R, pow_le_of_coheight hR (Ideal.pow_mem_pow ha R)⟩⟩

theorem le_radical {A : Type} [CommRing A] {I J : Ideal A} (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → J ≤ P) : J ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P hP => h P hP.2 hP.1

theorem of_sub_one_mem_of_pow {P : Ideal (Iwasawa K Γ)} [P.IsPrime] {g : Γ} {k : ℕ} (h : of K (g ^ p ^ k) - 1 ∈ P) : of K g - 1 ∈ P := by
  refine (inferInstance : P.IsPrime).mem_of_pow_mem (p ^ k) ?_
  rwa [sub_pow_char_pow, one_pow, ← map_pow]

theorem descend (ν : Γ →ₜ* Δ) (n : ℕ) (hν : ∀ c : Δ, ∃ y, ν y = c ^ p ^ n) {I : Ideal (Iwasawa K Γ)} {J : Ideal (Iwasawa K Δ)}
    (hker : ∀ y, ν y = 1 → of K y - 1 ∈ I.radical) (hJ : J ≤ (I.map (push K ν).toRingHom).radical) {m : ℕ}
    (h : ∃ R, Cuts J m R) : ∃ R, Cuts I m R := by
  obtain ⟨R, h⟩ := h
  obtain ⟨f, hf, hr⟩ := radical_of_cuts h
  have : ExpChar (Iwasawa K Δ) p := .prime Fact.out
  have lift : ∀ z : Iwasawa K Δ, ∃ w : Iwasawa K Γ, push K ν w = z ^ p ^ n := by
    intro z
    let N : Subgroup Δ := ν.toMonoidHom.range
    have hN : IsClosed (N : Set Δ) := (isCompact_range (map_continuous ν)).isClosed
    have : IsFiniteZpModule p N := IsFiniteZpModule.subgroup N hN
    let ν' : Γ →ₜ* N := ⟨ν.toMonoidHom.rangeRestrict, (map_continuous ν).subtype_mk _⟩
    let pw : Δ →ₜ* N := ⟨(powMonoidHom (p ^ n) : Δ →* Δ).codRestrict N fun c => hν c, (continuous_pow (p ^ n)).subtype_mk _⟩
    let ι : N →ₜ* Δ := ⟨N.subtype, continuous_subtype_val⟩
    obtain ⟨w, hw⟩ := push_surjective (A := K) (φ := ν') ν.toMonoidHom.rangeRestrict_surjective
      (push K pw (mapCoeff Δ (iterateFrobenius K p n) z))
    refine ⟨w, ?_⟩
    have e : iterateFrobenius (Iwasawa K Δ) p n =
        ((push K ι).toRingHom.comp (push K pw).toRingHom).comp (mapCoeff Δ (iterateFrobenius K p n)) := by
      refine ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) (fun g => ?_)
      · rw [iterateFrobenius_def, ← map_pow]
        exact CutAux.of_sub_one_mem _
      · simp [iterateFrobenius_def, ← map_pow]
      · simp [iterateFrobenius_def, ← map_pow, ι, pw] <;> rfl
    rw [show ν = ι.comp ν' from rfl, ← push_push, hw]
    exact (RingHom.congr_fun e z).symm
  choose w hw using lift
  refine exists_cuts_of_radical (fun i => w (f i)) (fun i => fun hu => ?_) (le_radical fun P hP hIP => ?_)
  · have := hu.map (push K ν)
    rw [hw] at this
    exact hf i ((isUnit_pow_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 this)
  have kerP : ∀ a, push K ν a = 0 → a ∈ P := fun a ha => by
    have : a ∈ augIdeal K {g | ν g = 1} := (ker_push ν).le ha
    exact augIdeal_le.2 (fun g hg => hP.radical_le_iff.2 (le_sup_left.trans hIP) (hker g hg)) this
  have same : ∀ a b, push K ν a = push K ν b → a ∈ P → b ∈ P := fun a b e ha => by
    simpa using P.sub_mem ha (kerP (a - b) (by rw [map_sub, e, sub_self]))
  let Q : Ideal (Iwasawa K Δ) :=
    { carrier := {z | w z ∈ P}
      zero_mem' := same 0 _ (by rw [hw, map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]) P.zero_mem
      add_mem' := fun {a b} ha hb => same (w a + w b) _ (by rw [map_add, hw, hw, hw, add_pow_char_pow]) (P.add_mem ha hb)
      smul_mem' := fun c a ha => same (w c * w a) _ (by rw [map_mul, hw, hw, hw, smul_eq_mul, mul_pow]) (P.mul_mem_left _ ha) }
  have hQ : Q.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 (same (w 1) 1 (by rw [hw, one_pow, map_one]) h1)),
      fun {a b} hab => hP.mem_or_mem (same (w (a * b)) _ (by rw [map_mul, hw, hw, hw, mul_pow]) hab)⟩
  have inQ : ∀ a ∈ P, push K ν a ∈ Q := fun a ha =>
    same (a ^ p ^ n) _ (by rw [map_pow, hw]) (Ideal.pow_mem_of_mem _ ha _ (pow_pos (Fact.out : p.Prime).pos _))
  have hle : maximalIdeal _ ≤ Q := hr.trans <| hQ.radical_le_iff.2 <| sup_le
    (hJ.trans <| hQ.radical_le_iff.2 <| Ideal.map_le_iff_le_comap.2 fun a ha => inQ a (hIP (Ideal.mem_sup_left ha)))
    (Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => hIP (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))
  intro a ha
  have : push K ν a ∈ Q := hle fun hu => ha (isUnit_of_map_unit (push K ν) a hu)
  exact hP.mem_of_pow_mem _ (same (w _) (a ^ p ^ n) (by rw [hw, map_pow]) this)

omit [IsFiniteZpModule p Γ] in
theorem toAdd_pow_eq_zero {π : Γ →* Multiplicative ℤ_[p]} {g : Γ} {k : ℕ} (hk : k ≠ 0) (h : (π (g ^ k)).toAdd = 0) : (π g).toAdd = 0 := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hk)

theorem toAdd_eq_zero_of_finOrder {G : Type} [Monoid G] (π : G →* Multiplicative ℤ_[p]) {g : G} (h : IsOfFinOrder g) :
    (π g).toAdd = 0 := by
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have : k • (π g).toAdd = 0 := by rw [← toAdd_pow, ← map_pow, e, map_one, toAdd_one]
  rw [nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hk.ne')

variable (Γ) in
theorem exists_coords_mod (G₀ : Set Γ) : ∃ (r : ℕ) (π : Fin r → Γ →* Multiplicative ℤ_[p]) (φ : Multiplicative (Fin r → ℤ_[p]) →ₜ* Γ),
    (∀ i v, (π i (φ v)).toAdd = v.toAdd i) ∧ (∀ i, ∀ g ∈ G₀, π i g = 1) ∧
      ∀ x, (∀ i, π i x = 1) → ∃ k : ℕ, x ^ p ^ k ∈ (Subgroup.closure G₀).topologicalClosure := by
  classical
  let N := (Subgroup.closure G₀).topologicalClosure
  have : IsClosed (N : Set Γ) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) (Γ ⧸ N)
  let q : Γ →* Γ ⧸ N := QuotientGroup.mk' N
  let π : Fin r → Γ →* Multiplicative ℤ_[p] := fun i =>
    ((IsFiniteZpModule.coord i).toMonoidHom.comp (MonoidHom.snd _ _)).comp (e.toMulEquiv.toMonoidHom.comp q)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose g hg using fun i : Fin r => hq (e.symm (1, .ofAdd (Pi.single i 1)))
  obtain ⟨φ, hφ⟩ := IsFiniteZpModule.exists_lift (p := p) g
  have hπ : ∀ i x, (π i x).toAdd = (e (q x)).2.toAdd i := fun i x => rfl
  refine ⟨r, π, φ, fun i v => ?_, fun i x hx => ?_, fun x hx => ?_⟩
  · have : (⟨(π i).comp φ.toMonoidHom, IsFiniteZpModule.continuous _⟩ : Multiplicative (Fin r → ℤ_[p]) →ₜ* _) = IsFiniteZpModule.coord i :=
      IsFiniteZpModule.pi_ext fun j => Multiplicative.toAdd.injective (show (π i (φ _)).toAdd = (Pi.single j 1 : Fin r → ℤ_[p]) i by simp [hπ, hφ, hg])
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this v)
  · have : q x = 1 := (QuotientGroup.eq_one_iff x).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx))
    exact Multiplicative.toAdd.injective (by simp [hπ, this])
  · have h2 : (e (q x)).2 = 1 := Multiplicative.toAdd.injective <| funext fun i => by rw [← hπ, hx]; simp
    have hcl : IsClosed (CommGroup.torsion (Γ ⧸ N) : Set (Γ ⧸ N)) := inferInstance
    have : IsFiniteZpModule p (CommGroup.torsion (Γ ⧸ N)) := IsFiniteZpModule.subgroup _ hcl
    obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem (p := p) (⟨⊥, isOpen_discrete _⟩ : OpenSubgroup (CommGroup.torsion (Γ ⧸ N)))
    have hk : (e (q x)).1 ^ p ^ k = 1 := hk _
    refine ⟨k, (QuotientGroup.eq_one_iff _).1 ?_⟩
    apply e.injective
    rw [show ((x ^ p ^ k : Γ) : Γ ⧸ N) = q x ^ p ^ k from map_pow q x _, map_pow, map_one]
    exact Prod.ext hk (by simp [h2])

theorem expand {G₀ : Set Γ} {r : ℕ} {π : Fin r → Γ →* Multiplicative ℤ_[p]} {φ : Multiplicative (Fin r → ℤ_[p]) →ₜ* Γ}
    (hπ : ∀ i v, (π i (φ v)).toAdd = v.toAdd i)
    (hk : ∀ x, (∀ i, π i x = 1) → ∃ k : ℕ, x ^ p ^ k ∈ (Subgroup.closure G₀).topologicalClosure)
    (η : Γ →* Multiplicative ℤ_[p]) (hη : ∀ g ∈ G₀, η g = 1) (x : Γ) :
    (η x).toAdd = ∑ i, (π i x).toAdd * (η (φ (.ofAdd (Pi.single i 1)))).toAdd := by
  classical
  let v : Multiplicative (Fin r → ℤ_[p]) := .ofAdd fun i => (π i x).toAdd
  obtain ⟨k, hk⟩ := hk (x / φ v) fun i => Multiplicative.toAdd.injective (by simp [hπ, v])
  have hc : IsClosed (η.ker : Set Γ) := isClosed_singleton.preimage (IsFiniteZpModule.continuous η)
  have h0 : η ((x / φ v) ^ p ^ k) = 1 :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun a ha => MonoidHom.mem_ker.2 (hη a ha)) hc hk
  have h1 := toAdd_pow_eq_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (congrArg Multiplicative.toAdd h0)
  have lin : ∀ w, (η (φ w)).toAdd = ∑ i, w.toAdd i * (η (φ (.ofAdd (Pi.single i 1)))).toAdd := by
    intro w
    let g : Multiplicative (Fin r → ℤ_[p]) →* Multiplicative ℤ_[p] := .mk'
      (fun w => .ofAdd (∑ i, w.toAdd i * (η (φ (.ofAdd (Pi.single i 1)))).toAdd)) fun a b =>
        Multiplicative.toAdd.injective (by simp [add_mul, Finset.sum_add_distrib])
    have : (⟨η.comp φ.toMonoidHom, IsFiniteZpModule.continuous _⟩ : Multiplicative (Fin r → ℤ_[p]) →ₜ* _) = ⟨g, IsFiniteZpModule.continuous _⟩ :=
      IsFiniteZpModule.pi_ext fun j => Multiplicative.toAdd.injective (show (η (φ _)).toAdd = ∑ i, (Pi.single j 1 : Fin r → ℤ_[p]) i * _ by simp [Pi.single_apply])
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this w)
  rw [map_div, toAdd_div, sub_eq_zero, lin] at h1
  simpa [v] using h1

section Cuts
variable (π : Γ →* Multiplicative ℤ_[p])

def lin (z : Iwasawa K Γ) : K := measureIntegral z fun g => (π g).toAdd

theorem continuous_lin : Continuous fun g => (π g).toAdd := continuous_toAdd.comp (IsFiniteZpModule.continuous π)

theorem lin_add (a b : Iwasawa K Γ) : lin π (a + b) = lin π a + lin π b := moment_add_left _ _ (continuous_lin π)

theorem lin_mul (a b : Iwasawa K Γ) : lin π (a * b) = lin π a * aug K Γ b + aug K Γ a * lin π b := by
  have := dvd_moment_mul_sub_sum a b (ι := Bool) (u := fun i => bif i then (fun g => (π g).toAdd) else 1)
    (v := fun i => bif i then 1 else fun g => (π g).toAdd) (continuous_lin π)
    (fun i => by cases i <;> simp [continuous_lin, continuous_const, Pi.one_def])
    (fun i => by cases i <;> simp [continuous_lin, continuous_const, Pi.one_def]) (c := 0) (fun x y => by simp)
  simpa [sub_eq_zero, measureIntegral_one, lin] using this

theorem lin_of_sub_one (g : Γ) : lin π (of K g - 1) = padicIntHom p K (π g).toAdd := by
  have h := lin_add (K := K) π (of K g - of K 1) (of K 1)
  rw [sub_add_cancel] at h
  rw [← map_one (of K (G := Γ))]
  simp only [lin, measureIntegral_of (continuous_lin π)] at h ⊢
  rw [h, map_one π, toAdd_one, map_zero, add_zero]

def linKer : Ideal (Iwasawa K Γ) where
  carrier := {z | aug K Γ z = 0 ∧ lin π z = 0}
  zero_mem' := ⟨map_zero _, moment_zero_left (continuous_lin π)⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [lin_add, ha.2, hb.2]⟩
  smul_mem' c z hz := ⟨by simp [hz.1], by simp [lin_mul, hz.1, hz.2]⟩

end Cuts

theorem cuts_of_linear {G₀ : Set Γ} {r : ℕ} {π : Fin r → Γ →* Multiplicative ℤ_[p]} {φ : Multiplicative (Fin r → ℤ_[p]) →ₜ* Γ}
    (hπ : ∀ i v, (π i (φ v)).toAdd = v.toAdd i)
    (hk : ∀ x, (∀ i, π i x = 1) → ∃ k : ℕ, x ^ p ^ k ∈ (Subgroup.closure G₀).topologicalClosure)
    {k m : ℕ} (e : Fin k → Iwasawa K Γ) (he : ∀ i, aug K Γ (e i) = 0)
    (hind : LinearIndependent K fun i j => lin (π j) (e i)) (hr : r ≤ m + k) :
    ∃ R, Cuts (augIdeal K G₀ ⊔ Ideal.span (Set.range e)) m R := by
  classical
  let x : Fin r → Iwasawa K Γ := fun j => of K (φ (.ofAdd (Pi.single j 1))) - 1
  let W := Submodule.span K (Set.range fun i j => lin (π j) (e i))
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hd : Module.finrank K W' ≤ m := by
    have := Submodule.finrank_add_eq_of_isCompl hW'
    rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  let B := Module.finBasis K W'
  let b : Fin m → Fin r → K := fun i => if h : i.1 < Module.finrank K W' then (B ⟨i.1, h⟩ : Fin r → K) else 0
  let comb : (Fin r → K) →ₗ[K] Iwasawa K Γ := Fintype.linearCombination K x
  have xm : ∀ j, x j ∈ maximalIdeal _ := fun j => CutAux.of_sub_one_mem _
  refine exists_cuts_of_radical (fun i => comb (b i)) (fun i => ?_) (le_radical fun P hP hPle => ?_)
  · simp only [comb, Fintype.linearCombination_apply, Algebra.smul_def]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (xm j)
  let Z : Set Γ := {y | ∀ i, π i y = 1}
  have hZ : augIdeal K Z ≤ P := augIdeal_le.2 fun y hy => by
    obtain ⟨l, hl⟩ := hk y hy
    refine of_sub_one_mem_of_pow (k := l) ?_
    exact ((augIdeal_topologicalClosure G₀).le.trans (le_sup_left.trans (le_sup_left.trans hPle))) (of_sub_one_mem_augIdeal hl)
  have span : maximalIdeal (Iwasawa K Γ) ≤ augIdeal K Z ⊔ Ideal.span (Set.range x) := by
    intro z hz
    have hz' : z ∈ augIdeal K (Set.univ : Set Γ) := (ker_aug (A := K) (G := Γ)).le (by simpa [Iwasawa.isUnit_iff] using hz)
    refine augIdeal_le.2 (fun y _ => ?_) hz'
    let v : Multiplicative (Fin r → ℤ_[p]) := .ofAdd fun i => (π i y).toAdd
    have h1 : of K (y / φ v) - 1 ∈ augIdeal K Z :=
      of_sub_one_mem_augIdeal (fun i => Multiplicative.toAdd.injective (by simp [hπ, v]))
    have h2 : of K (φ v) - 1 ∈ Ideal.span (Set.range x) := by
      have hM := IsFiniteZpModule.apply_mem φ (Subgroup.closure (Set.range fun j => φ (.ofAdd (Pi.single j 1)))).topologicalClosure
        (Subgroup.isClosed_topologicalClosure _) (fun j => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, rfl⟩)) v
      have := (augIdeal_topologicalClosure _).le (of_sub_one_mem_augIdeal (A := K) hM)
      exact augIdeal_le.2 (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨j, rfl⟩) this
    have : of K y - 1 = (of K (y / φ v) - 1) * of K (φ v) + (of K (φ v) - 1) := by
      rw [sub_mul, ← map_mul, div_mul_cancel, one_mul]; ring
    rw [this]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ h1)) (Ideal.mem_sup_right h2)
  let M := P ⊔ maximalIdeal (Iwasawa K Γ) ^ 2
  have row : ∀ i, comb (fun j => lin (π j) (e i)) ∈ M := by
    intro i
    obtain ⟨a, ha, s, hs, hsum⟩ := Submodule.mem_sup.1 (span (show e i ∈ maximalIdeal _ by simp [Iwasawa.isUnit_iff, he i]))
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
    have hl : ∀ j, lin (π j) (e i) = aug K Γ (c j) := by
      intro j
      have hJ : a ∈ linKer (K := K) (π j) := (augIdeal_le (I := linKer (K := K) (π j))).2
        (fun y hy => show aug K Γ _ = 0 ∧ lin _ _ = 0 from ⟨by simp, by rw [lin_of_sub_one, hy j, toAdd_one, map_zero]⟩) ha
      have hx : ∀ l, lin (π j) (x l) = if l = j then (1 : K) else 0 := fun l => by
        rw [lin_of_sub_one, hπ]; simp [Pi.single_apply, apply_ite (padicIntHom p K), eq_comm]
      have hadd : ∀ (t : Finset (Fin r)), lin (π j) (∑ l ∈ t, c l * x l) = ∑ l ∈ t, lin (π j) (c l * x l) := fun t => by
        induction t using Finset.induction with
        | empty => simpa [lin] using moment_zero_left (R := K) (continuous_lin (π j))
        | insert l t hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, lin_add, ih]
      rw [← hsum, lin_add, hJ.2, zero_add, ← hc, hadd]
      simp [lin_mul, hx, x]
    rw [show comb (fun j => lin (π j) (e i)) = e i - a - ∑ j, (c j - algebraMap K _ (aug K Γ (c j))) * x j by
      rw [show (fun j => lin (π j) (e i)) = fun j => aug K Γ (c j) from funext hl, ← hsum, ← hc]
      simp [comb, Fintype.linearCombination_apply, Algebra.smul_def, sub_mul, Finset.sum_sub_distrib]]
    refine sub_mem (Ideal.mem_sup_left (sub_mem (hPle (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))) (hZ ha)))
      (Ideal.mem_sup_right (Ideal.sum_mem _ fun j _ => ?_))
    rw [pow_two]
    exact Ideal.mul_mem_mul (by simp [Iwasawa.isUnit_iff]) (xm j)
  have all : ∀ v, comb v ∈ M := by
    intro v
    have hle : W ⊔ W' ≤ (M.restrictScalars K).comap comb := by
      refine sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 row)) ?_
      intro w hw
      have : (⟨w, hw⟩ : W') ∈ Submodule.span K (Set.range B) := B.mem_span _
      have := Submodule.mem_map_of_mem (f := W'.subtype) this
      rw [Submodule.map_span] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      have hb : b ⟨i, hi.trans_le hd⟩ = (B ⟨i, hi⟩ : Fin r → K) := by simp [b, hi]
      show comb (B ⟨i, hi⟩ : Fin r → K) ∈ M
      rw [← hb]
      exact Ideal.mem_sup_left (hPle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩)))
    rw [hW'.sup_eq_top] at hle
    exact hle Submodule.mem_top
  have hx : ∀ j, x j ∈ M := fun j => by simpa [comb] using all (Pi.single j 1)
  have top : maximalIdeal (Iwasawa K Γ) ≤ P ⊔ maximalIdeal (Iwasawa K Γ) • maximalIdeal (Iwasawa K Γ) := by
    rw [smul_eq_mul, ← pow_two]
    exact span.trans (sup_le (hZ.trans le_sup_left) (Ideal.span_le.2 (Set.range_subset_iff.2 hx)))
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal (Iwasawa K Γ)) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) top

end ArtinAllFieldsProofs.LinearFormCutsDescent
