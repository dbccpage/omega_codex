import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open NumberField HeckeSeries₂ Function

theorem exists_matrix {J : Type} [Fintype J] [DecidableEq J] (Λ : AddSubgroup (J → ℤ)) (h : Λ.index ≠ 0) :
    ∃ M : Matrix J J ℤ, M.det.natAbs = Λ.index ∧ (∀ j, M j ∈ Λ) ∧ ∀ x ∈ Λ, ∃ c : J → ℤ, ∑ j, c j • M j = x := by
  obtain ⟨e⟩ := Int.addSubgroup_index_ne_zero_iff.1 h
  let b := Module.Basis.ofEquivFun e.toIntLinearEquiv
  refine ⟨.of fun j => b j, ?_, fun j => (b j).2, fun x hx => ⟨b.repr ⟨x, hx⟩, ?_⟩⟩
  · rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ J) Λ b, Pi.basisFun_det_apply]
  · exact (map_sum Λ.subtype _ _).symm.trans (congrArg Λ.subtype (b.sum_repr ⟨x, hx⟩))

variable {p n : ℕ} [hp : Fact p.Prime]

theorem exists_ext {G D : Type} [AddCommGroup G] [AddCommGroup D] (Θ : G →+ D) (φ : G →+ ZMod (p ^ n)) (k : ∀ x, Θ x = 0 → φ x = 0)
    (h : ¬ p ∣ Θ.range.index) : ∃ ψ : D →+ ZMod (p ^ n), ∀ x, ψ (Θ x) = φ x := by
  obtain ⟨c, hc⟩ := ((ZMod.isUnit_iff_coprime _ _).2 (hp.1.coprime_pow_of_not_dvd (m := n) h)).exists_left_inv
  choose s hs using fun d => AddMonoidHom.mem_range.1 (Θ.range.nsmul_index_mem d)
  have e x y (e : Θ x = Θ y) : φ x = φ y := by simpa [sub_eq_zero] using k (x - y) (by simp [e])
  exact ⟨.mk' (fun d => c * φ (s d)) fun a b => by simp [e (s (a + b)) (s a + s b) (by simp [hs]), mul_add],
    fun x => by simp [e (s (Θ x)) (Θ.range.index • x) (by simp [hs]), ← mul_assoc, hc]⟩

theorem exists_ne {Q : Type} [AddCommGroup Q] [Finite Q] (h : p ∣ Nat.card Q) : ∃ (ψ : Q →+ ZMod (p ^ 1)) (x : Q), ψ x ≠ 0 := by
  rw [pow_one]
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p h
  let N := (nsmulAddMonoidHom p : Q →+ Q).range
  obtain ⟨x, hx⟩ : ∃ x, x ∉ N := not_forall.1 fun k => hp.1.ne_one <| ha ▸ AddMonoid.addOrderOf_eq_one_iff.2
    (Finite.injective_iff_surjective.2 k (by simp [← ha]))
  let _ := QuotientAddGroup.zmodModule (n := p) (H := N) fun x => ⟨x, rfl⟩
  have key (V : Type) [AddCommGroup V] [Module (ZMod p) V] (v : V) (h : v ≠ 0) : ∃ f : V →+ ZMod p, f v ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) h
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := key (Q ⧸ N) x (by simpa)
  exact ⟨f.comp (QuotientAddGroup.mk' N), x, hf⟩

variable {K : Type} [Field K] [NumberField K] {J ι : Type} [Fintype J] [Fintype ι] (S : Set (Pl K)) (q : J → Pl K)

def ordMonoidHom₂ (v : Pl K) : Kˣ →* Multiplicative ℤ := .mk' (fun x => .ofAdd (ord v x)) fun x y => ord_mul _ x.ne_zero y.ne_zero

theorem ord_eq (v : Pl K) (x : Kˣ) : ord v x = (ordMonoidHom₂ v x).toAdd := rfl

def principalOffDivisors : AddSubgroup (Pl K →₀ ℤ) where
  carrier := {D | ∃ x : Kˣ, ∀ v ∉ S, (ordMonoidHom₂ v x).toAdd = D v}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨x, h⟩ ⟨y, k⟩ => ⟨x * y, fun v hv => by simp [h v hv, k v hv]⟩
  neg_mem' := fun ⟨x, h⟩ => ⟨x⁻¹, fun v hv => by simp [h v hv]⟩

theorem index_prin_eq_classNo : (principalOffDivisors S).index = classNo S := by
  let c : (Pl K →₀ ℤ) →+ Additive (ClassGroup (𝓞 K)) := .mk' (fun D => .ofMul (cl D)) cl_add
  have c1 v : c (.single v 1) = .ofMul (cls v) := by simp [c, cl]
  have onto : Surjective c := fun x => by
    obtain ⟨⟨I, hI⟩, rfl⟩ := (Additive.ofMul.surjective.comp ClassGroup.mk0_surjective) x
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp at hI
    | h₂ I h => obtain rfl := isUnit_iff_eq_one.1 h; exact ⟨0, c.map_zero.trans (map_one (ClassGroup.mk0 (R := 𝓞 K))).symm⟩
    | h₃ I P h0 hP ih =>
      obtain ⟨D, e⟩ := ih (mem_nonZeroDivisors_of_ne_zero h0)
      exact ⟨.single ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩ 1 + D, by rw [map_add, e, c1]; exact (map_mul (ClassGroup.mk0 (R := 𝓞 K)) _ _).symm⟩
  rw [classNo, ← Subgroup.index_toAddSubgroup, ← AddSubgroup.index_comap_of_surjective _ onto]
  refine congrArg AddSubgroup.index ?_
  refine (le_antisymm (fun D ⟨x, h⟩ => ?_) ?_)
  swap
  · change cl D ∈ Subgroup.closure _
    rw [← sub_add_cancel D (dv x), cl_add, cl_eq_one.2 ⟨x, rfl⟩, mul_one]
    exact Subgroup.prod_mem _ fun v hv => zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _
      (by_contra fun k => by simp [ord_eq, h v k] at hv))) _
  · rw [← AddSubgroup.comap_map_eq_self (f := c) (H := principalOffDivisors S) fun D h => ((cl_eq_one (D := D)).1 h).imp fun x (e : dv x = D) v _ => DFunLike.congr_fun e v,
      Subgroup.toAddSubgroup_closure]
    exact AddSubgroup.comap_mono ((AddSubgroup.closure_le _).2 fun _ ⟨v, hv, e⟩ =>
      ⟨.single v 1, ⟨1, fun w hw => by simp [ne_of_mem_of_not_mem hv hw]⟩, (c1 v).trans e⟩)

def qd : (J → ℤ) →+ Pl K →₀ ℤ := .mk' (fun a => ∑ j, .single (q j) (a j)) (by simp [Finset.sum_add_distrib])

def IsRel (x : Kˣ) (a : J → ℤ) : Prop := ∀ v ∉ S, (ordMonoidHom₂ v x).toAdd = qd q a v

def rest : ℕ := (principalOffDivisors S ⊔ (qd q).range).index

theorem classNo_eq : ((principalOffDivisors S).comap (qd q)).index * rest S q = classNo S := by
  rw [AddSubgroup.index_comap, ← AddSubgroup.relIndex_sup_left, rest, AddSubgroup.relIndex_mul_index le_sup_left, index_prin_eq_classNo]

theorem classNo_ne : classNo S ≠ 0 := Subgroup.index_ne_zero_of_finite

structure IsRels [DecidableEq J] (M : Matrix J J ℤ) (x : J → Kˣ) : Prop where
  det : M.det.natAbs * rest S q = classNo S
  rel : ∀ j, IsRel S q (x j) (M j)
  gen : ∀ y a, IsRel S q y a → ∃ c : J → ℤ, ∑ j, c j • M j = a ∧ y / ∏ j, x j ^ c j ∈ UnitsAt Sᶜ

theorem exists_rels [DecidableEq J] : ∃ M x, IsRels S q M x := by
  obtain ⟨M, d, m, g⟩ := exists_matrix ((principalOffDivisors S).comap (qd q)) (left_ne_zero_of_mul (classNo_eq S q ▸ classNo_ne S))
  choose x hx using m
  refine ⟨M, x, d ▸ classNo_eq S q, hx, fun y a h => (g a ⟨y, h⟩).imp fun c e => ⟨e, fun v hv => ?_⟩⟩
  rw [← ord_eq_zero _ (Units.ne_zero _), ord_eq]
  simp only [map_div, map_prod, map_zpow, toAdd_div, toAdd_prod, toAdd_zpow, h v hv, hx _ v hv, ← e, map_sum, map_zsmul]
  simp

variable {S q} {T : Set (Pl K)} {u : ι → Pl K}

theorem isRel_zero {x : Kˣ} (h : x ∈ UnitsAt Sᶜ) : IsRel S q x 0 := fun v hv => by
  rw [map_zero]; exact (ord_eq_zero _ x.ne_zero).2 (h v hv)

theorem IsRel.ord {x a} (h : IsRel S q x a) {v} (hv : v ∉ S) (k : ∀ j, q j ≠ v) : ord v x = 0 := (h v hv).trans (by simp [qd, k])

local notation "A" => Multiplicative (ZMod (p ^ n))

omit hp in
theorem ray_rel (inj : Injective u) (hT : .range u = T) (hS : S ⊆ T) (hq : ∀ j, q j ∉ T) (ρ : Ray T A) {x a} (h : IsRel S q x a) :
    (∏ i, ρ.loc (u i) x) * ∏ j, ρ.frob (q j) ^ a j = 1 := by
  classical
  subst hT
  rw [← ρ.prod x, finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.image u ∪ Finset.univ.image q), Finset.prod_union,
    Finset.prod_image inj.injOn, Finset.prod_image' (fun j => ρ.frob (q j) ^ a j)]
  · intro j _
    rw [ρ.unr _ (hq j), ord_eq, h _ fun k => hq j (hS k)]
    apply Multiplicative.toAdd.injective
    simp +contextual [qd, Finsupp.single_apply, Finset.sum_filter, Finset.sum_mul]
  · simpa [Finset.disjoint_right] using hq
  · refine mulSupport_subset_iff'.2 fun v hv => ?_
    obtain ⟨a, b⟩ : v ∉ Set.range u ∧ ∀ j, q j ≠ v := by simpa using hv
    rw [ρ.unr v a, h.ord (fun k => a (hS k)) b, zpow_zero]

omit hp in
theorem exists_ray' (inj : Injective u) (hT : .range u = T) (r : ι → Kˣ →* A) (hr : ∀ i, SmoothAt (u i) (r i))
    (ψ : (Pl K →₀ ℤ) →+ ZMod (p ^ n)) (e : ∀ x, (∏ i, r i x) * .ofAdd (ψ (dv x)) = 1) :
    ∃ ρ : Ray T A, ∀ v x, ρ.loc v x = extend u r 1 v x * .ofAdd (ψ (.single v 1)) ^ ord v x := by
  classical
  subst hT
  have out v (h : v ∉ Set.range u) : extend u r 1 v = 1 := extend_apply' _ _ _ h
  refine ⟨⟨fun v => extend u r 1 v * (zpowersHom A (.ofAdd (ψ (.single v 1)))).comp (ordMonoidHom₂ v), fun v => .ofAdd (ψ (.single v 1)),
    fun v => ?_, fun v hv x => by simp [out v hv, ord_eq], fun x => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨M, M0, h⟩ : SmoothAt v (extend u r 1 v) := by
      by_cases h : v ∈ Set.range u
      · obtain ⟨i, rfl⟩ := h; rw [inj.extend_apply]; exact hr i
      · exact ⟨1, by simp [out v h]⟩
    obtain ⟨N, N0, k⟩ := exists_nat_lt v
    refine ⟨M * N, by positivity, fun x hx => ?_⟩
    have : (ordMonoidHom₂ v x).toAdd = 0 := (ord_eq_zero _ x.ne_zero).2 (by
      simpa using Valuation.map_one_add_of_lt _ (((hx v rfl).trans (val_dvd v (dvd_mul_left N M))).trans_lt k))
    simp [this, h x fun w hw => (hx w hw).trans (val_dvd w (dvd_mul_right M N))]
  · have s1 : mulSupport (fun v => extend u r 1 v x) ⊆ (Finset.univ.image u : Finset _) :=
      mulSupport_subset_iff'.2 fun v hv => by simp [out v (by simpa using hv)]
    have s2 : mulSupport (fun v => Multiplicative.ofAdd (ψ (.single v 1)) ^ ord v x) ⊆ (dv x).support :=
      mulSupport_subset_iff'.2 (by simp +contextual)
    refine (finprod_mul_distrib ((Finset.finite_toSet _).subset s1) ((Finset.finite_toSet _).subset s2)).trans ?_
    rw [finprod_eq_prod_of_mulSupport_subset _ s1, finprod_eq_prod_of_mulSupport_subset _ s2, Finset.prod_image inj.injOn, ← e x]
    simp only [inj.extend_apply, ← ofAdd_zsmul, ← ofAdd_sum, ← map_zsmul, ← map_sum, Finsupp.smul_single_one]
    congr 3; exact (dv x).sum_single

theorem exists_ray (inj : Injective u) (hT : .range u = T) (hq : ∀ j, q j ∉ T) (h : ¬ p ∣ rest S q) (r : ι → Kˣ →* A)
    (hr : ∀ i, SmoothAt (u i) (r i)) (b : J → A) (e : ∀ x a, IsRel S q x a → (∏ i, r i x) * ∏ j, b j ^ a j = 1) :
    ∃ ρ : Ray T A, (∀ i (x : Kˣ), u i ∈ S ∨ ord (u i) x = 0 → ρ.loc (u i) x = r i x) ∧ ∀ j (x : Kˣ), ρ.loc (q j) x = b j ^ ord (q j) x := by
  classical
  let d : Additive Kˣ →+ Pl K →₀ ℤ := .mk' (fun x => dv x.toMul) fun x y => Finsupp.ext fun v => map_mul (ordMonoidHom₂ v) x.toMul y.toMul
  have hd x v : d x v = (ordMonoidHom₂ v x.toMul).toAdd := rfl
  obtain ⟨ψ, hψ⟩ := exists_ext (p := p) (n := n) (((-d).coprod (qd q)).coprod (Finsupp.filterAddHom (· ∈ S)))
    (((MonoidHom.toAdditiveLeft (∏ i, r i)).coprod (Fintype.linearCombination ℤ fun j => (b j).toAdd).toAddMonoidHom).coprod 0)
    (fun ⟨⟨x, a⟩, D⟩ k => by
      simpa [Fintype.linearCombination_apply] using congrArg Multiplicative.toAdd (e x.toMul a fun v hv => by
        simpa [Finsupp.filterAddHom, hv, hd, neg_add_eq_zero] using DFunLike.congr_fun k v))
    fun k => h (k.trans (AddSubgroup.index_dvd_of_le (sup_le (fun D ⟨x, hx⟩ => ⟨((-.ofMul x, 0), D - d (.ofMul x)), by
      ext v; by_cases hv : v ∈ S <;> simp [Finsupp.filterAddHom, hv, hd, hx]⟩) fun D ⟨a, ha⟩ => ⟨((0, a), 0), by simpa⟩)))
  obtain ⟨ρ, hρ⟩ := exists_ray' inj hT r hr ψ fun x => Multiplicative.toAdd.injective (by
    have := hψ ((.ofMul x, 0), 0)
    simp at this; simp [← this, d])
  refine ⟨ρ, fun i x k => ?_, fun j x => ?_⟩
  · rcases k with k | k
    · have := hψ (0, .single (u i) 1)
      simp [Finsupp.filterAddHom, k] at this
      simp [hρ, inj.extend_apply, this]
    · simp [hρ, inj.extend_apply, k]
  · have := hψ ((0, Pi.single j 1), 0)
    simp [show qd q (Pi.single j 1) = .single (q j) 1 by simp [qd, Pi.single_apply, apply_ite]] at this
    simp [hρ, this, extend_apply' r (1 : Pl K → Kˣ →* A) (q j) (show q j ∉ Set.range u from hT ▸ hq j)]

theorem exists_ray_ne (inj : Injective u) (hT : .range u = T) (h : p ∣ rest S q) :
    ∃ ρ : Ray T (Multiplicative (ZMod (p ^ 1))), (∀ j x, ρ.loc (q j) x = 1) ∧ ∃ v x, ρ.loc v x ≠ 1 := by
  classical
  let N := principalOffDivisors S ⊔ (qd q).range
  have : N.FiniteIndex := ⟨right_ne_zero_of_mul (classNo_eq S q ▸ classNo_ne S)⟩
  obtain ⟨ψ, k, ne⟩ : ∃ ψ : (Pl K →₀ ℤ) →+ ZMod (p ^ 1), (∀ D ∈ N, ψ D = 0) ∧ ψ ≠ 0 := by
    obtain ⟨ψ, ⟨D⟩, k⟩ := exists_ne (Q := _ ⧸ N) h
    exact ⟨ψ.comp (QuotientAddGroup.mk' N), fun D h => by simp [(QuotientAddGroup.eq_zero_iff D).2 h], fun e => k (DFunLike.congr_fun e D)⟩
  obtain ⟨ρ, hρ⟩ := exists_ray' inj hT 1 (fun _ => ⟨1, by simp⟩) ψ fun x => by
    simp [k (dv x) (AddSubgroup.mem_sup_left ⟨x, fun _ _ => rfl⟩)]
  simp only [extend_one, Pi.one_apply, MonoidHom.one_apply, one_mul] at hρ
  obtain ⟨v, hv⟩ : ∃ v, ψ (.single v 1) ≠ 0 := not_forall.1 fun e => ne (Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int (e v))
  obtain ⟨x, hx : ord v x = 1⟩ := ord_surj v 1
  refine ⟨ρ, fun j x => ?_, v, x, by simpa [hρ, hx]⟩
  simp [hρ, k (.single (q j) 1) (AddSubgroup.mem_sup_right ⟨Pi.single j 1, by simp [qd, Pi.single_apply, apply_ite]⟩)]

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
