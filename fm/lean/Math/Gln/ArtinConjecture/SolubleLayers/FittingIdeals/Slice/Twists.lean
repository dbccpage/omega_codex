import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.CoefficientField
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa Aux

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T Q : Set (Place p)}

variable (D) in
include D in
theorem odd : p ≠ 2 := by have := D.seven_le; omega

variable (D) in
theorem complex : TotallyComplex D.K.toSubgroup := D.E.complex.mono D.K_le_E

theorem eventually_ne {G : Type} [CommGroup G] [IsMulTorsionFree G] {g z : G} (h : g ≠ 1 ∨ z ≠ 1) :
    ∀ᶠ n : ℕ in Filter.cofinite, g * z ^ n ≠ 1 := by
  by_cases hz : z = 1
  · exact .of_forall (by simp_all)
  · exact ((mul_right_injective g).comp (injective_pow_iff_not_isOfFinOrder.mpr
      (not_isOfFinOrder_of_isMulTorsionFree hz))).tendsto_cofinite.eventually (Filter.eventually_cofinite_ne 1)

variable (D) in
theorem exists_good : ∃ z : D.GK, eps p z = 1 ∧ D.toΓ z ≠ 1 := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨z, -, hz, rfl⟩ := D.exists_toΓ_eq t
  exact ⟨z, hz, ht⟩

theorem rich_toGamma_ne_one_and_ne_one {G : Type} [CommGroup G] [IsMulTorsionFree G] (a : D.GK →* G) {z : D.GK} (hz : eps p z = 1)
    (ha : a z ≠ 1) : Rich D.K.toSubgroup {x | ∃ h : x ∈ D.K, D.toΓ ⟨x, h⟩ ≠ 1 ∧ a ⟨x, h⟩ ≠ 1} := by
  obtain ⟨y, hy, h1, h2⟩ : ∃ y : D.GK, eps p y = 1 ∧ D.toΓ y ≠ 1 ∧ a y ≠ 1 := by
    obtain ⟨y, hy, h⟩ := exists_good D
    obtain ⟨n, hn⟩ := ((eventually_ne (z := D.toΓ z) (.inl h)).and (eventually_ne (g := a y) (.inr ha))).exists
    exact ⟨y * z ^ n, by simp [hy, hz], by simpa using hn⟩
  refine .of_mul fun g hg => ?_
  have key : ∀ g : D.GK, ∀ᶠ n : ℕ in Filter.cofinite, D.toΓ (g * y ^ n) ≠ 1 ∧ a (g * y ^ n) ≠ 1 := fun g => by
    simp only [map_mul, map_pow]
    exact (eventually_ne (.inr h1)).and (eventually_ne (.inr h2))
  obtain ⟨n, hn, hn'⟩ := ((key 1).and (key ⟨g, hg.1⟩)).exists
  rw [one_mul] at hn
  exact ⟨(y ^ n : D.GK), ⟨(y ^ n).2, by simp [hy]⟩, ⟨(y ^ n).2, hn⟩, ⟨(⟨g, hg.1⟩ * y ^ n : D.GK).2, hn'⟩⟩

theorem toCl_eq_of_ramKer {g h : D.GK} (e : (g : 𝔾 p)⁻¹ * h ∈ ramKer D.K S) : toCl _ S g = toCl _ S h := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer e

theorem toΓ_eq_of_toCl (hS : pPlaces p ⊆ S) {g h : D.GK} (e : toCl _ S g = toCl _ S h) : D.toΓ g = D.toΓ h := by
  rw [← D.clToΓ_toCl hS, e, D.clToΓ_toCl]

theorem goodModulus_union (hS : D.IsGoodModulus S) (hQ : IsPrimeSet D.K Q) (h : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) :
    D.IsGoodModulus (S ∪ Q) :=
  ⟨⟨hS.toIsLevel.union hQ, hS.R_subset.trans Set.subset_union_left⟩,
    fun w hw hp => hw.elim (hS.good w · hp) (h w · |>.1), fun w hw hp => hw.elim (hS.deep w · hp) (h w · |>.2)⟩

theorem good_prime {w : Place p} (hg : D.Good w) (hd : w.IsDeep D.K) : ∀ v ∈ w.prime D.K, D.Good v ∧ v.IsDeep D.K := by
  rintro _ ⟨g, h, rfl⟩
  exact ⟨(D.good_smul (D.K_le_F h)).mpr hg, hd.smul h⟩

theorem exists_prime (hS : IsLevel D.K S) {g : D.GK} (hg : eps p g = 1) (hΓ : D.toΓ g ≠ 1) :
    ∃ (w : Place p) (τ φ : D.GK), Marked.IsDeep ⟨w, τ, φ⟩ D.K ∧ D.Good w ∧ w ∉ S ∧ (g : 𝔾 p)⁻¹ * φ ∈ ramKer D.K S := by
  obtain ⟨q, hq, -, -, hqS, hφ, he, -⟩ := chebotarev hS.toIsPrimeSet g.2 Set.countable_empty
  have hp := hq.moving.not_mem_pPlaces
  refine ⟨q.w, ⟨q.τ, hq.isTau.1.2⟩, ⟨q.φ, hq.isFrob.1⟩, ⟨hq, (hq.isFrob.isDeep_iff hp).mpr (he.trans hg)⟩,
    ⟨hp, q.φ, hq.isFrob.mem_D, hq.isFrob.1, ?_⟩, by simpa using hqS 1, hφ⟩
  rwa [← toΓ_eq_of_toCl hS.pPlaces_subset (toCl_eq_of_ramKer (g := g) (h := ⟨q.φ, hq.isFrob.1⟩) hφ)]

theorem exists_aux {G : Type} [CommGroup G] [IsMulTorsionFree G] (a : Cl D.K.toSubgroup S →* G) {z : D.GK}
    (hz : eps p z = 1) (ha : a (toCl _ S z) ≠ 1) (hT : IsLevel D.K T) (hST : S ⊆ T) :
    ∃ Q, IsPrimeSet D.K Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) ∧ (∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T) ∧
      Onto D.K ℤ_[p] T Q ∧ ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → a (toCl _ S φ) ≠ 1 := by
  obtain ⟨Q, hQ, hd, ho⟩ := exists_onto (odd D) (complex D) hT (rich_toGamma_ne_one_and_ne_one (a.comp (toCl _ S).toMonoidHom) hz ha)
  have key : ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → D.toΓ φ ≠ 1 ∧ a (toCl _ S φ) ≠ 1 := by
    intro w hw φ hφ
    obtain ⟨x, ⟨hx, h⟩, hx', e⟩ := hQ.cl_frob hw hφ
    simp only [cl_coe, cl_of_mem hx'] at e
    rw [e S hST, toΓ_eq_of_toCl hT.pPlaces_subset (e T le_rfl)]; exact h
  refine ⟨Q, hQ.primeSet, fun w hw => ⟨?_, hd w hw⟩, hQ.avoid, ho, fun w hw φ hφ => (key w hw φ hφ).2⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
  exact ⟨(hd w hw).1.not_mem_pPlaces, φ, hφ.mem_D, hφ.1, (key w hw ⟨φ, hφ.1⟩ hφ).1⟩

theorem exists_good_aux (hT : IsLevel D.K T) :
    ∃ Q, IsPrimeSet D.K Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) ∧ (∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T) ∧ Onto D.K ℤ_[p] T Q := by
  obtain ⟨z, hz, h⟩ := exists_good D
  obtain ⟨Q, a, b, c, d, -⟩ := exists_aux (D.clToΓ hT.pPlaces_subset).toMonoidHom hz
    ((D.clToΓ_toCl hT.pPlaces_subset z).trans_ne h) hT le_rfl
  exact ⟨Q, a, b, c, d⟩

theorem isFreeFamily_of_basis {G ι : Type} [CommGroup G] [TopologicalSpace G] [DecidableEq ι] {g : ι → G}
    (F : G →ₜ* Multiplicative (ι → ℤ_[p])) (h : ∀ i, F (g i) = .ofAdd (Pi.single i 1)) : IsFreeFamily p g := by
  intro i
  let e : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    ⟨(Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative, continuous_apply (A := fun _ : ι => ℤ_[p]) i⟩
  have : ∀ j, e.comp F (g j) = .ofAdd ((Pi.single j 1 : ι → ℤ_[p]) i) := fun j => congrArg e (h j)
  exact ⟨e.comp F, by rw [this]; simp, fun j hj => by rw [this]; simp [hj]⟩

theorem isFree_of_onto {ι : Type} {q : ι → Marked p} (h : Onto D.K ℤ_[p] T Q) (hq : ∀ i, (q i).IsDeep D.K)
    (hT : ∀ i, (q i).w ∈ T) (hinj : ∀ i j, ∀ g ∈ D.K, g • (q i).w = (q j).w → i = j) (hS : IsStable D.K (T ∪ Q)) :
    System.IsFree D.K (T ∪ Q) q := by
  classical
  obtain ⟨F, hF⟩ := h.free q hq hT hinj hS Set.subset_union_right fun i => .inl (hT i)
  exact isFreeFamily_of_basis F (by rintro (i | i); exacts [(hF i).1, (hF i).2])

variable (D) (Λ κ : Type) [CommRing Λ] [Field κ] [Algebra Λ κ] (S₀ W : Set (Place p))

structure Point where
  S : Set (Place p)
  good : D.IsGoodModulus S
  le : S₀ ⊆ S
  f : Iwasawa Λ (Cl D.K.toSubgroup S) →ₐ[Λ] κ
  a : Cl D.K.toSubgroup S →* Multiplicative ℤ_[p]
  gen : ∀ x, a x ≠ 1 → ∀ P : Λ[X], P.coeff 0 = 1 → aeval (f (of Λ x)) P ≠ 0
  reg : ∀ v ∈ S, v ∉ W → ∃ x : D.GK, x • v = v ∧ a (toCl _ S x) ≠ 1
  z : D.GK
  z_mem : z ∈ inertiaOff D.K.toSubgroup S₀
  eps_z : eps p z = 1
  a_z : a (toCl _ S z) ≠ 1

variable {D Λ κ S₀ W}

noncomputable def Point.χ (P : Point D Λ κ S₀ W) : D.GK →* κ :=
  P.f.toMonoidHom.comp ((of Λ).comp (toCl _ P.S).toMonoidHom)

theorem Point.χ_apply (P : Point D Λ κ S₀ W) (g : D.GK) : P.χ g = P.f (of Λ (toCl _ P.S g)) := rfl

theorem exists_point {𝒵 : Set κ} (h𝒵 : HasPoints p Λ 𝒵) (hS₀ : D.IsGoodModulus S₀) {ι : Type} [Subsingleton ι]
    (w : ι → Marked p) (hw : ∀ i, (w i).IsDeep D.K) (hwS : ∀ i, (w i).w ∈ S₀) {δ α β : κ} (hδ : δ ∈ 𝒵) (hα : α ∈ 𝒵)
    (hβ : β ∈ 𝒵) {g : D.GK} (hg : eps p g = 1) (hΓ : D.toΓ g ≠ 1) :
    ∃ (P : Point D Λ κ S₀ (⋃ i, (w i).w.prime D.K)) (g' : D.GK), (g : 𝔾 p)⁻¹ * g' ∈ ramKer D.K S₀ ∧ eps p g' = 1 ∧
      D.toΓ g' ≠ 1 ∧ β * P.χ g' = 1 ∧
      ∀ i, δ * P.f (of Λ (cl _ P.S (w i).τ)) = 1 ∧ α * P.f (of Λ (cl _ P.S (w i).φ)) = 1 := by
  classical
  obtain ⟨q, τ, φ, hq, hqg, hqS, hφ⟩ := exists_prime hS₀.toIsLevel hg hΓ
  have hτD : (τ : 𝔾 p) ∈ q.D := q.I_le_D hq.isTau.1.1
  have hφD : (φ : 𝔾 p) ∈ q.D := hq.isFrob.mem_D
  have hT := goodModulus_union hS₀ (q.isPrimeSet_prime _) (good_prime hqg hq.deep)
  set T := S₀ ∪ q.prime D.K
  have hqT : q ∈ T := .inr (q.mem_prime_self _)
  set W := ⋃ i, (w i).w.prime D.K
  have hSW : IsPrimeSet D.K (S₀ \ W) := hS₀.toIsPrimeSet.diff (System.isPrimeSet_iUnion _).stable
  obtain ⟨Q₁, hQ₁, hg₁, -, ho₁⟩ := exists_good_aux hT.toIsLevel
  obtain ⟨n, v, hv⟩ := hSW.exists_reps
  choose u _ hu using fun i => (v i).exists_unramChar D.K
  obtain ⟨F₁, a₁, b₁, c₁⟩ := ho₁ v (fun i => .inl (hv.mem i).1) hv.inj u
  replace b₁ : ∀ y ∈ T, y ∉ S₀ \ W → ∀ x : D.GK, ↑x ∈ y.D → F₁ x = 1 := fun y hy h =>
    b₁ y hy fun i hi => h (System.prime_subset hSW.stable (hv.mem i) hi)
  obtain ⟨k, kτ, kφ, -⟩ := hq.exists_coords
  let fst : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    ⟨(AddMonoidHom.fst _ _).toMultiplicative, continuous_fst⟩
  obtain ⟨F₂, a₂, b₂, c₂⟩ := ho₁ (fun _ : Unit => q) (fun _ => hqT) (fun _ _ _ _ _ => rfl) fun _ => fst.comp k
  replace b₂ : ∀ y ∈ S₀, ∀ x : D.GK, ↑x ∈ y.D → F₂ x = 1 := fun y hy =>
    b₂ y (.inl hy) fun _ => Set.disjoint_left.mp (System.disjoint_prime hS₀.stable hqS) hy
  obtain ⟨F, hF⟩ : ∃ F : D.GK →ₜ* Multiplicative ℤ_[p], ∀ x, F x = F₁ x * F₂ x := ⟨F₁ * F₂, fun _ => rfl⟩
  have Fq : ∀ (x : D.GK) (hx : ↑x ∈ q.D), F x = fst (k ⟨x, hx, x.2⟩) := fun x hx => by
    rw [hF, b₁ q hqT (fun h => hqS h.1) x hx, a₂ () x hx, one_mul]; rfl
  have Fτ : F τ ≠ 1 := by rw [Fq τ hτD, kτ _ rfl]; exact one_ne_zero (α := ℤ_[p])
  have Fφ : F φ = 1 := by rw [Fq φ hφD, kφ _ rfl]; rfl
  have Fw : ∀ i (x : D.GK), ↑x ∈ (w i).w.D → F x = 1 := fun i x hx => by
    rw [hF, b₂ _ (hwS i) x hx, b₁ _ (.inl (hwS i)) (fun h => h.2 (Set.mem_iUnion.mpr ⟨i, Place.mem_prime_self _ _⟩)) x hx,
      one_mul]
  let Reg : Set (Place p) := {y | ∃ x : D.GK, ↑x ∈ y.D ∧ F x ≠ 1}
  have hReg : IsStable D.K Reg := fun h hh y ⟨x, hx, e⟩ =>
    ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, Place.conj_mem_D_smul.mpr hx, by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩
  have hS₁ : D.IsGoodModulus (T ∪ Q₁ ∩ Reg) := goodModulus_union hT
    ⟨fun h hh y hy => ⟨hQ₁.stable h hh y hy.1, hReg h hh y hy.2⟩, hQ₁.finite.subset (Set.image_mono Set.inter_subset_left)⟩
    fun y hy => hg₁ y hy.1
  have hcl : ∀ S, T ∪ Q₁ ∩ Reg ⊆ S → ∃ a : Cl D.K.toSubgroup S →ₜ* Multiplicative ℤ_[p], ∀ x, a (toCl _ S x) = F x := by
    intro S hS
    obtain ⟨a, ha⟩ := exists_cl (S := S) F fun y hy x hx => by
      by_contra h
      have : y ∉ T ∪ Q₁ := fun h' => hy (hS (h'.imp_right fun h' => ⟨h', x, y.I_le_D hx, h⟩))
      exact h (by rw [hF, c₁ y this x hx, c₂ y this x hx, one_mul])
    exact ⟨a, fun x => by simpa using ha x x.2⟩
  obtain ⟨a', ha'⟩ := hcl _ le_rfl
  obtain ⟨Q₂, hQ₂, hg₂, -, ho₂, hr₂⟩ := exists_aux a'.toMonoidHom (z := τ) (hq.deep.2 ⟨hτD, τ.2⟩)
    ((ha' τ).trans_ne Fτ) hS₁.toIsLevel le_rfl
  have hS := goodModulus_union hS₁ hQ₂ hg₂
  obtain ⟨a, ha⟩ := hcl (T ∪ Q₁ ∩ Reg ∪ Q₂) Set.subset_union_left
  let S := T ∪ Q₁ ∩ Reg ∪ Q₂
  have := System.zpFinite hS.toIsLevel
  let m : Option ι → Marked p := fun o => o.elim ⟨q, τ, φ⟩ w
  have hm : ∀ o, (m o).w ∈ T := by rintro (_ | i); exacts [hqT, .inl (hwS i)]
  have hfree : System.IsFree D.K S m := isFree_of_onto ho₂ (by rintro (_ | i); exacts [hq, hw i]) (fun o => .inl (hm o))
    (by
      rintro (_ | i) (_ | j) h hh e
      · rfl
      · exact (hqS ((hS₀.stable.smul_mem_iff hh).mp ((show h • q = (w j).w from e) ▸ hwS j))).elim
      · exact (hqS ((show h • (w i).w = q from e) ▸ hS₀.stable h hh _ (hwS i))).elim
      · rw [Subsingleton.elim i j]) hS.stable
  obtain ⟨f, hf, hgen⟩ := h𝒵 _ a _ _ hfree (Sum.elim (fun _ => δ) fun o => o.elim β fun _ => α)
    (by rintro (_ | _ | _); exacts [hδ, hβ, hα])
  have hall : ∀ y ∈ S, y ∉ W → y ∈ Reg := by
    rintro y (((hy | hy) | hy) | hy) hW
    · obtain ⟨i, h, hh, rfl⟩ := hv.surj y ⟨hy, hW⟩
      obtain ⟨x, hx⟩ := (v i).exists_isFrob D.K
      refine hReg h hh _ ⟨⟨x, hx.1⟩, hx.mem_D, ?_⟩
      rw [hF, b₂ _ (hv.mem i).1 _ hx.mem_D, a₁ i _ hx.mem_D, hu i _ hx, mul_one]
      exact one_ne_zero (α := ℤ_[p])
    · exact System.prime_subset hReg ⟨τ, hτD, Fτ⟩ hy
    · exact hy.2
    · obtain ⟨x, hx⟩ := y.exists_isFrob D.K
      exact ⟨⟨x, hx.1⟩, hx.mem_D, (ha' _).symm.trans_ne (hr₂ y hy ⟨x, hx.1⟩ hx)⟩
  refine ⟨⟨S, hS, fun y hy => .inl (.inl (.inl hy)), f, a.toMonoidHom, hgen, fun y hy hW => ?_, τ, ⟨q, hqS, hq.isTau.1.1⟩,
    hq.deep.2 ⟨hτD, τ.2⟩, (ha τ).trans_ne Fτ⟩, φ, hφ, hq.deep.2 ⟨hφD, φ.2⟩, ?_, ?_, fun i => ⟨hf (.inl (some i)) ?_, hf (.inr (some i)) ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := hall y hy hW
    exact ⟨x, Place.mem_D.mp hx, (ha x).trans_ne e⟩
  · rwa [← toΓ_eq_of_toCl hS₀.pPlaces_subset (toCl_eq_of_ramKer hφ)]
  · have : a (cl _ S φ) = 1 → β * f (of Λ (cl _ S φ)) = 1 := hf (.inr none)
    rw [cl_coe] at this
    exact this ((ha φ).trans Fφ)
  · change a (cl _ S (w i).τ) = 1
    rw [cl_of_mem (hw i).isTau.1.2]; exact (ha _).trans (Fw i _ (Place.I_le_D _ (hw i).isTau.1.1))
  · change a (cl _ S (w i).φ) = 1
    rw [cl_of_mem (hw i).isFrob.1]; exact (ha _).trans (Fw i _ (hw i).isFrob.mem_D)

end ArtinSoluble.R.Nine
