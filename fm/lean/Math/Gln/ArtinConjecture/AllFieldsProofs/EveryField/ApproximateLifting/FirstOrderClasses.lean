import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LocalCharacters.GrunwaldWang
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]


namespace FirstOrderClasses
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF Topology Filter

theorem mem_of_toGQ_mem_map {p : ℕ} {K : Subgroup (𝔾 p)} (hK : IsFixedField K) {g : 𝔾 p}
    (h : toAbsoluteGalois p g ∈ K.map (toAbsoluteGalois p).toMonoidHom) : g ∈ K := by
  obtain ⟨k, hk, e⟩ := Subgroup.mem_map.1 h
  have e' : toAbsoluteGalois p (k⁻¹ * g) = 1 := by
    rw [map_mul, map_inv]
    change (toAbsoluteGalois p) k = _ at e
    rw [e, inv_mul_cancel]
  simpa using mul_mem hk (hK _ e')

theorem toGQ_mem_map_of_mem {p : ℕ} {K : Subgroup (𝔾 p)} {g : 𝔾 p} (h : g ∈ K) :
    toAbsoluteGalois p g ∈ K.map (toAbsoluteGalois p).toMonoidHom := Subgroup.mem_map_of_mem _ h

theorem isOpen_map_of_fixed {p : ℕ} (K : OpenSubgroup (𝔾 p)) (hK : IsFixedField K.toSubgroup) :
    IsOpen ((K.toSubgroup.map (toAbsoluteGalois p).toMonoidHom : Subgroup GQ) : Set GQ) := by
  have hc : IsClosed ((K : Set (𝔾 p))ᶜ) := (OpenSubgroup.isClosed K).isOpen_compl.isClosed_compl.isOpen_compl.isClosed_compl |> fun h => by
    simpa using (K.isOpen).isClosed_compl
  have hcomp : IsCompact ((toAbsoluteGalois p) '' (K : Set (𝔾 p))ᶜ) := (hc.isCompact).image (toAbsoluteGalois p).continuous
  have e : (((K.toSubgroup.map (toAbsoluteGalois p).toMonoidHom : Subgroup GQ) : Set GQ))ᶜ = (toAbsoluteGalois p) '' (K : Set (𝔾 p))ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) x
      exact ⟨g, fun hg => hx (toGQ_mem_map_of_mem hg), rfl⟩
    · rintro ⟨g, hg, rfl⟩ hx
      exact hg (mem_of_toGQ_mem_map hK hx)
  rw [← isClosed_compl_iff, e]
  exact hcomp.isClosed

end FirstOrderClasses

namespace FirstOrderClasses
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF Topology Filter

theorem conj_mul_conj (p : ℕ) : Qb.conj * Qb.conj = 1 := by
  have h := congrArg (toAbsoluteGalois p) (complexConjugation_sq₂ (p := p))
  simpa [complexConjugation, map_mul] using h

theorem ofQ_char {p : ℕ} (v : QPlace) : (Place.ofQ p v).char = Germ.const v.char := by
  unfold Place.ofQ
  rw [Place.char_ofSeq]
  rfl

theorem ofQ_not_mem_pPlaces {p : ℕ} {v : QPlace} (h : v.char ≠ p) : Place.ofQ p v ∉ pPlaces p := by
  intro hm
  apply h
  have e : (Place.ofQ p v).char = Germ.const p := hm
  rw [ofQ_char] at e
  exact Germ.const_inj.1 e

theorem ofAbsGaloisRat_mem_ofQ_I {p : ℕ} {v : QPlace} {x : GQ} (hx : x ∈ v.I) : ofAbsGaloisRat p x ∈ (Place.ofQ p v).I := by
  unfold Place.ofQ
  rw [Place.I_ofSeq]
  exact ofSeq_mem_limSub (Filter.Eventually.of_forall fun _ => hx)

theorem exists_normal_le (U : Subgroup GQ) (hU : IsOpen (U : Set GQ)) :
    ∃ N : Subgroup GQ, N.Normal ∧ IsOpen (N : Set GQ) ∧ N ≤ U := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  exact ⟨H.toOpenSubgroup.toSubgroup, inferInstance, H.toOpenSubgroup.isOpen, hH⟩

theorem exists_split (N : Subgroup GQ) [N.Normal] (hN : IsOpen (N : Set GQ)) (n : ℕ) :
    ∃ v : QPlace, n < v.char ∧ v.D ≤ N := by
  obtain ⟨v, hv, hI, hF⟩ := GQ.chebotarev hN 1 n
  refine ⟨v, hv, fun g hg => ?_⟩
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have hφN : φ ∈ N := by simpa using inv_mem (hF φ hφ)
  obtain ⟨j, i, hi, e⟩ := hφ.generates (U := N) hN hg
  have hi' : i ∈ N := hI v rfl hi
  have h2 : φ ^ j * i ∈ N := mul_mem (pow_mem hφN j) hi'
  have e2 : ((g : GQ) : GQ ⧸ N) = ((φ ^ j * i : GQ) : GQ ⧸ N) := by rw [e]; simp
  rw [QuotientGroup.eq] at e2
  have h3 := mul_mem h2 (inv_mem e2)
  simpa [mul_assoc] using h3

end FirstOrderClasses

namespace FirstOrderClasses
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF Topology Filter
variable {p : ℕ} [Fact p.Prime]

theorem L₀_le_k (D : Setting p) : D.L₀ ≤ D.k := le_inf D.galois.le D.L₀_le_E

theorem k_fixed (D : Setting p) : IsFixedField D.k.toSubgroup := fun g hg => L₀_le_k D (D.fixed g hg)

theorem complexConjugation_mem_F₂ (D : Setting p) : complexConjugation p ∈ D.F := by simpa using D.real 1

omit [Fact p.Prime] in
theorem complexConjugation_inv₂ : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_right complexConjugation_sq₂

theorem conj_mem_k (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.k) : complexConjugation p * g * complexConjugation p ∈ D.k := by
  have hg' : g ∈ D.F ⊓ D.E.E := hg
  rw [OpenSubgroup.mem_inf] at hg'
  show complexConjugation p * g * complexConjugation p ∈ D.F ⊓ D.E.E
  rw [OpenSubgroup.mem_inf]
  refine ⟨mul_mem (mul_mem (complexConjugation_mem_F₂ D) hg'.1) (complexConjugation_mem_F₂ D), ?_⟩
  have hn : (D.E.E.toSubgroup).Normal := Subgroup.normal_of_index_eq_two D.E.index_eq
  have := hn.conj_mem g hg'.2 (complexConjugation p)
  rwa [complexConjugation_inv₂] at this

theorem complexConjugation_not_mem_k (D : Setting p) : complexConjugation p ∉ D.k := by
  intro h
  have h' : complexConjugation p ∈ D.F ⊓ D.E.E := h
  rw [OpenSubgroup.mem_inf] at h'
  exact D.E.complex 1 (by simpa using h'.2)

theorem eps_eq_of_toGQ_eq {g h : 𝔾 p} (e : toAbsoluteGalois p g = toAbsoluteGalois p h) : eps p g = eps p h := by
  simp only [eps, ContinuousMonoidHom.comp_toFun, e]

theorem Γ_le_k (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.Γ) : g ∈ D.k := L₀_le_k D (Subgroup.mem_inf.1 hg).1

theorem Γ_le_K (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.Γ) : g ∈ D.K.G := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  have e : eps p g = 1 := mem_epsKer.1 h2
  exact D.mem_K g h1 (by rw [e]; simp)

theorem K_fixed (D : Setting p) : IsFixedField D.K.K.toSubgroup := by
  intro g hg
  have hL : g ∈ D.L₀ := D.fixed g hg
  have e : eps p g = 1 := by
    rw [eps_eq_of_toGQ_eq (h := 1) (by rw [hg, map_one]), map_one]
  exact D.mem_K g hL (by rw [e]; simp)

end FirstOrderClasses

namespace FirstOrderClasses
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF Topology Filter
variable {p : ℕ}

theorem hom_conj {H : Subgroup GQ} {ψ : GQ → ZMod p} (hψ : ∀ x ∈ H, ∀ y ∈ H, ψ (x * y) = ψ x + ψ y)
    {d z : GQ} (hd : d ∈ H) (hz : z ∈ H) : ψ (d⁻¹ * z * d) = ψ z := by
  have h1 : ψ 1 = 0 := by
    have := hψ 1 H.one_mem 1 H.one_mem
    simp only [mul_one] at this
    simpa using this
  have h2 : ψ d⁻¹ + ψ d = 0 := by
    rw [← hψ _ (inv_mem hd) _ hd, inv_mul_cancel, h1]
  rw [hψ _ (mul_mem (inv_mem hd) hz) _ hd, hψ _ (inv_mem hd) _ hz]
  linear_combination h2

noncomputable def orbitLocalChar (U : Subgroup GQ) (v : QPlace) (ψ₀ : GQ → ZMod p) (w : QPlace) (y : GQ) : ZMod p :=
  open Classical in
  if h : ∃ u ∈ U, u • v = w then ψ₀ ((Classical.choose h)⁻¹ * y * Classical.choose h) else 0

theorem orbitLocalChar_of_not {U : Subgroup GQ} {v w : QPlace} {ψ₀ : GQ → ZMod p} (h : ¬ ∃ u ∈ U, u • v = w) (y : GQ) :
    orbitLocalChar U v ψ₀ w y = 0 := by
  unfold orbitLocalChar
  rw [dif_neg h]

theorem orbitLocalChar_of {U : Subgroup GQ} {v w : QPlace} {ψ₀ : GQ → ZMod p} (h : ∃ u ∈ U, u • v = w) (y : GQ) :
    orbitLocalChar U v ψ₀ w y = ψ₀ ((Classical.choose h)⁻¹ * y * Classical.choose h) := by
  unfold orbitLocalChar
  rw [dif_pos h]

variable {U : Subgroup GQ} {v : QPlace} {ψ₀ : GQ → ZMod p}
  (hψ : ∀ x ∈ v.D, ∀ y ∈ v.D, ψ₀ (x * y) = ψ₀ x + ψ₀ y)
include hψ

theorem orbitLocalChar_mul (w : QPlace) (x : GQ) (hx : x ∈ w.D ⊓ U) (y : GQ) (hy : y ∈ w.D ⊓ U) :
    orbitLocalChar U v ψ₀ w (x * y) = orbitLocalChar U v ψ₀ w x + orbitLocalChar U v ψ₀ w y := by
  by_cases h : ∃ u ∈ U, u • v = w
  · rw [orbitLocalChar_of h, orbitLocalChar_of h, orbitLocalChar_of h]
    obtain ⟨-, hu⟩ := Classical.choose_spec h
    set u := Classical.choose h
    have hx' : u⁻¹ * x * u ∈ v.D := by
      have := (Subgroup.mem_inf.1 hx).1
      rw [← hu, QPlace.mem_D_smul] at this
      exact this
    have hy' : u⁻¹ * y * u ∈ v.D := by
      have := (Subgroup.mem_inf.1 hy).1
      rw [← hu, QPlace.mem_D_smul] at this
      exact this
    rw [← hψ _ hx' _ hy']
    congr 1
    group
  · rw [orbitLocalChar_of_not h, orbitLocalChar_of_not h, orbitLocalChar_of_not h, add_zero]

omit hψ in
theorem orbitLocalChar_cont (hc : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ v.D, ∀ y ∈ v.D ⊓ N, ψ₀ (x * y) = ψ₀ x)
    (w : QPlace) : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ w.D ⊓ U, ∀ y ∈ w.D ⊓ N,
      orbitLocalChar U v ψ₀ w (x * y) = orbitLocalChar U v ψ₀ w x := by
  obtain ⟨N₀, hN₀, hc⟩ := hc
  obtain ⟨H, hHn, hHo, hH⟩ := exists_normal_le N₀ hN₀
  refine ⟨H, hHo, fun x hx y hy => ?_⟩
  by_cases h : ∃ u ∈ U, u • v = w
  · rw [orbitLocalChar_of h, orbitLocalChar_of h]
    obtain ⟨-, hu⟩ := Classical.choose_spec h
    set u := Classical.choose h
    have hx' : u⁻¹ * x * u ∈ v.D := by
      have := (Subgroup.mem_inf.1 hx).1
      rw [← hu, QPlace.mem_D_smul] at this
      exact this
    have hy' : u⁻¹ * y * u ∈ v.D := by
      have := (Subgroup.mem_inf.1 hy).1
      rw [← hu, QPlace.mem_D_smul] at this
      exact this
    have hyH : u⁻¹ * y * u ∈ H := by
      have := hHn.conj_mem y (Subgroup.mem_inf.1 hy).2 u⁻¹
      simpa using this
    have e : u⁻¹ * (x * y) * u = (u⁻¹ * x * u) * (u⁻¹ * y * u) := by group
    rw [e]
    exact hc _ hx' _ ⟨hy', hH hyH⟩
  · rw [orbitLocalChar_of_not h, orbitLocalChar_of_not h]

theorem orbitLocalChar_conj (w : QPlace) (u' : GQ) (hu' : u' ∈ U) (x : GQ) (hx : x ∈ w.D ⊓ U) :
    orbitLocalChar U v ψ₀ (u' • w) (u' * x * u'⁻¹) = orbitLocalChar U v ψ₀ w x := by
  by_cases h : ∃ u ∈ U, u • v = w
  · have h2 : ∃ u ∈ U, u • v = u' • w := by
      obtain ⟨u, hu, e⟩ := h
      exact ⟨u' * u, mul_mem hu' hu, by rw [mul_smul, e]⟩
    rw [orbitLocalChar_of h, orbitLocalChar_of h2]
    obtain ⟨hu1U, hu1⟩ := Classical.choose_spec h
    obtain ⟨hu2U, hu2⟩ := Classical.choose_spec h2
    set u₁ := Classical.choose h
    set u₂ := Classical.choose h2
    have hd : u₁⁻¹ * u'⁻¹ * u₂ ∈ v.D := by
      rw [QPlace.mem_D, mul_smul, mul_smul, hu2, ← mul_smul u'⁻¹, inv_mul_cancel, one_smul, ← hu1, ← mul_smul,
        inv_mul_cancel, one_smul]
    have hz : u₁⁻¹ * x * u₁ ∈ v.D := by
      have := (Subgroup.mem_inf.1 hx).1
      rw [← hu1, QPlace.mem_D_smul] at this
      exact this
    have e : u₂⁻¹ * (u' * x * u'⁻¹) * u₂ = (u₁⁻¹ * u'⁻¹ * u₂)⁻¹ * (u₁⁻¹ * x * u₁) * (u₁⁻¹ * u'⁻¹ * u₂) := by group
    rw [e, hom_conj hψ hd hz]
  · have h2 : ¬ ∃ u ∈ U, u • v = u' • w := by
      rintro ⟨u, hu, e⟩
      exact h ⟨u'⁻¹ * u, mul_mem (inv_mem hu') hu, by rw [mul_smul, e, ← mul_smul, inv_mul_cancel, one_smul]⟩
    rw [orbitLocalChar_of_not h, orbitLocalChar_of_not h2]

theorem orbitLocalChar_self (y : GQ) (hy : y ∈ v.D) : orbitLocalChar U v ψ₀ v y = ψ₀ y := by
  have h : ∃ u ∈ U, u • v = v := ⟨1, U.one_mem, one_smul _ _⟩
  rw [orbitLocalChar_of h]
  obtain ⟨-, hu⟩ := Classical.choose_spec h
  have hd : Classical.choose h ∈ v.D := QPlace.mem_D.2 hu
  exact hom_conj hψ hd hy

end FirstOrderClasses

namespace FirstOrderClasses
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF Topology Filter
variable {p : ℕ} [Fact p.Prime]

theorem good_infinite (N₁ : Subgroup GQ) [N₁.Normal] (hN₁ : IsOpen (N₁ : Set GQ)) (T₀ : Finset ℕ) :
    {ℓ : ℕ | ∃ v : QPlace, v.char = ℓ ∧ v.D ≤ N₁ ∧ ℓ ∉ T₀}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨v, hv, hD⟩ := exists_split N₁ hN₁ (max a (T₀.sup id))
  refine ⟨v.char, ⟨v, rfl, hD, fun h => ?_⟩, lt_of_le_of_lt (le_max_left _ _) hv⟩
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega

theorem exists_chars (hp : p ≠ 2) {U U₁ : Subgroup GQ} (hU : IsOpen (U : Set GQ)) (hU₁ : IsOpen (U₁ : Set GQ))
    (h₁ : U₁ ≤ U) (hμ : ∀ x ∈ U₁, (p : ℤ_[p]) ∣ ((eps p (ofAbsGaloisRat p x) : ℤ_[p]ˣ) : ℤ_[p]) - 1)
    {c : GQ} (hc : c * c = 1) (hcU : c ∉ U) (hcn : ∀ x ∈ U, c * x * c ∈ U)
    (T₀ : Finset ℕ) (hpT : p ∈ T₀) (J : Type) [Finite J] [DecidableEq J] :
    ∃ (ℓ : J → ℕ) (v : J → QPlace) (τ : J → GQ) (χ : J → GQ → ZMod p) (N : Subgroup GQ),
      Function.Injective ℓ ∧ (∀ j, (v j).char = ℓ j) ∧ (∀ j, ℓ j ∉ T₀) ∧ (∀ j, (v j).D ≤ U₁) ∧
      (∀ j, τ j ∈ (v j).I) ∧ IsOpen (N : Set GQ) ∧ N.Normal ∧ N ≤ U ∧
      (∀ j, ∀ x ∈ U, ∀ y ∈ N, χ j (x * y) = χ j x) ∧
      (∀ j, ∀ x ∈ U, ∀ y ∈ U, χ j (x * y) = χ j x + χ j y) ∧
      (∀ j, ∀ w : QPlace, w.char ∈ T₀ → ∀ x ∈ w.D ⊓ U, χ j x = 0) ∧
      (∀ j j', χ j (τ j') = if j = j' then 1 else 0) ∧
      (∀ j j', χ j (c * τ j' * c) = 0) := by
  classical
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  obtain ⟨N₁, hN₁n, hN₁o, hN₁⟩ := exists_normal_le U₁ hU₁
  have hS := good_infinite N₁ hN₁o T₀
  have := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let f := hS.natEmbedding
  let ℓ : J → ℕ := fun j => (f (e j)).1
  have hℓ : Function.Injective ℓ := fun a b h => e.injective (Fin.ext (f.injective (Subtype.ext h)))
  have hspec : ∀ j, ∃ v : QPlace, v.char = ℓ j ∧ v.D ≤ N₁ ∧ ℓ j ∉ T₀ := fun j => (f (e j)).2
  choose v hvc hvD hvT using hspec
  have hvD₁ : ∀ j, (v j).D ≤ U₁ := fun j => (hvD j).trans hN₁
  have hvU : ∀ j, (v j).D ≤ U := fun j => (hvD₁ j).trans h₁
  have hvp : ∀ j, (v j).char ≠ p := fun j h => hvT j (by rw [← hvc j, h]; exact hpT)
  have loc := fun j => exists_ramified_local_char (p := p) (v j) (hvp j) (fun x hx => hμ x (hvD₁ j hx))
  choose ψ₀ hψm hψc τ hτI hτ using loc
  let B : Finset ℕ := T₀ ∪ Finset.univ.image ℓ
  let P : Set QPlace := {w | w.char ∈ B}
  have hPf : (QPlace.char '' P).Finite := (B.finite_toSet).subset (by rintro _ ⟨w, hw, rfl⟩; exact hw)
  have hPs : ∀ u ∈ U, ∀ w ∈ P, u • w ∈ P := fun u _ w hw => by
    show (u • w).char ∈ B
    rw [QPlace.char_smul]; exact hw
  have gw := fun j => grunwaldWang hp hU P hPf hPs (orbitLocalChar U (v j) (ψ₀ j))
    (fun w _ x hx y hy => orbitLocalChar_mul (hψm j) w x hx y hy)
    (fun w _ => orbitLocalChar_cont (hψc j) w)
    (fun w _ u hu x hx => orbitLocalChar_conj (hψm j) w u hu x hx)
  choose χ hχN hχm hχP using gw
  choose N' hN'o hN'U hN'c using hχN
  have hNo : IsOpen (((⨅ j, N' j) ⊓ U : Subgroup GQ) : Set GQ) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite hN'o).inter hU
  obtain ⟨N, hNn, hNo', hNle⟩ := exists_normal_le _ hNo
  have hvP : ∀ j, v j ∈ P := fun j => by
    show (v j).char ∈ B
    rw [hvc j]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have horb : ∀ j w, (∃ u ∈ U, u • v j = w) → w.char = ℓ j := fun j w ⟨u, _, e⟩ => by
    rw [← e, QPlace.char_smul, hvc j]
  have hτD : ∀ j, τ j ∈ (v j).D ⊓ U := fun j => ⟨QPlace.I_le_D _ (hτI j), hvU j (QPlace.I_le_D _ (hτI j))⟩
  refine ⟨ℓ, v, τ, χ, N, hℓ, hvc, hvT, hvD₁, hτI, hNo', hNn, fun x hx => (hNle hx).2, ?_, hχm, ?_, ?_, ?_⟩
  · intro j x hx y hy
    exact hN'c j x hx y (iInf_le N' j (hNle hy).1)
  · intro j w hw x hx
    rw [hχP j w (Finset.mem_union_left _ hw) x hx]
    refine orbitLocalChar_of_not (fun h => hvT j ?_) x
    rw [← horb j w h]; exact hw
  · intro j j'
    rw [hχP j (v j') (hvP j') (τ j') (hτD j')]
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl, orbitLocalChar_self (hψm j) _ (QPlace.I_le_D _ (hτI j)), hτ j]
    · rw [if_neg hjj]
      refine orbitLocalChar_of_not (fun h => hjj (hℓ ?_)) _
      rw [← horb j _ h, hvc j']
  · intro j j'
    have hmem : c * τ j' * c ∈ (c • v j').D ⊓ U := by
      refine Subgroup.mem_inf.2 ⟨?_, hcn _ (hτD j').2⟩
      rw [QPlace.mem_D_smul, hcinv]
      have : c * (c * τ j' * c) * c = τ j' := by
        calc c * (c * τ j' * c) * c = (c * c) * τ j' * (c * c) := by group
          _ = τ j' := by rw [hc, one_mul, mul_one]
      rw [this]; exact (hτD j').1
    have hP : c • v j' ∈ P := by
      show (c • v j').char ∈ B
      rw [QPlace.char_smul]; exact hvP j'
    rw [hχP j _ hP _ hmem]
    refine orbitLocalChar_of_not (fun h => ?_) _
    have hjj : j = j' := hℓ (by rw [← horb j _ h, QPlace.char_smul, hvc j'])
    subst hjj
    obtain ⟨u, hu, e⟩ := h
    have hd : c⁻¹ * u ∈ (v j).D := by rw [QPlace.mem_D, mul_smul, e, ← mul_smul, inv_mul_cancel, one_smul]
    have := mul_mem hu (inv_mem (hvU j hd))
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact hcU this

end FirstOrderClasses

theorem first_classes {D : Setting p} {T T' : Finset ℕ} {n : ℕ} {ι : Type} [Finite ι] (G : Guards D T T')
    {E : PField p} [FiniteDimensional ℚ_[p] E] {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) :
    ∃ (A : ι → 𝔾 p → Mat n (ZMod p)) (Q : Finset ℕ), p ∉ Q ∧ Disjoint Q T ∧
      (∀ i, IsLocallyConstant fun g : D.k => A i g) ∧ (∀ i, ∀ g ∈ D.k, ∀ h ∈ D.k, A i (g * h) = A i g + A i h) ∧
      (∀ i, ∀ g ∈ D.k, (A i g).trace = 0) ∧ (∀ i, ∀ g ∈ D.k, A i (complexConjugation p * g * complexConjugation p) = -(A i g).transpose) ∧
      (∀ i, ∀ g ∈ D.k, toAbsoluteGalois p g = 1 → A i g = 0) ∧ (∀ i, ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ D.k.toSubgroup, A i g = 0) ∧
      (∀ i, ∀ w : Place p, w.IsFixed → w ∉ above p (insert p Q) → ∀ g ∈ w.I ⊓ D.k.toSubgroup, A i g = 0) ∧
      ∀ X : ι → Mat n (ZMod p), (∀ i, (X i).trace = 0) → ∃ g ∈ D.Γ, r g = 1 ∧ ∀ i, A i g = X i := by
  classical
  have hp : p ≠ 2 := D.K.odd
  have hkfix := FirstOrderClasses.k_fixed D
  have hUo := FirstOrderClasses.isOpen_map_of_fixed D.k hkfix
  set U : Subgroup GQ := D.k.toSubgroup.map (toAbsoluteGalois p).toMonoidHom with hUdef
  have hLfix : IsFixedField (D.L₀ ⊓ D.K.K).toSubgroup := fun g hg =>
    (OpenSubgroup.mem_inf).2 ⟨D.fixed g hg, FirstOrderClasses.K_fixed D g hg⟩
  have hU₁o := FirstOrderClasses.isOpen_map_of_fixed (D.L₀ ⊓ D.K.K) hLfix
  set U₁ : Subgroup GQ := (D.L₀ ⊓ D.K.K).toSubgroup.map (toAbsoluteGalois p).toMonoidHom with hU₁def
  have hLk : (D.L₀ ⊓ D.K.K).toSubgroup ≤ D.k.toSubgroup := fun g hg =>
    FirstOrderClasses.L₀_le_k D ((OpenSubgroup.mem_inf).1 hg).1
  have h₁ : U₁ ≤ U := Subgroup.map_mono hLk
  have hμ : ∀ x ∈ U₁, (p : ℤ_[p]) ∣ ((eps p (ofAbsGaloisRat p x) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hx
    have e : eps p (ofAbsGaloisRat p (toAbsoluteGalois p g)) = eps p g := FirstOrderClasses.eps_eq_of_toGQ_eq (toAbsGaloisRat_ofAbsGaloisRat _)
    have hgK : g ∈ D.K.K := ((OpenSubgroup.mem_inf).1 hg).2
    change (p : ℤ_[p]) ∣ ((eps p (ofAbsGaloisRat p (toAbsoluteGalois p g)) : ℤ_[p]ˣ) : ℤ_[p]) - 1
    rw [e]
    exact D.K.mu g hgK
  have hcg : toAbsoluteGalois p (complexConjugation p) = Qb.conj := by simp [complexConjugation]
  have hc : Qb.conj * Qb.conj = 1 := FirstOrderClasses.conj_mul_conj p
  have hcinv : Qb.conj⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_right hc
  have hcU : Qb.conj ∉ U := fun h => FirstOrderClasses.complexConjugation_not_mem_k D (FirstOrderClasses.mem_of_toGQ_mem_map hkfix (by rw [hcg]; exact h))
  have hcg3 : ∀ g : 𝔾 p, toAbsoluteGalois p (complexConjugation p * g * complexConjugation p) = Qb.conj * toAbsoluteGalois p g * Qb.conj := fun g => by
    rw [map_mul, map_mul, hcg]
  have hcn : ∀ x ∈ U, Qb.conj * x * Qb.conj ∈ U := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hx
    have := FirstOrderClasses.toGQ_mem_map_of_mem (FirstOrderClasses.conj_mem_k D hg)
    change toAbsoluteGalois p (complexConjugation p * g * complexConjugation p) ∈ U at this
    rwa [hcg3] at this
  have hkU : ∀ g ∈ D.k, toAbsoluteGalois p g ∈ U := fun g hg => FirstOrderClasses.toGQ_mem_map_of_mem hg
  let T₀ : Finset ℕ := insert p T
  obtain ⟨ℓ, v, τ, χ, N, hℓ, hvc, hvT, hvD₁, hτI, hNo, hNn, hNU, hNc, hχm, hχT, hχτ, hχcτ⟩ :=
    FirstOrderClasses.exists_chars hp hUo hU₁o h₁ hμ hc hcU hcn T₀ (Finset.mem_insert_self _ _)
      (ι × {X : Mat n (ZMod p) // X.trace = 0})
  have hχ1 : ∀ j, χ j 1 = 0 := fun j => by
    have := hχm j 1 U.one_mem 1 U.one_mem
    simp only [mul_one] at this
    simpa using this
  let a : ι → GQ → Mat n (ZMod p) := fun i x => ∑ Y : {X : Mat n (ZMod p) // X.trace = 0},
      (χ (i, Y) x • Y.1 + χ (i, Y) (Qb.conj * x * Qb.conj) • (-(Y.1.transpose)))
  have ha0 : ∀ i x, (∀ j, χ j x = 0) → (∀ j, χ j (Qb.conj * x * Qb.conj) = 0) → a i x = 0 := by
    intro i x h1 h2
    simp [a, h1, h2]
  have hcc : ∀ x : GQ, Qb.conj * (Qb.conj * x * Qb.conj) * Qb.conj = x := fun x => by
    calc Qb.conj * (Qb.conj * x * Qb.conj) * Qb.conj = (Qb.conj * Qb.conj) * x * (Qb.conj * Qb.conj) := by group
      _ = x := by rw [hc, one_mul, mul_one]
  have hcmul : ∀ x y : GQ, Qb.conj * (x * y) * Qb.conj = (Qb.conj * x * Qb.conj) * (Qb.conj * y * Qb.conj) := fun x y => by
    calc Qb.conj * (x * y) * Qb.conj = Qb.conj * x * (Qb.conj * Qb.conj) * y * Qb.conj := by rw [hc]; group
      _ = (Qb.conj * x * Qb.conj) * (Qb.conj * y * Qb.conj) := by group
  have hadd : ∀ i, ∀ x ∈ U, ∀ y ∈ U, a i (x * y) = a i x + a i y := by
    intro i x hx y hy
    simp only [a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [hχm _ x hx y hy, hcmul, hχm _ _ (hcn x hx) _ (hcn y hy), add_smul, add_smul]
    abel
  have hconst : ∀ i, ∀ x ∈ U, ∀ y ∈ N, a i (x * y) = a i x := by
    intro i x hx y hy
    simp only [a]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hy' : Qb.conj * y * Qb.conj ∈ N := by
      have := hNn.conj_mem y hy Qb.conj
      rwa [hcinv] at this
    rw [hNc _ x hx y hy, hcmul, hNc _ _ (hcn x hx) _ hy']
  have hcD : ∀ (w : QPlace) (x : GQ), x ∈ w.D → Qb.conj * x * Qb.conj ∈ (Qb.conj • w).D := fun w x hx => by
    rw [QPlace.mem_D_smul, hcinv, hcc]; exact hx
  have hcI : ∀ (w : QPlace) (x : GQ), x ∈ w.I → Qb.conj * x * Qb.conj ∈ (Qb.conj • w).I := fun w x hx => by
    rw [QPlace.mem_I_smul, hcinv, hcc]; exact hx
  obtain ⟨B, hB⟩ := QPlace.exists_ram_bound hNo
  let Q : Finset ℕ := (Finset.range (B + 1)).filter (fun l => l ≠ p ∧ l ∉ T)
  refine ⟨fun i g => a i (toAbsoluteGalois p g), Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Q]
  · rw [Finset.disjoint_left]
    intro l hl
    exact ((Finset.mem_filter.1 hl).2).2
  · intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hcont : Continuous fun h : D.k => toAbsoluteGalois p ((g : 𝔾 p)⁻¹ * h) :=
      (toAbsoluteGalois p).continuous.comp (continuous_const.mul continuous_subtype_val)
    have h1 : toAbsoluteGalois p ((g : 𝔾 p)⁻¹ * g) ∈ N := by rw [inv_mul_cancel, map_one]; exact N.one_mem
    filter_upwards [hcont.continuousAt.eventually_mem (hNo.mem_nhds h1)] with h hh
    show a i (toAbsoluteGalois p h) = a i (toAbsoluteGalois p g)
    have e : toAbsoluteGalois p (h : 𝔾 p) = toAbsoluteGalois p g * toAbsoluteGalois p ((g : 𝔾 p)⁻¹ * h) := by rw [← map_mul, mul_inv_cancel_left]
    rw [e]
    exact hconst i _ (hkU g g.2) _ hh
  · intro i g hg h hh
    show a i (toAbsoluteGalois p (g * h)) = a i (toAbsoluteGalois p g) + a i (toAbsoluteGalois p h)
    rw [map_mul]
    exact hadd i _ (hkU g hg) _ (hkU h hh)
  · intro i g hg
    show (a i (toAbsoluteGalois p g)).trace = 0
    simp only [a, Matrix.trace_sum, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_transpose]
    refine Finset.sum_eq_zero fun Y _ => ?_
    rw [Y.2]
    simp
  · intro i g hg
    show a i (toAbsoluteGalois p (complexConjugation p * g * complexConjugation p)) = -(a i (toAbsoluteGalois p g)).transpose
    rw [hcg3]
    simp only [a, hcc, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_transpose, smul_neg]
    abel
  · intro i g hg h1
    show a i (toAbsoluteGalois p g) = 0
    rw [h1]
    apply ha0 i 1 (fun j => hχ1 j)
    intro j
    rw [mul_one, hc, hχ1]
  · intro i w hw g hg
    show a i (toAbsoluteGalois p g) = 0
    obtain ⟨hgD, hgk⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨v', hv'c, -, hD, -, -⟩ := Place.IsFixed.exists_qPlace (p := p) (w := w) ⟨p, hw⟩
    have hvp : v'.char = p := by
      have e : w.char = Filter.Germ.const p := hw
      rw [hv'c] at e
      exact Filter.Germ.const_inj.1 e
    have hx : toAbsoluteGalois p g ∈ v'.D := hD.mapsTo hgD
    have hxU := hkU g hgk
    apply ha0
    · intro j
      exact hχT j v' (by rw [hvp]; exact Finset.mem_insert_self _ _) _ ⟨hx, hxU⟩
    · intro j
      exact hχT j (Qb.conj • v') (by rw [QPlace.char_smul, hvp]; exact Finset.mem_insert_self _ _) _
        ⟨hcD v' _ hx, hcn _ hxU⟩
  · intro i w hwf hwa g hg
    show a i (toAbsoluteGalois p g) = 0
    obtain ⟨hgI, hgk⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨v', hv'c, -, -, hI, -⟩ := Place.IsFixed.exists_qPlace (p := p) hwf
    have hx : toAbsoluteGalois p g ∈ v'.I := hI.mapsTo hgI
    have hxU := hkU g hgk
    have hnot : v'.char ∉ insert p Q := fun h => hwa ⟨v'.char, h, hv'c⟩
    by_cases hBl : B < v'.char
    · apply ha0
      · intro j
        have := hNc j 1 U.one_mem _ (hB v' hBl hx)
        rwa [one_mul, hχ1] at this
      · intro j
        have := hNc j 1 U.one_mem _ (hB (Qb.conj • v') (by rw [QPlace.char_smul]; exact hBl) (hcI v' _ hx))
        rwa [one_mul, hχ1] at this
    · have hT : v'.char ∈ T := by
        by_contra hT
        apply hnot
        refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, hT⟩)
        intro e
        apply hnot
        rw [e]
        exact Finset.mem_insert_self _ _
      have hT₀ : v'.char ∈ T₀ := Finset.mem_insert_of_mem hT
      apply ha0
      · intro j
        exact hχT j v' hT₀ _ ⟨QPlace.I_le_D _ hx, hxU⟩
      · intro j
        exact hχT j (Qb.conj • v') (by rw [QPlace.char_smul]; exact hT₀) _
          ⟨hcD v' _ (QPlace.I_le_D _ hx), hcn _ hxU⟩
  · intro X hX
    have := Fintype.ofFinite ι
    let jX : ι → ι × {X : Mat n (ZMod p) // X.trace = 0} := fun i => (i, ⟨X i, hX i⟩)
    let f : ι → 𝔾 p := fun i => ofAbsGaloisRat p (τ (jX i))
    have hτU₁ : ∀ j, τ j ∈ U₁ := fun j => hvD₁ j (QPlace.I_le_D _ (hτI j))
    have hvp : ∀ j, (v j).char ≠ p := fun j h => hvT j (by rw [← hvc j, h]; exact Finset.mem_insert_self _ _)
    have hnp : ∀ i, Place.ofQ p (v (jX i)) ∉ pPlaces p := fun i => FirstOrderClasses.ofQ_not_mem_pPlaces (hvp _)
    have hfI : ∀ i, f i ∈ (Place.ofQ p (v (jX i))).I := fun i => FirstOrderClasses.ofAbsGaloisRat_mem_ofQ_I (hτI _)
    have hfΓ : ∀ i, f i ∈ D.Γ := by
      intro i
      refine Subgroup.mem_inf.2 ⟨?_, mem_epsKer.2 (Place.eps_eq_one_of_mem_I (hnp i) (hfI i))⟩
      apply FirstOrderClasses.mem_of_toGQ_mem_map D.fixed
      obtain ⟨h, hh, e⟩ := Subgroup.mem_map.1 (hτU₁ (jX i))
      show toAbsoluteGalois p (ofAbsGaloisRat p (τ (jX i))) ∈ _
      rw [toAbsGaloisRat_ofAbsGaloisRat]
      exact Subgroup.mem_map.2 ⟨h, ((OpenSubgroup.mem_inf).1 hh).1, e⟩
    have hfr : ∀ i, r (f i) = 1 := fun i => unr _ (hnp i) _ ⟨hfI i, FirstOrderClasses.Γ_le_K D (hfΓ i)⟩
    have key : ∀ (i i' : ι) (Y : {X : Mat n (ZMod p) // X.trace = 0}), (i', Y) = jX i ↔ (i' = i ∧ Y.1 = X i) := by
      intro i i' Y
      simp only [jX, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, congrArg Subtype.val h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Subtype.ext h2⟩
    have hfa : ∀ i i', a i' (toAbsoluteGalois p (f i)) = if i' = i then X i' else 0 := by
      intro i i'
      show a i' (toAbsoluteGalois p (ofAbsGaloisRat p (τ (jX i)))) = _
      rw [toAbsGaloisRat_ofAbsGaloisRat]
      simp only [a, hχτ, hχcτ, zero_smul, add_zero, ite_smul, one_smul]
      by_cases h : i' = i
      · subst h
        rw [if_pos rfl, Finset.sum_eq_single (⟨X i', hX i'⟩ : {X : Mat n (ZMod p) // X.trace = 0})]
        · rw [if_pos ((key _ _ _).2 ⟨rfl, rfl⟩)]
        · intro Y _ hY
          rw [if_neg]
          intro e
          exact hY (Subtype.ext ((key _ _ _).1 e).2)
        · simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun Y _ => ?_
        rw [if_neg]
        intro e
        exact h ((key _ _ _).1 e).1
    obtain ⟨v₀, hv₀, -⟩ := FirstOrderClasses.exists_split ⊤ isOpen_univ p
    have hr1 : r 1 = 1 := unr (Place.ofQ p v₀) (FirstOrderClasses.ofQ_not_mem_pPlaces (ne_of_gt hv₀)) 1 (one_mem _)
    have hlist : ∀ l : List ι, (l.map f).prod ∈ D.Γ ∧ r (l.map f).prod = 1 ∧
        ∀ i', a i' (toAbsoluteGalois p (l.map f).prod) = (l.map fun i => a i' (toAbsoluteGalois p (f i))).sum := by
      intro l
      induction l with
      | nil =>
        refine ⟨D.Γ.one_mem, hr1, fun i' => ?_⟩
        simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
        apply ha0 i' 1 (fun j => hχ1 j)
        intro j
        rw [mul_one, hc, hχ1]
      | cons b l ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨mul_mem (hfΓ b) h1, ?_, fun i' => ?_⟩
        · have hm := hr.mul ⟨f b, FirstOrderClasses.Γ_le_K D (hfΓ b)⟩ ⟨_, FirstOrderClasses.Γ_le_K D h1⟩
          have e : r (f b * (l.map f).prod) = r (f b) * r (l.map f).prod := hm
          rw [e, hfr b, h2, one_mul]
        · rw [map_mul, hadd i' _ (hkU _ (FirstOrderClasses.Γ_le_k D (hfΓ b))) _ (hkU _ (FirstOrderClasses.Γ_le_k D h1)), h3 i']
    obtain ⟨h1, h2, h3⟩ := hlist Finset.univ.toList
    refine ⟨_, h1, h2, fun i' => ?_⟩
    show a i' (toAbsoluteGalois p _) = X i'
    rw [h3 i']
    simp only [hfa]
    first
      | rw [Finset.sum_toList]
      | rw [Finset.sum_to_list]
      | rw [Finset.sum_map_toList]
    simp

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
