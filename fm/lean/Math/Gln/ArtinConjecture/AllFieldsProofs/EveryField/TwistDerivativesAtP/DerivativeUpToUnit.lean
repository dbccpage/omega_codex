import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.FiniteModel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.HomomorphismEvaluation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.FiniteLocalAlgebras
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.PadicTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct

theorem co_amap_eq_map_co {A A' G : Type} [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A'] [CommGroup G] [TopologicalSpace G]
    (f : A →+* A') [IsLocalHom f] (θ : MC.𝔸 A G) (U : OpenSubgroup G) (g : G) (k : ℤ) :
    MC.co (MC.measureRingMap f θ) U g k = f (MC.co θ U g k) := by
  rw [MC.co, MC.measureRingMap, Iwasawa.coeff_proj_mapCoeff, MC.𝕆.coeff_map, MC.co]

section Common
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_nil (Dm : Subalgebra E.Λ R) (d : Dm) (h : R.r (d : R) = 0) : IsNilpotent d := by
  obtain ⟨t, ht⟩ := maximalIdeal_nilpotent (R := R)
  refine ⟨t, Subtype.ext ?_⟩
  have : (d : R) ^ t ∈ maximalIdeal R ^ t := Ideal.pow_mem_pow (mem_max_of_r h) t
  rw [ht, Ideal.mem_bot] at this
  simpa using this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem c3_isLocalRing (Dm : Subalgebra E.Λ R) [Module.Finite E.Λ Dm] : IsLocalRing Dm := by
  let g : Dm →ₐ[E.Λ] E.κ := (R.r.restrictScalars E.Λ).comp Dm.val
  let g' := g.rangeRestrict
  have sj : Function.Surjective g' := AlgHom.rangeRestrict_surjective g
  haveI : Module.Finite E.Λ g.range := Module.Finite.of_surjective g'.toLinearMap sj
  haveI : IsCNL g.range := isCNL_of_finite_of_isDomain (algebraMap E.Λ g.range) (RingHom.finite_algebraMap.2 inferInstance)
  have lift : ∀ d : Dm, IsUnit (g' d) → IsUnit d := by
    intro d hd
    obtain ⟨v, hv⟩ := hd.exists_right_inv
    obtain ⟨d', rfl⟩ := sj v
    have h0 : R.r ((d * d' - 1 : Dm) : R) = 0 := by
      have : g' (d * d' - 1) = 0 := by rw [map_sub, map_mul, hv, map_one, sub_self]
      exact congrArg Subtype.val this
    have hu := (c3_nil Dm _ h0).isUnit_one_add
    simp only [add_sub_cancel] at hu
    exact isUnit_of_mul_isUnit_left hu
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun d => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (g' d) with h | h
  · exact Or.inl (lift d h)
  · refine Or.inr (lift _ ?_)
    rwa [map_sub, map_one]

variable {B : Type} [CommRing B] [Algebra O B]

theorem c3_common (y : Tay E B R) {B₀ : Type} [CommRing B₀] [Algebra E.Λ B₀] [Module.Finite E.Λ B₀]
    (i : B₀ →ₐ[E.Λ] R) : ∃ Dm : Subalgebra E.Λ R, Module.Finite E.Λ Dm ∧ (∀ b, i b ∈ Dm) ∧ (∀ b, y.f b ∈ Dm) := by
  have bd : Lat.Bdd (fun b : B => y.f b) (fun b => y.pt b) := ⟨y.res, y.fin⟩
  obtain ⟨B', fin, -, -, memA, -, -, -⟩ := bd.ring bd
  haveI : Module.Finite E.Λ i.range := Module.Finite.of_surjective i.rangeRestrict.toLinearMap (AlgHom.rangeRestrict_surjective i)
  haveI := fin
  exact ⟨i.range ⊔ B', Subalgebra.finite_sup _ _, fun b => Algebra.mem_sup_left (AlgHom.mem_range_self i b),
    fun b => Algebra.mem_sup_right (memA b)⟩

theorem c3_isLocalHom_f (y : Tay E B R) [IsLocalHom y.pt] (Dm : Subalgebra E.Λ R) [Module.Finite E.Λ Dm] [IsLocalRing Dm]
    (hD : ∀ b, y.f b ∈ Dm) : IsLocalHom ((y.f : B →+* R).codRestrict Dm hD) := by
  refine ⟨fun b hb => ?_⟩
  by_contra hn
  have h1 : y.pt b ∈ maximalIdeal E.Λ := fun hu => hn (isUnit_of_map_unit y.pt b hu)
  have h2 : algebraMap E.Λ Dm (y.pt b) ∈ maximalIdeal Dm := by
    have : y.pt b ∈ (maximalIdeal Dm).comap (algebraMap E.Λ Dm) := by rw [c3_comap_max]; exact h1
    exact this
  have h3 : IsNilpotent ((y.f : B →+* R).codRestrict Dm hD b - algebraMap E.Λ Dm (y.pt b)) := by
    apply c3_nil
    change R.r (y.f b - algebraMap E.Λ R (y.pt b)) = 0
    rw [map_sub, r_algebraMap, y.res, sub_self]
  have h4 : (y.f : B →+* R).codRestrict Dm hD b - algebraMap E.Λ Dm (y.pt b) ∈ maximalIdeal Dm :=
    (IsLocalRing.mem_maximalIdeal _).2 h3.not_isUnit
  have h5 := (maximalIdeal Dm).add_mem h4 h2
  rw [sub_add_cancel] at h5
  exact (IsLocalRing.mem_maximalIdeal _).1 h5 hb
end Common

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B] {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ}

theorem c3_der_unit {α : E.Λ} (y : Tay E B R) [IsLocalHom y.pt] {ρ : MatRep D.K.G (Fin (n + 1)) B}
    (h : MC.Small τ.T ρ) {x : D.K.G → Mat n R} (e : ∀ g, (ρ g).map y.f = k.rep x g)
    (ts : IsCont E.Λ (τ.twist χ (x (frob τ.q.1) - 1).charpoly α) ∧
      (∀ g, τ.lam (τ.T'.toCl g) = 1 → τ.twist χ (x (frob τ.q.1) - 1).charpoly α (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
      let a := τ.twist χ (x (frob τ.q.1) - 1).charpoly α (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); ((x (frob τ.q.1) - 1).charpoly).IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α) :
    ∃ u, IsUnit u ∧ ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p], τ.der χ (k.KuriharaMeasure τ.T' x) (x (frob τ.q.1) - 1).charpoly α ξ =
      u * τ.der χ (y.f ∘ meas (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')) (x (frob τ.q.1) - 1).charpoly α ξ := by
  have h0B := c3_integ_twist τ y h e ts
  obtain ⟨c, -, -⟩ := ts
  set Q := (x (frob τ.q.1) - 1).charpoly with hQ
  obtain ⟨B₀, i1, i2, i3, i4, i, y₀, fin₀, sm₀, e₀, hXi⟩ := c3_Xi_spec τ y h e
  haveI := fin₀
  obtain ⟨Dm, finD, hi, hf⟩ := c3_common y i
  haveI := finD
  haveI : IsLocalRing Dm := c3_isLocalRing Dm
  haveI : IsCNL Dm := isCNL_of_finite_of_isLocalRing (algebraMap E.Λ Dm) (RingHom.finite_algebraMap.2 inferInstance)
  haveI : PComplete p Dm := .of_mem (maximalIdeal Dm) (by
    have hp : (p : E.Λ) ∈ (maximalIdeal Dm).comap (algebraMap E.Λ Dm) := by
      rw [c3_comap_max]; exact PComplete.mem_maximalIdeal p E.Λ
    simpa using hp)
  let i' : B₀ →ₐ[E.Λ] Dm := i.codRestrict Dm hi
  let f' : B →+* Dm := (y.f : B →+* R).codRestrict Dm hf
  haveI : IsLocalHom (i' : B₀ →+* Dm) := c3_isLocalHom i'
  haveI : IsLocalHom f' := c3_isLocalHom_f y Dm hf
  have hrep : y₀.map (i' : B₀ →+* Dm) = ρ.map f' := by
    ext g a b
    rw [MatRep.map_apply, MatRep.map_apply, Matrix.map_apply, Matrix.map_apply]
    change i (y₀ g a b) = y.f (ρ g a b)
    have h1 := congrFun (congrFun (e₀ g) a) b
    have h2 := congrFun (congrFun (e g) a) b
    rw [Matrix.map_apply] at h1 h2
    exact h1.trans h2.symm
  have hj : (i' : B₀ →+* Dm).comp ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) =
      f'.comp ((algebraMap O B).comp k.j) := by
    ext u
    change i (algebraMap E.Λ B₀ (algebraMap O E.Λ (k.j u))) = y.f (algebraMap O B (k.j u))
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  have l' : τ.T ≤ τ.T' := τ.le'.le
  obtain ⟨b₁, hb₁, H₁⟩ := MC.Xi_map D.B k.t ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) sm₀ le_rfl
    (i' : B₀ →+* Dm)
  obtain ⟨u₁, hu₁, E₁⟩ := H₁ τ.T' le_rfl
  obtain ⟨b₂, hb₂, H₂⟩ := MC.Xi_map D.B k.t ((algebraMap O B).comp k.j) (h.mono l') le_rfl f'
  obtain ⟨u₂, hu₂, E₂⟩ := H₂ τ.T' le_rfl
  rw [hj, hrep] at E₁
  obtain ⟨v₂, hv₂⟩ : IsUnit (MC.inc Dm τ.T'.LevelClassGroup u₂ * MC.glob τ.T' τ.T' b₂) := (hu₂.map _).mul (hb₂.map _)
  set w := MC.inc Dm τ.T'.LevelClassGroup u₁ * MC.glob τ.T' τ.T' b₁ * ↑v₂⁻¹ with hw_def
  have hw : IsUnit w := ((hu₁.map _).mul (hb₁.map _)).mul (Units.isUnit _)
  have hkey : MC.measureRingMap (i' : B₀ →+* Dm) (MC.Xi D.B k.t ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) y₀ τ.T') =
      w * MC.measureRingMap f' (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T') := by
    rw [E₁, E₂, ← hv₂, hw_def]
    calc _ = MC.inc Dm τ.T'.LevelClassGroup u₁ * MC.glob τ.T' τ.T' b₁ * (↑v₂⁻¹ * ↑v₂) * MC.Xi D.B k.t (f'.comp ((algebraMap O B).comp k.j)) (ρ.map f') τ.T' := by
          rw [Units.inv_mul, mul_one]
      _ = _ := by ring
  have hk : k.KuriharaMeasure τ.T' x = (Dm.val : Dm →+* R) ∘ meas (MC.measureRingMap (i' : B₀ →+* Dm)
      (MC.Xi D.B k.t ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) y₀ τ.T')) := by
    rw [hXi]
    funext t
    simp only [Function.comp_apply, meas]
    rw [co_amap_eq_map_co]
    rfl
  have hθ : (y.f ∘ meas (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T') : Meas R τ.T'.LevelClassGroup) =
      (Dm.val : Dm →+* R) ∘ meas (MC.measureRingMap f' (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')) := by
    funext t
    simp only [Function.comp_apply, meas]
    rw [co_amap_eq_map_co]
    rfl
  have hgood := c3_good_of_finite Dm
  obtain ⟨ev, hev, -, -⟩ := c3_ringHom (p := p) hgood c
  refine ⟨ev w, hw.map ev, fun ξ => ?_⟩
  obtain ⟨hA, hAc, -⟩ := twist_props (p := p) (E := E) ξ
  have hsm : (fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g) =
      fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd) • τ.twist χ Q α g :=
    funext fun g => (algebraMap_smul E.Λ _ _).symm
  have h0 : integ ((Dm.val : Dm →+* R) ∘ meas (MC.measureRingMap f' (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')))
      (τ.twist χ Q α) = 0 := by rw [← hθ]; exact h0B
  unfold Line.der
  rw [hk, hkey, hθ, hsm, c3_leibniz (p := p) hgood c _ hA hAc, h0, mul_zero, zero_add, hev]
end ArtinAllFieldsProofs.KuranishiAtP
