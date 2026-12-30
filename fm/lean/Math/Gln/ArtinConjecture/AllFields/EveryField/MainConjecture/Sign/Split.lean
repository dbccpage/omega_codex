import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble Iwasawa TensorProduct
open MonoidAlgebra (single mapRingHom)
variable {A A' C C' G H Δ : Type} [CommRing A] [CommRing A'] [CommRing C] [CommRing C'] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

def IsEv (e : Iwasawa A H →+* C) : Prop := ∃ (W : _) (k : Level A W →+* C), ∀ x, e x = k (proj W x)

theorem isEv {W : OpenSubgroup H} (k : Level A W →+* C) : IsEv (k.comp (proj W).toRingHom) := ⟨W, k, fun _ => rfl⟩

namespace IsEv
variable {e e' : Iwasawa A H →+* C}
theorem comp (h : IsEv e) (f : C →+* C') : IsEv (f.comp e) := let ⟨W, k, h⟩ := h; ⟨W, f.comp k, fun x => congrArg f (h x)⟩
theorem coeff (h : IsEv e) (f : A' →+* A) : IsEv (e.comp (mapCoeff H f)) := let ⟨W, k, h⟩ := h; ⟨W, k.comp (mapRingHom _ f), fun _ => h _⟩

theorem ext (h : IsEv e) (h' : IsEv e') (ha : ∀ a, e (algebraMap A _ a) = e' (algebraMap A _ a)) (hg : ∀ g, e (of A g) = e' (of A g)) (x) : e x = e' x := by
  obtain ⟨W, k, h⟩ := h
  obtain ⟨W', k', h'⟩ := h'
  rw [h, h', ← transition_proj (inf_le_left : W ⊓ W' ≤ W), ← transition_proj (inf_le_right : W ⊓ W' ≤ W')]
  refine Level.induction (proj (W ⊓ W') x) (fun g a => ?_) (by simp +contextual)
  have : e (a • of A g) = e' (a • of A g) := by simp only [Algebra.smul_def, map_mul, ha, hg]
  erw [transition_single, transition_single]
  simpa [h, h'] using this
end IsEv

section
variable [CommGroup Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [Finite Δ] (ν : H →ₜ* G) (π : H →ₜ* Δ)

theorem ext_proj {x y : MonoidAlgebra (Iwasawa A G) Δ} (h : ∀ V, mapRingHom Δ (proj V).toRingHom x = mapRingHom Δ (proj V).toRingHom y) : x = y := by
  ext δ
  exact Iwasawa.ext fun V => by simpa using congr(($(h V)).coeff δ)

variable (A) in
theorem exists_splitHom : ∃ s : Iwasawa A H →+* MonoidAlgebra (Iwasawa A G) Δ, (∀ a, s (algebraMap A _ a) = single 1 (algebraMap A _ a)) ∧
    (∀ g, s (of A g) = single (π g) (of A (ν g))) ∧ ∀ V, IsEv ((mapRingHom Δ (proj V).toRingHom).comp s) := by
  have ex (V : OpenSubgroup G) : ∃ e : Iwasawa A H →+* MonoidAlgebra (Level A V) Δ, IsEv e ∧ (∀ a, e (algebraMap A _ a) = single 1 (proj V (algebraMap A _ a))) ∧
      ∀ g, e (of A g) = single (π g) (proj V (of A (ν g))) := by
    let χ : H →* MonoidAlgebra (Level A V) Δ := ⟨⟨fun g => single (π g) (proj V (of A (ν g))), by simp only [map_one]; rfl⟩, by simp⟩
    let W : OpenSubgroup H := V.comap ν.toMonoidHom ν.continuous ⊓ OpenSubgroup.comap π.toMonoidHom π.continuous ⟨⊥, isOpen_discrete _⟩
    refine ⟨(evalLevel (algebraMap A _) χ.toHomUnits W fun g h => Units.ext ?_).comp (proj W).toRingHom, isEv _, fun a => ?_, by simp [χ]⟩
    · change single (π g) (single (ν g : G ⧸ V.toSubgroup) 1) = _
      rw [show π g = 1 from h.2, (QuotientGroup.eq_one_iff (ν g)).2 h.1]; rfl
    · change evalLevel _ _ _ _ (proj W _) = _
      rw [proj_algebraMap, evalLevel_single]; simp
  choose e ev ea eg using ex
  have ex (x : Iwasawa A H) : ∃ y : MonoidAlgebra (Iwasawa A G) Δ, ∀ V, mapRingHom Δ (proj V).toRingHom y = e V x := by
    refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun δ => Iwasawa.mk (fun V => (e V x).coeff δ) fun U V l => ?_), fun V => by ext; simp⟩
    rw [← ((ev U).comp (mapRingHom Δ (transition A l).toRingHom)).ext (ev V) (fun a => by simp only [RingHom.comp_apply, ea, MonoidAlgebra.mapRingHom_single]; exact congrArg _ (transition_proj l _)) (by simp [eg])]; simp
  choose s hs using ex
  refine ⟨.mk' ⟨⟨s, ext_proj ?_⟩, fun _ _ => ext_proj ?_⟩ fun _ _ => ext_proj ?_, fun _ => ext_proj fun V => (hs _ V).trans (by simp [ea]),
    fun _ => ext_proj fun V => (hs _ V).trans (by simp [eg]), fun V => (ev V).imp fun _ => .imp fun _ h x => (hs x V).trans (h x)⟩ <;>
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, hs, map_one, map_mul, map_add, implies_true]

def sp : Iwasawa A H →+* MonoidAlgebra (Iwasawa A G) Δ := (exists_splitHom A ν π).choose
@[simp] theorem sp_algebraMap_eq_single (a) : sp ν π (algebraMap A (Iwasawa A H) a) = single 1 (algebraMap A _ a) := (exists_splitHom A ν π).choose_spec.1 a
@[simp] theorem splitHom_of (g) : sp ν π (of A g) = single (π g) (of A (ν g)) := (exists_splitHom A ν π).choose_spec.2.1 g
theorem isEv_splitHom (V) : IsEv ((mapRingHom Δ (proj (A := A) V).toRingHom).comp (sp ν π)) := (exists_splitHom A ν π).choose_spec.2.2 V

theorem sp_mapCoeff_eq_mapRingHom (f : A →+* A') (x) : sp ν π (mapCoeff H f x) = mapRingHom Δ (mapCoeff G f) (sp ν π x) := ext_proj fun V =>
  (((isEv_splitHom ν π V).coeff f).ext ((isEv_splitHom ν π V).comp (mapRingHom Δ (mapRingHom _ f))) (by simp) (by simp) x).trans (by ext; simp)

theorem IsEv.sp {e : Iwasawa A G →+* C} (h : IsEv e) (f : MonoidAlgebra (Iwasawa A G) Δ →+* C) (hf : ∀ x, f (single 1 x) = e x) :
    IsEv (f.comp (CharacterRelations.sp ν π)) := by
  obtain ⟨V, k, h⟩ := h
  have : f = (MonoidAlgebra.liftNCRingHom k (f.toMonoidHom.comp (MonoidAlgebra.of _ _)) fun _ _ => .all _ _).comp (mapRingHom Δ (proj V).toRingHom) :=
    MonoidAlgebra.ringHom_ext (by simp [hf, h]) (by simp)
  rw [this, RingHom.comp_assoc]
  exact (isEv_splitHom (A := A) ν π V).comp _

theorem augmentation_splitHom_eq_push (x : Iwasawa A H) : MonoidAlgebra.lift _ (Iwasawa A G) Δ 1 (sp ν π x) = push A ν x := Iwasawa.ext fun V =>
  (IsEv.sp ν π (e := (proj V).toRingHom) ⟨V, .id _, fun _ => rfl⟩ ((proj V).toRingHom.comp (MonoidAlgebra.lift _ (Iwasawa A G) Δ 1).toRingHom) (by simp)).ext
    (e' := ((proj V).comp (push A ν)).toRingHom) ⟨_, (levelMap A ν _ V (mem_of_mem_comap ν V)).toRingHom, fun _ => rfl⟩ (by simp) (by simp) x
end

variable (A) in
theorem exists_evFin {χ : H →* ℂˣ} (h : IsOpen (χ.ker : Set H)) : ∃ e : Iwasawa A H →+* ℂ ⊗[ℤ] A, IsEv e ∧ (∀ a, e (algebraMap A _ a) = 1 ⊗ₜ a) ∧
    (∀ g, e (of A g) = (χ g).1 ⊗ₜ 1) ∧ evFin χ = e := by
  let k : MonoidAlgebra A ℂˣ →+* ℂ ⊗[ℤ] A := MonoidAlgebra.liftNCRingHom Algebra.TensorProduct.includeRight.toRingHom
    (Algebra.TensorProduct.includeLeftRingHom.toMonoidHom.comp (Units.coeHom ℂ)) fun _ _ => .all _ _
  refine ⟨k.comp (toGroupRing A χ h).toRingHom, .comp ⟨⟨_, h⟩, (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.kerLift χ)).toRingHom, fun _ => rfl⟩ k,
    by simp [k], by simp [k], funext fun x => (dif_pos h).trans (Finsupp.sum_congr fun z _ => by simp)⟩

variable {p : ℕ} [Fact p.Prime] [IsFiniteZpModule p H]

include p in
theorem open_mul {χ ξ : H →* ℂˣ} (h : IsOpen (χ.ker : Set H)) (k : IsOpen (ξ.ker : Set H)) : IsOpen ((χ * ξ).ker : Set H) :=
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := H)
  Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ξ.ker) (fun g => by simp +contextual) (h.inter k)

include p in
theorem fin_of_open {χ : H →* ℂˣ} (h : IsOpen (χ.ker : Set H)) : IsOfFinOrder χ :=
  have := χ.ker.quotient_finite_of_isOpen h
  isOfFinOrder_iff_pow_eq_one.2 ⟨χ.ker.index, Nat.card_pos, MonoidHom.ext fun g => (map_pow χ g _).symm.trans (χ.ker.pow_index_mem g)⟩

theorem evFin_measureNorm_eq_prod {I : Type} [Fintype I] {U : OpenSubgroup H} {χ : H →* ℂˣ} (h : IsOpen (χ.ker : Set H)) {ξ : I → H →* ℂˣ} (inj : Function.Injective ξ)
    (ker : ∀ i, ∀ g ∈ U, ξ i g = 1) (card : Fintype.card I = U.index) (θ : Iwasawa A H) : evFin χ (nm U θ) = ∏ i, evFin (χ * ξ i) θ := by
  obtain ⟨A₀, C, _, _, _, f, a, c, k, su, ka, kc⟩ : ∃ (A₀ C : Type) (_ : CommRing A₀) (_ : CommRing C) (_ : IsDomain C) (f : A₀ →+* A) (a : A₀ →+* C) (c : ℂ →+* C)
      (k : C →+* ℂ ⊗[ℤ] A), Function.Surjective f ∧ k.comp a = Algebra.TensorProduct.includeRight.toRingHom.comp f ∧ ∀ z, k (c z) = z ⊗ₜ 1 :=
    ⟨MvPolynomial A ℤ, MvPolynomial A ℂ, inferInstance, inferInstance, inferInstance, (MvPolynomial.aeval id).toRingHom, MvPolynomial.map (Int.castRingHom ℂ), MvPolynomial.C,
      (MvPolynomial.aeval ((1 : ℂ) ⊗ₜ[ℤ] ·)).toRingHom, fun x => ⟨.X x, by simp⟩, MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp), by simp⟩
  obtain ⟨θ, rfl⟩ := mapCoeff_surjective (G := H) su θ
  let V : OpenSubgroup H := ⟨_, h⟩ ⊓ U
  have key {χ : H →* ℂˣ} (h : IsOpen (χ.ker : Set H)) {χ' : H →* Cˣ} {hV} (e : ∀ g, χ' g = c (χ g)) {x} :
      k (evalLevel a χ' V hV (proj V x)) = evFin χ (mapCoeff H f x) := by
    obtain ⟨e', ev, ea, eg, eq⟩ := exists_evFin A h
    rw [eq]
    refine (IsEv.comp (e := (evalLevel a χ' V hV).comp (proj V).toRingHom) (isEv _) k).ext (ev.coeff f) (fun b => ?_) (by simp [e, eg, kc]) x
    change k (evalLevel _ _ _ _ (proj V _)) = _
    rw [proj_algebraMap, evalLevel_single]
    simpa [ea] using congr($ka b)
  have := congrArg k (evalLevel_measureNorm_eq_prod U θ a (V := V) (χ := (Units.map c.toMonoidHom).comp χ) (ξ := fun i => (Units.map c.toMonoidHom).comp (ξ i))
    (fun g m => by simp [show χ g = 1 from m.1]) (fun i j e => inj (MonoidHom.ext fun g => Units.ext (c.injective congr(($e g).1))))
    (fun i g m => by simp [ker i g m]) card fun i g m => by simp [show χ g = 1 from m.1, ker i g m.2])
  rw [key h fun _ => rfl, map_prod, mapCoeff_measureNorm₂] at this
  exact this.trans (Finset.prod_congr rfl fun i _ => key (open_mul h (Subgroup.isOpen_mono (H₁ := U) (ker i) U.isOpen)) (by simp))

end ArtinAllFields.EF.MC.CharacterRelations
