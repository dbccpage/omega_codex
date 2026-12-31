import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Coordinates
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {K F : Fld} {A : AbVar K} {B : AbVar F} {ι κ : Type} [Finite ι] [Finite κ]
namespace BAlg

theorem scale {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def chartSectionEval (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem ev_eq (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = chartSectionEval h s := dif_pos h

theorem ev_pull (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem ev_top {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (specMap e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ specMap e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem mem_basic {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem exists_section_ev_eq_eval2 {L : Type} [Field L] {X : Over (Spec (.of L))} (c : Coord X ι)
    (t : T ⟶ Spec (.of Qb)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) Qb) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : Qb →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = specMap e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : Qb →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of Qb)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [ev_eq h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (ev_eq h _).symm.trans ((ev_pull h t le_top _).trans ?_)
    rw [hP]
    exact ev_top e a
  · exact funext fun s => (ev_eq h _).symm.trans (ev_pull h _ _ _)

theorem many' (t : T ⟶ Spec (.of Qb)) [LocallyOfFiniteType t] :
    Many {P : Spec (.of Qb) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := many (RingHom.id Qb) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (GeometricBaseChange.specMap_id Qb), k⟩

theorem eq_zero (t : T ⟶ Spec (.of Qb)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of Qb) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := many' t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (mem_basic k' s).1 k (h P h1 k')

end BAlg

open BAlg GeometricBaseChange

open scoped CategoryTheory.MonObj in
theorem BAlg.add_rel' {I : Type} [Finite I] (c : Coord A.X I) {x : Geo A → I → Qb} (hx : ∀ P, c.IsCoordinateVector P.mor (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) Qb} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : Qb →+* R) (P Q : AdditiveValuedPoints A (e.comp (algebraMap K Qb))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.IsCoordinateVector (![P, Q, P + Q] j).mor (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : bar A ⟶ Spec (.of Qb) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of Qb) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (bar A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : Qb →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K Qb) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = specMap e) {P Q : AdditiveValuedPoints A i}, ovr t ha s hs ≫ a = P.hom →
      ovr t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).mor := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (ovr t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j j1 j2 j3 using hy
  obtain ⟨z, hz⟩ := exists_section_ev_eq_eval2 (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := eq_zero t fun s hs hV => by
    have hs' : s ≫ t = specMap (RingHom.id Qb) := hs.trans (specMap_id Qb).symm
    have k := hf (id_comp_algebraMap K) s hs' (P := ofHom _) (Q := ofHom _) rfl rfl
    generalize ofHom (ovr t (id_comp_algebraMap K) s hs' ≫ a) = P' at k
    generalize ofHom (ovr t (id_comp_algebraMap K) s hs' ≫ b) = Q' at k
    have m := fun i => Coord.IsCoordinateVector.chart c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := scale (RingHom.id Qb) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (sec e rfl P) (sec e rfl Q)
    ((sec_snd _ _ _).trans (sec_snd _ _ _).symm)
  have hs : s ≫ t = specMap e := (pullback.lift_fst_assoc _ _ _ _).trans (sec_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (sec_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (sec_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ j1 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, ev_eq hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => j3 s.1 s.2,
    scale e hp fun i => y i (j i), ← v, mul_zero]

theorem add_rel (c : Coord A.X ι) {x : Geo A → ι → Qb} (hx : ∀ P, c.IsCoordinateVector P.mor (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) Qb} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : Qb →+* R) (P Q : AdditiveValuedPoints A (e.comp (algebraMap K Qb))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.IsCoordinateVector (![P, Q, P + Q] j).mor (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  add_rel' c hx hp h R e P Q hy

end ThetaAlgebraization
