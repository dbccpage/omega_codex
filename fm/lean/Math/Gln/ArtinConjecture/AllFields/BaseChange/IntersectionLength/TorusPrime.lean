import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Semicontinuity
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing CutAux
variable {p : ℕ} [Fact p.Prime] {Γ Γ' Γ'' : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommGroup Γ''] [TopologicalSpace Γ''] [IsFiniteZpModule p Γ''] {m m' R R' : ℕ}
variable {W : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] {X X₁ 𝔤 𝔢 : Ideal (Iwasawa W Γ)} [𝔤.IsPrime] [𝔢.IsPrime]
  {A A₁ : Set Γ}

namespace CutAux
variable {B C : Type} [CommRing B] [CommRing C]

theorem map_augIdeal (f : B →+* C) (A : Set Γ) : (augIdeal B A).map (mapCoeff Γ f) = augIdeal C A := by
  simp [augIdeal, Ideal.map_span, Set.image_image]

theorem map_push_augIdeal (ι : Γ' →ₜ* Γ) (A : Set Γ') : (augIdeal B A).map (push B ι).toRingHom = augIdeal B (ι '' A) := by
  simp [augIdeal, Ideal.map_span, Set.image_image]

theorem map_push_maximal (ι : Γ' →ₜ* Γ) :
    (maximalIdeal _).map (push W ι).toRingHom = (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι) := by
  rw [maximalIdeal_eq, adicIdeal, Ideal.map_sup, map_push_augIdeal, Set.image_univ, Ideal.map_map, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap]

theorem aug_comul (x : Iwasawa W Γ) : aug _ Γ (comul W Γ x) = x :=
  RingHom.congr_fun (eq_id (F := (((aug (Iwasawa W Γ) Γ).restrictScalars W).comp (comul W Γ)).toRingHom) (AlgHom.commutes _)
    (by simp [comul_of])) x

theorem comul_push (ι : Γ' →ₜ* Γ) (x : Iwasawa W Γ') :
    comul W Γ (push W ι x) = push _ ι (mapCoeff Γ' (push W ι).toRingHom (comul W Γ' x)) := by
  refine RingHom.congr_fun (ringHom_ext' (F := (comul W Γ).toRingHom.comp (push W ι).toRingHom)
    (F' := (push _ ι).toRingHom.comp ((mapCoeff Γ' (push W ι).toRingHom).comp (comul W Γ').toRingHom)) (maximalIdeal _)
    (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) (by simp [comul_of])) x
  · simp [comul_of, Iwasawa.isUnit_iff]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [Iwasawa.algebraMap_apply (A := Iwasawa W Γ) a, Iwasawa.algebraMap_apply (A := Iwasawa W Γ') a]
    simp

variable (𝔤) in
def taylor : Iwasawa W Γ →+* Iwasawa 𝔤.ResidueField Γ := (mapCoeff Γ (algebraMap _ 𝔤.ResidueField)).comp (comul W Γ).toRingHom

theorem cutsAt_iff : CutsAt 𝔤 X A m R ↔ Cuts (X.map (taylor 𝔤) ⊔ augIdeal _ A) m R := by
  rw [CutsAt, Ideal.map_sup, map_augIdeal, taylor, ← Ideal.map_map]; rfl

theorem taylor_of {a : Γ} (h : of W a - 1 ∈ 𝔤) : taylor 𝔤 (of W a) = of _ a := by
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_one, sub_eq_zero] at h
  simp [taylor, comul_of, h]

theorem charP_at {P : Ideal B} [P.IsPrime] (hp : (p : B) ∈ P) : CharP P.ResidueField p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast _ p).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 hp))

theorem natCast_mem (hp : (maximalIdeal W).map (algebraMap W _) ≤ X) : (p : Iwasawa W Γ) ∈ X := by
  simpa using hp (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p W))

theorem isUnit_taylor (hp : (p : Iwasawa W Γ) ∈ 𝔤) {x : Iwasawa W Γ} (hx : x ∉ 𝔤) : IsUnit (taylor 𝔤 x) := by
  have := charP_at hp
  rw [Iwasawa.isUnit_iff]
  simpa [taylor, aug_comul] using hx

theorem cuts_fibre_field {K L : Type} [Field K] [Field L] [CharP L p] (j : K →+* L) (ι : Γ' →ₜ* Γ) {I : Ideal (Iwasawa K Γ')}
    {J : Ideal (Iwasawa L Γ)} (hI : (I.map (mapCoeff Γ' j)).map (push L ι).toRingHom ≤ J) (h : Cuts I m R)
    (h' : Cuts (J ⊔ augIdeal L (Set.range ι)) m' R') : Cuts J (m + m') (R * R') := by
  have : CharP K p := j.charP j.injective p
  have : IsLocalHom ((push L ι).toRingHom.comp (mapCoeff Γ' j)) := ⟨by simp [Iwasawa.isUnit_iff]⟩
  refine Cuts.fibre ((push L ι).toRingHom.comp (mapCoeff Γ' j)) (by rwa [← Ideal.map_map]) h ?_
  rwa [maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, ← Ideal.map_map, map_augIdeal, map_push_augIdeal,
    Set.image_univ]
end CutAux

theorem CutsAt.of_le [Infinite (ResidueField W)] (h : CutsAt 𝔢 X A m R) (hp : (maximalIdeal W).map (algebraMap W _) ≤ 𝔤)
    (hle : 𝔤 ≤ 𝔢) : CutsAt 𝔤 X A m R := by
  have := charP_at (natCast_mem hp)
  have := charP_at (hle (natCast_mem hp))
  let j : ResidueField W →+* 𝔤.ResidueField := Ideal.Quotient.lift _ ((algebraMap _ 𝔤.ResidueField).comp (algebraMap W (Iwasawa W Γ)))
    fun a ha => Ideal.algebraMap_residueField_eq_zero.2 (hp (Ideal.mem_map_of_mem _ ha))
  have := Infinite.of_injective j j.injective
  obtain ⟨b, hb, H⟩ := Cuts.isOpen (algebraMap _ 𝔢.ResidueField) h
  exact H 𝔤.ResidueField _ fun h0 => hb (Ideal.algebraMap_residueField_eq_zero.2 (hle (Ideal.algebraMap_residueField_eq_zero.1 h0)))

theorem cutsAt_maximal :
    CutsAt (maximalIdeal _) X A m R ↔ Cuts (X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W A) m R := by
  have key (K : Type) [Field K] [CharP K p] (q : Iwasawa W Γ →+* K) (hq : Function.Surjective q) (h0 : ∀ x ∈ maximalIdeal _, q x = 0) :
      Cuts ((X.map (comul W Γ).toRingHom ⊔ augIdeal _ A).map (mapCoeff Γ q)) m R ↔
        Cuts (X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W A) m R := by
    obtain ⟨j, hj⟩ : ∃ j : W →+* K, ∀ x, q x = j (aug W Γ x) := ⟨q.comp (algebraMap W _), fun x => by
      rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub]; exact h0 _ (by simp [Iwasawa.isUnit_iff])⟩
    have hs : Function.Surjective j := hq.forall.2 fun x => ⟨_, (hj x).symm⟩
    have e : mapCoeff Γ j = (mapCoeff Γ q).comp (comul W Γ).toRingHom := by
      refine ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (by simp [Iwasawa.isUnit_iff]) (fun a => ?_) (by simp [comul_of, hj])
      simp [Iwasawa.algebraMap_apply (A := Iwasawa W Γ) a, hj]
    rw [Ideal.map_sup, map_augIdeal, Ideal.map_map, ← e, ← map_augIdeal j, ← Ideal.map_sup, cuts_map_iff _ (mapCoeff_surjective hs),
      ker_mapCoeff _ (IsNoetherian.noetherian _), ker_eq_maximalIdeal j hs, sup_right_comm]
  have := charP_at (PComplete.mem_maximalIdeal p (Iwasawa W Γ))
  exact key (maximalIdeal (Iwasawa W Γ)).ResidueField _ (Ideal.algebraMap_residueField_surjective _) fun _ => Ideal.algebraMap_residueField_eq_zero.2

theorem CutsAt.mono (h : CutsAt 𝔤 X A m R) (hp : (p : Iwasawa W Γ) ∈ 𝔤) (hX : ∀ x ∈ X, MemAt 𝔤 X₁ x) (hA : A ⊆ A₁) :
    CutsAt 𝔤 X₁ A₁ m R := by
  rw [cutsAt_iff] at h ⊢
  refine h.of_le (sup_le_sup (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.span_mono (Set.image_mono hA)))
  obtain ⟨s, hs, h⟩ := hX x hx
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (isUnit_taylor hp hs), ← map_mul]
  exact Ideal.mem_map_of_mem _ h

theorem CutsAt.drop {a : Γ} (ha : a ∈ A) (ha' : of W a - 1 ∈ 𝔤) (h : CutsAt 𝔤 (X ⊔ Ideal.span {of W a - 1}) A m R) : CutsAt 𝔤 X A m R := by
  rw [cutsAt_iff] at h ⊢
  rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_sub, map_one, taylor_of ha', sup_assoc,
    sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 (of_sub_one_mem_augIdeal ha))] at h

theorem CutsAt.fibre (ι : Γ' →ₜ* Γ) {X' : Ideal (Iwasawa W Γ')} {A' : Set Γ'} (hp : (p : Iwasawa W Γ) ∈ 𝔢) (hA : ι '' A' ⊆ A)
    (hX : X'.map (push W ι) ≤ X) (h : CutsAt (𝔢.comap (push W ι)) X' A' m R) (h' : CutsAt 𝔢 X (A ∪ Set.range ι) m' R') :
    CutsAt 𝔢 X A (m + m') (R * R') := by
  have := charP_at hp
  rw [cutsAt_iff] at h h' ⊢
  obtain ⟨j, hj⟩ : ∃ j : (𝔢.comap (push W ι)).ResidueField →+* 𝔢.ResidueField,
      j.comp (algebraMap _ _) = (algebraMap _ 𝔢.ResidueField).comp (push W ι).toRingHom :=
    ⟨Ideal.ResidueField.map _ 𝔢 (push W ι).toRingHom rfl, RingHom.ext (Ideal.ResidueField.map_algebraMap _ _ _ _)⟩
  refine cuts_fibre_field j ι ?_ h ?_
  · rw [Ideal.map_sup, Ideal.map_sup, map_augIdeal, map_push_augIdeal, Ideal.map_map, Ideal.map_map]
    have e : ((push 𝔢.ResidueField ι).toRingHom.comp (mapCoeff Γ' j)).comp (taylor (𝔢.comap (push W ι))) =
        (taylor 𝔢).comp (push W ι).toRingHom := RingHom.ext fun x => by
      simp only [taylor, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comul_push, push_mapCoeff, mapCoeff_mapCoeff, hj]
    rw [e, ← Ideal.map_map]
    exact sup_le_sup (Ideal.map_mono hX) (Ideal.span_mono (Set.image_mono hA))
  · rwa [augIdeal, Set.image_union, Ideal.span_union, ← sup_assoc] at h'

theorem CutsAt.step [Infinite (ResidueField W)] (ι : Γ' →ₜ* Γ) {X' : Ideal (Iwasawa W Γ')} {A' : Set Γ'} {a a₀ : Γ} {γ : Iwasawa W Γ}
    (hp : (maximalIdeal W).map (algebraMap W _) ≤ 𝔤) (hle : 𝔤 ≤ 𝔢) (h₀ : a₀ ∈ A) (ha : a ∈ A) (hA : ι '' A' ⊆ A)
    (ht : of W a₀ - 1 ∈ 𝔢) (ht' : of W a₀ - 1 ∉ 𝔤) (ha' : of W a - 1 ∈ 𝔤) (hγ : of W a - 1 - (of W a₀ - 1) * γ ∈ X)
    (hX : X'.map (push W ι) ≤ X ⊔ Ideal.span {of W a₀ - 1}) (hbase : CutsAt (𝔢.comap (push W ι)) X' A' m R)
    (exists_place_above₆ : Cuts (X ⊔ Ideal.span {γ} ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (A ∪ Set.range ι)) m' R') :
    CutsAt 𝔤 X A (m + m') (R * R') := by
  have hp' := natCast_mem hp
  have h1 : CutsAt 𝔢 _ _ m' R' := (cutsAt_maximal.2 exists_place_above₆).of_le (hp.trans hle) (le_maximalIdeal Ideal.IsPrime.ne_top')
  have h2 : CutsAt 𝔢 (X ⊔ Ideal.span {γ}) A (m + m') (R * R') := CutsAt.drop h₀ ht <|
    CutsAt.fibre ι (hle hp') hA (hX.trans (sup_le_sup_right le_sup_left _)) hbase <|
      h1.mono (hle hp') (fun x hx => ⟨1, 𝔢.primeCompl.one_mem, Ideal.mem_sup_left (by rwa [one_mul])⟩) le_rfl
  refine CutsAt.drop ha ha' ((h2.of_le hp hle).mono hp' (fun x hx => ⟨_, ht', ?_⟩) le_rfl)
  rw [sup_comm, Ideal.mem_span_singleton_sup] at hx ⊢
  obtain ⟨c, d, hd, rfl⟩ := hx
  exact ⟨c, _, sub_mem (X.mul_mem_left (of W a₀ - 1) hd) (X.mul_mem_left c hγ), by ring⟩

theorem surjective_of_embed (ι : Γ' →ₜ* Γ)
    (h : maximalIdeal _ ≤ X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι)) (f : Iwasawa W Γ) :
    ∃ f', f - push W ι f' ∈ X := by
  rw [sup_assoc, ← map_push_maximal] at h
  let F := (Ideal.Quotient.mk X).comp (push W ι).toRingHom
  have : IsHausdorff ((maximalIdeal _).map F) (Iwasawa W Γ ⧸ X) := by
    rw [← Ideal.map_map]
    refine (IsHausdorff.map_algebraMap_iff (S := Iwasawa W Γ ⧸ X)).2 (IsHausdorff.of_isLocalRing _ _ ?_)
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.map_le_iff_le_comap.2 fun x => by simp)
  have hs : Function.Surjective F := surjective_of_mk_map_comp_surjective (I := maximalIdeal _) F <|
    Ideal.Quotient.mk_surjective.forall.2 <| Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨algebraMap W _ (aug W Γ x), by
      rw [RingHom.comp_apply, Ideal.Quotient.eq, ← Ideal.map_map, RingHom.comp_apply, ← map_sub, Ideal.mem_quotient_iff_mem_sup, sup_comm]
      exact h (by simp [Iwasawa.isUnit_iff])⟩
  exact (hs (Ideal.Quotient.mk X f)).imp fun _ h => Ideal.Quotient.eq.1 h.symm

theorem le_span_of_two (ι : Γ' →ₜ* Γ) (ι' : Γ'' →ₜ* Γ) (hΓ : ∀ g, ∃ a b, g = ι a * ι' b)
    (h : maximalIdeal _ ≤ X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι ∩ Set.range ι')) :
    X ≤ Ideal.span ((X : Set _) ∩ (Set.range (push W ι) ∪ Set.range (push W ι'))) := by
  set Y := Ideal.span ((X : Set _) ∩ (Set.range (push W ι) ∪ Set.range (push W ι')))
  by_cases hX : X = ⊤
  · exact le_top.trans ((Ideal.eq_top_iff_one Y).2 (Ideal.subset_span ⟨by simp [hX], .inl ⟨1, map_one _⟩⟩)).ge
  let P : Subgroup (Γ' × Γ'') := (ι.toMonoidHom.comp (.fst _ _)).eqLocus (ι'.toMonoidHom.comp (.snd _ _))
  have : IsFiniteZpModule p P := .subgroup P (isClosed_eq (ι.continuous.comp continuous_fst) (ι'.continuous.comp continuous_snd))
  let i : P →ₜ* Γ' × Γ'' := ⟨P.subtype, continuous_subtype_val⟩
  let j := ι.comp ((ContinuousMonoidHom.fst _ _).comp i)
  have hj : j = ι'.comp ((ContinuousMonoidHom.snd _ _).comp i) := ContinuousMonoidHom.ext fun x => x.2
  have r1 (f) : push W j f ∈ (push W ι).range := ⟨_, push_push _ _ f⟩
  have r2 (f) : push W j f ∈ (push W ι').range := by rw [hj]; exact ⟨_, push_push _ _ f⟩
  have hs := surjective_of_embed (X := X) j (h.trans (sup_le_sup_left (Ideal.span_mono (Set.image_mono
    (by rintro g ⟨⟨a, ha⟩, b, hb⟩; exact ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩))) _))
  have key (x : Iwasawa W Γ) (hx : x ∈ maximalIdeal _) (hr : x ∈ (push W ι).range ∨ x ∈ (push W ι').range) :
      x ∈ Y ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range j) := by
    obtain ⟨f, hf⟩ := hs x
    rw [sup_assoc, ← map_push_maximal]
    refine Submodule.mem_sup.2 ⟨_, Ideal.subset_span ⟨hf, hr.imp (sub_mem · (r1 f)) (sub_mem · (r2 f))⟩, _,
      Ideal.mem_map_of_mem _ (x := f) ?_, sub_add_cancel _ _⟩
    simpa using sub_mem hx (le_maximalIdeal hX hf)
  intro x hx
  obtain ⟨f, hf⟩ := surjective_of_embed (X := Y) j (by
    rw [maximalIdeal_eq]
    refine sup_le (le_sup_right.trans le_sup_left) (augIdeal_le.2 fun g _ => ?_)
    obtain ⟨a, b, rfl⟩ := hΓ g
    convert add_mem (key _ (of_sub_one_mem (ι a)) (.inl ⟨of W a - 1, by simp⟩))
      (Ideal.mul_mem_left _ (of W (ι a)) (key _ (of_sub_one_mem (ι' b)) (.inr ⟨of W b - 1, by simp⟩))) using 1
    rw [map_mul]; ring) x
  have hY : Y ≤ X := Ideal.span_le.2 Set.inter_subset_left
  rw [← sub_add_cancel x (push W j f)]
  exact add_mem hf (Ideal.subset_span ⟨by simpa using sub_mem hx (hY hf), .inl (r1 f)⟩)

end ArtinAllFields.BaseChange₃
