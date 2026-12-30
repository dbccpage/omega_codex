import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.CohomologyProjection
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap cyclesMap)
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {P Q X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem Hq.homology {φ ψ : P ⟶ Q} (h : Hq φ ψ) (i : ℕ) : (homologyMap φ i).hom = (homologyMap ψ i).hom := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨c, rfl⟩ := class_surj P i η
  rw [(class_map φ i c).1, (class_map ψ i c).1, ← sub_eq_zero, ← map_sub, class_zero]
  obtain ⟨k, hk⟩ := h
  refine ⟨k i ((P.iCycles i).hom c), ?_⟩
  rw [map_sub, (class_map φ i c).2, (class_map ψ i c).2, hk, iCycles_cyc, map_zero, add_zero]

theorem Hq.sub' {φ ψ φ' ψ' : P ⟶ Q} : Hq φ ψ → Hq φ' ψ' → Hq (φ - φ') (ψ - ψ') := by
  rintro ⟨h, e⟩ ⟨k, e'⟩
  refine ⟨fun j => h j - k j, fun j x => ?_⟩
  have h1 : ev (φ - φ') j x = ev φ j x - ev φ' j x := rfl
  have h2 : ev (ψ - ψ') j x = ev ψ j x - ev ψ' j x := rfl
  have h3 : ∀ w, nx (fun j => h j - k j) j w = nx h j w - nx k j w := fun w => rfl
  rw [h1, h2, h3, LinearMap.sub_apply, map_sub]
  linear_combination (norm := abel) e j x - e' j x

theorem Hq.smul' {φ ψ : P ⟶ Q} (r : R) : Hq φ ψ → Hq (r • φ) (r • ψ) := by
  rintro ⟨h, e⟩
  refine ⟨fun j => r • h j, fun j x => ?_⟩
  have h1 : ∀ χ : P ⟶ Q, ev (r • χ) j x = r • ev χ j x := fun χ => rfl
  have h3 : ∀ w, nx (fun j => r • h j) j w = r • nx h j w := fun w => rfl
  rw [h1, h1, h3, LinearMap.smul_apply, map_smul, ← smul_sub, e, smul_add]

def Lifts (f : P ⟶ X) (e : X ⟶ X) : Prop := ∃ a : P ⟶ P, Hq (a ≫ f) (f ≫ e)

theorem Lifts.one (f : P ⟶ X) : Lifts f (𝟙 X) := ⟨𝟙 P, by simpa using Hq.rfl' f⟩

theorem Lifts.comp {f : P ⟶ X} {e e' : X ⟶ X} : Lifts f e → Lifts f e' → Lifts f (e ≫ e') := by
  rintro ⟨a, h⟩ ⟨a', h'⟩
  refine ⟨a ≫ a', ?_⟩
  have h1 : Hq ((a ≫ a') ≫ f) ((a ≫ f) ≫ e') := by simpa using h'.whiskerL a
  exact h1.trans (by simpa using h.whiskerR e')

theorem Lifts.sub {f : P ⟶ X} {e e' : X ⟶ X} : Lifts f e → Lifts f e' → Lifts f (e - e') := by
  rintro ⟨a, h⟩ ⟨a', h'⟩
  exact ⟨a - a', by simpa [Preadditive.sub_comp, Preadditive.comp_sub] using h.sub' h'⟩

theorem Lifts.smul {f : P ⟶ X} {e : X ⟶ X} (r : R) : Lifts f e → Lifts f (r • e) := by
  rintro ⟨a, h⟩
  exact ⟨r • a, by simpa [Linear.smul_comp, Linear.comp_smul] using h.smul' r⟩

def Nice (P : CochainComplex (ModuleCat.{0} R) ℕ) (m : ℕ) : Prop :=
  (∀ j, Module.Projective R (P.X j)) ∧ ∀ j, m < j → ∀ x : P.X j, x = 0

theorem iterate_id_hom_eq_id : ∀ r, pw (𝟙 X) r = 𝟙 X
  | 0 => rfl
  | r + 1 => by rw [pw, iterate_id_hom_eq_id r, Category.comp_id]

theorem left_inv {m : ℕ} (hP : Nice P m) (a : P ⟶ P) (ha : ∀ i, (homologyMap a i).hom = LinearMap.id) :
    ∃ b : P ⟶ P, Hq (b ≫ a) (𝟙 P) := by
  obtain ⟨b, r, hb⟩ := exists_lift (m := m) (a := 𝟙 P) (e := 𝟙 P) (f := a) (by simpa using Hq.rfl' a)
    (injectiveOnCohomology_of_injective fun i => by rw [ha i]; exact fun _ _ h => h)
    (cohomologyImageContained_of_range_le fun i _ => by rw [ha i, LinearMap.range_id]; exact le_top) hP.1 hP.2 (𝟙 P)
  rw [iterate_id_hom_eq_id, Category.comp_id] at hb
  exact ⟨b, hb.symm⟩

theorem two_inv {m : ℕ} (hP : Nice P m) (a : P ⟶ P) (ha : ∀ i, (homologyMap a i).hom = LinearMap.id) :
    ∃ b : P ⟶ P, Hq (b ≫ a) (𝟙 P) ∧ Hq (a ≫ b) (𝟙 P) := by
  obtain ⟨b, hb⟩ := left_inv hP a ha
  have hb' : ∀ i, (homologyMap b i).hom = LinearMap.id := fun i => by
    have h := hb.homology i
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id, ModuleCat.hom_comp, ha i,
      LinearMap.id_comp] at h
    exact h
  obtain ⟨c, hc⟩ := left_inv hP b hb'
  have h1 : Hq c a := by
    have h2 : Hq (c ≫ b ≫ a) c := by simpa using hb.whiskerL c
    have h3 : Hq (c ≫ b ≫ a) a := by simpa using hc.whiskerR a
    exact h2.symm.trans h3
  exact ⟨b, hb, (h1.whiskerR b).symm.trans hc⟩

theorem elementwiseHomotopic_pow_comp_pow_id {a b : P ⟶ P} (h : Hq (b ≫ a) (𝟙 P)) : ∀ r, Hq (pw b r ≫ pw a r) (𝟙 P)
  | 0 => by simpa [pw] using Hq.rfl' (𝟙 P)
  | r + 1 => by
      have hc : b ≫ pw b r = pw b r ≫ b := by
        clear h
        induction r with
        | zero => simp [pw]
        | succ r ih => rw [pw, ← Category.assoc, ih]
      have h1 : Hq (pw b (r + 1) ≫ pw a (r + 1)) (b ≫ a) := by
        have := ((elementwiseHomotopic_pow_comp_pow_id h r).whiskerL b).whiskerR a
        simpa [pw, ← hc] using this
      exact h1.trans h

def Eff (f : P ⟶ X) (e : X ⟶ X) (m : ℕ) : Prop :=
  Nice P m ∧ InjectiveOnCohomology f ∧ CohomologyImageContained f e m ∧ ∃ a b : P ⟶ P, Hq (a ≫ f) (f ≫ e) ∧ Hq (b ≫ a) (𝟙 P) ∧ Hq (a ≫ b) (𝟙 P)

theorem eff_of {f : P ⟶ X} {e : X ⟶ X} {m : ℕ} (hP : Nice P m)
    (hinj : ∀ i, Function.Injective (homologyMap f i).hom)
    (hr : ∀ i, i ≤ m → LinearMap.range (hm e i) ≤ LinearMap.range (homologyMap f i).hom)
    (hfix : ∀ i, i ≤ m → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm e i x = x) (he : Lifts f e) : Eff f e m := by
  obtain ⟨a, ha⟩ := he
  have ha' : ∀ i, (homologyMap a i).hom = LinearMap.id := fun i => by
    refine LinearMap.ext fun x => ?_
    rcases Nat.lt_or_ge m i with hi | hi
    · obtain ⟨c, rfl⟩ := class_surj P i x
      have : c = 0 := iCycles_inj P i (by rw [map_zero]; exact hP.2 i hi _)
      simp [this]
    · refine hinj i ?_
      have h := ha.homology i
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
        ModuleCat.hom_comp] at h
      exact (LinearMap.congr_fun h x).trans (hfix i hi _ (LinearMap.mem_range_self _ x))
  obtain ⟨b, hb, hb'⟩ := two_inv hP a ha'
  exact ⟨hP, injectiveOnCohomology_of_injective hinj, cohomologyImageContained_of_range_le hr, a, b, ha, hb, hb'⟩

theorem Eff.lift {f : P ⟶ X} {f' : Q ⟶ X} {e : X ⟶ X} {m : ℕ} (hf : Eff f e m) (hf' : Eff f' e m) :
    ∃ g : Q ⟶ P, Hq f' (g ≫ f) := by
  obtain ⟨-, hinj, himg, a, -, ha, -, -⟩ := hf
  obtain ⟨hQ, -, -, a', b', ha', hb', -⟩ := hf'
  obtain ⟨g, r, hg⟩ := exists_lift ha hinj himg hQ.1 hQ.2 f'
  refine ⟨pw b' r ≫ g, ?_⟩
  have h1 : Hq ((pw b' r ≫ pw a' r) ≫ f') f' := by simpa using (elementwiseHomotopic_pow_comp_pow_id hb' r).whiskerR f'
  have h2 : Hq ((pw b' r ≫ pw a' r) ≫ f') ((pw b' r ≫ g) ≫ f) := by
    simpa using ((elementwiseHomotopic_pow_comm ha' r).trans hg).whiskerL (pw b' r)
  exact h1.symm.trans h2

theorem Eff.unique {f : P ⟶ X} {e : X ⟶ X} {m : ℕ} (hf : Eff f e m) (hQ : Nice Q m) {g g' : Q ⟶ P}
    (h : Hq (g ≫ f) (g' ≫ f)) : Hq g g' := by
  obtain ⟨-, hinj, himg, a, b, ha, -, hb⟩ := hf
  have h0 : Hq ((g - g') ≫ f) 0 := by simpa [Preadditive.sub_comp] using h.sub' (Hq.rfl' (g' ≫ f))
  obtain ⟨r, hr⟩ := unique_lift ha hinj himg hQ.1 hQ.2 (g - g') h0
  have h1 : Hq ((g - g') ≫ pw a r ≫ pw b r) (g - g') := by simpa using (elementwiseHomotopic_pow_comp_pow_id hb r).whiskerL (g - g')
  have h2 : Hq ((g - g') ≫ pw a r ≫ pw b r) 0 := by simpa using hr.whiskerR (pw b r)
  obtain ⟨k, hk⟩ := h1.symm.trans h2
  exact ⟨k, fun j x => by
    rw [← hk j x]
    simp [ev]⟩

theorem compare {f : P ⟶ X} {f' : Q ⟶ X} {e : X ⟶ X} {m : ℕ} (hf : Eff f e m) (hf' : Eff f' e m) {Ω : Type}
    (opP : Ω → (P ⟶ P)) (opQ : Ω → (Q ⟶ Q)) (opX : Ω → (X ⟶ X))
    (hP : ∀ ω, Hq (opP ω ≫ f) (f ≫ opX ω)) (hQ : ∀ ω, Hq (opQ ω ≫ f') (f' ≫ opX ω)) :
    ∃ (g : Q ⟶ P) (g' : P ⟶ Q), Hq (g ≫ g') (𝟙 Q) ∧ Hq (g' ≫ g) (𝟙 P) ∧ ∀ ω, Hq (opQ ω ≫ g) (g ≫ opP ω) := by
  obtain ⟨g, hg⟩ := hf.lift hf'
  obtain ⟨g', hg'⟩ := hf'.lift hf
  refine ⟨g, g', hf'.unique hf'.1 ?_, hf.unique hf.1 ?_, fun ω => hf.unique hf'.1 ?_⟩
  · have h1 : Hq ((g ≫ g') ≫ f') (g ≫ f) := by simpa using (hg'.whiskerL g).symm
    simpa using h1.trans hg.symm
  · have h1 : Hq ((g' ≫ g) ≫ f) (g' ≫ f') := by simpa using (hg.whiskerL g').symm
    simpa using h1.trans hg'.symm
  · have h1 : Hq ((opQ ω ≫ g) ≫ f) (opQ ω ≫ f') := by simpa using (hg.whiskerL (opQ ω)).symm
    have h2 : Hq (f' ≫ opX ω) ((g ≫ f) ≫ opX ω) := hg.whiskerR (opX ω)
    have h3 : Hq ((g ≫ f) ≫ opX ω) ((g ≫ opP ω) ≫ f) := by simpa using ((hP ω).whiskerL g).symm
    exact ((h1.trans (hQ ω)).trans h2).trans h3

end ArtinGaloisProofs.CochainHomotopyLifting
