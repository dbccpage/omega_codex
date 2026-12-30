import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
set_option autoImplicit false
open CategoryTheory
open HomologicalComplex (homologyMap)
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {P Q X Y : CochainComplex (ModuleCat.{0} R) ℕ}

theorem pw_comp_comm_of_comm₂ {e o : X ⟶ X} (h : e ≫ o = o ≫ e) : ∀ r, pw e r ≫ o = o ≫ pw e r
  | 0 => by simp [pw]
  | r + 1 => by rw [pw, Category.assoc, h, ← Category.assoc, pw_comp_comm_of_comm₂ h r, Category.assoc]

theorem inv_of_bij {m : ℕ} (hP : Nice P m) (a : P ⟶ P) (ha : ∀ i, Function.Bijective (homologyMap a i).hom) :
    ∃ b : P ⟶ P, Hq (b ≫ a) (𝟙 P) ∧ Hq (a ≫ b) (𝟙 P) := by
  have left : ∀ a : P ⟶ P, (∀ i, Function.Bijective (homologyMap a i).hom) →
      ∃ b : P ⟶ P, Hq (b ≫ a) (𝟙 P) ∧ ∀ i, Function.Bijective (homologyMap b i).hom := by
    intro a ha
    obtain ⟨b, r, hb⟩ := exists_lift (m := m) (a := 𝟙 P) (e := 𝟙 P) (f := a) (by simpa using Hq.rfl' a)
      (injectiveOnCohomology_of_injective fun i => (ha i).1)
      (cohomologyImageContained_of_range_le fun i _ => by rw [LinearMap.range_eq_top.2 (ha i).2]; exact le_top) hP.1 hP.2 (𝟙 P)
    rw [iterate_id_hom_eq_id, Category.comp_id] at hb
    refine ⟨b, hb.symm, fun i => ?_⟩
    have h := hb.homology i
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id, ModuleCat.hom_comp] at h
    have hid : (homologyMap a i).hom ∘ₗ (homologyMap b i).hom = LinearMap.id := h.symm
    have hinj : Function.Injective (homologyMap b i).hom := fun x y hxy => by
      have := congrArg (homologyMap a i).hom hxy
      simpa [← LinearMap.comp_apply, hid] using this
    refine ⟨hinj, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (ha i).2 y
    refine ⟨(homologyMap a i).hom ((homologyMap a i).hom x), ?_⟩
    apply (ha i).1
    rw [← LinearMap.comp_apply, hid, LinearMap.id_apply]
  obtain ⟨b, hb, hbb⟩ := left a ha
  obtain ⟨c, hc, -⟩ := left b hbb
  have h1 : Hq c a := by
    have h2 : Hq (c ≫ b ≫ a) c := by simpa using hb.whiskerL c
    have h3 : Hq (c ≫ b ≫ a) a := by simpa using hc.whiskerR a
    exact h2.symm.trans h3
  exact ⟨b, hb, (h1.whiskerR b).symm.trans hc⟩


section core
variable {Pn P0 Xn X0 : CochainComplex (ModuleCat.{0} R) ℕ} {fn : Pn ⟶ Xn} {f0 : P0 ⟶ X0}
  {en : Xn ⟶ Xn} {e0 : X0 ⟶ X0} {m : ℕ}

theorem lifts (hn : Eff fn en m) (h0 : Eff f0 e0 m) (res : X0 ⟶ Xn) (cor : Xn ⟶ X0) :
    ∃ (ι : Pn ⟶ P0) (π : P0 ⟶ Pn) (r s : ℕ), Hq ((fn ≫ cor) ≫ pw e0 r) (ι ≫ f0) ∧
      Hq ((f0 ≫ res) ≫ pw en (s + 1)) (π ≫ fn) := by
  obtain ⟨hP0, hinj0, himg0, a0, -, ha0, -, -⟩ := h0
  obtain ⟨hPn, hinjn, himgn, an, -, han, -, -⟩ := hn
  obtain ⟨ι, r, hι⟩ := exists_lift ha0 hinj0 himg0 hPn.1 hPn.2 (fn ≫ cor)
  obtain ⟨π, s, hπ⟩ := exists_lift han hinjn himgn hP0.1 hP0.2 (f0 ≫ res)
  refine ⟨ι, π ≫ an, r, s, hι, ?_⟩
  have e1 : Hq (((f0 ≫ res) ≫ pw en s) ≫ en) ((π ≫ fn) ≫ en) := hπ.whiskerR en
  have e2 : Hq ((π ≫ fn) ≫ en) ((π ≫ an) ≫ fn) := by simpa using (han.whiskerL π).symm
  simpa [pw] using e1.trans e2

theorem core (hn : Eff fn en m) (h0 : Eff f0 e0 m) (res : X0 ⟶ Xn) (cor : Xn ⟶ X0)
    (hbij : ∀ (g : Pn ⟶ Pn) (r s : ℕ), Hq (g ≫ fn) (fn ≫ cor ≫ pw e0 r ≫ res ≫ pw en (s + 1)) →
      ∀ i, Function.Bijective (homologyMap g i).hom)
    {Ω : Type} (oPn : Ω → (Pn ⟶ Pn)) (oP0 : Ω → (P0 ⟶ P0)) (oXn : Ω → (Xn ⟶ Xn)) (oX0 : Ω → (X0 ⟶ X0))
    (hPn : ∀ ω, Hq (oPn ω ≫ fn) (fn ≫ oXn ω)) (hP0 : ∀ ω, Hq (oP0 ω ≫ f0) (f0 ≫ oX0 ω))
    (hres : ∀ ω, Hq (res ≫ oXn ω) (oX0 ω ≫ res)) (hcor : ∀ ω, Hq (cor ≫ oX0 ω) (oXn ω ≫ cor))
    (hen : ∀ ω, en ≫ oXn ω = oXn ω ≫ en) (he0 : ∀ ω, e0 ≫ oX0 ω = oX0 ω ≫ e0) :
    ∃ (ι : Pn ⟶ P0) (π : P0 ⟶ Pn), Hq (ι ≫ π) (𝟙 _) ∧
      ∀ ω, Hq (oPn ω ≫ ι) (ι ≫ oP0 ω) ∧ Hq (π ≫ oPn ω) (oP0 ω ≫ π) := by
  obtain ⟨ι, π, r, s, hι, hπ⟩ := lifts hn h0 res cor
  have cι : ∀ ω, Hq (oPn ω ≫ ι) (ι ≫ oP0 ω) := fun ω => by
    refine h0.unique hn.1 ?_
    have e1 : Hq ((oPn ω ≫ ι) ≫ f0) (oPn ω ≫ (fn ≫ cor) ≫ pw e0 r) := by
      simpa using (hι.whiskerL (oPn ω)).symm
    have e2 : Hq (oPn ω ≫ (fn ≫ cor) ≫ pw e0 r) (fn ≫ oXn ω ≫ cor ≫ pw e0 r) := by
      simpa using (hPn ω).whiskerR (cor ≫ pw e0 r)
    have e3 : Hq (fn ≫ oXn ω ≫ cor ≫ pw e0 r) (fn ≫ cor ≫ oX0 ω ≫ pw e0 r) := by
      simpa using (((hcor ω).symm.whiskerL fn).whiskerR (pw e0 r))
    have e4 : fn ≫ cor ≫ oX0 ω ≫ pw e0 r = ((fn ≫ cor) ≫ pw e0 r) ≫ oX0 ω := by
      rw [← pw_comp_comm_of_comm₂ (he0 ω) r]; simp
    have e5 : Hq (((fn ≫ cor) ≫ pw e0 r) ≫ oX0 ω) ((ι ≫ f0) ≫ oX0 ω) := hι.whiskerR (oX0 ω)
    have e6 : Hq ((ι ≫ f0) ≫ oX0 ω) ((ι ≫ oP0 ω) ≫ f0) := by
      simpa using ((hP0 ω).symm.whiskerL ι)
    exact ((e1.trans e2).trans (e4 ▸ e3)).trans (e5.trans e6)
  have cπ : ∀ ω, Hq (π ≫ oPn ω) (oP0 ω ≫ π) := fun ω => by
    refine hn.unique h0.1 ?_
    have e1 : Hq ((π ≫ oPn ω) ≫ fn) ((π ≫ fn) ≫ oXn ω) := by simpa using (hPn ω).whiskerL π
    have e2 : Hq ((π ≫ fn) ≫ oXn ω) (((f0 ≫ res) ≫ pw en (s + 1)) ≫ oXn ω) := hπ.symm.whiskerR (oXn ω)
    have e3 : ((f0 ≫ res) ≫ pw en (s + 1)) ≫ oXn ω = f0 ≫ res ≫ oXn ω ≫ pw en (s + 1) := by
      rw [Category.assoc, pw_comp_comm_of_comm₂ (hen ω) (s + 1)]; simp
    have e4 : Hq (f0 ≫ res ≫ oXn ω ≫ pw en (s + 1)) (f0 ≫ oX0 ω ≫ res ≫ pw en (s + 1)) := by
      simpa using (((hres ω).whiskerL f0).whiskerR (pw en (s + 1)))
    have e5 : Hq (f0 ≫ oX0 ω ≫ res ≫ pw en (s + 1)) (oP0 ω ≫ f0 ≫ res ≫ pw en (s + 1)) := by
      simpa using ((hP0 ω).symm.whiskerR (res ≫ pw en (s + 1)))
    have e6 : Hq (oP0 ω ≫ f0 ≫ res ≫ pw en (s + 1)) ((oP0 ω ≫ π) ≫ fn) := by
      simpa using hπ.whiskerL (oP0 ω)
    exact (e1.trans e2).trans ((e3 ▸ e4).trans (e5.trans e6))
  have hg : Hq ((ι ≫ π) ≫ fn) (fn ≫ cor ≫ pw e0 r ≫ res ≫ pw en (s + 1)) := by
    have e1 : Hq ((ι ≫ π) ≫ fn) (ι ≫ (f0 ≫ res) ≫ pw en (s + 1)) := by simpa using (hπ.whiskerL ι).symm
    have e2 : Hq (ι ≫ (f0 ≫ res) ≫ pw en (s + 1)) (((fn ≫ cor) ≫ pw e0 r) ≫ res ≫ pw en (s + 1)) := by
      simpa using hι.symm.whiskerR (res ≫ pw en (s + 1))
    simpa using e1.trans e2
  obtain ⟨b, hb, hb'⟩ := inv_of_bij hn.1 (ι ≫ π) (hbij _ r s hg)
  refine ⟨ι, π ≫ b, by simpa using hb', fun ω => ⟨cι ω, ?_⟩⟩
  have ca : Hq ((ι ≫ π) ≫ oPn ω) (oPn ω ≫ ι ≫ π) := by
    have e1 : Hq ((ι ≫ π) ≫ oPn ω) (ι ≫ oP0 ω ≫ π) := by simpa using (cπ ω).whiskerL ι
    have e2 : Hq (ι ≫ oP0 ω ≫ π) ((oPn ω ≫ ι) ≫ π) := by simpa using (cι ω).symm.whiskerR π
    simpa using e1.trans e2
  have cb : Hq (b ≫ oPn ω) (oPn ω ≫ b) := by
    have e1 : Hq (b ≫ oPn ω) (b ≫ oPn ω ≫ (ι ≫ π) ≫ b) := by
      simpa using (hb'.whiskerL (b ≫ oPn ω)).symm
    have e2 : Hq (b ≫ oPn ω ≫ (ι ≫ π) ≫ b) (b ≫ (ι ≫ π) ≫ oPn ω ≫ b) := by
      simpa using ((ca.symm.whiskerL b).whiskerR b)
    have e3 : Hq (b ≫ (ι ≫ π) ≫ oPn ω ≫ b) (oPn ω ≫ b) := by
      simpa using (hb.whiskerR (oPn ω ≫ b))
    exact (e1.trans e2).trans e3
  have e1 : Hq ((π ≫ b) ≫ oPn ω) (π ≫ oPn ω ≫ b) := by simpa using cb.whiskerL π
  have e2 : Hq (π ≫ oPn ω ≫ b) (oP0 ω ≫ π ≫ b) := by simpa using (cπ ω).whiskerR b
  exact e1.trans e2
end core
end ArtinGaloisProofs.ResCorHomologicalComparison
