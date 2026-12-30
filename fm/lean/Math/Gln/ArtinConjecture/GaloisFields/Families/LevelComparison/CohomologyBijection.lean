import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixRetraction
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap cyclesMap)
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting

section cls
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem cls_eq_iff (i : ℕ) (c c' : X.cycles i) : (X.homologyπ i).hom c = (X.homologyπ i).hom c' ↔
    ∃ b, (X.iCycles i).hom c = (X.iCycles i).hom c' + dd X (i - 1) i b := by
  rw [← sub_eq_zero, ← map_sub, class_zero]
  constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, ?_⟩
  · rw [map_sub] at hb; rw [hb]; abel
  · rw [map_sub, hb]; abel

theorem cls_range_iff (u : X ⟶ X) (k i : ℕ) (c : X.cycles i) :
    (X.homologyπ i).hom c ∈ LinearMap.range (hm (pw u k) i) ↔
      ∃ v b, dd X i (i + 1) v = 0 ∧ (X.iCycles i).hom c = ev (pw u k) i v + dd X (i - 1) i b := by
  constructor
  · rintro ⟨η, hη⟩
    obtain ⟨c'', rfl⟩ := class_surj X i η
    rw [hm, (class_map (pw u k) i c'').1] at hη
    obtain ⟨b, hb⟩ := (cls_eq_iff i _ _).1 hη.symm
    exact ⟨_, b, iCycles_cyc X i c'', by rw [hb, (class_map (pw u k) i c'').2]⟩
  · rintro ⟨v, b, hv, hc⟩
    obtain ⟨c'', hc''⟩ := exists_cycle X i v hv
    refine ⟨(X.homologyπ i).hom c'', ?_⟩
    rw [hm, (class_map (pw u k) i c'').1]
    refine (cls_eq_iff i _ _).2 ⟨-b, ?_⟩
    rw [(class_map (pw u k) i c'').2, hc'', hc, map_neg]; abel

theorem cls_fix_iff (e : X ⟶ X) (i : ℕ) (c : X.cycles i) :
    hm e i ((X.homologyπ i).hom c) = (X.homologyπ i).hom c ↔
      ∃ b, ev e i ((X.iCycles i).hom c) = (X.iCycles i).hom c + dd X (i - 1) i b := by
  rw [hm, (class_map e i c).1, cls_eq_iff, (class_map e i c).2]

theorem hm_pw_apply_of_fixed (e : X ⟶ X) (i : ℕ) (η : X.homology i) (h : hm e i η = η) : ∀ r, hm (pw e r) i η = η
  | 0 => by rw [hm_pw_eq_pow, pow_zero]; rfl
  | r + 1 => by rw [hm_pw_eq_pow, pow_succ, Module.End.mul_apply, h, ← hm_pw_eq_pow, hm_pw_apply_of_fixed e i η h r]
end cls

theorem restrictScalars_map_compPow {S R : Type} [CommRing S] [CommRing R] (φ : S →+* R) {X : CochainComplex (ModuleCat.{0} R) ℕ}
    (u : X ⟶ X) : ∀ k, (rsC φ).map (pw u k) = pw ((rsC φ).map u) k
  | 0 => CategoryTheory.Functor.map_id _ _
  | k + 1 => by rw [pw, pw, CategoryTheory.Functor.map_comp, restrictScalars_map_compPow φ u k]


theorem homologyMap_bijective_of {S R : Type} [CommRing S] [CommRing R] (φ : S →+* R) {m : ℕ}
    {Pn Xn : CochainComplex (ModuleCat.{0} S) ℕ} {P0 X0 : CochainComplex (ModuleCat.{0} R) ℕ}
    (fn : Pn ⟶ Xn) (hinj : ∀ i, Function.Injective (homologyMap fn i).hom) (hPn : Nice Pn m)
    (f0 : P0 ⟶ X0) (e0 : X0 ⟶ X0)
    (hfix0 : ∀ i, i ≤ m → ∀ x ∈ LinearMap.range (homologyMap f0 i).hom, hm e0 i x = x)
    {ι0 : Type} (U0 : ι0 → (X0 ⟶ X0)) (Un : ι0 → (Xn ⟶ Xn))
    (hP3 : ∀ i, (⨅ j, fittingInvertiblePart (hm (U0 j) i)) ≤ LinearMap.range (homologyMap f0 i).hom)
    (res : (rsC φ).obj X0 ⟶ Xn) (cor : Xn ⟶ (rsC φ).obj X0)
    (hUcor : ∀ j, Hq (Un j ≫ cor) (cor ≫ (rsC φ).map (U0 j)))
    (hPn3 : ∀ i, LinearMap.range (homologyMap fn i).hom ≤ ⨅ j, fittingInvertiblePart (hm (Un j) i))
    (Υ : Xn ⟶ Xn) (hΥ : Hq (cor ≫ res) Υ) (en : Xn ⟶ Xn) (s : ℕ)
    (hE : ∀ i, i ≤ m → ∀ y ∈ LinearMap.range (homologyMap fn i).hom, hm (pw en s) i (hm Υ i y) = y)
    (g : Pn ⟶ Pn) (r : ℕ) (hg : Hq (g ≫ fn) (fn ≫ cor ≫ pw ((rsC φ).map e0) r ≫ res ≫ pw en s)) :
    ∀ i, Function.Bijective (homologyMap g i).hom := by
  intro i
  rcases Nat.lt_or_ge m i with hi | hi
  · have hsub : Subsingleton (Pn.homology i) := ⟨fun a b => by
      obtain ⟨c, rfl⟩ := class_surj Pn i a
      obtain ⟨c', rfl⟩ := class_surj Pn i b
      have h1 : c = 0 := iCycles_inj Pn i (by rw [map_zero]; exact hPn.2 i hi _)
      have h2 : c' = 0 := iCycles_inj Pn i (by rw [map_zero]; exact hPn.2 i hi _)
      rw [h1, h2]⟩
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
  suffices hid : ∀ η, (homologyMap g i).hom η = η by
    exact ⟨fun a b h => by rwa [hid, hid] at h, fun b => ⟨b, hid b⟩⟩
  intro η
  refine hinj i ?_
  have hH := congrArg (fun u => u η) (hg.homology i)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hH
  rw [hH]
  set y := (homologyMap fn i).hom η with hy
  have hyr : y ∈ LinearMap.range (homologyMap fn i).hom := ⟨η, rfl⟩
  have hY : (homologyMap (pw ((rsC φ).map e0) r) i).hom ((homologyMap cor i).hom y) = (homologyMap cor i).hom y := by
    obtain ⟨c, hc⟩ := class_surj ((rsC φ).obj X0) i ((homologyMap cor i).hom y)
    obtain ⟨c0, hc0⟩ := exists_cycle X0 i ((((rsC φ).obj X0).iCycles i).hom c) (iCycles_cyc _ i c)
    have hU : ∀ j k, (X0.homologyπ i).hom c0 ∈ LinearMap.range (hm (pw (U0 j) k) i) := by
      intro j k
      have h1 : (((rsC φ).obj X0).homologyπ i).hom c ∈ LinearMap.range (hm (pw ((rsC φ).map (U0 j)) k) i) := by
        have hyU : y ∈ LinearMap.range ((hm (Un j) i) ^ k) := by
          have := (Submodule.mem_iInf _).1 (hPn3 i hyr) j
          exact (Submodule.mem_iInf _).1 this k
        obtain ⟨v, hv⟩ := hyU
        refine ⟨(homologyMap cor i).hom v, ?_⟩
        rw [hc, ← hv, ← hm_pw_eq_pow]
        have := (elementwiseHomotopic_pow_comm (hUcor j) k).homology i
        simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp] at this
        exact (LinearMap.congr_fun this v).symm
      obtain ⟨v, b, hv, he⟩ := (cls_range_iff _ k i c).1 h1
      refine (cls_range_iff (U0 j) k i c0).2 ⟨v, b, hv, ?_⟩
      rw [hc0, he, ← restrictScalars_map_compPow]
      rfl
    have hin : (X0.homologyπ i).hom c0 ∈ LinearMap.range (homologyMap f0 i).hom := by
      refine hP3 i ((Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).2 fun k => ?_)
      have := hU j k
      rwa [hm_pw_eq_pow] at this
    have hfx := hm_pw_apply_of_fixed e0 i _ (hfix0 i hi _ hin) r
    obtain ⟨b, hb⟩ := (cls_fix_iff (pw e0 r) i c0).1 hfx
    rw [← hc]
    refine (cls_fix_iff _ i c).2 ⟨b, ?_⟩
    rw [← restrictScalars_map_compPow]
    have e1 : ev ((rsC φ).map (pw e0 r)) i ((((rsC φ).obj X0).iCycles i).hom c) =
        ev (pw e0 r) i ((X0.iCycles i).hom c0) := by rw [hc0]; rfl
    rw [e1, hb, hc0]
    rfl
  have e : (homologyMap res i).hom ((homologyMap cor i).hom y) = hm Υ i y := by
    have := LinearMap.congr_fun (hΥ.homology i) y
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  rw [hY, e]
  exact hE i hi y hyr
end ArtinGaloisProofs.ResCorHomologicalComparison
