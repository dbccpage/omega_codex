import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.BlockMinors
namespace ArtinSoluble.R.Divides
open Setting Iwasawa Bundle Layers
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
  {L : D.Layer} {Q : Finset D.Probe} {b : Bool} {U : OpenSubgroup (Cl D.K.toSubgroup S)} {A B O : Type} [CommRing A] [CommRing B] [CommRing O]
namespace Minors

theorem exists_lift {F : SafeModules D A} {Z} (ch : F.family.ChartAt (.id _) L Q Q Z) (hL : L.Safe) (hQ : L.Splits Q) {φ : A →+* O}
    (hφ : Function.Surjective φ) {Y : Matrix Q _ O} (h : ∀ v ∈ F.mod L Q, Y.mulVec (φ ∘ v) = 0) :
    ∃ M : Matrix Q _ A, M.map φ = Y ∧ ∀ v ∈ F.mod L Q, M.mulVec v = 0 := by
  obtain ⟨Y, rfl⟩ : ∃ M : Matrix Q _ A, M.map φ = Y := hφ.comp_left.comp_left Y
  choose w h1 h2 using fun j => ch.surj₀ (Layer.isFn_ofFin (L := L) (Q := Q) (Pi.single j 1))
  let P := Matrix.of fun i j => L.toFin Q (w j) i
  refine ⟨Y - Y * P, ?_, fun v hv => ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, sub_eq_self]
    exact funext₂ fun k j => congrFun (h _ (h1 j).2.1) k
  have : ∑ j, v j • w j = L.ofFin Q v := ch.ext (sum_mem fun j _ => Submodule.smul_mem _ _ (h1 j))
    (F.push_ofFin_mem (.id _) hL hQ hv) fun i g z => by
      simp only [Finset.sum_apply, Pi.smul_apply, h2 _ i g z]
      rcases i with q | q <;> by_cases k : q ∈ Q <;> simp [Layer.ofFin, k, Pi.single_apply]
  have : P.mulVec v = v := .trans (funext fun i => by
    simp [P, Matrix.mulVec, dotProduct, Layer.toFin, mul_comm]) ((congrArg (L.toFin Q) this).trans (Layer.toFin_ofFin v))
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, this, sub_self]

theorem atLayer_mulVec [Algebra A O] (c : O) (x : Q → Q ⊕ Q → D.GK →₀ A) (v k) :
    (atLayer L c x).mulVec v k = c * ∑ i : Q ⊕ Q, Finsupp.linearCombination A (L.ofFin Q v (Sum.map (↑) (↑) i)) (x k i) := by
  have h (i : Q ⊕ Q) : Finsupp.linearCombination A (L.ofFin Q v (Sum.map (↑) (↑) i)) (x k i) =
      ∑ g, (x k i).mapDomain L.toGal g • v (i.map (·, g) (·, g)) := by
    rw [← linearCombination_comp_eq]
    cases i <;> simp [Layer.ofFin]
  simp only [h]
  simp [Matrix.mulVec, dotProduct, atLayer, ofRows, Fintype.sum_prod_type, mul_add, Finset.mul_sum, Algebra.smul_def, mul_assoc]

variable (S b) in
theorem exists_minor (x : Q → Q ⊕ Q → L.Gal → A) (I : Finset Q) : ∃ z : Iwasawa A (Cl D.K.toSubgroup S),
    ∀ U : OpenSubgroup (Cl D.K.toSubgroup S), (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) → proj U z = minor b U (ofRows x) I := by
  choose y hy using fun k i => Finsupp.mapDomain_surjective (f := L.toGal) (fun g => ⟨_, L.toGal_lift g⟩)
    (Finsupp.equivFunOnFinite.symm (x k i))
  exact (exists_measure S b (1 : A) y I).imp fun z h U hU => by simpa [atLayer, hy] using h L U hU

theorem identity [IsDomain B] {r : Reduction A B} {F : SafeModules D (r.O ⊥)} {σ Z} (a : Atlas ⊥ ⊤ Q σ F.family Z)
    (hq : ∀ q ∈ Q, σ.simple q) (hl : ∀ {L : D.Layer}, L.Splits Q → L ∈ Cube.layers ⊤ Q σ.Al)
    (hsp : ∀ {L : D.Layer}, Inside S L → L.Splits Q) (hS : D.IsLarge S) (hc : D.CStable S) {I J} {d e : Iwasawa A (Cl D.K.toSubgroup S)}
    (H : ∀ {L : D.Layer} {V : OpenSubgroup (Cl D.K.toSubgroup S)}, Inside S L → L.Safe → (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ V) →
      ∀ M : Matrix Q _ (r.O ⊥), (∀ v ∈ F.mod L Q, M.mulVec v = 0) →
      proj V (mapCoeff _ (algebraMap A _) d) * minor b V M J = proj V (mapCoeff _ (algebraMap A _) e) * minor b V M I)
    (hL : Inside S L) (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {m} (hm : 0 < m) [Fintype (D.GK ⧸ L.sub)] {x : Q → _}
    (hx : ∀ k, Annihilates (F.family.bundle r.u) L.sub Q m (x k)) :
    algebraMap A _ (r.u ^ m) ∣ proj U d * minor b U (ofRows (L := L) x) J - proj U e * minor b U (ofRows (L := L) x) I := by
  obtain ⟨O, _, _, _, _, _, φ, hs, hφ, hk⟩ := exists_artinian r σ.dvd hm
  have h0 (z : Level A U) (hz : MonoidAlgebra.mapRingHom _ (algebraMap A O) z = 0) : algebraMap A _ (r.u ^ m) ∣ z := by
    have this (g) : r.u ^ m ∣ z.coeff g := by
      rw [← r.pow_dvd_algebraMap_iff' ⊥, ← hk, hφ]
      simpa using congr(($hz).coeff g)
    choose w hw using this
    exact ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm w), .trans (MonoidAlgebra.ext (Finsupp.ext hw)) (Algebra.smul_def _ _)⟩
  have hu : algebraMap A O (r.u ^ m) = 0 := by rw [← hφ, hk, map_pow]
  have hψ (s) (h : s ∈ ((⊥ : PrimeSpectrum B).asIdeal.comap r.π).primeCompl) : IsUnit (algebraMap A O s) :=
    hφ s ▸ (r.isUnit_algebraMap ⊥ h).map φ
  obtain ⟨L', hL', dense⟩ := exists_safe_bound (A := O) (.comp (ZMod.castHom (m := ringChar O) (ringChar.dvd (by
    simpa only [hu, zero_dvd_iff, ← Nat.cast_pow, map_natCast] using map_dvd (algebraMap A O) (pow_dvd_pow_of_dvd σ.dvd m))) O)
    (PadicInt.toZModPow m)) hS hc hS.tame U
  have sp := a.splitOn hq (hl (hsp (hL.inf hL')))
  obtain ⟨s, hs', lift⟩ := exists_lift_row (N := L.sub) sp (fun _ h => h.1) (fun _ h => L.le_Kω h) m
  choose x' h1 h2 using fun k => lift _ (hx k)
  obtain ⟨c, hc⟩ := (hψ s hs').exists_left_inv
  have h3 : (ofRows (L := L) x).map (algebraMap _ O) = atLayer L c x' := by
    have this (k i g) : algebraMap _ O (x k i g) = c * algebraMap _ O ((x' k i).mapDomain ((↑) : D.GK → D.GK ⧸ L.sub) g) := by
      have := map_dvd (algebraMap _ O) (h2 k i g)
      rw [hu, zero_dvd_iff, map_sub, sub_eq_zero] at this
      rw [this, map_mul, ← mul_assoc, hc, one_mul]
    ext k (z | z) <;> exact this _ _ _
  choose z hz using exists_measure S b c x'
  refine h0 _ (.trans ?_ (dense (mapCoeff _ (algebraMap A O) d * z J - mapCoeff _ (algebraMap A O) e * z I) fun M V hle hM hV => ?_))
  · simp only [map_sub, map_mul, map_minor, h3, hz _ L U hU, proj_mapCoeff]
  have hin := hL'.mono hle
  obtain ⟨Y, y1, y2⟩ := exists_lift (a.chart₀ subset_rfl le_top (hsp hin) hM) hM (hsp hin) hs (Y := atLayer M c x')
    fun v hv => funext fun k => by
      have : (F.family.bundle r.u).Mem M.sub Q (M.ofFin Q (φ ∘ v)) :=
        (a.sec_eq hq (hl (hsp hin)) hM φ hφ (m := m) (by rwa [← map_pow])).ge (Submodule.subset_span
          ⟨M.ofFin Q v, F.push_ofFin_mem _ hM (hsp hin) (by convert hv; exact funext fun _ => r.spec_self _), by
            ext (q | q) g <;> by_cases k : q ∈ Q <;> simp [Layer.ofFin, k]⟩)
      rw [atLayer_mulVec, pair_eq_zero sp (.of_algebra O hu hψ) (h1 k) (this.mono le_rfl fun _ h => hle h.2), mul_zero]
      rfl
  have := congrArg (MonoidAlgebra.mapRingHom _ φ) (H hin hM hV Y y2)
  simp only [map_mul, map_minor, y1, ← proj_mapCoeff, mapCoeff_mapCoeff, show φ.comp (algebraMap A _) = _ from RingHom.ext hφ] at this
  simp only [map_sub, map_mul, hz _ M V hV, this, sub_self]

end Minors
end ArtinSoluble.R.Divides
