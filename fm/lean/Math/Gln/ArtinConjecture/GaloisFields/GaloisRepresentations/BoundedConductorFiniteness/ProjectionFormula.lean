import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.EpsilonExponent
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.ConjugateRestrictions
set_option autoImplicit false
set_option maxHeartbeats 400000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

theorem exists_of_oneClass {x : LocalCorrespondence.LF} {n : ℕ} {Q : WD x n → Prop} (h : WeilDeligneDictionary.OneClass Q) : ∃ U, Q U := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U, (hU U).2 ⟨1, by simp, fun _ => by simp⟩⟩

theorem one_ex (hB : WDb) (x : LocalCorrespondence.LF) : ∃ o : WD x 1, o.N = 0 ∧ o.tr = 1 := by
  obtain ⟨o, h0, ht⟩ := (hB x).1 1 (by simp)
  exact ⟨o, h0, by rw [ht]; funext w; simp⟩

theorem hom_tr (hA : WDa) {x : LocalCorrespondence.LF} {n n' m : ℕ} {V : WD x n} {V' : WD x n'} (h : V.tr = V'.tr) (U : WD x m) :
    hom V U = hom V' U := by
  have := (hA x).2.2.2.1 1 1 m (fun _ => n) (fun _ => n') (fun _ => V) (fun _ => V') U (by simp [h])
  simpa using this

theorem hom_symm (hA : WDa) {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) : hom V U = hom U V :=
  ((hA x).2.2.1 n m V U).1

theorem hom_tr' (hA : WDa) {x : LocalCorrespondence.LF} {n m m' : ℕ} (V : WD x n) {U : WD x m} {U' : WD x m'} (h : U.tr = U'.tr) :
    hom V U = hom V U' := by
  rw [hom_symm hA, hom_tr hA h, hom_symm hA]

theorem hom_one (hA : WDa) (hB : WDb) {x : LocalCorrespondence.LF} {n m l : ℕ} (V : WD x n) (U : WD x m) (T : WD x l)
    (hT : T.tr = fun w => V.tr w * U.tr w⁻¹) (o : WD x 1) (ho : o.tr = 1) : hom V U = hom T o := by
  obtain ⟨U', hU'⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.1 m U)
  obtain ⟨T0, hT0⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 n m V U')
  have h3 := (hB x).2.2.1 n m (n * m) V U U' T0 hU' hT0
  have h2 := (hB x).2.1 (n * m) T0 o 1 (by rw [ho]; funext w; simp)
  rw [← h3, h2]
  apply hom_tr hA
  rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT0, hT]
  funext w
  simp [ArtinGaloisProofs.e_ranks.tr_dual hU' w]

theorem frob (hC : WDc) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {m n l : ℕ} (V : WD y m) (I : WD x n)
    (hI : WD.IsInd (fun _ : Unit => e) (fun _ => V) I) (X : WD x l) (Y : WD y l) (hY : WD.IsRes e X Y) :
    hom I X = hom V Y := by
  have hI' : WD.IsInd (fun _ : Fin 1 => e) (fun _ => V) I := by
    obtain ⟨hn, j, hj, hj2⟩ := hI
    refine ⟨by simpa using hn, fun _ => j (), ?_, fun _ => hj2 ()⟩
    simpa using hj
  have := ((hC x 1 n (fun _ => y) (fun _ => e) m (fun _ => V) I hI').1 l X (fun _ => Y) fun _ => hY)
  simpa using this

theorem proj (hLLC : LocalCorrespondence.LLC) (hA : WDa) (hB : WDb) (hC : WDc) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n m l p : ℕ}
    (oE : WD y 1) (hoE : oE.tr = 1) (I : WD x n) (hI : WD.IsInd (fun _ : Unit => e) (fun _ => oE) I)
    (U : WD x m) (T : WD x p) (hT : T.tr = I.tr * U.tr) (X : WD x l) (RU : WD y m) (hRU : WD.IsRes e U RU)
    (RX : WD y l) (hRX : WD.IsRes e X RX) : hom T X = hom RU RX := by
  obtain ⟨ox, -, hox⟩ := one_ex hB x
  obtain ⟨X', hX'⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.1 l X)
  obtain ⟨T1, hT1⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 p l T X')
  obtain ⟨U', hU'⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.1 m U)
  obtain ⟨Z, hZ⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 m l U' X)
  obtain ⟨RZ, hRZ⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.1 y e (m * l) Z)
  obtain ⟨RX', hRX'⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops y).2.2.2.1 l RX)
  obtain ⟨T3, hT3⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops y).2.1 m l RU RX')
  have t1 : T1.tr = fun w => T.tr w * X.tr w⁻¹ := by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT1]; funext w; simp [ArtinGaloisProofs.e_ranks.tr_dual hX' w]
  have tz : Z.tr = fun w => U.tr w⁻¹ * X.tr w := by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hZ]; funext w; simp [ArtinGaloisProofs.e_ranks.tr_dual hU' w]
  have t3 : T3.tr = fun u => RU.tr u * RX.tr u⁻¹ := by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT3]; funext w; simp [ArtinGaloisProofs.e_ranks.tr_dual hRX' w]
  rw [hom_one hA hB T X T1 t1 ox hox, ← hom_one hA hB I Z T1 ?_ ox hox, frob hC e oE I hI Z RZ hRZ,
    hom_one hA hB oE RZ T3 ?_ oE hoE, ← hom_one hA hB RU RX T3 t3 oE hoE]
  · rw [t3]; funext u
    rw [ArtinGaloisProofs.WeilGroupInducedCharacters.res_tr hLLC hRU, ArtinGaloisProofs.WeilGroupInducedCharacters.res_tr hLLC hRX, ArtinGaloisProofs.WeilGroupInducedCharacters.res_tr hLLC hRZ, tz, hoE]
    simp [map_inv]
  · rw [t1, hT, tz]; funext w; simp only [Pi.mul_apply, inv_inv]; ring

end ArtinGaloisProofs.BoundedConductorFiniteness₂
