import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.Assembly
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
open R.Divides

def Split.W (s : Bool) : Bundle (boundaryRingReduction X).u D.Probe D.GK := (P.mod s).family.bundle _

theorem Split.exists_minors (hX : HeckeLaws X) (hl : Y.relabel.lam = 1) (s b) (hk : Kills (θ s b)) {S} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
    (hS : D.IsLarge S) (hc : D.CStable S) (x : PrimeSpectrum (BoundaryRing D X.Λbar)) (hx : D.MemOpenSet (under x))
    (hh : ((under x).asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1) (m : ℕ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) :
    ∃ m' ≥ m, ∃ (L : D.Layer) (Q : _), L.Admissible X.n ∧ Inside S L ∧ (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) ∧
      (∀ L' : D.Layer, Inside S L' → L'.Sufficient (under x) Q) ∧
      ∀ [Fintype (D.GK ⧸ L.sub)] (z : Q → _), (∀ k, Annihilates (P.W s) L.sub Q m' (z k)) → ∃ t, (boundaryRingReduction X).π t ∉ x.asIdeal ∧
        t • minor b U (ofRows (L := L) z) ∅ ∈ Ideal.span {proj U ((θ s b).meas S), algebraMap _ _ ((boundaryRingReduction X).u ^ m)} ∧
        ∀ w ∈ S \ D.pR, (∀ g ∈ w.I, cl D.K S g ∈ U) → ∀ φ, w.IsFrob D.K φ → ∀ J,
          t • minor b U (ofRows (L := L) z) J ∈ Ideal.span {proj U ((θ s b).euler S w φ), algebraMap _ _ ((boundaryRingReduction X).u ^ m)} := by
  obtain ⟨Q, d, hd, hcl, suf⟩ := Minors.exists_kuriharaNumerators hX (P.isSys s b) hk hS hc hx
  have h0 := (suf ⊤ fun _ h _ => h).anti bot_le
  have h1 := h0.anti (under_bot (X := X)).le
  obtain ⟨Z, a, -⟩ := P.atlas s ⊥ ⟨R.Setting.Layer.safe_top, h1.splits, h1.inU, h1.simple⟩ R.Setting.Layer.isAnticyclotomic_top h1
  obtain ⟨m', hm, L, l1, l2, l3, H⟩ := hd.minors (hd.grade hh) (P.isSys s b).normRel a h1.simple (congrArg Cube.harmlessSet under_bot)
    (fun h => (suf _ h).splits) hS hc (fun h k => P.minors hl s b hS hc k h.abelian h.unram (suf _ h).splits h0 hcl) X.n m U
  exact ⟨m', hm, L, Q, l1, l2, l3, suf, @H⟩

end ArtinSoluble.L.Rep
