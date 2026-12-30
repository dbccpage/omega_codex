import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Filter Main.LayerFamilies
open ArtinGalois.Fam (Datum Lies DatumLiesOver Off)
variable {J : ArtinGalois.Fam.Base} {D D' : Datum J} {k : DworkFamily.St.Fld} [NumberField k] {v : ℕ → QPlace} {K : LimitField J.p}

theorem square {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] {a : R ≃+* R'} {b : S ≃+* S'} {f : R →+* S} {g : R' →+* S'} {P : Polynomial R} {Q H}
    (h : P.map a.toRingHom = Q) (k : H = Q.map g) (e : ∀ t, b (f t) = g (a t)) : (P.map f).map b.toRingHom = H := by
  subst h k; ext; simp [e]

theorem lies_iff {v : QPlace} {w : RamanujanSelberg.Pl k} : Lies v.ideal w ↔ pl k v = w := ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.2, fun h => ⟨inferInstance, h ▸ rfl⟩⟩

theorem fixed_of {s} (h : ∀ᶠ n in NatHyperfilter, pl k (v n) = s) : (Place.ofSeq J.p v).IsFixed := by
  obtain ⟨u, rfl⟩ := place_surjective₃ s
  exact ⟨u.char, (Place.char_ofSeq v).trans (Germ.coe_eq.2 (h.mono fun n e => QPlace.char_eq_of_mem u.char_prime (natCast_mem_place_iff.1 (e ▸ natCast_mem_place_iff.2 u.char_mem))))⟩

variable (D v) in
theorem off_or : (Off D fun n => pl _ (v n)) ∨ (∃ s ∈ D.S0, ∀ᶠ n in NatHyperfilter, pl _ (v n) = s) ∨ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n) := by
  simp only [← Finset.mem_coe (s := D.S0)]
  rw [Off, ← Ultrafilter.eventually_exists_mem_iff D.S0.finite_toSet, ← Ultrafilter.eventually_exists_iff, ← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]
  refine .of_forall fun n => not_or_of_imp fun h => Or.imp (fun h => ⟨_, h, rfl⟩) (fun h => ?_) (in_place_iff_place_mem.1 h)
  rw [Datum.AuxiliaryPlaceSet₂, Set.mem_ite_empty_left] at h
  exact h.2.imp fun _ e => lies_iff.2 e.symm

theorem R_below (l : DatumLiesOver D D') : (∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D'.q i n)) → ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n) := fun ⟨i, h⟩ =>
  ⟨l.ρ i, (h.and l.hR).mono fun _ h => lies_iff.2 ((place_lies_over_iff l.hF).1 (lies_iff.1 h.1 ▸ (h.2.1 i).1)).symm⟩

variable (D) in
theorem off_moving (m : (Place.ofSeq J.p v).IsMoving) (n : ¬ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n)) : Off D fun n => pl _ (v n) :=
  (off_or D v).resolve_right (not_or.2 ⟨fun ⟨_, _, h⟩ => m (fixed_of h), n⟩)

variable (K) in
theorem exists_seq (w : Place J.p) : ∃ v, ∃ g ∈ K, w = g • Place.ofSeq J.p v :=
  let ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime K w
  ⟨v, g⁻¹, inv_mem hg, eq_inv_smul_iff.2 e⟩

theorem exists_ofQ (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois J.p g ∈ DworkFamily.St.Gal k) {w : Place J.p} (h : w.IsFixed) : ∃ v, ∃ g ∈ K, w = g • Place.ofQ J.p v := by
  obtain ⟨v, -, ⟨g, e, k⟩, -⟩ := h.exists_qPlace
  exact ⟨v, g, (hK g).2 (e ▸ one_mem _), k⟩

variable {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {S : R.Setting J.p} {κ : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ J.p} {m : ℕ}
  {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra κ m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam S κ m} {Bz : Z.Base J.p} {X : Z.Family Bz S.K 𝓕.HeckeRingScalarExtension} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 s Y) (hX : X.IsClassicalPointFamily 𝓕)
  (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois J.p g ∈ DworkFamily.St.Gal D.K) (hR : ∀ v, Place.ofSeq J.p v ∈ S.R ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n))
include hX hR

theorem notMem_level (s0 : ∀ v ∈ D.S0, ↑J.p ∈ v.asIdeal) {v : QPlace} (n : v.char ≠ J.p) : Place.ofSeq J.p (fun _ => v) ∉ X.S₀ := by
  refine (hX.level _ (fun _ => pl _ v) fun _ => rfl).1.2 ((off_or D fun _ => v).resolve_right ?_)
  rintro (⟨s, m, h⟩ | h)
  · obtain ⟨_, rfl⟩ := h.exists
    exact n (QPlace.char_eq_of_mem Fact.out (natCast_mem_place_iff.1 (s0 _ m)))
  · exact (S.isGoodModulus_basePlaces.deep _ (.inr ((hR _).2 h)) fun e => n (Germ.const_inj.1 ((Place.char_ofSeq (fun _ => v)).symm.trans e))).1 (fixed_of (s := pl D.F v) (.of_forall fun _ => rfl))

include l hK
theorem level_le : X.S₀ ⊆ S.pR ∪ Y.lev := fun w h => or_iff_not_imp_left.2 fun n => by
  classical
  obtain ⟨v, g, hg, rfl⟩ := exists_seq S.K w
  obtain o | ⟨s, m, e⟩ | r := off_or D v
  · exact ((hX.level v _ fun _ => rfl).1.2 o ((X.level.stable.smul_mem_iff hg).1 h)).elim
  · obtain ⟨u, hu⟩ := place_surjective₃ s
    exact (l.lev _).2 ⟨⟨(fixed_of e).imp fun _ => (Place.char_smul _ _).trans, fun h => n (.inl h)⟩, g, fun n => if pl _ (v n) = s then v n else u, (hK g).1 hg,
      congrArg _ (Place.ofSeq_congr (e.mono fun _ e => (if_pos e).symm)), .inl ⟨s, m, fun n => lies_iff.2 (by beta_reduce; split_ifs <;> assumption)⟩⟩
  · exact (n ((S.isGoodModulus_basePlaces.stable.smul_mem_iff hg).2 (.inr ((hR v).2 r)))).elim

set_option maxHeartbeats 800000 in
theorem H_eq (w) (n : w ∉ S.pR ∪ Y.lev) : ((Y.H w).map (algebraMap _ Y.TW)).map l.eW.toRingHom = X.H w := by
  obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime S.K w
  obtain ⟨o, k⟩ := hX.level v (fun n => pl _ (v n)) fun _ => rfl
  replace o := o.1 fun h => n (level_le l hX hK hR ((X.level.stable.smul_mem_iff hg).1 (e ▸ h)))
  rw [← Y.H_smul w n g hg, ← X.H_smul w g hg, e]
  exact square (l.H v _ (fun _ => lies_iff.2 rfl) o) (k o) l.algW

end ArtinSoluble.L.Fix.LimitFormRealisation
