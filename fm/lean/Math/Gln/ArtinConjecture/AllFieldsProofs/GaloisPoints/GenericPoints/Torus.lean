import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
variable {O A k : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [Field k]

theorem desc_toCl {M : Type} [CommGroup M] {χ : F.G →* M} (h : S.Has χ) (g : F.G) : S.desc χ (S.toCl g) = χ g := by
  have e : S.desc χ = QuotientGroup.lift (clKer F.G S.set) χ h := dif_pos h
  rw [e]; rfl

theorem residue_chars {R : Type} [CommRing R] [IsLocalRing R] {P : GPt F n R} (h : IsLocPt b S P) (i g) : residue R (P.χ i g) = 1 := by
  rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]
  simpa [GPt.coord, Frame.o, GPt.χ] using h.mem (.y g i i)

theorem small_sum {R : Type} [CommRing R] [IsCNL R] {χ : Fin (n + 1) → F.G →* Rˣ} (hp : (p : R) ∈ maximalIdeal R)
    (h : ∀ i g, residue R (χ i g) = 1) : Pt.Small p (S.sum χ) := by
  refine ⟨maximalIdeal R, inferInstance, hp, fun a => ?_⟩
  rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  have key (i) (c : S.LevelClassGroup) : residue R ((S.desc (χ i) c : Rˣ) : R) = 1 := by
    by_cases hc : S.Has (χ i)
    · obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set c
      exact (congrArg (fun u : Rˣ => residue R u) (desc_toCl hc g)).trans (h i g)
    · have e : S.desc (χ i) = 1 := dif_neg hc
      simp [e]
  simp only [Fld.Lev.sum, MonoidHom.finsetProd_apply, Units.coe_prod, map_prod, MonoidHom.coe_comp, Function.comp_apply]
  exact Finset.prod_eq_one fun i _ => key i _

theorem sum_emb {M : Type} [CommGroup M] (χ : Fin (n + 1) → F.G →* M) (i) (a : S.H) :
    S.sum χ (S.emb i a) = S.desc (χ i) (S.art a) := by
  simp only [Fld.Lev.sum, MonoidHom.finsetProd_apply, MonoidHom.coe_comp, Function.comp_apply]
  rw [Finset.prod_eq_single i (fun l _ ne => ?_) (by simp)]
  · simp [Fld.Lev.Sd.emb_apply]
  · simp [Fld.Lev.Sd.emb_apply, ne]

variable {φ : Y n b S →+* A} [IsLocalHom φ] {ι : O →+* A} {f : A →+* k} {x : Pt O (S.Tor (n + 1)) k}

def toField (h0 : I0 n b S ≤ RingHom.ker (f.comp φ)) : Y0 n b S →+* k := Ideal.Quotient.lift _ (f.comp φ) h0

omit [IsCNL A] [IsLocalHom φ] in
theorem ker_toField (h0 : I0 n b S ≤ RingHom.ker (f.comp φ)) : RingHom.ker (toField h0) = (Point.mk (f.comp φ)).specialFibrePrime :=
  Ideal.ker_quotient_lift _ h0

theorem exists_lift (hS : S.IsDeep) (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : ((upt n b S).map (f.comp φ)).InOrder S x.chr ⊥)
    (hI : (I0 n b S).map φ ≤ RingHom.ker f) :
    (∀ i, S.Has (Y0.chars n b S i)) ∧ Pt.Small p (S.sum (Y0.chars n b S)) ∧
    ∃ Ψ : Pt O (S.Tor (n + 1)) (A ⧸ (I0 n b S).map φ), x = Ψ.map (Ideal.Quotient.lift _ f hI) ∧
      (∀ a, Ψ (algebraMap O _ a) = Ideal.Quotient.mk _ (ι a)) ∧
      Ψ.zp = (Y0.torus n b S).map (Ideal.quotientMap _ φ Ideal.le_comap_map) := by
  have loc := isLocPt_universalPoint n b S
  have lY : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have loc0 := loc.map (Ideal.Quotient.mk (I0 n b S))
  have has := (IsLocPt.toTorus_sum loc0 hS (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) fun i g => Y0.coe_chars n b S i g).1
  let I := (I0 n b S).map φ
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top f) hI)
  have : IsCNL (A ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have lA : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  let ψ : Y0 n b S →+* A ⧸ I := Ideal.quotientMap I φ Ideal.le_comap_map
  let f0 : A ⧸ I →+* k := Ideal.Quotient.lift _ f hI
  let χ (i : Fin (n + 1)) : F.G →* (A ⧸ I)ˣ := (Units.map ψ.toMonoidHom).comp (Y0.chars n b S i)
  have locA := loc.map φ
  have loc1 := locA.map (Ideal.Quotient.mk I)
  have : PComplete p (A ⧸ I) := .of_mem (maximalIdeal _) loc1.p_mem
  have hχ (i g) : ((χ i g : (A ⧸ I)ˣ) : A ⧸ I) = (((upt n b S).map φ).map (Ideal.Quotient.mk I)).χ i g := rfl
  have t0 : (((upt n b S).map φ).map (Ideal.Quotient.mk I)).t = 0 := funext fun j =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem φ (Ideal.subset_span (.inr ⟨j, rfl⟩)))
  obtain ⟨hasχ, tor, ord⟩ := IsLocPt.toTorus_sum loc1 hS ((Ideal.Quotient.mk I).comp ι) t0 χ hχ
  have sm : Pt.Small p (S.sum χ) := small_sum loc1.p_mem fun i g => by rw [hχ]; exact residue_chars loc1 i g
  have sm0 : Pt.Small p (S.sum (Y0.chars n b S)) := small_sum loc0.p_mem fun i g => residue_chars loc0 i g
  have fe : f0.comp (Ideal.Quotient.mk I) = f := Ideal.Quotient.lift_comp_mk _ _ _
  have t' : ((upt n b S).map φ).ToTorus b S ι f ((Pt.ofChr ((Ideal.Quotient.mk I).comp ι) (S.sum χ)).map f0) := by
    have := (IsLocPt.toTorus_comp locA hS (Ideal.Quotient.mk I) f0).1 (by simpa using tor.map f0)
    rwa [fe] at this
  have val (w : F.Prime) (hw : w ∈ S.primes) (hd : Deep w) (i : Fin (n + 1)) :
      (((Pt.ofChr ((Ideal.Quotient.mk I).comp ι) (S.sum χ)).map f0).chr (S.emb i (S.loc w.place (frob w))) : k) = f (φ ((upt n b S).χ i (frob w))) := by
    have := Ideal.mem_bot.1 (ord w hw hd i)
    rw [Pt.coe_chr_map, Pt.chr_ofChr _ sm, sub_eq_zero.1 this]
    rfl
  have valx (w : F.Prime) (hw : w ∈ S.primes) (hd : Deep w) (i : Fin (n + 1)) :
      (x.chr (S.emb i (S.loc w.place (frob w))) : k) = f (φ ((upt n b S).χ i (frob w))) :=
    (sub_eq_zero.1 (Ideal.mem_bot.1 (ho w hw hd i))).trans rfl
  have eq : x = (Pt.ofChr ((Ideal.Quotient.mk I).comp ι) (S.sum χ)).map f0 :=
    (IsLocPt.existsUnique_torus locA hS ι f (fun w i => x.chr (S.emb i (S.loc w.place (frob w))))
      (hx.chars locA.p_mem).1.roots).unique ⟨hx, fun _ _ _ _ => rfl⟩
      ⟨t', fun w hw hd i => (val w hw hd i).trans (valx w hw hd i).symm⟩
  have eχ : (Units.map ψ.toMonoidHom).comp (S.sum (Y0.chars n b S)) = S.sum χ := by
    refine MonoidHom.ext fun a => ?_
    simp only [Fld.Lev.sum, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.finsetProd_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    generalize S.art (Pi.evalMonoidHom (fun _ : Fin (n + 1) => S.H) i a) = c
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set c
    exact (congrArg _ (desc_toCl (has i) g)).trans (desc_toCl (hasχ i) g).symm
  refine ⟨has, sm0, Pt.ofChr ((Ideal.Quotient.mk I).comp ι) (S.sum χ), eq, fun a => Pt.ofChr_algebraMap .., ?_⟩
  rw [Pt.ofCharacter_padicIntPoint, Y0.torus, Pt.ofChr_map ψ (padicIntHom p (Y0 n b S)) sm0 (eχ ▸ sm), eχ, ← padicIntHom_unique (ψ.comp _)]

theorem zp_eq_torus_map (hS : S.IsDeep) (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : ((upt n b S).map (f.comp φ)).InOrder S x.chr ⊥)
    (h0 : I0 n b S ≤ RingHom.ker (f.comp φ)) :
    (∀ i, S.Has (Y0.chars n b S i)) ∧ Pt.Small p (S.sum (Y0.chars n b S)) ∧ x.zp = (Y0.torus n b S).map (toField h0) := by
  obtain ⟨has, sm, Ψ, e, -, ez⟩ := exists_lift hS hx ho (Ideal.map_le_iff_le_comap.2 h0)
  refine ⟨has, sm, ?_⟩
  rw [e, Pt.padicIntPoint_map, ez, Pt.map_map]
  exact congrArg _ (Ideal.Quotient.ringHom_ext rfl)

theorem torus_ker' (ok : Ok n b S) (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : ((upt n b S).map (f.comp φ)).InOrder S x.chr ⊥)
    (h0 : I0 n b S ≤ RingHom.ker (f.comp φ)) : S.eis O _ ≤ RingHom.ker x ∧
    S.ratios (RingHom.ker x) = (Point.mk (f.comp φ)).characterRatioPrimes ∧
    ∀ I, S.IsFamily I ∧ S.famIdeal O I ≤ RingHom.ker x ↔ (Point.mk (f.comp φ)).Contributes I := by
  obtain ⟨has, sm, e⟩ := zp_eq_torus_map ok.deep hx ho h0
  have hU := BaseChange₃.hypU_of_full ok.full
  have hc : x.chr = ((Y0.torus n b S).map (toField h0)).chr := by rw [← e, Pt.character_padicIntPoint]
  have he (i) (a : S.H) : x.chr (S.emb i a) = Units.map (toField h0).toMonoidHom (S.desc (Y0.chars n b S i) (S.art a)) := by
    ext; rw [hc, Pt.coe_chr_map, Y0.torus, Pt.chr_ofChr _ sm, sum_emb]; rfl
  refine ⟨Fld.Lev.eis_le_iff.2 ⟨?_, fun i a ha => ?_⟩, ?_, fun I => and_congr_right fun _ => ?_⟩
  · rw [RingHom.mem_ker, map_natCast, ← map_natCast (toField h0), Y0.p_eq, map_zero]
  · rw [RingHom.mem_ker, map_sub, map_one, ← Pt.coe_chr, he, show S.art a = 1 from ha, map_one, map_one]
    simp
  · funext i j
    have g : (Y0.torus n b S).pull (S.glob i / S.glob j) = S.ev (Y0.chars n b S i / Y0.chars n b S j) := by
      rw [Y0.torus, Pt.ofChr_pull _ _ sm, Fld.Lev.ev]
      congr 1
      refine MonoidHom.ext fun c => ?_
      have hij : S.Has ⇑(Y0.chars n b S i / Y0.chars n b S j) := fun g hg => by
        rw [MonoidHom.div_apply, has i g hg, has j g hg, div_self']
      obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set c
      rw [MonoidHom.comp_apply, desc_toCl hij]
      show S.sum _ ((S.glob i / S.glob j) (S.toCl g)) = _
      rw [Fld.Lev.Sd.glob_div, map_div, sum_emb, sum_emb,
        hU.artin_section, desc_toCl (has i), desc_toCl (has j), MonoidHom.div_apply]
    have e1 : (RingHom.ker x).comap ((Pt.univ O (S.Tor (n + 1))).pull (S.glob i / S.glob j)).zp
        = RingHom.ker ((x.pull (S.glob i / S.glob j)).zp) := rfl
    show (RingHom.ker x).comap _ = _
    rw [e1, Pt.zp_pull_comm, e, Pt.map_pull, g]
    show _ = Ideal.comap _ _
    rw [← ker_toField h0, RingHom.comap_ker]
    rfl
  · rw [Fld.Lev.famIdeal, Fld.Lev.famIdeal, x.augIdeal_le_ker, ← ker_toField h0, RingHom.comap_ker]
    exact (iff_of_eq (by rw [hc])).trans ((Y0.torus n b S).map (toField h0)).augIdeal_le_ker.symm

end ArtinAllFieldsProofs.YSeeds
