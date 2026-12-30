import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.TowerDescent
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.SatakeParameterComparison
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.DegreeZero
import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.LocalParameters.CharactersAndRanks
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.EF.MC.TupleDescent.GlobalBaseChange
open NumberField Polynomial SymmetricPowerDeduction.Loc ThetaMeasures.Desc
open WeilDeligneTheory (chP weil)
open ArtinSoluble (QPlace)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
open ArtinGaloisProofs.b1_b91 (FrobeniusParameters)
variable {p n : ℕ} [Fact p.Prime] {K : CharactersWithLocalConditions.Fld} [NumberField K] {ι : PadicAlgCl p ≃+* ℂ} {ρ : DworkFamily.St.Rep p (n + 1)} {π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))} {P : QPlace}
  {v : RamanujanSelberg.Pl K} {x : WeilDeligneTheory.Pt}

theorem mem_ideal {l : ℕ} (h : l.Prime) : (l : CharactersWithLocalConditions.Zb) ∈ P.ideal ↔ P.char = l := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec, Nat.dvd_prime h]
  exact or_iff_right CharP.ringChar_ne_one

theorem natCast_mem_place_iff_char_eq {l : ℕ} (h : l.Prime) : (l : 𝓞 K) ∈ (pl K P).asIdeal ↔ P.char = l := by
  rw [← mem_ideal h, ← map_natCast (algebraMap (𝓞 K) CharactersWithLocalConditions.Zb)]; rfl

theorem exists_qPlace_eq_place (v : RamanujanSelberg.Pl K) : ∃ P, v = pl K P :=
  have ⟨Q, h, e⟩ := ArtinGaloisProofs.b1_b91.exists_eq_place v
  ⟨⟨Q, h⟩, e⟩

theorem charpolyRoots_eq_roots_map_inv (g) : FrobeniusParameters ι ρ g = ((ρ g⁻¹).1.charpoly.map ι.toRingHom).roots := ((IsAlgClosed.splits _).roots_map ι.toRingHom).symm

theorem charpolyRev_coeff_eq_iff_satake_eq {s : Multiset ℂ} (c : s.card = n + 1) (g) :
    (∀ j ∈ Finset.Icc 1 (n + 1), Sh.PatchedCuspForms.heckeEigenvalue₂ v ((ρ g⁻¹).1.charpolyRev.map ι.toRingHom) j = UnitaryTraceFormula.ev v (n + 1) j s) ↔
      s.map (· * (Ideal.absNorm v.asIdeal : ℂ) ^ (n / 2 : ℂ)) = FrobeniusParameters ι ρ g := by
  have q : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  have d : ((ρ g⁻¹).1.charpoly.map ι.toRingHom).natDegree = n + 1 := by simp
  have key (j) (le : j ≤ n + 1) : Sh.PatchedCuspForms.heckeEigenvalue₂ v ((ρ g⁻¹).1.charpolyRev.map ι.toRingHom) j = UnitaryTraceFormula.ev v (n + 1) j s ↔
      (s.map (· * (Ideal.absNorm v.asIdeal : ℂ) ^ (n / 2 : ℂ))).esymm j = (FrobeniusParameters ι ρ g).esymm j := by
    have sc (a : ℂ) : (s.map (· * a)).esymm j = a ^ j * s.esymm j := by simpa [mul_comm] using (s.pow_smul_esymm a j).symm
    rw [Sh.PatchedCuspForms.heckeEigenvalue₂, coeff_map, ← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le le, ← coeff_map,
      coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by omega), d, Nat.sub_sub_self le, ((Matrix.charpoly_monic _).map _).leadingCoeff, one_mul,
      mul_div_mul_left _ _ (by simp), ← charpolyRoots_eq_roots_map_inv, div_eq_iff (pow_ne_zero _ q), eq_comm, sc, UnitaryTraceFormula.ev, mul_right_comm, ← Complex.cpow_nat_mul, ← Complex.cpow_natCast,
      show (SymplecticTransfer.qv v : ℂ) = Ideal.absNorm v.asIdeal from rfl, ← Complex.cpow_add _ _ q]
    congr! 3
    push_cast [Nat.cast_choose_two, le]; ring
  refine ⟨fun h => RamanujanSelberg.HeckeCosetSatake.vieta ?_ fun j le => ?_, fun h j m => (key j (Finset.mem_Icc.1 m).2).2 (by rw [h])⟩
  · rw [Multiset.card_map, c, charpolyRoots_eq_roots_map_inv, IsAlgClosed.card_roots_eq_natDegree, d]
  rw [Multiset.card_map, c] at le
  rcases j.eq_zero_or_pos with rfl | pos
  · simp [Multiset.esymm]
  exact (key j le).1 (h j (Finset.mem_Icc.2 ⟨pos, le⟩))

variable (ι) in
theorem exists_par (rep : DworkFamily.St.IsRep K ρ) (u : RegularReciprocity.St.UnrAt K P.ideal ρ) : ∃ φ : WeilDeligneTheory.Par (pt K P), Unr φ ∧ (∀ g, CharactersWithLocalConditions.IsFrob K P.ideal g → sat φ = FrobeniusParameters ι ρ g) ∧
    ∀ w : (pt K P).W, chP _ φ w = ι (ρ w).1.trace := by
  let R : (pt K P).W →* WeilDeligneTheory.Mat (n + 1) ℂ := (ι.toRingHom.mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp
    (.mk' (fun g => ρ g) fun a b => rep.1 _ (ArtinSoluble.Z.PadicHeckeCharacter.mem_grp a) _ (ArtinSoluble.Z.PadicHeckeCharacter.mem_grp b))
  have e (w) : R w = (ρ w).1.map ι.toRingHom := rfl
  have triv (g : (pt K P).W) (m : g.1 ∈ WeilDeligneTheory.LocalInertiaGroup K P.ideal) : R g = 1 := by rw [e, u _ m]; simp
  let V : WeilDeligneTheory.WeilDeligneRep₂ (pt K P).k (pt K P).P ℂ (n + 1) := ⟨R, 0, ⟨⊥, inferInstance, fun g m _ => triv g m⟩, .zero, by simp⟩
  obtain ⟨a, b⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of V rfl triv
  refine ⟨V.par, a, fun g f => ?_, fun w => ?_⟩
  · have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq R triv ⟨g⁻¹, inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob f)⟩
    rw [show WeilDeligneTheory.deg (pt K P).k (pt K P).P g⁻¹ = -1 from (WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob f)).trans (congrArg _ (WeilDeligneTheory.deg_frob f)), neg_neg, zpow_one, e] at this
    rw [charpolyRoots_eq_roots_map_inv, ← Matrix.charpoly_map, this]
    exact ((congrArg roots b).trans (roots_multiset_prod_X_sub_C _)).symm
  rw [WeilDeligneTheory.P.character_par, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_coe]
  exact (AddMonoidHom.map_trace ι (ρ w).1).symm

def Flat (φ : WeilDeligneTheory.Par x) : Prop := ∀ a ∈ φ, a.1.2 = 0

theorem Flat.of_unr {φ : WeilDeligneTheory.Par x} (h : Unr φ) : Flat φ := fun a m => (h a m).1

theorem Flat.shift {φ : WeilDeligneTheory.Par x} (h : Flat φ) (c) : Flat (shift c φ) := Multiset.forall_mem_map_iff.2 h

theorem Flat.sup {φ : WeilDeligneTheory.Par x} (h : Flat φ) : sup φ = φ := by
  refine (Multiset.bind_congr fun ⟨⟨a, j⟩, t⟩ m => ?_).trans ((Multiset.bind_singleton φ id).trans φ.map_id)
  obtain rfl : j = 0 := h _ m
  simp [WeilDeligneTheory.locOf]

theorem Flat.ext {φ ψ : WeilDeligneTheory.Par x} (h : Flat φ) (k : Flat ψ) (e : ∀ w : x.W, WeilDeligneTheory.deg x.k x.P w ≠ 0 → chP x φ w = chP x ψ w) : φ = ψ := by
  rw [← h.sup, ← k.sup, ← LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq]
  have ex (φ : WeilDeligneTheory.Par x) : ∃ (m : ℕ) (R : x.W →* WeilDeligneTheory.Mat m ℂ), chP x φ = WeilDeligneTheory.ch R :=
    have ⟨V, e⟩ := LocalCoefficients.Det.ex_wd φ rfl
    ⟨_, _, (congrArg _ e.symm).trans (WeilDeligneTheory.P.character_par V)⟩
  obtain ⟨_, R, a⟩ := ex φ
  obtain ⟨_, R', b⟩ := ex ψ
  simp only [a, b, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_coe] at e ⊢
  refine congrArg _ (funext (degZero_holds (.mk' (fun w : x.W => .ofAdd (WeilDeligneTheory.deg x.k x.P w)) fun a b => weil.mul x _ a.2 _ b.2) R R'
    (fun z => ⟨⟨_, (weil.phi x).1⟩ ^ (-z.toAdd), Multiplicative.toAdd.injective ?_⟩) e))
  rw [map_zpow]; simp [(weil.phi x).2.1]

theorem shift_shift (a b) (φ : WeilDeligneTheory.Par x) : shift b (shift a φ) = shift (a + b) φ := by simp [SymmetricPowerDeduction.Loc.shift, add_assoc]

variable (x) in
theorem par_tw (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) (c : ℝ) : (π.twAbs c).par x = shift c (π.par x) := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n x π).2.2.1 c

variable (x) in
theorem sph_iff (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) : (π.loc x.v).Sph ↔ Unr (π.par x) := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n x π).2.2.2.2.2.1

theorem sat_par (h : (π.loc (pl K P)).Sph) : AutomorphicTensorProduct.sat (π.loc (pl K P)) = sat (π.par (pt K P)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := CyclicBaseChange.Top.inn.glob K _ π (pl K P) n.succ_pos
  obtain ⟨⟨α, a, -⟩, -⟩ := sp h
  exact (AutomorphicTensorProduct.sat_of_hecke a).trans (LocalCoefficients.hecke_recUnramifiedFrobenius_of_supercuspidal LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (pt K P) _ _ α (LocalCoefficients.locF_holds _ _ π _).1.1 a).2.1.symm

variable (π P) in
abbrev weilParameterAtPlace : WeilDeligneTheory.Par (pt K P) := shift (-n / 2) (π.par (pt K P))

theorem tr_eq (w) : tr π P w = chP _ (weilParameterAtPlace π P) w := by
  rw [GaloisLifts.TameLevel.Lo.parameterCharacter_shift, tr, show (-n / 2 : ℂ) = (-n / 2 : ℝ) by simp, ← Complex.ofReal_cpow (norm_nonneg _), ArtinSoluble.Z.PadicHeckeCharacter.norm_recip,
    ← Real.rpow_intCast_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_mul]
  rfl

theorem satAt_iff : SatAt ι ρ π P ↔ Unr (π.par (pt K P)) ∧ ∀ g, CharactersWithLocalConditions.IsFrob K P.ideal g → sat (weilParameterAtPlace π P) = FrobeniusParameters ι ρ g := by
  have key (g) : Sh.PatchedCuspForms.Sat (π.loc (pl K P)) ((ρ g⁻¹).1.charpolyRev.map ι.toRingHom) ↔ Unr (π.par (pt K P)) ∧ sat (weilParameterAtPlace π P) = FrobeniusParameters ι ρ g := by
    rw [← sph_iff]
    refine and_congr_right fun h => ?_
    rw [sat_par h, charpolyRev_coeff_eq_iff_satake_eq ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_card ((sph_iff (pt K P) π).1 h)).trans (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ (pt K P) π).2.2.2.2.1), AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift,
      show -((-n / 2 : ℝ) : ℂ) = n / 2 by push_cast; ring]
    rfl
  obtain ⟨g, f⟩ := One.exists_frob K P.ideal
  rw [SatAt, inv_surjective.forall]
  simp only [inv_inv, key]
  exact ⟨fun h => ⟨(h g f).1, fun g f => (h g f).2⟩, fun h g f => ⟨h.1, h.2 g f⟩⟩

def scale (v : RamanujanSelberg.Pl K) (c : ℝ) (s : Multiset ℂ) : Multiset ℂ := s.map (· * ((RamanujanSelberg.q v ^ (-c) : ℝ) : ℂ))

theorem frobAt_of_satAt (h : ∀ P : QPlace, P.char ≠ p → SatAt ι ρ π P) (off : (p : 𝓞 K) ∉ v.asIdeal) {b c : ℝ} (e : b + c = -n / 2) :
    ((π.twAbs b).loc v).Sph ∧ FrobAt ι K ρ v (scale v c (AutomorphicTensorProduct.sat ((π.twAbs b).loc v))) := by
  have key (P) (e : v = pl K P) := satAt_iff.1 (h P ((natCast_mem_place_iff_char_eq Fact.out).not.1 (e ▸ off)))
  have sph : ((π.twAbs b).loc v).Sph := by
    obtain ⟨P, rfl⟩ := exists_qPlace_eq_place v
    refine (sph_iff (pt K P) _).2 ?_
    rw [par_tw (pt K P), AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift]
    exact (key P rfl).1
  refine ⟨sph, fun Q m ov g f => Desc26G.frobenius_charpoly_inv_eq_prod_roots ?_⟩
  obtain rfl : v = pl K ⟨Q, m⟩ := ArtinGaloisProofs.b1_b91.eq_place_of_asIdeal_eq m ov
  rw [← (key _ rfl).2 g f, sat_par sph, par_tw (pt K _), weilParameterAtPlace, ← e, ← shift_shift, AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift c, scale, Complex.ofReal_cpow (Desc26G.q_pos _).le, Complex.ofReal_neg]
  rfl

variable (rep : DworkFamily.St.IsRep K ρ) (u : RegularReciprocity.St.UnrAt K P.ideal ρ)
include rep u

theorem tr_of_satAt (h : SatAt ι ρ π P) (w) : tr π P w = ι (ρ w).1.trace := by
  obtain ⟨φ, a, b, c⟩ := exists_par ι rep u
  obtain ⟨g, f⟩ := One.exists_frob K P.ideal
  rw [satAt_iff] at h
  rw [tr_eq, ← c, ← AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_ext ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _).2 h.1) a ((h.2 g f).trans (b g f).symm)]

theorem satAt_of_tr (off : P.char ≠ p) (fl : Flat (π.par (WeilDeligneTheory.ptV K (pl K P))))
    (h : ∀ P : QPlace, P.char ≠ p → ∀ w : (pt K P).W, WeilDeligneTheory.deg K P.ideal w ≠ 0 → tr π P w = ι (ρ w).1.trace) : SatAt ι ρ π P := by
  have key {P : QPlace} (off : P.char ≠ p) (u : RegularReciprocity.St.UnrAt K P.ideal ρ) (fl : Flat (π.par (pt K P))) : SatAt ι ρ π P := by
    obtain ⟨φ, a, b, c⟩ := exists_par ι rep u
    obtain rfl : weilParameterAtPlace π P = φ := (fl.shift _).ext (.of_unr a) fun w d => by rw [c, ← h P off w d, tr_eq]
    exact satAt_iff.2 ⟨(AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _).1 a, b⟩
  have sph (v Q m ov) (e : v = pl K P) (fl : Flat (π.par ⟨K, inferInstance, v, Q, m, ov⟩)) : (π.loc v).Sph := by
    obtain rfl : v = pl K ⟨Q, m⟩ := ArtinGaloisProofs.b1_b91.eq_place_of_asIdeal_eq m ov.symm
    refine (sph_iff (pt K ⟨Q, m⟩) π).2 (satAt_iff.1 (key ?_ (Match.unrAt_of_same rep P.2 m (congrArg (·.asIdeal) e) u) fl)).1
    rwa [Ne, ← natCast_mem_place_iff_char_eq (K := K) Fact.out, e, natCast_mem_place_iff_char_eq Fact.out]
  exact key off u (.of_unr ((sph_iff (pt K P) π).1 (sph _ _ _ _ rfl fl)))

end ArtinAllFields.EF.MC.TupleDescent.GlobalBaseChange
