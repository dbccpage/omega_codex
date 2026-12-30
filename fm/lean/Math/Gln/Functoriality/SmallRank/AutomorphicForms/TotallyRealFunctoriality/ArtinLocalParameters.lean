import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorSupports
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.KernelIndex
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {F : Fld} {n : ℕ}
def psi (ρ : Gal F →* Mat n ℂ) (x : Pt) : Par x := parameterOfCharacter x (restrictConjCharacter x.W 1 (ch ρ))
def IsTrivialOnGalois (ρ : Gal F →* Mat n ℂ) (M : Fld) : Prop := ∀ g : Gal F, (g : G) ∈ Gal M → ρ g = 1
lemma bdd_of {H : Subgroup G} (ρ : H →* Mat n ℂ) {M : Fld} (hM : FiniteDimensional ℚ M)
    (h : ∀ g : H, (g : G) ∈ Gal M → ρ g = 1) : Bdd ρ := by
  have := finiteIndex_gal_of_finiteDimensional M
  have : Finite (G ⧸ Gal M) := inferInstance
  have fin : (Set.range ρ).Finite := by
    let f : G ⧸ Gal M → Mat n ℂ := fun q => if e : ∃ g : H, QuotientGroup.mk (g : G) = q then ρ e.choose else 0
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨QuotientGroup.mk (g : G), ?_⟩
    have e : ∃ g' : H, QuotientGroup.mk (g' : G) = (QuotientGroup.mk (g : G) : G ⧸ Gal M) := ⟨g, rfl⟩
    simp only [f, dif_pos e]
    have h1 := h (e.choose⁻¹ * g) (by simpa using QuotientGroup.eq.1 e.choose_spec)
    have h2 : ρ e.choose * ρ (e.choose⁻¹ * g) = ρ g := by rw [← map_mul]; simp
    rwa [h1, mul_one] at h2
  obtain ⟨C, hC⟩ := (fin.image fun A => ∑ i, ∑ j, ‖A i j‖).bddAbove
  refine ⟨C, fun g i j => le_trans ?_ (hC ⟨ρ g, ⟨g, rfl⟩, rfl⟩)⟩
  exact (Finset.single_le_sum (f := fun j => ‖ρ g i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖ρ g i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))
lemma leW (x : Pt) (h : F ≤ x.k) : x.W ≤ Gal F := fun g hg => Gal_anti h ((weil.le x).2 hg).2
def rW (ρ : Gal F →* Mat n ℂ) (x : Pt) (h : F ≤ x.k) : x.W →* Mat n ℂ := ρ.comp (Subgroup.inclusion (leW x h))
lemma res_eq (ρ : Gal F →* Mat n ℂ) (x : Pt) (h : F ≤ x.k) : restrictConjCharacter x.W 1 (ch ρ) = ch (rW ρ x h) := by
  unfold restrictConjCharacter
  refine congrArg subgroupExtendByZero₃ (funext fun g => ?_)
  rw [inv_one, one_mul, mul_one]
  exact subgroupExtendByZero_of_mem₂ _ (leW x h g.2)
section
variable {M : Fld} (hM : FiniteDimensional ℚ M) {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ M) (x : Pt) (h : F ≤ x.k)
def wd : WeilDeligneRep₂ x.k x.P ℂ n := ⟨rW ρ x h, 0, ⟨M, hM, fun g _ hg => t ⟨g, leW x h g.2⟩ hg⟩, IsNilpotent.zero, fun _ => by simp⟩
include hM t h
lemma wd_par : (wd hM t x h).par = psi ρ x :=
  (WeilDeligneTheory.par_N0 weil _ rfl).trans (congrArg (parameterOfCharacter x) (res_eq ρ x h).symm)
lemma isB : IsSmoothCharacterBounded True x.k x.P n (restrictConjCharacter x.W 1 (ch ρ)) :=
  ⟨rW ρ x h, (wd hM t x h).smooth, fun _ => bdd_of _ hM fun g hg => t ⟨g, leW x h g.2⟩ hg, res_eq ρ x h⟩
lemma Z_psi (τ) {g} (hg : g ∈ x.W) : Z x (psi ρ x) τ g = ch ρ g := by
  rw [psi, invariant_parameterOfCharacter weil x (isB hM t x h), restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
lemma snd_eq_zero_of_mem_psi : ∀ a ∈ psi ρ x, a.2 = 0 := by
  have e : psi ρ x = ((boundedConstituents x.k x.P (restrictConjCharacter x.W 1 (ch ρ))).map fun c => (c, 0)).map fun c => (c, 0) :=
    Z_inj weil x (funext fun τ => funext fun g => by
      rw [psi, invariant_parameterOfCharacter weil x (isB hM t x h), invariant_boundedConstituents x (isB hM t x h)]
      simp [sg, nrm])
  intro a ha
  rw [e] at ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  rfl
lemma small_psi : SymmetricPowerDeduction.Loc.Small (psi ρ x) := fun a ha => by rw [snd_eq_zero_of_mem_psi hM t x h a ha]; norm_num
lemma parameterChar_artinParameter : chP x (psi ρ x) = restrictConjCharacter x.W 1 (ch ρ) := by
  rw [← wd_par hM t x h, P.character_par]
  exact (res_eq ρ x h).symm
lemma unr_psi (hI : LocalInertiaGroup x.k x.P ≤ Gal M) : Unr (psi ρ x) := by
  rw [← wd_par hM t x h]
  exact (GaloisRepresentationBasics.unr_of _ rfl fun g hg => t ⟨g, leW x h g.2⟩ (hI hg)).1
lemma psi_res {y : Pt} {s : G} (o : Ov x y s) : psi ρ y = resP x y s (psi ρ x) :=
  GaloisRepresentationBasics.Z_ext fun τ g hg => by
    have m := (o.memW weil).1 (o.leW weil hg)
    rw [Z_psi hM t y (h.trans o.le) τ hg]
    refine Eq.trans ?_ ((Z_res weil o _ τ g).symm)
    rw [restrictConjCharacter_of_mem hg, Z_psi hM t x h τ m]
    exact (character_conj₃ ρ (Gal_anti h o.mem) g).symm
end
theorem sat_psi {L : Fld} [NumberField F] {k : Fld} [NumberField k] (hF : F ≤ k) (fL : FiniteDimensional ℚ L)
    (hN : GalOver F L) {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ L) (w : AutomorphicTensorProduct.Pl k) (hI : Ine (ptV k w).P ≤ Gal L) :
    SymmetricPowerDeduction.Loc.sat (psi ρ (ptV k w)) = (SymmetricPowerDeduction.Loc.sat (psi ρ (ptV F (und hF w)))).map (· ^ fd hF w) := by
  have e1 : (ptV k w).P.under (𝓞 F) = (und hF w).asIdeal := under_eq_placeUnder_of_under (ptV k w).ov
  have := (ptV F (und hF w)).max
  have := (ptV k w).max
  obtain ⟨s, hs, e⟩ := trans_primes F (ptV F (und hF w)).P (ptV k w).P ((ptV F (und hF w)).ov.trans e1.symm)
  have o : Ov (ptV F (und hF w)) (ptV k w) s := ⟨hF, hs, e⟩
  have o1 : Ov (ptV F (und hF w)) o.mid s := ⟨le_rfl, hs, e⟩
  have o2 : Ov o.mid (ptV k w) 1 := ⟨hF, one_mem _, (one_smul _ _).symm⟩
  have u : Unr (psi ρ (ptV F (und hF w))) := unr_psi fL t _ le_rfl fun g hg => by
    have a : s * g * s⁻¹ ∈ Gal L := hI (e ▸ mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1))
    have := hN.2 s⁻¹ (inv_mem hs) _ a
    simpa [mul_assoc] using this
  have tr : GaloisRepresentationBasics.Tr s F F := fun g => ⟨fun m => mul_mem (mul_mem hs m) (inv_mem hs), fun m => by
    have := mul_mem (mul_mem (inv_mem hs) m) hs
    simpa [mul_assoc] using this⟩
  have a := GaloisRepresentationBasics.unr_tr (x := ptV F (und hF w)) (y := o.mid) e tr u
  rw [← psi_res fL t _ le_rfl o1] at a
  have b := GaloisRepresentationBasics.unr_res o.mid_le a.1
  rw [← psi_res fL t _ le_rfl o2, a.2] at b
  rw [b.2, fd_eq_fdeg_ptV hF w]
  rfl
section
variable {k : Fld} [NumberField k]
theorem sat_par (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (π : CF k) {v : AutomorphicTensorProduct.Pl k} (hs : (π.f.loc v).Sph) :
    AutomorphicTensorProduct.sat (π.f.loc v) = SymmetricPowerDeduction.Loc.sat (π.f.par (ptV k v)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨⟨α, a, -⟩, -⟩ := sp hs
  rw [sat_of_hecke a]
  exact ((LocalCoefficients.hecke_recUnramifiedFrobenius_of_supercuspidal S (ptV k v) _ _ α (LocalCoefficients.locF_holds _ _ π.f v).1.1 a).2.1).symm
theorem satake_eq_satake_localParameter (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (A : Isob k) {v : AutomorphicTensorProduct.Pl k} (hs : SphI A v) :
    satI A v = SymmetricPowerDeduction.Loc.sat (LocalLanglandsCorrespondence.parI (ptV k v) A) := by
  rw [satI, LocalLanglandsCorrespondence.parI, SymmetricPowerDeduction.Loc.sat, Multiset.map_bind]
  exact Multiset.bind_congr fun π hπ => sat_par I S π (hs π hπ)
theorem pt_ext {x y : Pt} (hk : x.k = y.k) (hP : x.P = y.P) : x = y := by
  obtain ⟨k₁, f₁, v₁, P₁, m₁, o₁⟩ := x
  obtain ⟨k₂, f₂, v₂, P₂, m₂, o₂⟩ := y
  obtain rfl : k₁ = k₂ := hk
  obtain rfl : P₁ = P₂ := hP
  obtain rfl : v₁ = v₂ := IsDedekindDomain.HeightOneSpectrum.ext (o₁.symm.trans o₂)
  rfl
theorem point_of_place_eq_self (w : AutomorphicTensorProduct.Pl k) : PolarisedDeformation.pt k (ptV k w).P (ptV k w).max = ptV k w := pt_ext rfl rfl
theorem localParameter_eq_of_weilChar_eq (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (π : CF k) (u : π.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (φ : Par (ptV k v))
    (hφ : SymmetricPowerDeduction.Loc.Small φ) (e : LocalLanglandsCorrespondence.wI (ptV k v) {π} = chP (ptV k v) φ) : π.f.par (ptV k v) = φ :=
  (hs S).1 _ _ _ ((hs S).2 k π v u).1 hφ (((hr S (ptV k v)).2 _ _).1.1 (by
    rw [← e, LocalLanglandsCorrespondence.wI, LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]))
end
end TotallyRealFunctoriality.ArtinLocalParameters₃
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {F : Fld} [NumberField F] {n : ℕ}
theorem exists_B0 {L : Fld} (fL : FiniteDimensional ℚ L) (hN : GalOver F L) : ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F),
    ∀ (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)), B₀ ⊆ B → Q.Spl B →
      ∀ g : Gal F, ∃ g' : Gal F, (g' : G) ∈ Gal Q.k ∧ (g' : G)⁻¹ * g ∈ Gal L := by
  have := finiteIndex_gal_of_finiteDimensional L
  let N := (Gal L).subgroupOf (Gal F)
  have : Finite (Gal F ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have ex : ∀ q : Gal F ⧸ N, ∃ (v : AutomorphicTensorProduct.Pl F) (φ : Gal F), (∀ (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)), v ∈ B → Q.Spl B →
      (φ : G) ∈ Gal Q.k) ∧ (φ : G)⁻¹ * q.out ∈ Gal L := fun q => by
    obtain ⟨P, hP, -, -, φ, f1, f2⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F L fL hN q.out q.out.2 ∅ (by simp)
    have m : φ ∈ Dec P ⊓ Gal F := ((weil.le (PolarisedDeformation.pt F P hP)).2 (mem_weilGroup_of_isFrob f1))
    exact ⟨(PolarisedDeformation.pt F P hP).v, ⟨φ, f1.1⟩, fun Q B hv hQ => T3.dec_le Q hQ hv hP (PolarisedDeformation.pt F P hP).ov m, f2⟩
  choose v φ h1 h2 using ex
  have := Fintype.ofFinite (Gal F ⧸ N)
  refine ⟨Finset.univ.image v, fun Q B hB hQ g => ⟨φ (QuotientGroup.mk g : Gal F ⧸ N),
    h1 _ Q B (hB (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hQ, ?_⟩⟩
  have e : (Quotient.out (QuotientGroup.mk g : Gal F ⧸ N))⁻¹ * g ∈ N :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : Gal F ⧸ N))
  have := mul_mem (h2 (QuotientGroup.mk g : Gal F ⧸ N)) (Subgroup.mem_subgroupOf.1 e)
  simpa [mul_assoc] using this
variable {k : Fld}
def rs (h : F ≤ k) (ρ : Gal F →* Mat n ℂ) : Gal k →* Mat n ℂ := ρ.comp (Subgroup.inclusion (Gal_anti h))
omit [NumberField F] in
lemma irred_rs_of_irred (h : F ≤ k) {L : Fld} {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ L) (hi : Irred ρ)
    (e : ∀ g : Gal F, ∃ g' : Gal F, (g' : G) ∈ Gal k ∧ (g' : G)⁻¹ * g ∈ Gal L) : Irred (rs h ρ) :=
  ⟨hi.1, fun V hV => hi.2 V fun g v hv => by
    obtain ⟨g', m, c⟩ := e g
    have a : ρ (g'⁻¹ * g) = 1 := t _ c
    have b : ρ g' * ρ (g'⁻¹ * g) = ρ g := by rw [← map_mul]; simp
    rw [← b, a, mul_one]
    exact hV ⟨g', m⟩ v hv⟩
omit [NumberField F] in
lemma weilTrace_restrict (x : Pt) (h : F ≤ x.k) (ρ : Gal F →* Mat n ℂ) : TotallyRealFunctoriality.trW x (rs h ρ) = restrictConjCharacter x.W 1 (ch ρ) := funext fun g => by
  by_cases hg : g ∈ x.W
  · have m := ((weil.le x).2 hg).2
    rw [TotallyRealFunctoriality.trW, dif_pos ⟨hg, m⟩, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
    exact (subgroupExtendByZero_of_mem₂ (fun g : Gal F => (ρ g).trace) (Gal_anti h m)).symm
  · rw [TotallyRealFunctoriality.trW, dif_neg (fun c => hg c.1), restrictConjCharacter_of_not_mem hg]
theorem pi_k (h5 : C5k) {L : Fld} (fL : FiniteDimensional ℚ L) (tr : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal L) (hN : GalOver F L)
    {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ L) (hi : Irred ρ) (Q : QuadraticTowerSquare F)
    (e : ∀ g : Gal F, ∃ g' : Gal F, (g' : G) ∈ Gal Q.k ∧ (g' : G)⁻¹ * g ∈ Gal L) :
    ∃ T : CF Q.k, T.f.Unitary ∧ T.rk = n ∧ ∀ P hP, LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt Q.k P hP) {T} = restrictConjCharacter (PolarisedDeformation.pt Q.k P hP).W 1 (ch ρ) := by
  have nL : NumberField (L ⊔ Q.k : Fld) := { to_finiteDimensional := fd_sup fL inferInstance }
  have cL : IsCMField (L ⊔ Q.k : Fld) := LocalLanglandsCorrespondence.fx.isCM_sup_real L Q.k tr
  obtain ⟨T, a, b, c⟩ := h5 Q.k Q.base n (rs Q.le ρ) (L ⊔ Q.k) ⟨le_sup_right, fun g hg h hh => mem_Gal_sup.2
    ⟨hN.2 g (Gal_anti Q.le hg) h (mem_Gal_sup.1 hh).1, mul_mem (mul_mem hg (mem_Gal_sup.1 hh).2) (inv_mem hg)⟩⟩
    (fun g hg => t ⟨g, Gal_anti Q.le g.2⟩ (mem_Gal_sup.1 hg).1) (irred_rs_of_irred Q.le t hi e)
  exact ⟨T, a, b, fun P hP => (c P hP).trans (weilTrace_restrict _ Q.le ρ)⟩
theorem place_eq_place_point {k : Fld} [NumberField k] (w : AutomorphicTensorProduct.Pl k) : w = (PolarisedDeformation.pt k (ptV k w).P (ptV k w).max).v :=
  IsDedekindDomain.HeightOneSpectrum.ext (ptV k w).ov.symm
theorem weilChar_congr_place {k : Fld} [NumberField k] {P : Ideal Zb} {m : P.IsMaximal} {v v' : AutomorphicTensorProduct.Pl k} (o : P.under (𝓞 k) = v.asIdeal)
    (o' : P.under (𝓞 k) = v'.asIdeal) (f f' : FiniteDimensional ℚ k) (h : v = v') (T : CF k) :
    LocalLanglandsCorrespondence.wI (Pt.mk k f v P m o) {T} = LocalLanglandsCorrespondence.wI (Pt.mk k f' v' P m o') {T} := by
  subst h; rfl
theorem par_k (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) {k : Fld} [NumberField k] (hF : F ≤ k) {M : Fld} (fM : FiniteDimensional ℚ M)
    {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ M) (T : CF k) (u : T.f.Unitary)
    (e : ∀ P hP, LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) {T} = restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (ch ρ)) (w : AutomorphicTensorProduct.Pl k) :
    T.f.par (ptV k w) = psi ρ (ptV k w) := by
  refine localParameter_eq_of_weilChar_eq S hs hr T u w _ (small_psi fM t _ hF) ?_
  exact (weilChar_congr_place (ptV k w).ov (PolarisedDeformation.pt k _ (ptV k w).max).ov (ptV k w).fd (PolarisedDeformation.pt k _ (ptV k w).max).fd
    (place_eq_place_point w) T).trans ((e _ (ptV k w).max).trans (parameterChar_artinParameter fM t _ hF).symm)
theorem sat_k (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) {k : Fld} [NumberField k] (hF : F ≤ k) {L : Fld}
    (fL : FiniteDimensional ℚ L) (hN : GalOver F L) {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ L) (T : CF k) (u : T.f.Unitary)
    (e : ∀ P hP, LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) {T} = restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (ch ρ)) :
    ∀ᶠ x in cofinite, satI {T} x = (SymmetricPowerDeduction.Loc.sat (psi ρ (ptV F (und hF x)))).map (· ^ fd hF x) := by
  obtain ⟨B, hB⟩ := GaloisRepresentationBasics.ae_ram L fL
  filter_upwards [sph_ev I {T}, (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem] with w h1 h2
  rw [satake_eq_satake_localParameter I S _ h1, show LocalLanglandsCorrespondence.parI (ptV k w) {T} = T.f.par (ptV k w) from Multiset.singleton_bind _ _,
    par_k S hs hr hF fL t T u e w]
  exact sat_psi hF fL hN t w (hB _ (ptV k w).max (LB.not_mem_badPlaces_iff.1 h2))
end TotallyRealFunctoriality.ArtinLocalParameters₃
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {F : Fld} [NumberField F] {n : ℕ}
omit [NumberField F] in
lemma rank_pos' {F : Fld} [NumberField F] {A : Isob F} (h : A ≠ 0) : 0 < rank A := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem ha
  simpa [rank] using Or.inl a.2
lemma rank_one'' (π : CF F) : rank {π} = π.rk := by simp [rank]
lemma satakeOfSum_add {k : Fld} [NumberField k] (A B : Isob k) (v) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem one_form (I : AutomorphicTensorProduct.In) (hb : BCN) (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (tF : IsTotallyRealOrCM₂ F) (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)) (hQ : Q.Spl B)
    (U : Isob F) (T : CF Q.k) (sU : ∀ v ∉ B, SphI U v) (rk : rank U = rank {T}) (w : WBC Q.le U {T}) : ∃ π, U = {π} := by
  have U0 : U ≠ 0 := fun e => by
    subst e
    have := T.2
    have z : rank (0 : Isob F) = 0 := by simp [rank]
    rw [rank_one'', z] at rk
    change 0 = T.1.1 at rk
    omega
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero U0
  obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hπ
  by_cases e : U' = 0
  · exact ⟨π, by rw [e]; rfl⟩
  exfalso
  rw [← Multiset.singleton_add] at sU w
  obtain ⟨A₁, w₁, -, -, r₁⟩ := hb F Q B {π} tF hQ fun v hv a ha => sU v hv a (by simp [Multiset.mem_singleton.1 ha])
  obtain ⟨A₂, w₂, -, -, r₂⟩ := hb F Q B U' tF hQ fun v hv a ha => sU v hv a (by simp [ha])
  have s : A₁ + A₂ = {T} := hm _ _ _ (by
    filter_upwards [w, w₁, w₂] with x a b c
    rw [satakeOfSum_add, b, c, a, satakeOfSum_add, Multiset.map_add])
  have p₁ : A₁ ≠ 0 := fun e => by
    subst e
    have := rank_pos' (A := {π}) (by simp)
    have z : rank (0 : Isob Q.k) = 0 := by simp [rank]
    rw [z] at r₁
    omega
  have p₂ : A₂ ≠ 0 := fun e' => by
    subst e'
    have := rank_pos' e
    have z : rank (0 : Isob Q.k) = 0 := by simp [rank]
    rw [z] at r₂
    omega
  have := congrArg Multiset.card s
  rw [Multiset.card_add, Multiset.card_singleton] at this
  have := Multiset.card_pos.2 p₁
  have := Multiset.card_pos.2 p₂
  omega
theorem desc (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h5 : C5k) (hD : DescentFromSplitSquares) (hv : V4) (hb : BCN) (he : LocalLanglandsCorrespondence.ExT)
    (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (tF : IsTotallyRealOrCM₂ F) {L : Fld} (fL : FiniteDimensional ℚ L) (tr : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal L)
    (hN : GalOver F L) {ρ : Gal F →* Mat n ℂ} (t : IsTrivialOnGalois ρ L) (hi : Irred ρ) :
    ∃ π : CF F, π.f.Unitary ∧ π.rk = n ∧ ∀ v, π.f.par (ptV F v) = psi ρ (ptV F v) := by
  obtain ⟨B₀, hB₀⟩ := exists_B0 fL hN
  let R : ∀ Q : QuadraticTowerSquare F, Isob Q.k → Prop := fun Q A => ∃ T : CF Q.k, A = {T} ∧ T.f.Unitary ∧ T.rk = n ∧
    ∀ P hP, LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt Q.k P hP) {T} = restrictConjCharacter (PolarisedDeformation.pt Q.k P hP).W 1 (ch ρ)
  obtain ⟨U, hU⟩ := hD F (fun v => SymmetricPowerDeduction.Loc.sat (psi ρ (ptV F v))) R tF fun B => by
    obtain ⟨Q, q1, a, b, p₁, m₁, p₂, m₂, c⟩ := hv F (B ∪ B₀) tF
    obtain ⟨T, u, r, e⟩ := pi_k h5 fL tr hN t hi Q (hB₀ Q _ Finset.subset_union_right q1)
    exact ⟨Q, {T}, fun v hv => q1 v (Finset.mem_union_left _ hv), ⟨a, fun v hv => b v (Finset.mem_union_left _ hv),
      p₁, fun h => m₁ (Finset.mem_union_left _ h), p₂, fun h => m₂ (Finset.mem_union_left _ h), c⟩,
      ⟨T, rfl, u, r, e⟩, sat_k I S hs hr Q.le fL hN t T u e⟩
  have fin := sph_ev I U
  obtain ⟨π, rfl⟩ : ∃ π, U = {π} := by
    obtain ⟨Q, A, q1, -, ⟨T, rfl, u, r, e⟩, rk, w, -, -, -⟩ := hU (Set.Finite.toFinset fin)
    exact one_form I hb hm tF Q _ q1 U T (fun v hv => by_contra fun c => hv (fin.mem_toFinset.2 c)) rk w
  obtain ⟨Q, A, q1, -, ⟨T, rfl, uT, rT, eT⟩, rk, -, x, un, -⟩ := hU ∅
  have u : π.f.Unitary := un (fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact uT) π (Multiset.mem_singleton_self _)
  refine ⟨π, u, ?_, fun v => ?_⟩
  · rw [rank_one'', rank_one'', rT] at rk; exact rk
  obtain ⟨Q, A, q1, -, ⟨T, rfl, uT, rT, eT⟩, -, -, x, -, -⟩ := hU {v}
  have hx := (ptV F v).max
  let y : Pt := PolarisedDeformation.pt Q.k (ptV F v).P (ptV F v).max
  have l : (ptV F v).IsLocalExtension y := ⟨Q.le, rfl⟩
  have eD : (ptV F v).D = y.D := le_antisymm
    (fun g hg => ⟨hg.1, T3.dec_le Q q1 (Finset.mem_singleton_self _) hx (ptV F v).ov hg⟩)
    fun g hg => ⟨hg.1, Gal_anti Q.le hg.2⟩
  have eW : y.W = (ptV F v).W := by
    rw [(weil.sub _ _ l).1]
    exact inf_eq_left.2 fun g hg => (eD ▸ (weil.le (ptV F v)).2 hg : g ∈ y.D).2
  refine localParameter_eq_of_weilChar_eq S hs hr π u v _ (small_psi fL t _ le_rfl) ?_
  rw [parameterChar_artinParameter fL t _ le_rfl, ← he _ y l {π} {T} eD x, eT, eW]
end TotallyRealFunctoriality.ArtinLocalParameters₃
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open SymmetricPowerDeduction WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.ArtinLocalParameters₂
section
variable {k : Fld} [NumberField k]
def localParameterAddHom (x : Pt) : Isob x.k →+ Par x where
  toFun A := LocalLanglandsCorrespondence.parI x A
  map_zero' := rfl
  map_add' _ _ := Multiset.add_bind _ _ _
def reH (w : RP k) : Isob k →+ Multiset (SymmetricPowerDeduction.RI × ℝ) where
  toFun A := realParameterOfSum A w
  map_zero' := rfl
  map_add' _ _ := Multiset.add_bind _ _ _
def toI (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) : Isob k := S.map fun p => ofUnitaryCusp p.1
lemma localParameter_toI_eq_recS_fin {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k} (u : TotallyRealAndCMFunctoriality.Unitary S) (v) : LocalLanglandsCorrespondence.parI (ptV k v) (toI S) = (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v := by
  rw [LocalLanglandsCorrespondence.parI, toI, Multiset.bind_map]
  refine Multiset.bind_congr fun p hp => ?_
  rw [u p hp]
  simp [TotallyRealAndCMFunctoriality.cuspidalLocalParameters, SymmetricPowerDeduction.Loc.shift, ofUnitaryCusp]
lemma realParameterOfSum_toI_eq_recS_re {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k} (u : TotallyRealAndCMFunctoriality.Unitary S) (w) : realParameterOfSum (toI S) w = (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w := by
  rw [realParameterOfSum, toI, Multiset.bind_map]
  refine Multiset.bind_congr fun p hp => ?_
  rw [u p hp]
  simp [TotallyRealAndCMFunctoriality.cuspidalLocalParameters, ofUnitaryCusp]
lemma unitary_toI {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k} : AutomorphicTensorProduct.Unit (toI S) := fun π hπ => by
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hπ
  exact p.1.2.2
end
theorem ind_S (h1 : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField) {F K : TotallyRealSubfield} (h : F ≤ K) (σ : UC K.K) {φ : W0.Fam K} (e : UC.par σ = φ) :
    ∃ A : Isob F.K, AutomorphicTensorProduct.Unit A ∧ (∀ v, LocalLanglandsCorrespondence.parI (ptV F.K v) A = AutomorphicData.InduceFamily h φ (.inl v)) ∧
      ∀ w : TotallyRealFieldInfinitePlace F, realParameterOfSum A ⟨w, F.tr.isReal w⟩ = AutomorphicData.InduceFamily h φ (.inr w) := by
  subst e
  have := F.tr
  have := K.tr
  obtain ⟨S, u, i1, i2⟩ := h1 F.K K.K h K.tr σ
  refine ⟨toI S, unitary_toI, fun v => ?_, fun w => ?_⟩
  · rw [localParameter_toI_eq_recS_fin u, i1 v]
    exact (_root_.AutomorphicRepresentationsGL.CM.globalInduction_finite_eq (R := rest galoisHodgeTateData₂) h (UC.par σ) v).symm
  · rw [realParameterOfSum_toI_eq_recS_re u, i2 ⟨w, _⟩]
    have : IsEmpty (CP K.K) := ⟨TotallyRealAndCMFunctoriality.Br.no_complexPlace⟩
    refine Eq.trans ?_ ((_root_.AutomorphicRepresentationsGL.CM.reP_IndF_eq_sum h _ w).symm.trans (TotallyRealAndCMFunctoriality.Br.realParam_eq _ _))
    rw [Finset.univ_eq_empty (α := CP K.K), Finset.filter_empty, Finset.sum_empty, add_zero]
    refine Finset.sum_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ e => Subtype.ext e)
      (fun w hw => ⟨⟨w, IsTotallyReal.isReal w⟩, ?_, rfl⟩) fun w _ => (TotallyRealAndCMFunctoriality.Br.realParam_eq (E := K) (UC.par σ) w.1).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
theorem even' (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h5 : C5k) (hD : DescentFromSplitSquares) (hv : V4) (hb : BCN) (he : LocalLanglandsCorrespondence.ExT)
    (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (h1 : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField) {F L : TotallyRealSubfield} (hg : SymmetricPowerDeduction.Gal F L) {n : ℕ} {ρ : GG F →* WeilDeligneTheory.Mat n ℂ}
    (hρ : AutomorphicRepresentationsGL.ArtinLocalParameters₂.IsTrivialOnGaloisGroup ρ L.K) (hi : WeilDeligneTheory.Irred ρ) : ∃ π : UC F.K, π.1.1 = n ∧ UC.par π = artinLocalParameters F (ch ρ) := by
  have tr : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ CharactersWithLocalConditions.Gal L.K := fun c ⟨φ, hc⟩ => by
    have := WeilDeligneTheory.conj_mem hc L 1
    rwa [inv_one, one_mul, mul_one] at this
  obtain ⟨π, u, r, fin⟩ := desc I S hs hr h5 hD hv hb he hm (.inl F.tr) L.fd tr hg (ρ := ρ) hρ hi
  obtain ⟨J, _, m, E, h, χ, hE, hsum, -⟩ := brauerG hg hρ
  have ex : ∀ i, ∃ A : Isob F.K, AutomorphicTensorProduct.Unit A ∧ (∀ v, LocalLanglandsCorrespondence.parI (ptV F.K v) A = AutomorphicData.InduceFamily (W := W0) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) (.inl v)) ∧
      ∀ w : TotallyRealFieldInfinitePlace F, realParameterOfSum A ⟨w, F.tr.isReal w⟩ = AutomorphicData.InduceFamily (W := W0) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) (.inr w) := fun i => by
    obtain ⟨σ, -, e⟩ := exists_hecke_of_finite_order_character ClassFieldsTheory.classFieldTheory_of_reciprocity LocalCoefficients.locF_holds LocalCoefficients.locInf (LocalCoefficients.ht S) L.fd (hE i).2
    exact ind_S h1 (h i) σ e
  choose A uA fA rA using ex
  let X₁ : Isob F.K := {π} + ∑ i, (-m i).toNat • A i
  let X₂ : Isob F.K := ∑ i, (m i).toNat • A i
  have art := artin (R := rest galoisHodgeTateData₂) hρ J m E h χ (fun i => (hE i).2) hsum
  have pe : ∀ v, LocalLanglandsCorrespondence.parI (ptV F.K v) X₁ = LocalLanglandsCorrespondence.parI (ptV F.K v) X₂ := fun v => by
    have a := art (.inl v)
    change localParameterAddHom (ptV F.K v) X₁ = localParameterAddHom (ptV F.K v) X₂
    simp only [X₁, X₂, map_add, map_sum, map_nsmul]
    have f : ∀ i, localParameterAddHom (ptV F.K v) (A i) = _ := fun i => fA i v
    simp only [f]
    refine Eq.trans (congrArg (· + _) ?_) a
    exact (Multiset.singleton_bind _ _).trans (fin v)
  have e : X₁ = X₂ := hm _ _ _ (by
    filter_upwards [sph_ev I X₁, sph_ev I X₂] with v a b
    rw [satake_eq_satake_localParameter I S _ a, satake_eq_satake_localParameter I S _ b, pe])
  refine ⟨⟨π.1, π.2, u⟩, r, funext fun v => ?_⟩
  rcases v with v | w
  · exact fin v
  · have a := art (.inr w)
    have b := congrArg (reH ⟨w, F.tr.isReal w⟩) e
    simp only [X₁, X₂, map_add, map_sum, map_nsmul] at b
    have f : ∀ i, reH ⟨w, F.tr.isReal w⟩ (A i) = _ := fun i => rA i w
    simp only [f] at b
    have c : reH ⟨w, F.tr.isReal w⟩ {π} = π.f.parR ⟨w, F.tr.isReal w⟩ := Multiset.singleton_bind _ _
    rw [c] at b
    exact add_right_cancel (b.trans a.symm)
end TotallyRealFunctoriality.ArtinLocalParameters₃
end
end
section
open NumberField Filter
open scoped Classical Pointwise NumberField Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL.ArtinLocalParameters₂
section
variable (S : SupercuspidalCorrespondenceExists)
include S
theorem bas : Bas := ⟨LocalCoefficients.inv, LocalCoefficients.cusps, LocalCoefficients.habs, LocalCoefficients.conj, LocalCoefficients.gl1, LocalCoefficients.cc, LocalCoefficients.locF_holds, LocalCoefficients.locInf, LocalCoefficients.complexConjLocalComponents_holds, LocalCoefficients.locConj,
  recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S)⟩
theorem char_par' (x : Pt) (χ : Hecke x.k) : χ.cusp.par x = parameterOfQuasicharacter x (χ.loc x.v) :=
  (LocalCoefficients.Det.par_eq S (χ.isLoc x.v)).trans (((LocalCoefficients.recs S).1 x).gl1 _ (χ.loc_cont x.v))
theorem par_tw' {K : TotallyRealSubfield} (ρ χ : UC K.K) (h : χ.1.1 = 1) (v) : UC.par (ρ.tw χ) v = tenP (UC.par ρ v) (UC.par χ v) := by
  obtain ⟨c, h1, -, h2⟩ := χ.rank_one h
  rcases v with v | w
  · rw [(AutomorphicLFunctionHypotheses.par_congr (h2 ρ)).1, (AutomorphicLFunctionHypotheses.par_congr h1).1, char_par' S (pt K v) c]
    exact (LocalCoefficients.Det.parOps S _ (pt K v) ρ.1.2).2.1 c
  · rw [(AutomorphicLFunctionHypotheses.par_congr (h2 ρ)).2, (AutomorphicLFunctionHypotheses.par_congr h1).2]
    exact tw_parR (bas S) _ _ _
end
theorem artinAutomorphy_of_hypotheses (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h5 : C5k) (hD : DescentFromSplitSquares) (hv : V4) (hb : BCN) (he : LocalLanglandsCorrespondence.ExT)
    (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (h1 : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField) : AutomorphicRepresentationsGL.C5 := by
  intro F N ρ c hi hs'
  obtain ⟨M, hM, t⟩ := open_ker c
  have : Nonempty (Fin N) := ⟨⟨0, hi.1⟩⟩
  have sg : ∀ v, ∃ e : Bool, ∀ c : GG F, IsConjAt F.K v c → ρ c = ((-1 : ℂ) ^ e.toNat) • 1 := fun v => by
    obtain ⟨a, ha⟩ := hs' v _ (isConjAt_chosen_conjugation v)
    have sq : a * a = 1 := by
      have : ρ (cj F v * cj F v) = 1 := by
        rw [show cj F v * cj F v = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (isConjAt_chosen_conjugation v)), map_one]
      rw [map_mul, ha] at this
      simpa using congrFun (congrFun this ⟨0, hi.1⟩) ⟨0, hi.1⟩
    have all : ∀ c : GG F, IsConjAt F.K v c → ρ c = a • 1 := by
      rintro c ⟨φ, p1, p2⟩
      obtain ⟨ψ, q1, q2⟩ := isConjAt_chosen_conjugation v
      obtain ⟨g, hg⟩ := emb_rel φ ψ
      obtain rfl : twistedEmbedding₃ φ g = ψ := RingHom.ext hg
      have hu : (1 : G)⁻¹ * g ∈ CharactersWithLocalConditions.Gal F.K := infinitePlace_eq_iff_inv_mul_mem_gal.1 (p1.trans q1.symm)
      rw [inv_one, one_mul] at hu
      have e : c = ⟨g, hu⟩ * cj F v * ⟨g, hu⟩⁻¹ := eq_mul_inv_of_mul_eq (Subtype.ext
        (AlgEquiv.ext fun z => φ.injective ((p2 _).trans (q2 z).symm)))
      rw [e, map_mul, map_mul, ha, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul, mul_inv_cancel, map_one]
    rcases mul_self_eq_one_iff.1 sq with rfl | rfl
    exacts [⟨false, by simpa using all⟩, ⟨true, by simpa using all⟩]
  choose j hj using sg
  obtain ⟨η, M', hM', t', e2, s⟩ := exists_eta F j
  obtain ⟨N', hN, -, l1, l2⟩ := exists_normal_gal_le_gal hM hM'
  let η' := (Units.coeHom ℂ).comp η
  obtain ⟨L, hg, tL⟩ := exists_L (ρ := twR η' ρ) hN
    (fun g b => by simp [twistRep_apply₅, η', t g (l1 b), t' g (l2 b)])
    fun v c h => by simp [twistRep_apply₅, η', hj v c h, s v c h, smul_smul, ← mul_pow]
  obtain ⟨π, r, hπ⟩ := even' I S hs hr h5 hD hv hb he hm h1 hg tL (hi.tw η')
  obtain ⟨χ, r1, hχ⟩ := exists_hecke_of_finite_order_character ClassFieldsTheory.classFieldTheory_of_reciprocity LocalCoefficients.locF_holds LocalCoefficients.locInf (LocalCoefficients.ht S) hM' t'
  have e : twR η' (twR η' ρ) = ρ := MonoidHom.ext fun g => by
    rw [twistRep_apply₅, twistRep_apply₅, smul_smul, ← map_mul]
    simp [η', e2 g]
  have p : UC.par (π.tw χ) = artinLocalParameters F (ch ρ) := funext fun v => by
    rw [par_tw' S π χ r1, hπ, hχ]
    exact congrFun ((tensor_character_artinParameter (R := rest galoisHodgeTateData₂) hM' tL t').trans (congrArg (fun x => artinLocalParameters F (ch x)) e)) v
  obtain ⟨_, -, -, h2⟩ := χ.rank_one r1
  exact ⟨π.tw χ, (congrArg Sigma.fst (h2 π)).trans r, p⟩
end TotallyRealFunctoriality.ArtinLocalParameters₃
namespace TotallyRealFunctoriality
theorem c5_of_c1 (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h5 : C5k) (hD : DescentFromSplitSquares) (hv : V4) (hb : BCN) (he : LocalLanglandsCorrespondence.ExT)
    (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (h1 : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField) : TotallyRealAndCMFunctoriality.ArtinAutomorphyTotallyReal := TotallyRealAndCMFunctoriality.c5_of (ArtinLocalParameters₃.artinAutomorphy_of_hypotheses I S hs hr h5 hD hv hb he hm h1)
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.ArtinLocalParameters₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {F K : Fld} [NumberField F] [NumberField K]
def chH (x : Pt) : Par x →+ (G → ℂ) where
  toFun := chP x
  map_zero' := rfl
  map_add' a b := by simp [chP]
lemma placesOver_eq_toFinset (h : F ≤ K) (v : AutomorphicTensorProduct.Pl F) : BaseChangeAndInduction.ov h v = (AutomorphicRepresentationsGL.finite_placeLiesOver h v).toFinset := Finset.ext fun w => by
  rw [Set.Finite.mem_toFinset]
  let _ := (incl h).toAlgebra
  exact mem_placesOver_iff₃
theorem par_ind (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h : F ≤ K) (σ : UC K) (A : Isob F) (uA : AutomorphicTensorProduct.Unit A)
    (e : IsWeilInduction h {ofUnitaryCusp σ} A) (v : AutomorphicTensorProduct.Pl F) :
    LocalLanglandsCorrespondence.parI (ptV F v) A = AutomorphicRepresentationsGL.indFin h (fun w => σ.1.2.par (ptV K w)) v := by
  refine (hs S).1 _ _ _ (fun a ha => ?_) (fun a ha => ?_) (((hr S _).2 _ _).1.1 ?_)
  · obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
    exact ((hs S).2 F ρ v (uA ρ hρ)).1 a m
  · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 m
    exact ((hs S).2 K (ofUnitaryCusp σ) w σ.2.2).1 b hb
  · refine (e v).trans ?_
    change _ = chH _ _
    rw [AutomorphicRepresentationsGL.indFin, map_sum, ← placesOver_eq_toFinset]
    refine Finset.sum_congr rfl fun w hw => ?_
    have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := by
      have := Finset.mem_coe.2 ((placesOver_eq_toFinset h v) ▸ hw)
      simpa using this
    rw [show LocalLanglandsCorrespondence.wI (ptV K w) {ofUnitaryCusp σ} = chP (ptV K w) (σ.1.2.par (ptV K w)) by rw [LocalLanglandsCorrespondence.wI, LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]; rfl]
    exact (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced (_root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) _).symm
theorem automorphicInduction_totallyReal (S : SupercuspidalCorrespondenceExists) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (ha : WeakInductionRealOrCM) (hx : X2) (hi : ReInd) : TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField := by
  intro F K _ tF _ h tK σ
  have tK' : IsTotallyReal K := tK
  obtain ⟨A, uA, w⟩ := ha F K h (.inl tF) (.inl tK') {ofUnitaryCusp σ} (AutomorphicTensorProduct.unit_one.2 σ.2.2)
  have ind := (hx F K h (.inl tF) (.inl tK') A {ofUnitaryCusp σ} uA (AutomorphicTensorProduct.unit_one.2 σ.2.2)).2 w
  obtain ⟨T, -, un, fin, re, -⟩ := hd S F A
  refine ⟨T, un uA, fun v => (fin v).trans (par_ind S hs hr h σ A uA ind v), fun v => (re v).trans ?_⟩
  refine (hi F K h {ofUnitaryCusp σ} A (AutomorphicTensorProduct.unit_one.2 σ.2.2) uA w v).trans ?_
  congr 1
  · exact Finset.sum_congr rfl fun u _ => Multiset.singleton_bind _ _
  · exact Finset.sum_congr rfl fun u _ => congrArg _ (Multiset.singleton_bind _ _)
end TotallyRealFunctoriality.ArtinLocalParameters₃
namespace TotallyRealFunctoriality
theorem c5 (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h5 : C5k) (hD : DescentFromSplitSquares) (hv : V4) (hb : BCN)
    (he : LocalLanglandsCorrespondence.ExT) (hm : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (ha : WeakInductionRealOrCM) (hx : X2) (hi : ReInd) : TotallyRealAndCMFunctoriality.ArtinAutomorphyTotallyReal :=
  c5_of_c1 I S hs hr h5 hD hv hb he hm (ArtinLocalParameters₃.automorphicInduction_totallyReal S hd hs hr ha hx hi)
end TotallyRealFunctoriality
end
end
