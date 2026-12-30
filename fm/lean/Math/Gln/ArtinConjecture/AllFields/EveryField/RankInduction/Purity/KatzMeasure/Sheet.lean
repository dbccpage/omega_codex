import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaCharacterProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.OnSheet
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.NumberedFrameDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.MassesMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
open IsLocalRing Gal Filter Function ArtinSoluble.CA
open ArtinSoluble (Iwasawa MatRep PComplete)
open ArtinSoluble.Iwasawa (integral mapCoeff)
open Pat (OO)
open TowerConstituents (Fine)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔵 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {R Λ Λ' B K K' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] [CommRing B]
  [Field K] [Field K'] {s : Bool}

def Mass (s : Bool) (v : (𝔷.zetaAlphabet true S).L → R) (μ : Iwasawa R (BlockStep₂.ClassGroupModTorsion T)) : Prop :=
  ∀ U g l, BlockStep₂.IsCoset U g l → ∃ h, v ⟨((none, s), ⟨T, U, g, 0⟩), h⟩ = integral μ l

theorem int_map (f : Λ →+* R) (μ : Iwasawa Λ (BlockStep₂.ClassGroupModTorsion T)) (l) : integral (mapCoeff _ f μ) l = f (integral μ l) := ArtinSoluble.Iwasawa.integral_map f.toAddMonoidHom (by simp) l
theorem int_mul (c : R) (μ : Iwasawa R (BlockStep₂.ClassGroupModTorsion T)) (l) : integral (algebraMap R _ c * μ) l = c * integral μ l :=
  ArtinSoluble.Iwasawa.integral_map (.mulLeft c) (ArtinSoluble.Iwasawa.coeff_proj_algebraMap_mul c μ) l

theorem mul_mem_of (𝔊 : Subring (R × B)) {μ ν : Iwasawa R (BlockStep₂.ClassGroupModTorsion T)} {μ' ν' : Iwasawa B (BlockStep₂.ClassGroupModTorsion T)} (a : ∀ U g l, BlockStep₂.IsCoset U g l → (integral μ l, integral μ' l) ∈ 𝔊)
    (b : ∀ U g l, BlockStep₂.IsCoset U g l → (integral ν l, integral ν' l) ∈ 𝔊) {U g l} (h : BlockStep₂.IsCoset U g l) : (integral (μ * ν) l, integral (μ' * ν') l) ∈ 𝔊 := by
  obtain ⟨V, rfl⟩ := (Rat.LinkedModules.RigidFaces.tors_iff (U := U)).1 fun t f => by
    have e : BlockStep₂.ClassGroupModTorsion.mk T t = 1 := (QuotientGroup.eq_one_iff (N := BlockStep₂.tor T) t).2 (Subgroup.le_topologicalClosure _ f)
    have := h (t * g)
    rw [map_mul, e, one_mul, h g] at this
    simpa using this
  obtain rfl := (Rat.LinkedModules.RigidFaces.coset_eq h).symm.trans (Rat.LinkedModules.RigidFaces.coset_eq (Rat.LinkedModules.RigidFaces.ind_coset V g))
  have a := fun g => a _ g _ (Rat.LinkedModules.RigidFaces.ind_coset V g)
  have b := fun g => b _ g _ (Rat.LinkedModules.RigidFaces.ind_coset V g)
  have := Fintype.ofFinite (BlockStep₂.ClassGroupModTorsion T ⧸ V.toSubgroup)
  have su : ∀ x : BlockStep₂.ClassGroupModTorsion T ⧸ V.toSubgroup, ∃ g, QuotientGroup.mk (BlockStep₂.ClassGroupModTorsion.mk T g) = x := QuotientGroup.mk_surjective.comp Rat.LinkedModules.RigidFaces.mk_surj
  simp only [ArtinSoluble.Iwasawa.integral_ind, map_mul, CancellationLemmas₂.coeff_mul, prod_mk_sum] at a b ⊢
  refine sum_mem fun x _ => ?_
  generalize x⁻¹ * _ = y
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (su x) (su y)
  exact 𝔊.mul_mem (a x) (b y)

theorem isRep [IsCNL B] {f : 𝒰 (OO W) D.K n →+* B} (l : IsLocalHom f) (le : sols (OO W) n T ≤ RingHom.ker f) {ρ : MatRep D.K.G (Fin (n + 1)) B}
    (e : ∀ g i j, ρ g i j = f ((uS (OO W) D.K n).mat g i j)) (s) : (bif s then MC.dualRep ρ else ρ).IsRep B T.set := by
  obtain ⟨r, a, u, c⟩ := DirectSums.exists_mat f le
  obtain rfl : ρ = r := MonoidHom.ext fun g => Matrix.ext fun i j => (e g i j).trans (a g i j).symm
  have c := c inferInstance l
  have hp : ¬ IsUnit (p : B) := fun h => IsScal.p_mem (O := OO W) (by simpa using (l.1 p (by rwa [map_natCast])).map (Ser.const (OO W)))
  cases s
  · exact ⟨hp, c, u⟩
  · exact ⟨hp, fun i j => (c j i).comp continuous_inv, fun g m => (congrArg Matrix.transpose (u g⁻¹ (by
      obtain ⟨w, a, b⟩ := m; exact ⟨w, a, inv_mem b⟩))).trans Matrix.transpose_one⟩

theorem xi_one [IsCNL B] [PComplete p B] (z : n = 0) {ρ : MatRep D.K.G (Fin (n + 1)) B} (h : ρ.IsRep B T.set) {χ : D.K.G →* Bˣ} (e : ∀ g, (χ g).1 = ρ g 0 0) :
    BlockStep₂.xi T ρ = BlockStep₂.xi T (.ofChar χ) := by
  subst z
  have e (g : D.K.G) (i j : Unit) : ArtinSoluble.MatRep.ofChar χ g i j = ρ g 0 0 := (mul_one _).trans (e g)
  have k : (ArtinSoluble.MatRep.ofChar χ).IsRep B T.set := ⟨h.1, fun i j => by simp only [e]; exact h.2 0 0, fun g m => Matrix.ext fun i j => by rw [e, h.3 g m]; rfl⟩
  unfold BlockStep₂.xi ArtinSoluble.MatRep.SelmerDeterminant ArtinSoluble.MatRep.selmerDetGenerator
  rw [ArtinSoluble.Selmer.selIdeal_congr (by have := D.B.seven_le; omega) (.xi D.K.le T.isLevel) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG k) fun g => by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charpoly, Matrix.det_unique]
    simp only [Matrix.charmatrix_apply_eq, ArtinSoluble.MatRep.twistBy_apply, e]]

variable (S 𝔶 𝔷) in
structure Sheet (f : 𝒰 (OO W) D.K n →+* Λ) (s : Bool) (μ : ∀ T : D.K.Lev, Iwasawa Λ (BlockStep₂.ClassGroupModTorsion T)) : Prop where
  fin : f.Finite
  ker : RingHom.ker f = Cond.locus {} 𝔶 S
  mass : ∀ {T}, BlockStep₂.IsDeepModulus S T → ∀ {R : Type} [CommRing R] {e : Λ →+* R} {g}, e.comp f = g → Fine S 𝔶 g → Mass s ((𝔷.zetaAlphabet true S).val 𝔶 g) (mapCoeff _ e (μ T))
  xi : ∀ {T}, BlockStep₂.IsDeepModulus S T → ∀ {B : Type} [CommRing B] [IsCNL B] [PComplete p B] {e : Λ →+* B} {g}, e.comp f = g → IsLocalHom e → ∀ ρ : MatRep D.K.G (Fin (n + 1)) B,
    (∀ a i j, ρ a i j = g ((uS (OO W) D.K n).mat a i j)) → Associated (mapCoeff _ e (μ T)) (BlockStep₂.xi T (bif s then MC.dualRep ρ else ρ))

variable (𝔱) in
theorem ready (y : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S := by
  filter_upwards [high_le (far_isLevel.and y.1.eventually_isUnobstructed), y.2, y.1.unram, (mem_inf_of_right (mem_principal_self _) : {S | S.Large} ∈ high A)] with S a l u h
  exact ⟨y.1, a.1.1, h, a.2, (l _ _).isLine, u⟩

variable (𝔷 s) in
set_option maxHeartbeats 400000 in
theorem exists_sheet (y : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S ∧ ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (f : _ →+* Λ) (μ : _), Sheet S 𝔶 𝔷 f s μ := by
  filter_upwards [ready 𝔱 y, 𝔷.katz_xi y] with S r H
  obtain ⟨Λ, _, c, _, f, j, ρ, fin, inj, ej, eρ, H⟩ := H
  choose! μ as ms using H s
  clear H
  have ker : RingHom.ker f = Cond.locus {} 𝔶 S := by rw [← f.ker_comp_of_injective inj, ej, TowerConstituents.ker_gen]
  have := (TowerConstituents.nice r).prime
  refine ⟨r, Λ, _, c, f, μ, fin, ker, ?_, ?_⟩
  · rintro T m R _ e _ rfl F U g l co
    obtain ⟨h, v⟩ := ms T m U g l co
    obtain ⟨𝔭, N, un⟩ := F.2
    obtain ⟨a, c, nc, th⟩ := (TowerConstituents.rat (𝔞 := 𝔷.zetaAlphabet true S) r N ⟨_, h⟩).2
    have q := (TowerConstituents.fine (s := gen (Cond.locus {} 𝔶 S)) N (TowerConstituents.ker_gen _).ge ((TowerConstituents.ker_gen _).trans_le N.ge)).spec r th
    have q : f c * integral (μ T) l = f a := inj (by rw [j.map_mul, ← v, ← j.comp_apply, ← j.comp_apply, ej]; exact q)
    exact ⟨h, (un c nc).mul_left_cancel ((F.spec r th).trans (by rw [int_map, e.comp_apply, e.comp_apply, ← e.map_mul, q]))⟩
  · rintro T m B _ _ _ e _ rfl _ σ h
    obtain rfl : σ = ρ.map e := MonoidHom.ext fun g => Matrix.ext fun i j => (h g i j).trans (congrArg (fun x : Mat n Λ => e (x i j)) (eρ g).symm)
    have lf : IsLocalHom f := ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f fin.to_isIntegral _))
    rw [show (bif s then MC.dualRep (ρ.map e) else ρ.map e) = (bif s then MC.dualRep ρ else ρ).map e by cases s <;> rfl]
    exact ((as T m).map (mapCoeff _ e)).trans (BlockStep₂.xi_map (isRep lf ((sols_anti m.le).trans (le_sup_left.trans ((TowerConstituents.nice r).ge.trans ker.ge)))
      (fun g i j => by rw [eρ, Matrix.map_apply]) s) e).symm

theorem nice_half {c k} (H : DirectSums.Half C c k) (r : Ready 𝔱 A (summand 𝔶 c k) S) {b'} (h : Clear b' (summand 𝔶 c k) S (summand 𝔰 c k)) (w : Btw (sums (OO W) C b S) 𝔵 (sum C 𝔰)) :
    Nice (Cond.locus {} (summand 𝔶 c k) S) (summand 𝔵 c k) (summand 𝔶 c k) := by
  have w : Btw (Cond.all (OO W) k {} S) (summand 𝔵 c k) (summand 𝔰 c k) := ⟨w.1.comap _,
    (sheet_le_all _).trans ((DirectSums.part_le H).trans (Ideal.comap_mono (zero_condition_all_le_sums.trans w.2))), (Ideal.comap_mono w.3).trans (DirectSums.summand_sum H).le⟩
  exact h.nice ⟨w.1, h.locus_le r.unob TowerConstituents.std.valid w, w.3⟩

theorem other_eq {g : 𝒰 (OO W) D.K n →+* R} (h : sums (OO W) C b S ≤ RingHom.ker g) :
    g.comp (C.other (OO W) D.K).toRingHom = g.comp (subMap (OO W) D.K n C.c' C.k').toRingHom :=
  RingHom.ext fun z => (RingHom.sub_mem_ker_iff g).1 (Ideal.mem_of_dvd _ (C.other_sub z) (h (zero_condition_all_le_sums (Ideal.mem_sup_right (Cond.Eqn.mem .w)))))

end ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
