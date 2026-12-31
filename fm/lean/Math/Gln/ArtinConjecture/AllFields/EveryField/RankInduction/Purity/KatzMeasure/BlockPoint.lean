import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzMeasure.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstituentsToStep
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.OpenConditions
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Statement
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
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

set_option maxHeartbeats 400000

theorem exists_selfNumbering [IsCNL B] [IsDomain B] (dp : S.IsDeep) (e : C.k' = 0) (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (g : 𝒰 (OO W) D.K n →+* B) [IsLocalHom g]
    (le : sums (OO W) C b S ≤ RingHom.ker g)
    (sp : ∀ v : EndLemmas.TamePrimeOfLevel S, ∃ x : Fin (n + 1) → B, ((uS (OO W) D.K n).dat.map g).Q v.1 = ∏ i, (Polynomial.X - Polynomial.C (x i))) :
    ∃ (f : OO ν.Λ →+* B) (χ : S.LevelClassGroup →* Bˣ), f.comp ν.oo = (g.comp (data (OO W) D.K n).toRingHom).comp (𝔱.fr n S).ι ∧
      (∀ a, (χ (S.toCl a)).1 = g.comp (subMap (OO W) D.K n C.c' C.k').toRingHom ((uS (OO W) D.K C.k').mat a 0 0)) ∧
      ∀ a, (ν.y.st.map (f.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = χ (S.art a) := by
  have z := zero_condition_all_le_sums.trans le
  have en : ends₃ (OO W) C S ≤ RingHom.ker (g.comp (C.data₃ (OO W) D.K).toRingHom) := fun _ m => z (ends_le m)
  have h := EndLemmas.isSum _ en
  have r : rel₀ (OO W) n S ≤ RingHom.ker ((g.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₀ (OO W) D.K).toRingHom) :=
    fun _ m => en (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₀ (OO W) D.K) m))
  have as {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Algebra (OO W) X] [Algebra (OO W) Y] [Algebra (OO W) Z] (g : Z →+* B) (a : Y →ₐ[OO W] Z) (b : X →ₐ[OO W] Y) :
      (g.comp a.toRingHom).comp b.toRingHom = g.comp (a.comp b).toRingHom := rfl
  rw [as, C.data₃_comp.1] at r
  rw [as, as, as, C.data₃_comp.1, C.data₃_comp.2.2] at h
  obtain ⟨χ, eχ, o⟩ := exists_one (S := S) e (g.comp (C.other (OO W) D.K).toRingHom) (RingHom.isLocalHom_comp _ _) fun _ m => z (DirectSums.other_le m)
  rw [as] at o
  rw [other_eq le] at eχ
  rw [← dat_eq] at sp
  have l := RingHom.isLocalHom_comp g (data (OO W) D.K n).toRingHom
  obtain ⟨δ, nb, eδ⟩ := number_end dp e _ l r sp h o
  obtain ⟨f, ⟨a, c⟩, -⟩ := ν.exists_point dp r nb
  exact ⟨f, χ, a, eχ, fun a => .trans (Units.ext (.trans (congrArg f (Sh.lim_red (Λ := ν.Λ) fun _ => (ν.y.δ (bif C.first then .last n else 0) a).1)) (c _ a))) (DFunLike.congr_fun eδ a)⟩

theorem kerOf_comp {L : Type} {E : Type} [Ring E] [Algebra K E] {g : R →+* K} {g' : R →+* K'} {ρ : L → E} {v : L → K'} (h : kerOf g ρ ≤ kerOf g' v) (i : Λ →+* R) :
    kerOf (g.comp i) ρ ≤ kerOf (g'.comp i) v :=
  TowerConstituents.IsFractionSpecialization.kerOf_le (fun r => by have := TowerConstituents.IsFractionSpecialization.of (f := ev g ρ) (f' := ev g' v) (algebraMap R _ (i r)); rwa [TowerConstituents.ev_C, TowerConstituents.ev_C] at this)
    (fun l => by simpa only [TowerConstituents.ev_X] using TowerConstituents.IsFractionSpecialization.of (f := ev g ρ) (f' := ev g' v) (TowerConstituents.X R l)) h

theorem kerOf_alg {L : Type} [Algebra B K] (x : R →+* B) (v : L → K) : kerOf ((algebraMap B K).comp x) v = kerOf x v := rfl

theorem map_meas (j : B →+* K) (e : Λ →+* B) (e' : Λ' →+* B) (c) (μ : Iwasawa Λ (BlockStep₂.ClassGroupModTorsion T)) (μ' l) :
    integral (algebraMap K _ (j c) * (mapCoeff _ (j.comp e) μ * mapCoeff _ (j.comp e') μ')) l = j (integral (algebraMap B _ c * (mapCoeff _ e μ * mapCoeff _ e' μ')) l) := by
  rw [int_mul, int_mul, j.map_mul, ← int_map, RingHom.map_mul, ArtinSoluble.Iwasawa.mapCoeff_mapCoeff, ArtinSoluble.Iwasawa.mapCoeff_mapCoeff]

variable (𝔷 b) in
theorem exists_spot (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (u : 𝔷.Units n S) d 𝔰 𝔵,
    ZetaOperatorFamily.KatzConst u → ZetaOperatorFamily.IsBd u C b d → Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums (OO W) C (C.c + b) S) 𝔵 (sum C 𝔰) → ∀ ν : NumberedSplittingAlgebra (𝔱.fr n S),
    ∃ (B K : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (_ : PComplete p B) (_ : Field K) (_ : Algebra B K) (g : 𝒰 (OO W) D.K n →+* B) (f : OO ν.Λ →+* B)
      (ρ : MatRep D.K.G (Fin (C.k + 1)) B) (χ : S.LevelClassGroup →* Bˣ) (v : (𝔷.zetaAlphabet true S).L → K) (μ : ∀ T : D.K.Lev, Iwasawa B (BlockStep₂.ClassGroupModTorsion T)),
      Injective (algebraMap B K) ∧ IsLocalHom g ∧ IsLocalHom f ∧ RingHom.ker g = 𝔵 ∧ (∀ a, f (ν.oo a) = g (data (OO W) D.K n ((𝔱.fr n S).ι a))) ∧
      (∀ a, ρ a = (((uS (OO W) D.K n).sub C.c C.k).mat a).map g) ∧ (∀ a, (χ (S.toCl a)).1 = g (((uS (OO W) D.K n).sub C.c' 0).mat a 0 0)) ∧
      (∀ a, (ν.y.st.map (f.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = χ (S.art a)) ∧
      (∀ M : GeometricPointModule (𝕋 (OO W) D.K n) (𝔷.zetaAlphabet true S).L, M.ker ≤ (𝔷.zetaAlphabet true S).Q 𝔶 C d 𝔵 → kerOf (M.g.comp (𝔱.fr n S).ι) M.ρ ≤ kerOf (f.comp ν.oo) v) ∧
      (∀ w, 𝔷.IsKatz (!C.first) v w → ∀ a, w a = algebraMap B K (integral (μ a.T) a.l)) ∧ ∀ T, BlockStep₂.IsDeepModulus S T → Associated (μ T)
        (BlockStep₂.xi T (bif C.first then ρ else MC.dualRep ρ) * BlockStep₂.xi T (.ofChar (bif C.first then χ.comp S.toCl.toMonoidHom else (χ.comp S.toCl.toMonoidHom)⁻¹))) := by
  have l₁ := (DirectSums.half₁ (C := C)).le
  have l₂ := (DirectSums.half₂ (C := C)).le
  filter_upwards [exists_sheet 𝔷 (!C.first) (y _ _ l₁), exists_sheet 𝔷 (!C.first) (y _ _ l₂), sums_smooth e y' b]
  rintro S ⟨r₁, Λ₁, _, _, f₁, μ₁, s₁⟩ ⟨r₂, Λ₂, _, _, f₂, μ₂, s₂⟩ sm u d 𝔰 𝔵 kc bd cl w ν
  have dp := TowerConstituents.deep r₁
  have q := w.1
  obtain ⟨N₁, N₂⟩ := niceAt e r₁ r₂ cl w
  obtain ⟨B, _, dB, cB, g, lg, kg, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, sp⟩ := exists_ring S (J := sols (OO W) n S) q (le_sup_left.trans (zero_condition_all_le_sums.trans w.2)) s₁.fin s₂.fin _ _
    (s₁.ker.trans_le N₁.ge) (s₂.ker.trans_le N₂.ge) (uS (OO W) D.K n).dat
  have pc : PComplete p B := .of_mem _ (EndLemmas.p_mem g lg)
  obtain ⟨K, fK, aK, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), Injective (algebraMap B K) := ⟨FractionRing B, inferInstance, inferInstance, IsFractionRing.injective _ _⟩
  obtain ⟨f, χ, ef, eχ, eδ⟩ := exists_selfNumbering dp e ν g (w.2.trans kg.ge) sp
  have kK := (g.ker_comp_of_injective inj).trans kg
  choose! c un ms using prod_mass (g := (algebraMap B K).comp g) (e₁ := (algebraMap B K).comp e₁) (e₂ := (algebraMap B K).comp e₂) e r₁ r₂ cl kc bd (sm 𝔰 cl)
    (by rw [kK]; exact w) s₁ s₂ (by rw [RingHom.comp_assoc, h₁, RingHom.comp_assoc]) (by rw [RingHom.comp_assoc, h₂, RingHom.comp_assoc])
  have so {c k : ℕ} (H : DirectSums.Half C c k) : sols (OO W) k S ≤ RingHom.ker (g.comp (subMap (OO W) D.K n c k).toRingHom) :=
    fun _ m => kg.ge (w.2 (zero_condition_all_le_sums (DirectSums.part_le H (Ideal.mem_sup_left m))))
  have lo (c k : ℕ) := RingHom.isLocalHom_comp g (subMap (OO W) D.K n c k).toRingHom
  obtain ⟨ρ, eρ, -⟩ := DirectSums.exists_mat _ (so (DirectSums.half₁ C))
  obtain ⟨σ, eσ, -⟩ := DirectSums.exists_mat _ (so (DirectSums.half₂ C))
  have : IsCNL (OO ν.Λ) := (𝔷.rings ν).cnl
  refine ⟨B, K, _, dB, cB, pc, fK, aK, g, f, ρ, χ, prodAt 𝔶 d ((algebraMap B K).comp g), fun T => algebraMap B _ (g (c T)) * (mapCoeff _ e₁ (μ₁ T) * mapCoeff _ e₂ (μ₂ T)),
    inj, lg, local_over (ν.ok dp).2.1 ef (RingHom.isLocalHom_comp _ _), kg, RingHom.congr_fun ef, fun a => Matrix.ext fun i j => ?_, fun a => ?_, eδ, fun M le => ?_, ?_, fun T m => ?_⟩
  · rw [Matrix.map_apply, DirectSums.sub_mat l₁]; exact eρ a i j
  · have := eχ a
    rw [e] at this l₂
    rw [DirectSums.sub_mat l₂]; exact this
  · have := kerOf_comp (le.trans (TowerConstituents.prod_le (𝔞 := 𝔷.zetaAlphabet true S) (d := d) (𝔮 := 𝔵) (s := gen 𝔵) r₁ N₁ (TowerConstituents.ker_gen _) kK N₁.ge le_rfl)) (𝔱.fr n S).ι
    rw [RingHom.comp_assoc _ g, RingHom.comp_assoc _ _ (algebraMap B K), ← ef] at this
    rw [kerOf_alg] at this
    exact this
  · rintro w k ⟨T, m, l⟩
    refine .trans (Rat.LinkedModules.RigidFaces.ext_mass (a := .mk' (fun l => w ⟨T, m, l⟩) (k.add T m)) (fun U a l co => ?_) l) (map_meas ..)
    obtain ⟨_, x⟩ := k.mass T m U a
    obtain ⟨_, y⟩ := ms T m U a l co
    exact (x l co).symm.trans y
  have a := (s₁.xi m h₁ (local_over s₁.fin h₁ (lo _ _)) ρ eρ).mul_mul (s₂.xi m h₂ (local_over s₂.fin h₂ (lo _ _)) σ eσ)
  have z (a : D.K.G) : (χ.comp S.toCl.toMonoidHom a).1 = σ a 0 0 := (eχ a).trans (eσ a 0 0).symm
  generalize χ.comp S.toCl.toMonoidHom = ψ at z
  rw [xi_one (χ := bif C.first then ψ else ψ⁻¹) e (isRep (lo _ _) ((sols_anti m.le).trans (so (DirectSums.half₂ C))) eσ !C.first) fun a => by
    cases C.first
    exacts [(congrArg Units.val (ψ.map_inv a)).symm.trans (z a⁻¹), z a], Bool.cond_not] at a
  exact (associated_unit_mul_left _ _ (((un T m).map g).map (algebraMap B (Iwasawa B (BlockStep₂.ClassGroupModTorsion T))))).trans a

theorem lastChr_eq (hS : S.Large) {y z : Sh.Datum (n + 1) R S} (f : R →+* B) (s : Bool) (e : y.δ = fun i => bif s then z.δ i else (z.δ i.rev)⁻¹) {χ : S.LevelClassGroup →* Bˣ}
    (h : ∀ a, (z.map f).δ (bif s then .last n else 0) a = χ (S.art a)) :
    (bif s then χ.comp S.toCl.toMonoidHom else (χ.comp S.toCl.toMonoidHom)⁻¹) = BlockStep₂.lastChr (y.map f) := MonoidHom.ext fun g => by
  have := (h (S.sec (S.toCl g))).symm
  rw [(BaseChange₃.hypU_of_full hS.toFull).artin_section] at this
  show _ = Units.map f.toMonoidHom (y.δ (.last n) (S.sec (S.toCl g)))
  simp only [e, Fin.rev_last]
  cases s
  exacts [congrArg (·⁻¹) this, this]

theorem last_one {y z : Sh.Datum (n + 1) R S} (f : R →+* B) (s : Bool) (e : y.δ = fun i => bif s then z.δ i else (z.δ i.rev)⁻¹) :
    {a | (y.map f).δ (.last n) a = 1} = {a | (z.map f).δ (bif s then .last n else 0) a = 1} := Set.ext fun a => by
  show Units.map f.toMonoidHom (y.δ _ a) = 1 ↔ Units.map f.toMonoidHom (z.δ _ a) = 1
  cases s <;> simp [e]

theorem evp_algebraMap [Algebra B K] {ι : Type} (f : R → B) (v : ι → B) (z) : BlockStep₂.evalWords f (fun i => algebraMap B K (v i)) z = algebraMap B K (BlockStep₂.evalWords f v z) := by
  simp [BlockStep₂.evalWords, map_finsuppSum, map_list_prod, Algebra.smul_def, comp_def]

end ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
