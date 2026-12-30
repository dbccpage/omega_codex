import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.GoingDown
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.ConeGenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n}
  [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {R O k L B 𝔅 : Type} [CommRing R] [CommRing O] [IsDomain O] [CommRing k] [Ring B] [Algebra k B]

theorem rigid_spec [Ring 𝔅] [Algebra O 𝔅] [Module.IsTorsionFree O 𝔅] {s : R →+* k} {g : R →+* O} {ρ : L → B} {v : L → 𝔅} {y : L → k} {θ : L → O} (le : kerOf s ρ ≤ kerOf g v)
    (H : ∀ l, TowerConstituents.IsFractionSpecialization s g (y l) (θ l)) {ℓ} (h : IsRigid S (ρ ∘ ℓ) (y ∘ ℓ)) : IsRigid S (v ∘ ℓ) (θ ∘ ℓ) := fun U t w cw x => by
  classical
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  replace h := h U t w cw x
  simp only [finsum_eq_sum_of_fintype, Function.comp_apply] at h ⊢
  choose a c n _ e e' using fun i => H (ℓ (U, (x / i).out))
  have key {k B : Type} [CommRing k] [Ring B] [Algebra k B] {s : R →+* k} (ρ : L → B) {y : _ → k} (e : ∀ i, s (c i) * y i = s (a i)) :
      ev s ρ (∑ i, algebraMap R _ ((w i - w (x / i) : ℤ) * a i * ∏ j ∈ Finset.univ.erase i, c j) * TowerConstituents.X R (ℓ (U, i.out))) =
        s (∏ j, c j) • ∑ i, (w i - w (x / i)) • y i • ρ (ℓ (U, i.out)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i m => ?_
    rw [RingHom.map_mul, TowerConstituents.ev_C, TowerConstituents.ev_X, ← Algebra.smul_def, ← Finset.mul_prod_erase _ c m]
    simp only [map_mul, map_intCast, ← e]
    module
  exact (smul_eq_zero.1 ((key v e').symm.trans (le ((key ρ e).trans (by rw [h, smul_zero]))))).resolve_left
    (by rw [_root_.map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => n i)

open TensorProduct in
theorem exists_fibre (N : GeometricPointModule R L) [Algebra R B] [Module.Finite R B] (π : Pol R L →ₐ[R] B) (hπ : ∀ f, π f = 0 ↔ f ∈ N.ker) {g : R →+* O} {κ : Type} [Field κ] (q : O →+* κ)
    (r : RegAt (RingHom.ker N.g) (RingHom.ker (q.comp g))) (ge : RingHom.ker N.g ≤ RingHom.ker g) (frac : ∀ o, ∃ a c, q (g c) ≠ 0 ∧ g c * o = g a) {θ : L → O}
    (meets : N.ker ≤ kerOf (q.comp g) fun l => q (θ l)) : ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra O 𝔅) (_ : Module.IsTorsionFree O 𝔅) (v : L → 𝔅), N.ker ≤ kerOf g v ∧
      ∀ z ∈ Algebra.adjoin O (.range fun l => (v l, θ l)), z.1 = 0 → q z.2 = 0 := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra O K), FaithfulSMul O K := ⟨FractionRing O, inferInstance, inferInstance, inferInstance⟩
  algebraize [g, (algebraMap O K).comp g]
  let ι : Pol R L →ₐ[R] K ⊗[R] B := Algebra.TensorProduct.includeRight.comp π
  have e (f) : ev g (fun l => ι (TowerConstituents.X R l)) f = 1 ⊗ₜ π f := RingHom.congr_fun (TowerConstituents.ext (f' := ι.toRingHom) (fun r => (TowerConstituents.ev_C r).trans (ι.commutes r).symm) TowerConstituents.ev_X) f
  have den {𝔅 : Type} [Ring 𝔅] [Algebra O 𝔅] (v : L → 𝔅) (z) (m : z ∈ Algebra.adjoin O (.range fun l => (v l, θ l))) : ∃ f c, q (g c) ≠ 0 ∧ (ev g v).prod (ev g θ) f = g c • z := by
    have C (r) : (ev g v).prod (ev g θ) (algebraMap R _ r) = algebraMap O _ (g r) := Prod.ext (TowerConstituents.ev_C r) (TowerConstituents.ev_C r)
    refine Algebra.adjoin_induction ?_ (fun o => ?_) ?_ ?_ m
    · rintro _ ⟨l, rfl⟩; exact ⟨TowerConstituents.X R l, 1, by simp⟩
    · obtain ⟨a, c, n, e⟩ := frac o
      exact ⟨_, c, n, (C a).trans (by rw [← e, map_mul, Algebra.smul_def])⟩
    · rintro _ _ - - ⟨a, c, n, e⟩ ⟨b, d, m, h⟩
      refine ⟨algebraMap R _ d * a + algebraMap R _ c * b, c * d, by simp [n, m], ?_⟩
      simp only [RingHom.map_add, RingHom.map_mul, C, e, h]; simp only [← Algebra.smul_def]; module
    · rintro _ _ - - ⟨a, c, n, e⟩ ⟨b, d, m, h⟩
      exact ⟨a * b, c * d, by simp [n, m], by rw [RingHom.map_mul, e, h, g.map_mul, smul_mul_smul_comm]⟩
  refine ⟨K ⊗[R] B, inferInstance, inferInstance, .trans_faithfulSMul O K _, fun l => ι (TowerConstituents.X R l), fun f h => (e f).trans (by rw [(hπ f).2 h, tmul_zero]), fun z m z0 => ?_⟩
  obtain ⟨f, c, n, h⟩ := den _ z m
  have z0 : (1 : K) ⊗ₜ[R] π f = 0 := (e f).symm.trans ((congrArg Prod.fst h).trans (smul_eq_zero_of_right _ z0))
  have := RingHom.ker_isPrime g
  have inj : Function.Injective ((algebraMap O K).comp g.kerLift) := (FaithfulSMul.algebraMap_injective O K).comp g.kerLift_injective
  let _ := (IsFractionRing.lift (K := FractionRing (R ⧸ RingHom.ker g)) inj).toAlgebra
  have : IsScalarTower R (FractionRing (R ⧸ RingHom.ker g)) K := .of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap inj (Ideal.Quotient.mk _ a)).symm
  obtain ⟨u, hu, m⟩ := Lo.of_tmul (𝔮 := RingHom.ker g) z0
  have : q (ev g θ f) = 0 := (RingHom.congr_fun (TowerConstituents.ev_char (B := κ) (s := g) (θ := θ) q) f).symm.trans
    (Lo.kills N π (fun f => (hπ f).1) r meets ge (fun a h => (congrArg q h).trans q.map_zero) hu m)
  rwa [show ev g θ f = g c * z.2 from congrArg Prod.snd h, map_mul, mul_eq_zero_iff_left n] at this

theorem go_down {𝔞 : LevelAlphabet 𝔱 S} (r : Ready 𝔱 A 𝔶 S) (dp : S.IsDeep) {M Z 𝔣} (occ : IsModuleOnLocus 𝔞 b M ((zer D b Z).locus 𝔶 S)) (foot : Foot b 𝔶 S 𝔣) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔣)
    (meets : Meets 𝔞 𝔶 M 𝔣) {g : 𝒰 (OO W) D.K n →+* O} {𝔮 θ} (spot : IsSpot 𝔞 b 𝔶 g 𝔮 θ) (le : (zer D b .univ).diag.all (OO W) n S ≤ RingHom.ker g) {ℓ}
    (rig : IsRigid S (M.ρ ∘ ℓ) (𝔞.val 𝔶 M.g ∘ ℓ)) : ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra O 𝔅) (_ : Module.IsTorsionFree O 𝔅) (v : 𝔞.L → 𝔅), M.ker ≤ kerOf g v ∧
      IsRigid S (v ∘ ℓ) (θ ∘ ℓ) ∧ ∀ z ∈ Algebra.adjoin O (.range fun l => (v l, θ l)), z.1 = 0 → z.2 ∈ 𝔮 := by
  have U := r.unob
  have rg := U.regAt_diag (U.at_of_std (std_zero_condition (b := b) .univ))
  have w : Purity₃.Btw ((zer D b Z).all (OO W) n S) (delta b 𝔶 S) 𝔣 :=
    ⟨rg.isPrime_sat, (Lo.all_mono (Z' := .univ) fun _ _ _ => trivial).trans (RankInduction₂.FlaggedLoci.all_le.trans (le_sat rg.1)), sat_le foot.prime foot.ge foot.le⟩
  have nf := Lo.nice_foot U foot ⟨foot.prime, w.ge.trans w.le, le_rfl⟩
  have ns := Lo.nice_sheet U nf
  have nd := Lo.nice_foot U foot w
  have lg : RingHom.ker g ≤ 𝔶 := (Ideal.ker_le_comap _).trans spot.comap.le
  have ld : delta b 𝔶 S ≤ RingHom.ker g := sat_le (RingHom.ker_isPrime g) le lg
  replace rg : RegAt (delta b 𝔶 S) 𝔶 := rg.congr ((le_sat rg.1).trans (le_sat rg.1)) le_rfl
  obtain ⟨_, cm, frac, val⟩ := spot
  generalize delta b 𝔶 S = Δ at w nd ld rg val
  have := w.prime
  have := foot.prime
  have kg (J : Ideal (𝒰 (OO W) D.K n)) : RingHom.ker (gen J) = J := (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans Ideal.mk_ker
  have a₀ := U.at_of_std std_sheet
  have fr (l) : ∃ a, ∃ c ∉ 𝔣, ∀ {K : Type} [Field K] (s : 𝒰 (OO W) D.K n →+* K), (zer D b Z).locus 𝔶 S ≤ RingHom.ker s → RingHom.ker s ≤ 𝔣 → s c * 𝔞.val 𝔶 s l = s a := by
    obtain ⟨a, c, ne, h⟩ := (r.line.defAtU dp (U.nice a₀).prime (U.nice a₀).ge (Z := 𝔞.set n) (Set.forall_mem_range.2 (𝔞.letter n)) (U.regAt a₀ ns) (T := 𝔞.op n l)
      (Subring.subset_closure (by simp))).2
    exact ⟨a, c, ne, fun s ge le => LevelAlphabet.val_spec r ns s ((Lo.nice_zer_locus_of_unob U b Z).ge.trans ge) (fun _ n => Ne.isUnit fun z => n (le z)) h⟩
  have sp {K O' : Type} [Field K] [CommRing O'] (s : 𝒰 (OO W) D.K n →+* K) (q : O →+* O') (ge : Δ ≤ RingHom.ker s) (le : RingHom.ker s ≤ 𝔣) (lq : RingHom.ker (q.comp g) ≤ 𝔶) (l) :
      TowerConstituents.IsFractionSpecialization s (q.comp g) (𝔞.val 𝔶 s l) (q (θ l)) := by
    obtain ⟨⟨a, c, ne, e, h⟩, a', c', ne', H⟩ := And.intro (val l) (fr l)
    have : s (c * a') = s (c' * a) := (RingHom.sub_mem_ker_iff s).1 <| ge <| (kg Δ).le <| (RingHom.sub_mem_ker_iff _).2 <| by
      rw [RingHom.map_mul, RingHom.map_mul, ← e, ← H (gen Δ) (nd.ge.trans (kg Δ).ge) ((kg Δ).le.trans w.le), mul_left_comm]
    rw [s.map_mul, s.map_mul, ← H s (nd.ge.trans ge) le, mul_left_comm] at this
    exact ⟨a, c, fun z => ne (lq z), fun _ => .all .., mul_left_cancel₀ (a := s c') (fun z => ne' (le z)) this, (q.map_mul ..).symm.trans (congrArg q h)⟩
  obtain ⟨J, -, fin, -, hJ⟩ := LevelAlphabet.exists_ann dp 𝔞 false n b
  replace hJ := ((hJ _).1 occ.2).2
  have := Lo.finite (data (OO W) D.K n).toRingHom M J fin hJ
  obtain ⟨N, -, kN, lN, mN⟩ := Lo.going_down (𝔮 := Δ) M (by rw [occ.1, kg]; exact U.regAt (U.at_of_std (std_zero_condition Z)) nf) meets (occ.1.le.trans nd.ge) (w.le.trans (kg 𝔣).ge) <| by
    refine charZero_of_inj_zero fun m z => by_contra fun ne => ?_
    have e := congrArg ((gen Δ).comp ((algebraMap (OO W) _).comp (padicIntHom p _))) (PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne))
    rw [RingHom.map_mul, RingHom.map_pow, map_natCast, map_natCast, z] at e
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ fun z => ch (w.le ((kg Δ).le ((map_natCast (gen Δ) p).trans z)))) e.symm
  have := Lo.finite (data (OO W) D.K n).toRingHom N J fin (hJ.trans (Lo.comp_le _ lN))
  have kq : RingHom.ker ((algebraMap O 𝔮.ResidueField).comp g) = 𝔶 := by rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, cm]
  have up {K K' : Type} [Field K] [Field K'] {s : 𝒰 (OO W) D.K n →+* K} {s' : _ →+* K'} {y y' : 𝔞.L → _} (h : ∀ l, TowerConstituents.IsFractionSpecialization s s' (y l) (y' l)) :
    RingHom.ker s ≤ RingHom.ker s' → kerOf s y ≤ kerOf s' y' := TowerConstituents.IsFractionSpecialization.kerOf_le .of h
  obtain ⟨𝔅, _, _, tf, v, lv, H⟩ := exists_fibre N (Ideal.Quotient.mkₐ _ N.ker) (fun _ => Ideal.Quotient.eq_zero_iff_mem) (algebraMap O 𝔮.ResidueField) (by rwa [kN, kq]) (kN.le.trans ld)
    (fun o => have ⟨a, c, n, e⟩ := frac o; ⟨a, c, fun z => n (kq.le z), e⟩)
    (mN.trans (up (sp (gen 𝔣) _ (w.le.trans (kg 𝔣).ge) (kg 𝔣).le kq.le) ((kg 𝔣).le.trans (foot.le.trans kq.ge))))
  refine ⟨𝔅, _, _, tf, v, lN.trans lv, rigid_spec lv (sp N.g (.id O) kN.ge (kN.le.trans w.le) lg) (rigid_spec lN (fun l => ?_) rig),
    fun z m e => Ideal.algebraMap_residueField_eq_zero.1 (H z m e)⟩
  obtain ⟨a, c, ne, H⟩ := fr l
  exact ⟨a, c, fun z => ne (w.le (kN.le z)), fun _ => .all .., H _ occ.1.ge (occ.1.le.trans nf.ge), H _ (nd.ge.trans kN.ge) (kN.le.trans w.le)⟩

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
