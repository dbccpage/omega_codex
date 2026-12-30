import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.RigidMeasureDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.MassDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Theta.ConePoints
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.ConeGenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InductionStep
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.OnSheet
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n}
  [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)
  (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (fits : b + 2 * D.b ≤ C.k)
open ArtinSoluble.Iwasawa

theorem RigidFaceTheta.cone_le (U : IsUnobstructed₃ 𝔶 S) {Z} (m : C.edge ∈ Z) : Cond.locus { zero := {C.edge} } 𝔶 S ≤ (zer D b Z).locus 𝔶 S :=
  locus_mono (Lo.ideal_mono (zer D b Z) (wt := fun _ _ => none) (Z := {C.edge}) nofun fun _ _ e => Set.singleton_subset_iff.2 m e) le_rfl U U (TowerConstituents.std_zero _).valid (U.at_of_std (std_zero_condition _))

include e y y' fits

set_option maxHeartbeats 600000 in
theorem exists_spot : ∀ᶠ S in high A, ∀ 𝔰, Column C (C.c + b) 𝔶 S 𝔰 → ∃ (O O' : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ArtinSoluble.CA.IsCNL O) (_ : ArtinSoluble.PComplete p O)
    (_ : CommRing O') (_ : ArtinSoluble.CA.IsCNL O') (g : 𝒰 (OO W) D.K n →+* O) (j : O' →+* O) (o : OO 𝔷.W₀ →+* O) (𝔮 θ : _), IsLocalHom g ∧ IsLocalHom j ∧ RingHom.ker g = 𝔰 ∧
    IsSpot (𝔷.zetaAlphabet true S) (C.c + b) 𝔶 g 𝔮 θ ∧ 𝔮.comap j = ⊥ ∧ (∀ a, g (C.constituentSubMap (OO W) D.K a) ∈ j.range) ∧
    (∀ w, o (Pat.ultraLimitHom _ w) = g (algebraMap (OO W) _ (Pat.ultraLimitHom W fun i => algebraMap _ W (w i)))) ∧
    ∀ (ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O) (χ : D.K.G →* Oˣ), (∀ a, ρ a = (((uS (OO W) D.K n).sub C.c C.k).mat a).map g) →
      (∀ a, χ a = g (((uS (OO W) D.K n).sub C.c' 0).mat a 0 0)) → ∀ T, BlockStep₂.IsDeepModulus S T → ∃ μ ζ,
      Associated (mapCoeff _ j μ) (BlockStep₂.xi T (bif C.first then ρ else MC.dualRep ρ)) ∧
      IsShift (bif C.first then χ else χ⁻¹) ζ (mapCoeff _ o (push _ (BlockStep₂.ClassGroupModTorsion.mk T) ((Pat.real 𝔷.𝒪.κ).katz T))) ∧
      ∀ ℓ : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup → (𝔷.zetaAlphabet true S).L, (∀ c, (ℓ c).1 = ((none, !C.first), ⟨T, c.1, c.2, 0⟩)) → HasMass (mapCoeff _ j μ * ζ) (θ ∘ ℓ) := by
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  filter_upwards [TowerConstituents.ready 𝔱 y', TowerConstituents.ready 𝔱 (y _ _ l₁), TowerConstituents.ready 𝔱 (y _ _ l₂), RigidFaceTheta.fine_sub y'.1 C l₁ fun _ l m => TowerConstituents.ends_edge C l (.inl m),
    RigidFaceTheta.fine_sub y'.1 C l₂ fun _ l m => TowerConstituents.ends_edge C l (.inr m), 𝔷.exists_units C y y' b, 𝔷.katz_xi (y _ _ l₁)]
  rintro S r r₁ r₂ F₁ F₂ ⟨u, hu⟩ ⟨Λ, _, _, _, f, j, ρ₀, fin, ij, ej, hρ₀, xi⟩ 𝔰 col
  have U := r.unob
  obtain ⟨Δ, hΔ, rg, ls, le, N⟩ : ∃ Δ, delta (C.c + b) 𝔶 S = Δ ∧ RegAt Δ 𝔶 ∧ Δ ≤ 𝔰 ∧ (zer D (C.c + b) {C.edge}).all _ n S ≤ Δ ∧ Nice (Cond.locus { zero := {C.edge} } 𝔶 S) Δ 𝔶 := by
    have a := U.at_of_std (std_zero_condition (b := C.c + b) .univ)
    have rg := U.regAt_diag a
    have N := U.nice_diag a
    exact ⟨_, rfl, rg.congr ((le_sat rg.1).trans (le_sat rg.1)) le_rfl, sat_le col.prime (le_trans (ClearPoints.all_mono (𝔠 := (zer D (C.c + b) .univ).diag) (𝔠' := (zeroSetCondition D (C.c + b) .univ).diag)
      (fun _ _ _ => id) (by intro _; intros; exact Set.mem_univ _) le_rfl subset_rfl fun _ => trivial) col.ge) col.le, (Lo.all_mono (Z' := .univ) fun _ _ _ => trivial).trans N.ge,
      N.prime, (RigidFaceTheta.cone_le U (Set.mem_univ _)).trans (U.locus_le_diag a), N.le, N.avoids⟩
  have := N.prime
  have sh := (TowerConstituents.sheet_le r (U.at_of_std (TowerConstituents.std_zero _))).trans N.ge
  obtain ⟨B, _, g, φ, τ, θ, fg, inj, eg, eτ, hθ, hτ⟩ : ∃ (B : Type) (_ : CommRing B) (g : 𝒰 (OO W) D.K n →+* B) (φ : B →+* _) (τ : Λ →+* B) (θ : _ → B), g.Finite ∧ Function.Injective φ ∧
      φ.comp g = gen Δ ∧ τ.comp f = g.comp (C.constituentSubMap (OO W) D.K).toRingHom ∧ (𝔷.zetaAlphabet true S).val 𝔶 (gen Δ) = φ ∘ θ ∧ ∀ l x, (𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (gen _) l = j x →
        (𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) ((gen Δ).comp (C.constituentSubMap (OO W) D.K).toRingHom) l = φ (τ x) := by
    obtain ⟨Λ₀, _, f₀, j₀, fin₀, e₀, v⟩ := RigidFaceTheta.val_fin r (𝔷.zetaAlphabet true S)
    choose θ v using v
    obtain ⟨σ₀, c₀, h₀⟩ := RigidFaceTheta.val_spec r (𝔷.zetaAlphabet true S) (TowerConstituents.fine ⟨N.prime, sh, N.le, N.avoids⟩ (sh.trans (TowerConstituents.ker_gen Δ).ge) (TowerConstituents.ker_gen Δ).le) fin₀ e₀
    obtain ⟨σ, c, h⟩ := RigidFaceTheta.val_spec r₁ (𝔷.zetaAlphabet true S) (F₁ r₁ N) fin ej
    obtain ⟨B, _, g, φ, τ₀, τ, fg, inj, eg, rfl, rfl, eτ⟩ := RigidFaceTheta.exists_join fin₀ fin c₀ c
    exact ⟨B, _, g, φ, τ, τ₀ ∘ θ, fg, inj, eg, eτ, funext fun l => h₀ l _ (v l), h⟩
  have kg : RingHom.ker g = Δ := by rw [← RingHom.ker_comp_of_injective g inj, eg, TowerConstituents.ker_gen]
  have := inj.isDomain φ
  have := RigidFaceTheta.completeNoetherianLocal_of_finite fg (U.isCompleteNoetherianLocal_locus (U.at_of_std TowerConstituents.std)) (sh.trans kg.ge)
  have := RigidFaceTheta.local_of_finite fg
  have := RigidFaceTheta.local_of_finite fin
  have := RigidFaceTheta.pComplete g
  obtain ⟨O, _, _, _, π, 𝔮, su, pr, ker, cm, fr⟩ := RigidFaceTheta.exists_order rg fg eg col.prime ls col.le
  have := su.isLocalHom
  have pO := RigidFaceTheta.pComplete (π.comp g)
  have eσ : (π.comp τ).comp f = (π.comp g).comp (C.constituentSubMap (OO W) D.K).toRingHom := by rw [RingHom.comp_assoc, eτ, RingHom.comp_assoc]
  obtain ⟨_, O', _, _, q, i, li, bot, ei⟩ := RigidFaceTheta.exists_image fin (π.comp τ) (by rw [eσ]; infer_instance) (𝔮 := 𝔮) (by
    rw [eσ, ← Ideal.comap_comap, ← RingHom.comap_ker, cm, ker]; exact col.trunc.ge)
  have ra (a) : i (q (f a)) = π (g (C.constituentSubMap (OO W) D.K a)) := by rw [← ei] at eσ; exact RingHom.congr_fun eσ a
  obtain ⟨o, ho⟩ := RigidFaceTheta.exists_ringHom_limit_compat 𝔷 g
  refine ⟨O, O', inferInstance, inferInstance, inferInstance, pO, inferInstance, inferInstance, π.comp g, i, π.comp o, 𝔮, π ∘ θ, inferInstance, li, ker,
    ⟨pr, cm, su.forall.2 fun x => (fr x).imp fun _ => .imp fun _ => .imp_right And.right, fun l => by rw [hΔ, hθ]; exact fr (θ l)⟩, bot, fun a => ⟨_, ra a⟩,
    fun w => congrArg π (ho w), fun ρ χ hρ hχ T mdl => ?_⟩
  obtain ⟨w, χ₀, uw, sm, eχ, H⟩ := RigidFaceTheta.exists_zeta (TowerConstituents.deep r) r.large mdl.1 g ho e hu.katz (le.trans kg.ge) (!C.first)
  obtain ⟨μ, as, hμ⟩ := xi (!C.first) T mdl
  have ch : (p : O) = 0 := by
    have := ker.ge (col.ge (Ideal.mem_sup_right (Cond.Eqn.modp (p : OO W) trivial IsScal.p_mem).mem))
    rwa [RingHom.mem_ker, map_natCast, map_natCast] at this
  have sf := RigidFaceTheta.isShift sm (mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz T)) π ch (χ' := bif C.first then χ else χ⁻¹) fun a => by
    rw [eχ, ← RingHom.comp_apply, ← hχ]; cases C.first <;> simp
  generalize push B (BlockStep₂.ClassGroupModTorsion.mk T) (BlockStep₂.Dv.wt (fun a => (χ₀ a).1) (mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz T))) = ζ at H sf
  rw [push_mapCoeff, mapCoeff_mapCoeff] at sf
  refine ⟨mapCoeff _ q μ * algebraMap O' _ (q (f (algebraMap _ _ w))), mapCoeff _ π ζ, ?_⟩
  rw [RingHom.map_mul, mapCoeff_mapCoeff, ei, mapCoeff_algebraMap, ra, AlgHom.commutes]
  refine ⟨(associated_mul_unit_left _ _ ((uw.map π).map _)).trans ((as.map (mapCoeff _ (π.comp τ))).trans (RigidFaceTheta.xi_spec ?_ (π.comp τ) hρ₀ (fun a x z => ?_) C.first)), sf, fun ℓ hℓ => ?_⟩
  · rw [← RingHom.ker_comp_of_injective f ij, ej, TowerConstituents.ker_gen]
    exact (sols_anti mdl.1.1).trans (le_sup_left.trans (TowerConstituents.nice r₁).ge)
  · rw [hρ, eσ, Matrix.map_apply, DirectSums.sub_mat l₁]; rfl
  obtain ⟨val, has, t⟩ := RigidFaceTheta.times_val hu e r₂ N le (F₂ r₂ N)
  have m := (H inj eg has t hℓ).mass (μ := mapCoeff _ φ (mapCoeff _ τ μ)) fun V a l k => by
    obtain ⟨ok, v⟩ := hμ V a l k
    rw [RigidFaceTheta.int_map, RigidFaceTheta.int_map, ← hτ _ _ v, Function.comp_apply, show ℓ (V, a) = ⟨_, ok⟩ from Subtype.ext (hℓ _)]
  rw [← RingHom.map_mul, hθ, Function.comp_assoc] at m
  simpa only [RingHom.map_mul, mapCoeff_mapCoeff, mapCoeff_algebraMap, mul_assoc, Function.comp_assoc] using RigidFaceTheta.mass_map (RigidFaceTheta.mass_of_map inj m) π

set_option maxHeartbeats 600000 in
theorem inherits : ∀ᶠ S in high A, ∀ (u : 𝔷.Units n S) d ℓ, ZetaOperatorFamily.IsUnits u C 𝔶 b → ZetaOperatorFamily.IsBd u C b d → IsMass ℓ → Inherits (𝔷.zetaAlphabet true S) ℓ 𝔶 b C d := by
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  filter_upwards [TowerConstituents.ready 𝔱 y', TowerConstituents.ready 𝔱 (y _ _ l₁), TowerConstituents.ready 𝔱 (y _ _ l₂), RigidFaceTheta.fine_sub y'.1 C l₁ fun _ l m => TowerConstituents.ends_edge C l (.inl m),
    RigidFaceTheta.fine_sub y'.1 C l₂ fun _ l m => TowerConstituents.ends_edge C l (.inr m)] with S r r₁ r₂ F₁ F₂ u d ℓ hu bd ms M ker M' occ rig s
  have a := r.unob.at_of_std (std_zero_condition (b := C.c + b) {C.edge})
  have cnl := r.unob.isCompleteNoetherianLocal_locus a
  have le := (r.unob.nice a).ge
  have N₀ := Lo.nice_zer_locus_of_unob r.unob (C.c + b) {C.edge}
  have N : Nice _ _ 𝔶 := ⟨N₀.prime, RigidFaceTheta.cone_le r.unob (Set.mem_singleton C.edge), N₀.le, N₀.avoids⟩
  generalize (zer D (C.c + b) {C.edge}).locus 𝔶 S = x at cnl le N₀ N ker
  have := N.prime
  have := (Ideal.Quotient.mk_surjective (I := x)).isLocalHom
  have := RigidFaceTheta.pComplete (Ideal.Quotient.mk x)
  obtain ⟨ψ, eψ⟩ := ParallelLoci.RegularCompressions.exists_gen ker
  obtain ⟨o, ho⟩ := RigidFaceTheta.exists_ringHom_limit_compat 𝔷 (Ideal.Quotient.mk x)
  obtain ⟨w, χ, uw, sm, -, H⟩ := RigidFaceTheta.exists_zeta (T := S) (TowerConstituents.deep r) r.large ⟨le_rfl, fun _ a b => (b a).elim⟩ _ ho e hu.katz (le.trans Ideal.mk_ker.ge) s
  obtain ⟨val, has, t⟩ := RigidFaceTheta.times_val hu e r₂ N le (F₂ r₂ N)
  have has' := has.map ψ
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, eψ] at has'
  obtain ⟨-, c₁, c₂⟩ := C.data₃_comp (O := OO W) (D := D)
  have e₁ : (M.g.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₁ _ _).toRingHom = (M.g.comp (C.constituentSubMap (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom :=
    RingHom.ext fun a => congrArg M.g (AlgHom.congr_fun c₁ a)
  have e₂ : (M.g.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₂ _ _).toRingHom = (M.g.comp (C.other (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom :=
    RingHom.ext fun a => congrArg M.g (AlgHom.congr_fun c₂ a)
  have pd := bd false b (M.on (M.g.comp (C.data₃ (OO W) D.K).toRingHom) M.ρ) (ψ ∘ val) (.inr rfl) (fun _ m => ker.ge (le (Purity₃.ends_le m)))
    (by dsimp only [GeometricPointModule.on]; rw [e₁]; exact occ) (by dsimp only [GeometricPointModule.on]; rw [e₂]; exact has')
  have v := (TowerConstituents.fine N₀ (N₀.ge.trans (TowerConstituents.ker_gen x).ge) (TowerConstituents.ker_gen x).le).map (𝔞 := 𝔷.zetaAlphabet true S) r ψ
  have v₁ := TowerConstituents.Fine.map (𝔞 := 𝔷.zetaAlphabet true S) r₁ (s := (gen x).comp (C.constituentSubMap (OO W) D.K).toRingHom) (F₁ r₁ N) ψ
  rw [← RingHom.comp_assoc] at v₁
  rw [eψ] at v v₁
  replace rig := rig s
  dsimp only [M', GeometricPointModule.on] at rig ⊢
  rw [v, RigidFaceTheta.rigid_forms] at rig
  rw [v₁, RigidFaceTheta.rigid_forms]
  have inj := IsFractionRing.injective (_ ⧸ x) (FractionRing (_ ⧸ x))
  intro f
  have k := (H (φ := ψ.comp (algebraMap _ _)) (ψ.injective.comp inj) ((RingHom.comp_assoc ..).trans eψ) has' (pd f) (ms s)).cancel (H inj (x := gen x) rfl has t (ms s))
    ((uw.map _).mul_right_eq_zero.not.2 (RigidFaceTheta.wt_ne sm _ (RigidFaceTheta.katz_ne 𝔷 r.large o))) (rig f)
  exact k

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
