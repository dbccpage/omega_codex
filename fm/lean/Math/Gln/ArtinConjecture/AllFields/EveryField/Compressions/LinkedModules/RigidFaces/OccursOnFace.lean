import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.RigidAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.ConePoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.GoingDown
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.GenericFibrePoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.ZetaProduct
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.KatzMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Truncation
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstituentsToStep
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.OpenConditions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n}
  [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {O 𝔅 L : Type} [CommRing O] [IsDomain O] [Ring 𝔅] [Algebra O 𝔅]
open ArtinSoluble.Iwasawa (integral)

def big (𝔮 : Ideal O) [q : 𝔮.IsPrime] (v : L → 𝔅) (θ : L → O) : Submonoid 𝔅 where
  carrier := {s | ∃ z ∈ Algebra.adjoin O (.range fun l => (v l, θ l)), z.2 ∉ 𝔮 ∧ ∃ c ≠ (0 : O), c • z.1 = s}
  one_mem' := ⟨1, one_mem _, 𝔮.one_notMem, 1, one_ne_zero, one_smul ..⟩
  mul_mem' := by
    rintro _ _ ⟨z, m, n, c, h, rfl⟩ ⟨z', m', n', c', h', rfl⟩
    exact ⟨z * z', mul_mem m m', q.mul_notMem n n', c * c', mul_ne_zero h h', (smul_mul_smul_comm ..).symm⟩

theorem Divides.big {W k : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [Field k] [CharZero k] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] {C : BlockStep₂.Ctx D.K W} {𝔯 : BlockStep₂.Rings p W}
    {P : BlockStep₂.Step C 𝔯 n b} {f : 𝔯.Λ →+* O} [IsLocalHom f] {x : 𝔯.Λ →+* k} {𝔮 : Ideal O} [𝔮.IsPrime] {Y} (H : Divides P f x 𝔮 Y) (v : L → 𝔅) (θ : L → O) (w : BlockStep₂.Name C.S → 𝔅)
    (add : ∀ T m l l', w ⟨T, m, l + l'⟩ = w ⟨T, m, l⟩ + w ⟨T, m, l'⟩) (ℓ : ∀ T, BlockStep₂.IsDeepModulus C.S T → OpenSubgroup T.LevelClassGroup × T.LevelClassGroup → L)
    (hv : ∀ T m U g l, BlockStep₂.IsCoset U g l → v (ℓ T m (U, g)) = w ⟨T, m, l⟩) (hθ : ∀ T m, HasMass (Y T) (θ ∘ ℓ T m)) (rig : ∀ m, IsRigid C.S (v ∘ ℓ _ m) (θ ∘ ℓ _ m)) :
    ∃ s ∈ big 𝔮 v θ, s ∈ Submodule.span O (BlockStep₂.evalWords f w '' P.dropping x) := by
  have m : BlockStep₂.IsDeepModulus C.S C.S := (own 0).mdl
  obtain ⟨z, m, n, c, c0, h⟩ := H.drops w (add _ _) <| (rig m).imp ((AddMonoidHom.fst 𝔅 𝔅).eqLocus (.snd 𝔅 𝔅)) (fun _ e => Eq.symm e)
    fun U t g h => congrArg₂ (fun (a : O) (b : 𝔅) => a • b) (hθ _ m _ _ _ (coset_spec t g)) (hv _ m _ _ _ (coset_spec t h))
  refine ⟨_, ⟨z, Algebra.adjoin_le (Set.range_subset_iff.2 fun ν => ?_) m, n, c, c0, rfl⟩, h⟩
  let N := (Algebra.adjoin O (.range fun l => (v l, θ l))).toSubring.toAddSubgroup
  exact (QuotientAddGroup.eq_zero_iff (N := N) _).1 <| ext_mass (b := 0) (a := (QuotientAddGroup.mk' N).comp (.prod (.mk' (fun l => w ⟨ν.T, ν.mdl, l⟩) (add _ _)) (integral (Y ν.T))))
    (fun U g l h => (QuotientAddGroup.eq_zero_iff (N := N) _).2 (Algebra.subset_adjoin ⟨ℓ _ ν.mdl (U, g), Prod.ext (hv _ _ _ _ _ h) (hθ _ _ _ _ _ h)⟩)) ν.l

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

set_option maxHeartbeats 800000 in
theorem on_face (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (fits : b + 2 * D.b ≤ C.k) :
    ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S → S.IsDeep → ∀ ℓ, IsMass ℓ → ∀ M 𝔣, IsModuleOnLocus (𝔷.zetaAlphabet true S) (C.c + b) M ((zer D (C.c + b) {C.edge}).locus 𝔶 S) → LinkedModules.Rigid (𝔷.zetaAlphabet true S) ℓ 𝔶 M →
      Foot (C.c + b) 𝔶 S 𝔣 → (p : 𝒰 (OO W) D.K n) ∉ 𝔣 → Meets _ 𝔶 M 𝔣 → ∃ ν : NumberedSplittingAlgebra (𝔱.fr n S), ∃ s x, ν.OnFace (C.c + b) (𝔷.zetaAlphabet true S) C (.of false) s (LinkedModules.down _ M) x := by
  filter_upwards [exists_column e y'.1 fits, moving e y'.1, exists_spot 𝔷 e y y' fits, at_clear (𝔱 := 𝔱) (b := b) e y y'] with S ⟨𝔰, col⟩ mov spot clear r dp ℓ mass M 𝔣 occ rig foot ch meets
  obtain ⟨ν⟩ : Nonempty (NumberedSplittingAlgebra (𝔱.fr n S)) := have := Fact.mk dp; inferInstance
  refine ⟨ν, by_contra fun no => ?_⟩
  obtain ⟨O, O', _, _, _, _, _, _, g, j, o, 𝔮, θ, _, _, rfl, sp, inj, ran, ho, spot⟩ := spot 𝔰 col
  have := sp.prime
  have le := diag_le.trans col.ge
  have le' : (zer D (C.c + b) {C.edge}).all (OO W) n S ≤ RingHom.ker g := (Lo.all_mono (Z' := .univ) fun _ _ _ => trivial).trans (RankInduction₂.FlaggedLoci.all_le.trans le)
  obtain ⟨ρ, χ, hρ, hχ⟩ := exists_pair e le'
  obtain ⟨s₀, s₁, s₂⟩ := sum_same e le'
  choose! μ ζ hμ hζ hθ using spot ρ χ hρ hχ
  obtain ⟨f, _, ov, δ, 𝔯, φ, z, ok, nb, trunc, comm⟩ := exists_trunc 𝔷 ν dp r.large e g col.ge
  replace δ (a) : (ν.y.st.map (f.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = χ (S.out (S.art a)) := Units.ext (by rw [δ, hχ, end_mat e])
  obtain ⟨t, ht, clear⟩ := clear ν _ _ col.toBtw (.inl col.free) ⟨col.prime.comap _, sums_le_sum le', le_rfl⟩ col.simple
  have : IsLocalHom (sumMap (OO W) D C).toRingHom := ⟨(Ser.isLocalHom_ser (sumMap (OO W) D C)).1⟩
  obtain ⟨disc, det, ap, ap', pair, reg, simple⟩ := clear O (g.comp (sumMap (OO W) D C).toRingHom) f ρ χ rfl (fun a => (ov a).trans (s₀ _)) (fun a => (hρ a).trans (Matrix.ext (s₁ a)))
    (fun a => (hχ a).trans (s₂ a)) δ
  obtain ⟨N, P, eP, H⟩ := 𝔷.exists_step (b := b) ν dp r.large e (o := false) fits
  obtain ⟨glob, last⟩ := last_chr ν r.large δ pair.level eP
  obtain ⟨cl, H⟩ := H O f pair.char disc glob det ap ap'
  obtain ⟨𝔅, _, _, _, v, ker, rig, chr⟩ := go_down r dp occ foot ch meets sp le (rig (!C.first))
  obtain ⟨x, w, ox, under, katz, H⟩ := H _ occ.2 (fun s x h => no ⟨s, x, h⟩) 𝔅 v (big 𝔮 v θ)
    (by rw [show f.comp ν.oo = (g.comp (data (OO W) D.K n).toRingHom).comp (𝔱.fr n S).ι from RingHom.ext ov]; exact comp_le _ (comp_le _ ker))
    (fun ⟨z, m, n, c, c0, e⟩ => n (chr z m ((smul_eq_zero_iff_right c0).1 e))) fun c h => ⟨1, one_mem _, 𝔮.one_notMem, c, h, (Algebra.algebraMap_eq_smul_one c).symm⟩
  have t0 : x (ν.oo t) = 0 := (RingHom.congr_fun ox t).trans <| (congrArg M.g (AlgHom.congr_fun (C.data₃_comp (O := OO W) (D := D)).1 ((𝔱.fr n S).ι t))).symm.trans <|
    occ.1.ge ((r.unob.nice (r.unob.at_of_std (std_zero_condition _))).ge (ends_le ht))
  replace simple := simple M.k x under (.inr t0)
  rw [last_one ν x eP] at simple
  have loc (𝔯 : BlockStep₂.Rings p 𝔷.W₀) (f : 𝔯.Λ →+* O) (h : IsLocalHom f) := h
  have := loc (𝔷.rings ν) f ‹IsLocalHom f›
  clear loc
  have dv := divides P f x 𝔮 cl under ok nb φ (by rw [eP]; exact trunc) j inj (fun a => (comm a).elim fun r h => Set.mem_of_eq_of_mem h (ran r))
    (show C.k + 1 = n by have := C.sum; omega) last pair reg simple (fun L => mov O g 𝔮 _ _ L sp.comap pair (quot_eq hρ hχ)) μ ζ hμ
    fun T m => by have := hζ T m; rw [← map_zeta ν 𝔷 dp r.large ov ho] at this; exact this
  choose h hv using katz.mass
  obtain ⟨s, a, c⟩ := dv.big v θ w katz.add (fun T m c => ⟨_, h T m c.1 c.2⟩) hv (fun T m => hθ T m _ fun _ => rfl) fun m => by
    rwa [show ℓ (!C.first) = fun c => ⟨_, h S m c.1 c.2⟩ from funext fun c => Subtype.ext (mass _ c)] at rig
  exact H s a c

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
