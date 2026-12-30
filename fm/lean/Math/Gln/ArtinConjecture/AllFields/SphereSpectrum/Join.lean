import Gln.ArtinConjecture.AllFields.SphereSpectrum.Letters
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Tori
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerCongruence
import Gln.ArtinConjecture.AllFields.SphereSpectrum.TraceCongruenceUntwist
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Stalk
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld BaseChange₃ Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O]

attribute [local instance] ArtinAllFields.BaseChange₃.One.isCoef_witt

def HasTowers (Pa : CyclicPatchedModules.Patched E O) : Prop :=
  ∀ {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} {N n s : ℕ} (T : Tori le S (N + 1) n) (W : Letters le S (N + 1) n)
    (ν : GammaSpaceModel.Lat (Fin s) (p ^ n) →* (S.above (le n)).Tor (N + 1)), (∀ t, T.q n (ν (GammaSpaceModel.Lat.rot _ _ (.ofAdd 1) t)) = T.g (T.q n (ν t))) →
  ∀ {R : Type} [CommRing R] [CA.IsCNL R] [PComplete p R] (x : Pt O (S.Tor (N + 1)) R),
    (∀ k ≤ n, (S.above (le k)).Large ∧ (S.above (le k)).IsSeedPt (bc x (le k)).centre ∧
      Pa.IsAdapted (.id _) (bc x (le k)).centre (bc x (le k)).centre (W.word O k)) →
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] (y : R →+* WittVector p κ),
    (∀ t, y (x.chr t) = WittVector.teichmuller p (WittVector.constantCoeff (y (x.chr t)))) →
    (∀ k ≤ n, (S.above (le k)).IsInterior ((bc x (le k)).map (WittVector.constantCoeff.comp y)).chr) → ∀ j ≠ 0,
  ∃ (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (_ : CharP κ' p) (ι : κ →+* κ') (R' : Type) (_ : CommRing R') (φ : WittVector p κ' →+* R')
    (X : Tr.Tower p κ' n (GammaSpaceModel.Lat.rot (Fin s) (p ^ n) (.ofAdd 1))), Tr.IsTrunc φ p j ∧
    ∀ k ≤ n, ∀ (h : L n ≤ L k) Λ, (T.q k).toMonoidHom.ker = (Subgroup.closure Λ).topologicalClosure →
      X.IsLayer φ k ((S.above (le n)).toTor (S.above (le k)) _ h ∘ ν) Λ
        ((((Pa.toEnds.hat (fun _ => true) (bc x (le k)).taylor).map (mapCoeff _ y)).map ((S.above (le k)).onFlags _ _)).map (mapCoeff _ (WittVector.map ι)))

theorem layer_fn {F F' : Fld E} {ψ : F.G → ℤ_[p]} {ψ₁ ψ₂ : F'.G → ℤ_[p]} {k} (h₁ : IsLayer ψ k ψ₁) (h₂ : IsLayer ψ k ψ₂) : ψ₁ = ψ₂ :=
  funext fun g => mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne _)) ((h₁.eq g).trans (h₂.eq g).symm)

theorem HasTowers.congruence {Pa : CyclicPatchedModules.Patched E O} (tow : HasTowers Pa) (H : Pa.Imports) {Th : Theory E O} (gives : Pa.toEnds.Gives Th)
    (hD : Pa.toEnds.PartI) (hT : Th.ComplexesTheorems) (tr : p ≠ 2 → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p], Tr.TraceCongruence p κ) :
    Th.Congruence := by
  intro F S N R _ _ _ _ x _ _ ψ t w₀ mem deep g₀ loc one κ _ _ _ _ y teich int cm D dim F₁ ψ₁ h₁ k
  refine ⟨2 * k + 1, by omega, fun Fₙ ψₙ hₙ le hg => ?_⟩
  have h₀ : IsLayer ψ 0 ψ := ⟨le_rfl, by simp, fun _ => by rw [pow_zero, one_mul]; rfl⟩
  obtain ⟨L, ψ', h⟩ := exists_layers t.hom
  obtain rfl := layer_unique (h _) h₁
  obtain rfl := layer_unique (h _) hₙ
  obtain rfl := layer_unique (h _) h₀
  obtain rfl := layer_fn (h _) h₁
  obtain rfl := layer_fn (h _) hₙ
  obtain ⟨ord, T, eqv, ker⟩ := exists_tori h t mem deep loc one _ hg
  obtain ⟨u, free, hu⟩ := exists_lam_basis h t mem deep loc one (WittVector p κ)
  obtain ⟨s, ν, dense, rot⟩ := exists_lattice _ ord
  obtain ⟨W, ad⟩ := exists_letters H h t (2 * k + 1)
  have large (i) := (t.layer _ _ _ (h i)).2.2.1
  have seed (i) : (S.above (h i).le).IsSeedPt (bc x (h i).le).centre := by
    convert (t.layer _ _ _ (h i)).2.2.2 using 1
    exact Ideal.ext fun a => (isUnit_map_iff (IsLocalRing.residue R) _).symm.not
  obtain ⟨κ', _, _, _, ι, R', _, φ, X, tφ, lay⟩ := tow T W ν (fun t => by rw [← rot, eqv]) x (fun i l => ⟨large i, seed i, ad i l⟩) y teich
    (fun i _ => int _ _ _ (h i)) (k * (p * 2 ^ (D * p)) + 1) (by omega)
  have lay (i) (l : i ≤ 2 * k + 1) (le) : X.IsLayer φ i ((S.above (h _).le).toTor (S.above (h i).le) _ le ∘ ν) (lam _ (ψ' i) w₀ N)
      (((stalkT Th (bc x (h i).le) y).map ((S.above (h i).le).onFlags _ _)).map (mapCoeff _ (WittVector.map ι))) := by
    rw [stalkT, T_taylor gives hD hT (large i) (seed i)]
    exact lay i l le _ (ker i l)
  have l₀ := lay 0 (by omega) (h _).le
  have lₙ := lay _ le_rfl le_rfl
  have e : bc x (h 0).le = x := by
    change x.pull (S.toTor S _ le_rfl) = x
    simp
  simp only [layer_fn (h 0) h₀] at l₀
  rw [e] at l₀
  rw [Lev.toTor_self] at lₙ
  refine untwist (fun t => ?_) ?_
  · rw [← S.flagWt_toTor h₁.le]
    exact congrArg _ (funext fun i => (Lev.levelNormHom_levelNormHom (S.above hₙ.le) (S.above h₁.le) S le h₁.le Set.inter_subset_left (t i)).symm)
  simp only [Ideal.map_sup, map_aug]
  exact X.traceCongr (tr (L 0).odd κ') (L 0).odd ι tφ (Nat.le_succ _) ν dense ((S.above hₙ.le).toTor S _ hₙ.le).toMonoidHom
    ((S.above hₙ.le).toTor (S.above h₁.le) _ le).toMonoidHom rot l₀ (lay 1 (by omega) le) lₙ free hu
    (cm.of_equiv (Ideal.quotientEquiv _ _ (flagEquiv _ S _).toRingEquiv rfl))
    ((ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (flagEquiv _ S _).toRingEquiv rfl)).symm.trans dim)

end ArtinAllFields.SphereSpectrum
