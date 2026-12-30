import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Derivatives
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Components
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.TowerLinkDeterminant
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃ IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]} {𝔭 : Ideal S.Λ} [𝔭.IsPrime]

set_option maxHeartbeats 1000000 in
theorem norm_dzeta_ne (le : F' ≤ F) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (hψ : ψ ∈ S.homs ℤ_[p]) (hξ : ξ ∈ S.homs ℤ_[p])
    (h𝔭 : IsTowerLink S ψ ξ 𝔭) (h' : IsSimple _ (𝔭.comap (BaseChange₃.norm S le))) {a : (S.above le).H} (ha : a ∈ (S.above le).U)
    (hk : S.kummerClass ((S.above le).mapH S le a) = F.σ) [CharP 𝔭.ResidueField p] [PComplete p 𝔭.ResidueField]
    (y : Pt ℤ_[p] S.LevelClassGroup 𝔭.ResidueField) (hy : ∀ μ, y μ = 0 ↔ μ ∈ 𝔭) :
    y (S.zetaMul ψ) * measureIntegral (y.taylor (BaseChange₃.norm S le ((S.above le).zetaDifferential ((S.above le).kummerClass a)))) (ξ ∘ S.out) ≠
      y (S.zetaMul ξ) * measureIntegral (y.taylor (BaseChange₃.norm S le ((S.above le).zetaDifferential ((S.above le).kummerClass a)))) (ψ ∘ S.out) := by
  intro heq
  let κ := 𝔭.ResidueField
  let T := y.taylor
  let D : S.Λ → κ := fun μ => y (S.zetaMul ψ) * measureIntegral (T μ) (ξ ∘ S.out) - y (S.zetaMul ξ) * measureIntegral (T μ) (ψ ∘ S.out)
  have hD : ∀ μ ν, D (μ * ν) = y μ * D ν + y ν * D μ := fun μ ν => by
    simp only [D, T, map_mul, moment_mul_leibniz (isAdd_out hξ), moment_mul_leibniz (isAdd_out hψ), Pt.aug_taylor]; ring
  have D1 : D 1 = 0 := by simpa using hD 1 1
  let X : S.Λ →+* DualNumber κ :=
    { toFun := fun μ => TrivSqZeroExt.inl (y μ) + TrivSqZeroExt.inr (D μ)
      map_one' := by ext <;> simp [D1]
      map_mul' := fun μ ν => by ext <;> simp [hD] <;> ring
      map_zero' := by ext <;> simp [D, moment_zero_left (isAdd_out hξ).cont, moment_zero_left (isAdd_out hψ).cont]
      map_add' := fun μ ν => by
        ext <;> simp [D, moment_add_left _ _ (isAdd_out hξ).cont, moment_add_left _ _ (isAdd_out hψ).cont] <;> ring }
  have hX : ∀ μ, TrivSqZeroExt.fst (X μ) = y μ ∧ TrivSqZeroExt.snd (X μ) = D μ := fun μ => by
    constructor <;> simp [X]
  have : CharP (DualNumber κ) p := charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom κ κ) TrivSqZeroExt.inl_injective p
  have hc : Pt.centre (O := ℤ_[p]) (Γ := S.LevelClassGroup) X = 𝔭 := by
    ext μ
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not,
      (hX μ).1, hy]
  have hmom : ∀ {η : F.G → ℤ_[p]}, η ∈ S.homs ℤ_[p] → measureIntegral (T S.zeta) (η ∘ S.out) = y (S.zetaMul η) := fun h =>
    (Lev.apply_zetaMul (Lev.isFn_of_mem h) y).symm
  have hz : X S.zeta = 0 := by
    ext
    · rw [(hX _).1, TrivSqZeroExt.fst_zero, hy]; exact h𝔭.zeta_mem
    · rw [(hX _).2, TrivSqZeroExt.snd_zero]; simp only [D, hmom hψ, hmom hξ]; ring
  obtain ⟨u, hu⟩ := exists_projection le hS hS' X hz (by rw [hc]; exact isSimple_of_isLink h𝔭.toIsLink) (by rw [hc]; exact h')
  have e := congrArg TrivSqZeroExt.snd (hu a ha)
  have hσ : y (S.zetaDifferential F.σ) = 0 := (hy _).2 ((dzeta_σ_mem h𝔭.p_mem).2 h𝔭.zeta'_mem)
  rw [(hX _).2, hk, TrivSqZeroExt.snd_mul, (hX _).2, (hX _).1, hσ] at e
  simp [D, T, heq] at e
  replace e := e.resolve_left (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u.isUnit).ne_zero
  obtain ⟨c, hc1, -, hc2, -, -⟩ := F.exists_cyc
  have fc := Lev.isFn_of_mem (hc1 S)
  have e1 : ∀ {f : F.G → ℤ_[p]}, S.IsFn f → (∀ g, PadicInt.toZMod (c g) = PadicInt.toZMod (f g)) → X (S.zetaMul c) = X (S.zetaMul f) := by
    intro f hf ef
    obtain ⟨d, hd⟩ := Lev.IsFn.p_dvd_int_sub ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor S.zeta) fc hf ef
    refine sub_eq_zero.1 ?_
    rw [← map_sub, Lev.zetaMul, Lev.zetaMul, hd, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have e2 : X (S.zetaDifferential F.σ) = X (S.zetaMul c) := (e1 (Lev.isFn_val S.σ_mem) fun g => by simp [hc2]).symm
  have e3 : ∀ {η : F.G → ℤ_[p]}, η ∈ S.homs ℤ_[p] → measureIntegral (T (S.zetaMul c)) (η ∘ S.out) = y (S.zetaMul (F.dε * η)) := fun {η} h => by
    have tt : T.taylor S.zeta = (Pt.univ κ S.LevelClassGroup).taylor (T S.zeta) := by rw [Pt.taylor_taylor (p := p) y]; rfl
    rw [Lev.apply_zetaMul fc, Lev.int, tt]
    refine (moment_moment_taylor (p := p) (isAdd_out (hc1 S)) (isAdd_out h) _).trans ?_
    refine Eq.trans ?_ ((Lev.apply_zetaMul (fc.mul (Lev.isFn_of_mem h)) y).symm.trans ?_)
    · rfl
    obtain ⟨d, hd⟩ := Lev.IsFn.p_dvd_int_sub ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor S.zeta) (fc.mul (Lev.isFn_of_mem h))
      (Lev.isFn_dε.mul (Lev.isFn_of_mem h)) fun g => by simp [hc2, Fld.σ]
    refine sub_eq_zero.1 ?_
    rw [← map_sub, Lev.zetaMul, Lev.zetaMul, hd, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have k := congrArg TrivSqZeroExt.snd e2
  rw [(hX _).2, (hX _).2] at k
  simp only [D, T] at k e3
  rw [k, e3 hψ, e3 hξ, ← map_mul, ← map_mul, ← map_sub, hy] at e
  exact h𝔭.det e

end ArtinAllFieldsProofs.TowerLinkDeterminant
