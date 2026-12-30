import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneFactorization
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.OperatorDuality
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open MainConjecturePropagation.ThetaPropagation.RankOneTheta
open Sh (Oper)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R] [IsDomain R]
  {E : ImagQuad p} {F : Fld E} {S : F.Lev} {𝔣 : Frame W 0 S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

theorem rankAt_flip {A : Type} [CommRing A] [Algebra ℤ_[p] A] {L} {δ : Fin 1 → (ArtinAllFields.Cx.Af 𝔫.K)ˣ →* Aˣ} (c : ArtinAllFields.Cx.IsChar p L δ) {Z : Oper 1 A 𝔫.X L}
    (h : ArtinAllFields.OperatorCalculus.RankAt (.id _) (Z.on (𝔫.X.principalSeriesAt A L fun i => (δ i.rev)⁻¹) ∅) 0 0) : ArtinAllFields.OperatorCalculus.RankAt (.id _) (Z.flip.on (𝔫.X.principalSeriesAt A L δ) ∅) 0 0 := by
  obtain ⟨f, k⟩ := exists_iso (X := 𝔫.X) (δ := δ) c.lev c.nil fun _ => rfl
  rw [f.eq_comp_inv.2 (k Z)]; exact (h.precomp _).postcomp _

theorem hecke_inv {H} (l : Th.Laws 𝔬 θ H) {w} (o : w ∉ S.primes) : θ (ops (𝔫.hecke _ S _ w 1)) * θ (𝔫.hecke _ S _ w 1) = 1 := by
  have c := (Th.Val.hecke l o 1).1
  refine (Th.val_eq 𝔬 l (Th.Val.mul l ⟨ops_central c, rfl⟩ ⟨c, rfl⟩) (Th.Val.scalar l 1) fun j => (𝔫.mem_lev S w).mono fun m h => ?_).trans (map_one _)
  have : ops (𝔫.hecke _ S _ w 1 : 𝔣.Ops 𝔫) (j, m) * (𝔫.hecke _ S _ w 1 : 𝔣.Ops 𝔫) (j, m) = 1 :=
    (Oper.flip_hecke (𝔫.isLev S m) (Th.nil_st 𝔣.Λ (Th.p_mem 𝔣) j) _ le_rfl).trans (hecke_zero (𝔫.isLev S m) (mt h.1 o))
  simp only [RingHom.map_one]
  first | exact this | exact (congrArg Oper.Null (sub_eq_zero.2 this)).mpr Oper.null_zero

theorem rank_one [Algebra (OO W) R] {g : 𝕋 (OO W) F 0 →ₐ[OO W] R} [IsLocalHom g] {Θ} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g.toRingHom θ)
    (h : 𝔬.patchedTheta.dual.IsSys 𝔣 θ Θ) {χ : F.G →* Rˣ} (has : S.Has χ) (e : ∀ v ∉ S.primes, ((eig 𝔣 g.toRingHom).hecke v).coeff 1 = -χ (frob v))
    {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (t : c.Terms c') :
    c.of (fun T => MC.tw (T.desc χ) (Θ T)) = algebraMap _ R (ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)) := by
  obtain ⟨H, law, -⟩ := exists_laws 𝔬 dp v
  have l₀ := Th.laws 𝔬 dp v
  obtain ⟨δ, ch, sm, z⟩ := (isChar₁ dp v).datum
  have k : IsChar₁ 𝔫 𝔣 g.toRingHom fun Z => θ (ops Z) := by
    refine ⟨law.add, law.mul, fun a => (congrArg θ (funext fun _ => Oper.flip.commutes _)).trans (v.scalar a), fun lo w o => ?_, fun i k => (δ i k.rev)⁻¹,
      fun i => isChar_inv (ch i) _, fun i a => ?_, fun T c h => z _ (ops_central c) fun i => ?_⟩
    · convert Ideal.mul_mem_left _ (θ (ops (𝔫.hecke _ S _ w 1))) ((isChar₁ dp v).small lo w o) using 1
      linear_combination hecke_inv 𝔬 l₀ o
    · rw [MonoidHom.inv_apply, ← MonoidHom.map_inv]; exact sm i _
    · rw [ops_apply]; exact rankAt_flip (ch i) (h i)
  have has' : S.Has ⇑χ⁻¹ := fun g m => inv_eq_one.2 (has g m)
  have d : (c.S.desc χ⁻¹)⁻¹ = c.S.desc χ := MonoidHom.ext fun a => by
    rw [MonoidHom.inv_apply, ← c.S.toCl_out a, c.S.desc_toCl (has.mono (le_sup_right.trans l)), c.S.desc_toCl (has'.mono (le_sup_right.trans l))]; rfl
  rw [← rank_one_of dp 𝔬 k law (isSys_dual.1 h) has' (fun w o => ?_) l t]
  · simp only [ThetaCoefficientIndex.of, d]
  have := hecke_inv 𝔬 l₀ o
  rw [l₀.hecke w o, e w o, show θ _ = _ from law.hecke w o 1] at this
  rw [← neg_eq_iff_eq_neg]; exact Units.eq_inv_of_mul_eq_one_right (by simpa using this)

end ArtinAllFields.EF.MC.OperatorDuality
