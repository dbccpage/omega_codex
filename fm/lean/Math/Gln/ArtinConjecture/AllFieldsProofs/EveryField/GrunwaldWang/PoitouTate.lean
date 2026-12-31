import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.ExtendLocalCharacters
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.GrunwaldWangOddPrime
open ArtinSoluble ArtinSoluble.PoitouTate₃

variable {p : ℕ} [hp : Fact p.Prime]

def triv (p : ℕ) : GQ → ZMod (p ^ 1) →+ ZMod (p ^ 1) := fun _ => AddMonoidHom.id _

def epsMod (p : ℕ) [Fact p.Prime] : GQ →* ZMod (p ^ 1) :=
  (PadicInt.toZModPow (p := p) 1).toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp (ratCyclotomicCharacter p))

theorem mu_apply (g : GQ) (y : ZMod (p ^ 1)) : tw (ratCyclotomicCharacter p) (ZMod (p ^ 1)) g y = epsMod p g * y := by
  show pmul _ y = _
  rw [pmul_zmod]; rfl

theorem epsMod_of {g : GQ} (h : ratCyclotomicCharacter p g = 1) : epsMod p g = 1 := by
  simp [epsMod, h]

theorem epsMod_eq_one_of_fix {g : GQ} (h : g (Qb.zeta (p ^ 1)) = Qb.zeta (p ^ 1)) : epsMod p g = 1 := by
  have := Cheb.toZModPow_padicCyclotomicCharacter (p := p) (n := 1) (a := 1) (Qb.zeta_prim (p ^ 1)) (by rw [h]; exact (pow_one _).symm)
  exact this.trans Nat.cast_one

def kerEps (p : ℕ) [Fact p.Prime] : OpenNormalSubgroup GQ :=
  ⟨⟨(epsMod p).ker, Subgroup.isOpen_mono (H₁ := MulAction.stabilizer GQ (Qb.zeta (p ^ 1)))
    (fun _ hg => epsMod_eq_one_of_fix hg) ((GQ.isLocallyConstant_apply _).isOpen_fiber _)⟩, (epsMod p).normal_ker⟩

theorem smooth_cyclotomicCharacterMod : IsContinuousCochain1 fun g => epsMod p g :=
  ⟨kerEps p, fun a j hj => by
    have : epsMod p j = 1 := hj
    show epsMod p (a * j) = epsMod p a
    rw [map_mul, this, mul_one]⟩

theorem smooth_cyclotomicTwist : IsContinuousCochain1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) :=
  ⟨kerEps p, fun a j hj => by
    have : epsMod p j = 1 := hj
    exact AddMonoidHom.ext fun y => by rw [mu_apply, mu_apply, map_mul, this, mul_one]⟩

theorem isAct_mu (H : Subgroup GQ) : IsAct (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) H :=
  ⟨fun m => by rw [mu_apply, map_one, one_mul], fun a _ b _ m => by simp only [mu_apply, map_mul, mul_assoc]⟩

theorem isDual (H : Subgroup GQ) :
    IsDual (ratCyclotomicCharacter p) H (triv p) (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) AddMonoidHom.mul where
  left := ⟨inferInstance, IsTorsionKilledByPow.zmod 1, IsContinuousCochain1.const _, ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  right := ⟨inferInstance, IsTorsionKilledByPow.zmod 1, smooth_cyclotomicTwist, isAct_mu H⟩
  tors := IsTorsionKilledByPow.zmod 1
  cyclic := inferInstance
  equiv g _ x y := by
    simp only [triv, AddMonoidHom.id_apply, AddMonoidHom.mul_apply, mu_apply]; ring
  sepLeft x h := by simpa using h 1
  sepRight y h := by simpa using h 1

theorem torsion_zmod_prime_pow_one_smul_eq_zero : ∀ x : ZMod (p ^ 1), (p ^ 1) • x = 0 := fun x => by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem triv_of {J : Set GQ} (h : ∀ j ∈ J, ratCyclotomicCharacter p j = 1) : Triv (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) J :=
  fun j hj m => by rw [mu_apply, epsMod_of (h j hj), one_mul]

theorem bd_triv {H : Subgroup GQ} {h : GQ → ZMod (p ^ 1)} : OneCoboundary (triv p) H h ↔ ∀ a ∈ H, h a = 0 :=
  ⟨fun ⟨m, hm⟩ a ha => by simpa [triv] using hm a ha, fun h => ⟨0, fun a ha => by simpa [triv] using h a ha⟩⟩

theorem hom_triv {H : Subgroup GQ} {h : GQ → ZMod (p ^ 1)} (z : Z1 (triv p) H h) {a b : GQ} (ha : a ∈ H)
    (hb : b ∈ H) : h (a * b) = h a + h b := by
  simpa [triv] using z.cyc a ha b hb

theorem conj_triv {H : Subgroup GQ} {h : GQ → ZMod (p ^ 1)} (z : Z1 (triv p) H h) {g b : GQ} (hg : g ∈ H)
    (hb : b ∈ H) : h (g * b * g⁻¹) = h b := by
  have e1 := hom_triv z (H.mul_mem hg hb) (H.inv_mem hg)
  have e2 := hom_triv z hg hb
  have e3 := hom_triv z hg (H.inv_mem hg)
  have e4 := hom_triv z H.one_mem H.one_mem
  rw [mul_inv_cancel] at e3
  rw [mul_one] at e4
  rw [e1, e2]; linear_combination -e3 - e4

theorem z1_one {H : Subgroup GQ} {Y : GQ → ZMod (p ^ 1)} (z : Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) H Y) : Y 1 = 0 := by
  have := z.cyc 1 H.one_mem 1 H.one_mem
  rw [mul_one, mu_apply, map_one, one_mul] at this
  linear_combination -this

theorem conj_zero {H : Subgroup GQ} {Y : GQ → ZMod (p ^ 1)} (z : Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) H Y) {u b : GQ}
    (hu : u ∈ H) (hb : b ∈ H) (he : epsMod p b = 1) (h0 : Y b = 0) : Y (u * b * u⁻¹) = 0 := by
  have e1 := z.cyc u hu (b * u⁻¹) (H.mul_mem hb (H.inv_mem hu))
  have e2 := z.cyc b hb u⁻¹ (H.inv_mem hu)
  have e3 := z.cyc u hu u⁻¹ (H.inv_mem hu)
  rw [mul_inv_cancel, z1_one z, mu_apply] at e3
  rw [mu_apply] at e1 e2
  rw [mul_assoc, e1, e2, h0, he]
  linear_combination -e3

theorem bd2_cup {H : Subgroup GQ} {c Y : GQ → ZMod (p ^ 1)} (hc : Z1 (triv p) H c) (m : ZMod (p ^ 1))
    (hY : ∀ a ∈ H, Y a = tw (ratCyclotomicCharacter p) (ZMod (p ^ 1)) a m - m) :
    IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) H (cupOneOne AddMonoidHom.mul c Y) := by
  refine ⟨fun a => -(c a * (epsMod p a * m)), hc.sm.comp₂ smooth_cyclotomicCharacterMod fun x e => -(x * (e * m)), fun a ha b hb => ?_⟩
  simp only [cupOneOne, d1, AddMonoidHom.mul_apply, mu_apply] at hY ⊢
  rw [hY _ (H.mul_mem ha hb), hY _ ha, hom_triv hc ha hb, map_mul]
  ring

theorem exists_orbit_representatives_places {κ : Type} [Finite κ] (U : Subgroup GQ) (f : κ → QPlace) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → QPlace), (∀ i, ∃ k, v i = f k) ∧
      (∀ k, ∃ i, ∃ u ∈ U, u • v i = f k) ∧ (∀ i j, ∀ g ∈ U, g • v i = v j → i = j) := by
  let s : Setoid κ := ⟨fun k k' => ∃ u ∈ U, u • f k = f k', ⟨fun k => ⟨1, U.one_mem, one_smul _ _⟩,
    fun ⟨u, hu, e⟩ => ⟨u⁻¹, U.inv_mem hu, by rw [← e, inv_smul_smul]⟩,
    fun ⟨u, hu, e⟩ ⟨u', hu', e'⟩ => ⟨u' * u, U.mul_mem hu' hu, by rw [mul_smul, e, e']⟩⟩⟩
  classical
  have : Fintype (Quotient s) := Fintype.ofFinite _
  refine ⟨Quotient s, this, fun i => f i.out, fun i => ⟨_, rfl⟩, fun k => ⟨⟦k⟧, Quotient.mk_out (s := s) k⟩,
    fun i j g hg e => ?_⟩
  rw [← Quotient.out_eq i, ← Quotient.out_eq j]
  exact Quotient.sound ⟨g, hg, e⟩

theorem exists_reps (U : Subgroup GQ) (hU : IsOpen (U : Set GQ)) (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime) :
    ∃ (κ : Type) (_ : Finite κ) (f : κ → QPlace), (∀ k, (f k).char ∈ L) ∧
      ∀ w : QPlace, w.char ∈ L → ∃ k, ∃ u ∈ U, u • f k = w := by
  have := U.quotient_finite_of_isOpen hU
  choose w0 hw0 using fun ℓ : L => QPlace.exists_char_eq (hL ℓ ℓ.2)
  refine ⟨L × (GQ ⧸ U), inferInstance, fun k => (k.2.out)⁻¹ • w0 k.1, fun k => by
    rw [QPlace.char_smul, hw0]; exact k.1.2, fun w hw => ?_⟩
  obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (v := w0 ⟨w.char, hw⟩) (w := w) (hw0 _)
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U g⁻¹
  refine ⟨(⟨w.char, hw⟩, ((g⁻¹ : GQ) : GQ ⧸ U)), h, h.2, ?_⟩
  simp only [e, mul_inv_rev, inv_inv, smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact hg

theorem exists_local {H : Subgroup GQ} {ψ : GQ → ZMod (p ^ 1)}
    (hmul : ∀ x ∈ H, ∀ y ∈ H, ψ (x * y) = ψ x + ψ y)
    (hcont : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ H, ∀ y ∈ H ⊓ N, ψ (x * y) = ψ x) :
    ∃ x, Z1 (triv p) H x ∧ ∀ a ∈ H, x a = ψ a := by
  obtain ⟨N, hN, hc⟩ := hcont
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  obtain ⟨r, h1, h2, h3⟩ := exists_rep H N'
  have key : ∀ a ∈ H, ψ (r a) = ψ a := fun a ha => by
    have e : (r a)⁻¹ * a ∈ N' := QuotientGroup.eq.1 (h3 a ha)
    have := hc (r a) (h2 a) ((r a)⁻¹ * a) ⟨H.mul_mem (H.inv_mem (h2 a)) ha, hN' e⟩
    rwa [mul_inv_cancel_left, eq_comm] at this
  refine ⟨fun a => ψ (r a), ⟨⟨N', fun a j hj => by simp only [h1 a j hj]⟩, fun a ha b hb => ?_⟩, key⟩
  simp only [triv, AddMonoidHom.id_apply]
  rw [key _ (H.mul_mem ha hb), key a ha, key b hb, hmul a ha b hb]

end ArtinAllFieldsProofs.GrunwaldWangOddPrime
