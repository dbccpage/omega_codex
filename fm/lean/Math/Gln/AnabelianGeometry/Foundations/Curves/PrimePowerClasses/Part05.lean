import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem valuationRingModelStatement_of_powerClasses (hXGe : X.BoundedDegreeModelStatementA) (hCnt : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite) (hM0 : M0) (hZe : ExistsIntegralPrimitiveRoot) (hGn : GenusNonneg) (hKaA : ScaledResidueOrderFibres)
    (hKaH : PicZeroTorsionRepresentatives₂) (hKaP : ComponentPicTorsionClass) (hKb1 : ExistsRootExponents) (hKb : RootExponentsQuotientSpan) (hKd : PowerOfRootExponentsZero) (hKcF : RepresentativesLeFlows) : ValuationRingModelStatement := by
  intro l _ Ω κ F _ _ _ _ b M p t g g' hp hpl hgF hgi hRu hcard
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  have hFF : IsFunField Ω F := M.ff.1
  have hchar : CharP κ l := ((hM0 l Ω F).2 κ b).1
  have hFbar : PadicSections.V.IsAlgebraicOverFiniteField κ := ((hM0 l Ω F).2 κ b).2.1
  have : CharZero Ω := (RingHom.charZero_iff b.j.injective).2 inferInstance
  have hpΩ : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpκ : (p : κ) ≠ 0 := by
    intro h
    have hd : l ∣ p := (CharP.cast_eq_zero_iff κ l p).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 hd).symm
  have hg0 : 0 ≤ g := hGn Ω F g hFF hgF
  have hg0' : ∀ i, 0 ≤ g' i := fun i => hGn κ (M.Fb i) (g' i) (M.rd i).1 (hgi i)
  obtain ⟨hfinΩ, hcΩ⟩ := hCnt Ω F (Or.inl inferInstance) hFF g.toNat (by rwa [Int.toNat_of_nonneg hg0]) p hp.one_lt.le hpΩ
  have hκ : ∀ i, Finite (Pic0Tors κ (M.Fb i) p) ∧ Nat.card (Pic0Tors κ (M.Fb i) p) = p ^ (2 * (g' i).toNat) := fun i =>
    hCnt κ (M.Fb i) (Or.inr hFbar) (M.rd i).1 (g' i).toNat (by rw [Int.toNat_of_nonneg (hg0' i)]; exact hgi i) p hp.one_lt.le hpκ
  have hfin : Finite {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hp.pos t).ne')
  obtain ⟨ze, hze⟩ := hZe l Ω κ b p hp
  obtain ⟨R, hRk, hRfr, hRc⟩ := hKaH Ω F p hp hFF hfinΩ
  obtain ⟨R', hR'k, hR'fr, hR'c⟩ := hKaA l Ω κ F b M p hp hfin R hRk hRfr
  obtain ⟨S, hSk, hSfr, hSc⟩ := hKaP l Ω κ F b M p hp hpl (fun i => (hκ i).1) R' hR'k hR'fr
  have hs : ∀ f ∈ S, ∃ s, HasRootExponents M p ze f s := fun f hf => hKb1 l Ω κ F b M p ze hp hpl hze hRu f (hSk f hf).1 (hSk f hf).2
  choose sf hsf using hs
  let T : Finset (BadPlace M → ZMod p) := S.attach.image fun f => sf f.1 f.2
  have key : ∀ (f : F) (hf : f ∈ S) (f' : F) (hf' : f' ∈ S), sf f hf - sf f' hf' ∈ ComponentClassSpan M p → f = f' := by
    intro f hf f' hf' hB
    obtain ⟨x, hx0, hx⟩ := hKd l Ω κ F b M p ze hp hpl hze _ (hKb l Ω κ F b M p ze hp hpl hze f f' _ _ (hsf f hf) (hsf f' hf') hB)
    have hf'0 : f' ≠ 0 := by obtain ⟨E, hE⟩ := (hSk f' hf').1; exact hE.1
    refine hSfr f hf f' hf' ⟨x, hx0, ?_⟩
    rw [← hx]; field_simp
  have hST : S.card ≤ T.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro a _ a' _ h
    exact Subtype.ext (key a.1 a.2 a'.1 a'.2 (by simp only at h; rw [h, sub_self]; exact zero_mem _))
  have hT : T.card ≤ Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := by
    refine hKcF l Ω κ F b M p hp hfin T ?_
    intro s hs s' hs' hB
    simp only [T, Finset.mem_image] at hs hs'
    obtain ⟨a, -, rfl⟩ := hs
    obtain ⟨a', -, rfl⟩ := hs'
    have := key a.1 a.2 a'.1 a'.2 hB
    have ha : a = a' := Subtype.ext this
    subst ha; rfl
  let A := {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s ∧ ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w}
  let ι : A → {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := fun x => ⟨x.1, x.2.1⟩
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} => z.1) h)
  have hA : Nat.card A ≤ p ^ t := hcard ▸ Nat.card_le_card_of_injective ι hι
  have hprod : ∏ i, Nat.card (Pic0Tors κ (M.Fb i) p) = p ^ (2 * ∑ i, (g' i).toNat) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => (hκ i).2
  set G := g.toNat
  set G' := ∑ i, (g' i).toNat
  have hmain : p ^ (2 * G) ≤ Nat.card A * (p ^ (2 * G') * p ^ t) := by
    rw [← hcΩ, ← hRc]
    calc R.card ≤ Nat.card A * R'.card := hR'c
      _ ≤ Nat.card A * (p ^ (2 * G') * S.card) := Nat.mul_le_mul_left _ (hprod ▸ hSc)
      _ ≤ Nat.card A * (p ^ (2 * G') * p ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hST.trans (hT.trans hcard.le)))
  have hle : p ^ (2 * G) ≤ p ^ (2 * t + 2 * G') := by
    calc p ^ (2 * G) ≤ Nat.card A * (p ^ (2 * G') * p ^ t) := hmain
      _ ≤ p ^ t * (p ^ (2 * G') * p ^ t) := Nat.mul_le_mul_right _ hA
      _ = p ^ (2 * t + 2 * G') := by ring
  have hle' : 2 * G ≤ 2 * t + 2 * G' := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  have hGe := hXGe l Ω κ F b M p t g g' hp hgF hgi hcard
  have hGg : (G : ℤ) = g := Int.toNat_of_nonneg hg0
  have hGg' : (G' : ℤ) = ∑ i, g' i := by
    simp only [G', Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hg0' i)
  have heq : G = t + G' := by omega
  refine ⟨by omega, ?_⟩
  have hpos : 0 < p ^ (2 * G') * p ^ t := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _)
  have hAt : p ^ t ≤ Nat.card A := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc p ^ t * (p ^ (2 * G') * p ^ t) = p ^ (2 * G) := by rw [heq]; ring
      _ ≤ Nat.card A * (p ^ (2 * G') * p ^ t) := hmain
  have hbij := hι.bijective_of_nat_card_le (hcard ▸ hAt)
  intro s hs
  obtain ⟨x, hx⟩ := hbij.2 ⟨s, hs⟩
  obtain ⟨f, s', hk, ho, hw⟩ := x.2.2
  refine ⟨f, s', hk, ho, fun w => ?_⟩
  have : x.1 = s := congrArg Subtype.val hx
  rw [← this]; exact hw w
end PadicSections.G.LocalCurveModels
