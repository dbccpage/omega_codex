import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.DiscHypotheses
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentShift
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
  {K : Type} [NormedCommRing K] (L : Lr 0 ℂ_[l] K)
def cf (b : ConstantFieldWithResidueMap l Ω κ) (c : F → ℕ → Ω) (a : F) : ℕ → ℂ_[l] := fun n => b.j (c a n)
def ph (b : ConstantFieldWithResidueMap l Ω κ) (c : F → ℕ → Ω) (a : F) : K := L.of (ps (cf b c a))
variable (hc : D1LocP M k τ wj tj c)
include hc
theorem isRegularOverDisc_one : IsRegularOverDisc M wj 1 := by simpa using hc.lw.2.1 1
theorem isRegularOverDisc_mul {a a' : F} (ha : IsRegularOverDisc M wj a) (ha' : IsRegularOverDisc M wj a') : IsRegularOverDisc M wj (a * a') := (hc.lw.2.2 a a' ha ha').2
theorem isRegularOverDisc_add {a a' : F} (ha : IsRegularOverDisc M wj a) (ha' : IsRegularOverDisc M wj a') : IsRegularOverDisc M wj (a + a') := (hc.lw.2.2 a a' ha ha').1
theorem isRegularOverDisc_sub_algebraMap (z : Ω) : IsRegularOverDisc M wj (tj - algebraMap Ω F z) := by
  rw [sub_eq_add_neg, ← map_neg]
  exact isRegularOverDisc_add hc hc.lw.1 (hc.lw.2.1 _)
theorem co_ph_eq_ps_cf {a : F} (ha : IsRegularOverDisc M wj a) : L.co (ph L b c a) = ps (cf b c a) := ps_co L _ (hc.bd a ha)
theorem disc_expansion_mul {a a' : F} (ha : IsRegularOverDisc M wj a) (ha' : IsRegularOverDisc M wj a') : ph L b c (a * a') = ph L b c a * ph L b c a' := by
  apply coinj L
  rw [co_ph_eq_ps_cf L hc (isRegularOverDisc_mul hc ha ha'), ph, ph, mul_ps L (cf b c a) (cf b c a') (hc.bd a ha) (hc.bd a' ha')]
  congr 1
  funext n
  simp only [cf, cv, hc.mu a a' ha ha', map_sum, map_mul]
theorem disc_expansion_add {a a' : F} (ha : IsRegularOverDisc M wj a) (ha' : IsRegularOverDisc M wj a') : ph L b c (a + a') = ph L b c a + ph L b c a' := by
  apply coinj L
  rw [map_add, co_ph_eq_ps_cf L hc (isRegularOverDisc_add hc ha ha'), co_ph_eq_ps_cf L hc ha, co_ph_eq_ps_cf L hc ha']
  funext j n
  simp only [ps, cf, Pi.add_apply, hc.ad a a' ha ha', map_add]
  split_ifs <;> simp
theorem disc_expansion_algebraMap (z : Ω) : ph L b c (algebraMap Ω F z) = L.c (b.j z) := by
  apply coinj L
  rw [co_ph_eq_ps_cf L hc (hc.lw.2.1 z)]
  funext j n
  rw [L.cs]
  simp only [ps, cf, hc.cs]
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [not_le.2 h, h.ne]
  · simp
  · have h2 : n.toNat ≠ 0 := by omega
    simp [h.le, h.ne', h2]
theorem disc_expansion_one : ph L b c (1 : F) = 1 := by
  rw [← map_one (algebraMap Ω F), disc_expansion_algebraMap L hc, map_one, map_one]
theorem ph_sub_algebraMap (z : Ω) : ph L b c (tj - algebraMap Ω F z) = L.of (ps (lin (b.j z))) := by
  unfold ph
  congr 2
  funext n
  have h1 : tj - algebraMap Ω F z = tj + algebraMap Ω F (-z) := by rw [map_neg, sub_eq_add_neg]
  simp only [cf, lin, h1, hc.ad _ _ hc.lw.1 (hc.lw.2.1 _), hc.cs, hc.ct, map_add]
  rcases n with _ | _ | n <;> simp
theorem isRegularOverDisc_prod_and_ph_prod : ∀ (m : ℕ) (f : Fin m → F), (∀ s, IsRegularOverDisc M wj (f s)) →
    IsRegularOverDisc M wj (∏ s, f s) ∧ ph L b c (∏ s, f s) = ∏ s, ph L b c (f s)
  | 0, f, _ => ⟨by simpa using isRegularOverDisc_one hc, by simp [disc_expansion_one L hc]⟩
  | m + 1, f, hf => by
    obtain ⟨h1, h2⟩ := isRegularOverDisc_prod_and_ph_prod m (fun s => f s.succ) (fun s => hf s.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact ⟨isRegularOverDisc_mul hc (hf 0) h1, by rw [disc_expansion_mul L hc (hf 0) h1, h2]⟩
theorem wd {a e e' : F} {u u' : K} (he : IsRegularOverDisc M wj e) (hu : ph L b c e * u = 1) (he' : IsRegularOverDisc M wj e')
    (hu' : ph L b c e' * u' = 1) (hea : IsRegularOverDisc M wj (e * a)) (hea' : IsRegularOverDisc M wj (e' * a)) :
    ph L b c (e * a) * u = ph L b c (e' * a) * u' := by
  have h1 : ph L b c (e * a) * ph L b c e' = ph L b c (e' * a) * ph L b c e := by
    rw [← disc_expansion_mul L hc hea he', ← disc_expansion_mul L hc hea' he]
    congr 1
    ring
  linear_combination (u * u') * h1 + (ph L b c (e' * a) * u') * hu + (-(ph L b c (e * a) * u)) * hu'
theorem ex_ex : ∃ ex : F →+* K, (∀ a, IsRegularOverDisc M wj a → ex a = ph L b c a) ∧ ∀ a, ∃ (m : ℕ) (z : Fin m → Ω),
    (∀ s, ‖b.j (z s)‖ < 1) ∧ IsRegularOverDisc M wj ((∏ s, (tj - algebraMap Ω F (z s))) * a) ∧
      ex a = ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a) * ∏ s, L.of (gz (b.j (z s))) := by
  choose m z hz hL using hc.dn
  let D : F → F := fun a => ∏ s, (tj - algebraMap Ω F (z a s))
  let U : F → K := fun a => ∏ s, L.of (gz (b.j (z a s)))
  have hDL : ∀ a, IsRegularOverDisc M wj (D a) := fun a => (isRegularOverDisc_prod_and_ph_prod L hc _ _ (fun s => isRegularOverDisc_sub_algebraMap hc (z a s))).1
  have hDU : ∀ a, ph L b c (D a) * U a = 1 := by
    intro a
    rw [(isRegularOverDisc_prod_and_ph_prod L hc _ _ (fun s => isRegularOverDisc_sub_algebraMap hc (z a s))).2, ← Finset.prod_mul_distrib]
    simp only [ph_sub_algebraMap L hc, lin_inv L (hz a _)]
    simp
  have h1 : ph L b c 1 * 1 = (1 : K) := by rw [disc_expansion_one L hc, one_mul]
  have hon : ∀ a, IsRegularOverDisc M wj a → ph L b c (D a * a) * U a = ph L b c a := by
    intro a ha
    have := wd L hc (hDL a) (hDU a) (isRegularOverDisc_one hc) h1 (hL a) (by simpa using ha)
    simpa using this
  have hmu : ∀ a a', ph L b c (D (a * a') * (a * a')) * U (a * a') = ph L b c (D a * a) * U a * (ph L b c (D a' * a') * U a') := by
    intro a a'
    have he : IsRegularOverDisc M wj (D a * D a') := isRegularOverDisc_mul hc (hDL a) (hDL a')
    have hu : ph L b c (D a * D a') * (U a * U a') = 1 := by
      rw [disc_expansion_mul L hc (hDL a) (hDL a')]
      linear_combination (ph L b c (D a') * U a') * hDU a + hDU a'
    have hx : D a * D a' * (a * a') = (D a * a) * (D a' * a') := by ring
    have hxL : IsRegularOverDisc M wj (D a * D a' * (a * a')) := by rw [hx]; exact isRegularOverDisc_mul hc (hL a) (hL a')
    rw [wd L hc (hDL (a * a')) (hDU (a * a')) he hu (hL (a * a')) hxL, hx, disc_expansion_mul L hc (hL a) (hL a')]
    ring
  have had : ∀ a a', ph L b c (D (a + a') * (a + a')) * U (a + a') = ph L b c (D a * a) * U a + ph L b c (D a' * a') * U a' := by
    intro a a'
    have he : IsRegularOverDisc M wj (D a * D a') := isRegularOverDisc_mul hc (hDL a) (hDL a')
    have hu : ph L b c (D a * D a') * (U a * U a') = 1 := by
      rw [disc_expansion_mul L hc (hDL a) (hDL a')]
      linear_combination (ph L b c (D a') * U a') * hDU a + hDU a'
    have hx : D a * D a' * (a + a') = (D a * a) * D a' + (D a' * a') * D a := by ring
    have hxL : IsRegularOverDisc M wj (D a * D a' * (a + a')) := by
      rw [hx]; exact isRegularOverDisc_add hc (isRegularOverDisc_mul hc (hL a) (hDL a')) (isRegularOverDisc_mul hc (hL a') (hDL a))
    rw [wd L hc (hDL (a + a')) (hDU (a + a')) he hu (hL (a + a')) hxL, hx,
      disc_expansion_add L hc (isRegularOverDisc_mul hc (hL a) (hDL a')) (isRegularOverDisc_mul hc (hL a') (hDL a)),
      disc_expansion_mul L hc (hL a) (hDL a'), disc_expansion_mul L hc (hL a') (hDL a)]
    linear_combination (ph L b c (D a * a) * U a) * hDU a' + (ph L b c (D a' * a') * U a') * hDU a
  refine ⟨{ toFun := fun a => ph L b c (D a * a) * U a, map_one' := ?_, map_mul' := hmu, map_zero' := ?_, map_add' := had },
    fun a ha => hon a ha, fun a => ⟨m a, z a, hz a, hL a, rfl⟩⟩
  · exact (hon 1 (isRegularOverDisc_one hc)).trans (disc_expansion_one L hc)
  · have h0 : IsRegularOverDisc M wj (0 : F) := by simpa using hc.lw.2.1 0
    rw [hon 0 h0, ← map_zero (algebraMap Ω F), disc_expansion_algebraMap L hc, map_zero, map_zero]
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels
