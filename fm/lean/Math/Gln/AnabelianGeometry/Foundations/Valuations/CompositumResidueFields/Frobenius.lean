import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.FrobeniusFixedResidue

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem frobeniusIdModMaxOnConjugateInter_proof : FrobeniusIdModMaxOnConjugateInter := by
  intro M G _ _ _ _ p hp _ v e N m he hN _ _ H1 H2 _ x hx
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar M p := ExpChar.prime hp
  have hq2 : 2 ≤ p ^ (e * N) :=
    le_trans hp.two_le (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) p)
  set q := p ^ (e * N) with hq
  let φ : G → (M → M) := fun g y => g • y
  let ι := Set.range φ
  have hmemι : ∀ (g : G) (s : ι), (fun y => g • s.1 y) ∈ Set.range φ := by
    intro g s
    obtain ⟨h, hh⟩ := s.2
    refine ⟨g * h, funext fun y => ?_⟩
    show (g * h) • y = g • s.1 y
    rw [← hh, mul_smul]
  let eqv : G → ι ≃ ι := fun g =>
    { toFun := fun s => ⟨fun y => g • s.1 y, hmemι g s⟩
      invFun := fun s => ⟨fun y => g⁻¹ • s.1 y, hmemι g⁻¹ s⟩
      left_inv := fun s => Subtype.ext (funext fun y => inv_smul_smul g (s.1 y))
      right_inv := fun s => Subtype.ext (funext fun y => smul_inv_smul g (s.1 y)) }
  have hsmul : ∀ (s : ι) (a b : M), s.1 (a * b) = s.1 a * s.1 b := by
    intro s a b; obtain ⟨g, hg⟩ := s.2; rw [← hg]
    show g • (a * b) = g • a * g • b
    exact smul_mul' g a b
  have hspow : ∀ (s : ι) (a : M) (n : ℕ), s.1 (a ^ n) = s.1 a ^ n := by
    intro s a n; obtain ⟨g, hg⟩ := s.2; rw [← hg]
    show g • a ^ n = (g • a) ^ n
    rw [smul_pow']
  have hsone : ∀ s : ι, s.1 1 = 1 := by
    intro s; obtain ⟨g, hg⟩ := s.2; rw [← hg]
    show g • (1 : M) = 1
    exact smul_one g
  have hsx : ∀ s : ι, s.1 x ∈ v := by
    intro s; obtain ⟨g, hg⟩ := s.2; rw [← hg]; exact hx g
  let Km : Submonoid M :=
    { carrier := {c | c ^ q = c}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
      one_mem' := by simp only [Set.mem_ofPred_eq, one_pow] }
  have hKv : ∀ c : M, c ^ q = c → c ∈ v := fun c hc =>
    PadicSections.G.mem_valuationSubring_of_pow_eq_self₈ v hq2 hc
  have hsK : ∀ (s : ι) (c : M), c ^ q = c → (s.1 c) ^ q = s.1 c := by
    intro s c hc; rw [← hspow, hc]
  let r : v →+* IsLocalRing.ResidueField v := IsLocalRing.residue v
  have hr0 : ∀ a : v, r a = 0 ↔ v.valuation (a : M) < 1 := fun a => by
    rw [show r a = IsLocalRing.residue v a from rfl, IsLocalRing.residue_eq_zero_iff]
    exact v.valuation_lt_one_iff a
  let C : ι → Km → v := fun s c => ⟨s.1 c.1, hKv _ (hsK s c.1 c.2)⟩
  let χ : ι → (Km →* IsLocalRing.ResidueField v) := fun s =>
    { toFun := fun c => r (C s c)
      map_one' := by
        have h1 : C s 1 = 1 := Subtype.ext (hsone s)
        simp only [h1, map_one]
      map_mul' := fun a b => by
        have h1 : C s (a * b) = C s a * C s b := Subtype.ext (hsmul s a.1 b.1)
        simp only [h1, map_mul] }
  have hinjK : ∀ a b : M, a ^ q = a → b ^ q = b → ∀ (ha : a ∈ v) (hb : b ∈ v),
      r ⟨a, ha⟩ = r ⟨b, hb⟩ → a = b := by
    intro a b ha' hb' ha hb hab
    have hd : (a - b) ^ q = a - b := by rw [hq, sub_pow_char_pow, ← hq, ha', hb']
    have h0 := PadicSections.G.eq_zero_of_pow_eq_self_of_residue_eq_zero v hq2 (⟨a, ha⟩ - ⟨b, hb⟩)
      (Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hd))
      (by rw [show IsLocalRing.residue v (⟨a, ha⟩ - ⟨b, hb⟩) = r (⟨a, ha⟩ - ⟨b, hb⟩) from rfl,
        map_sub, hab, sub_self])
    have h2 := congrArg Subtype.val h0
    simpa [sub_eq_zero] using h2
  have hχ : Function.Injective χ := by
    intro s t hst
    have hc : ∀ c : M, c ^ q = c → s.1 c = t.1 c := by
      intro c hc
      have h1 := DFunLike.congr_fun hst ⟨c, hc⟩
      exact hinjK _ _ (hsK s c hc) (hsK t c hc) _ _ h1
    obtain ⟨g, hg⟩ := s.2
    obtain ⟨h, hh⟩ := t.2
    have hgh : ∀ y : M, (g⁻¹ * h) • y = y := H2 (g⁻¹ * h) (fun c hc' => by
      have h1 := hc c hc'
      rw [← hg, ← hh] at h1
      change g • c = h • c at h1
      rw [mul_smul, ← h1, inv_smul_smul])
    apply Subtype.ext
    funext y
    rw [← hg, ← hh]
    show g • y = h • y
    have h1 := hgh y
    rw [mul_smul] at h1
    calc g • y = g • (g⁻¹ • h • y) := by rw [h1]
      _ = h • y := smul_inv_smul g _
  let X : ι → v := fun s => ⟨s.1 x, hsx s⟩
  let T : Km → v := fun c => ∑ s : ι, C s c * X s
  have hTfix : ∀ (c : Km) (g : G), g • ((T c : v) : M) = T c := by
    intro c g
    have hT : ((T c : v) : M) = ∑ s : ι, s.1 (c.1 * x) := by
      simp only [T]; push_cast
      exact Finset.sum_congr rfl fun s _ => (hsmul s c.1 x).symm
    rw [hT, Finset.smul_sum]
    exact Fintype.sum_equiv (eqv g) _ _ (fun s => rfl)
  have hiter : ∀ (y : IsLocalRing.ResidueField v), y ^ (p ^ e) = y →
      ∀ n : ℕ, y ^ (p ^ (e * n)) = y := by
    intro y hy n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]
  have hTres : ∀ c : Km, r (T c) ^ q = r (T c) := by
    intro c
    have h1 := H1 _ (T c).2 (hTfix c)
    have h1' : r (T c ^ (p ^ e) - T c) = 0 := (hr0 _).2 (by push_cast; exact h1)
    rw [map_sub, map_pow, sub_eq_zero] at h1'
    exact hiter _ h1' N
  have hTq : ∀ c : Km, T c ^ q = ∑ s : ι, C s c * X s ^ q := by
    intro c
    apply Subtype.ext
    simp only [T]
    push_cast
    rw [hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← hq]
    congr 1
    exact hsK s c.1 c.2
  have hrel : ∀ c : Km, ∑ s : ι, (r (X s) ^ q - r (X s)) * χ s c = 0 := by
    intro c
    have h := hTres c
    rw [← map_pow, hTq c] at h
    simp only [T, map_sum, map_mul, map_pow] at h
    have h2 : ∑ s : ι, (r (X s) ^ q - r (X s)) * χ s c =
        ∑ s : ι, r (C s c) * r (X s) ^ q - ∑ s : ι, r (C s c) * r (X s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        show (r (X s) ^ q - r (X s)) * r (C s c) = _
        ring
    rw [h2, h, sub_self]
  have hli := (linearIndependent_monoidHom Km (IsLocalRing.ResidueField v)).comp χ hχ
  have hz := Fintype.linearIndependent_iff.mp hli (fun s => r (X s) ^ q - r (X s))
    (funext fun c => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Pi.zero_apply]
      exact hrel c)
  let s0 : ι := ⟨φ 1, Set.mem_range_self 1⟩
  have h0 := hz s0
  have hx1 : x ∈ v := by simpa using hx 1
  have hXs0 : X s0 = ⟨x, hx1⟩ := Subtype.ext (one_smul G x)
  have h3 : r (⟨x, hx1⟩ ^ q - ⟨x, hx1⟩) = 0 := by
    rw [map_sub, map_pow, ← hXs0]; exact h0
  have h4 := (hr0 _).1 h3
  have e1 : ((⟨x, hx1⟩ ^ q - ⟨x, hx1⟩ : v) : M) = x ^ q - x := by push_cast; try rfl
  rw [e1] at h4
  exact h4

end KummerReductionSourceData
end G
end PadicSections
