import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.RootOfUnityPowers
noncomputable section
open Classical Filter Matrix IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime]

def AlgHomEqualizerField (φ ψ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) : IntermediateField ℚ_[l] ℂ_[l] :=
  { AlgHom.equalizer φ ψ with
    inv_mem' := fun x hx => by
      show φ x⁻¹ = ψ x⁻¹
      have hx' : φ x = ψ x := hx
      rw [map_inv₀, map_inv₀, hx'] }

theorem mem_algHomEqualizerField_iff {φ ψ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]} {x : ℂ_[l]} : x ∈ AlgHomEqualizerField φ ψ ↔ φ x = ψ x := Iff.rfl

def IsometryAlgHom (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (τ' : Au l) (hτ : Iso τ') : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] :=
  { τ'.toRingHom with commutes' := fun a => ((hG0 l).2.2.1 τ' hτ).1 a }

theorem isometryAlgHom_apply (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (τ' : Au l) (hτ : Iso τ') (x : ℂ_[l]) : IsometryAlgHom hG0 τ' hτ x = τ' x := rfl

theorem Gk_pow₂ {k : FinitePadicSubfield l} {Φ : Au l} (h : IsIsometryFixingField k Φ) (i : ℕ) : IsIsometryFixingField k (Φ ^ i) := by
  induction i with
  | zero => exact ⟨fun z => rfl, fun c _ => rfl⟩
  | succ i ih => rw [pow_succ]; exact Gk_mul₂ ih h

theorem norm_pow_sub_lt_one_of_rootsOfUnity (x : Au l) (hx : ∀ z, ‖x z‖ = ‖z‖) (m : ℕ)
    (hr : ∀ (ζ : ℂ_[l]) (N : ℕ), 0 < N → ¬ l ∣ N → ζ ^ N = 1 → x ζ ^ l ^ m = ζ) :
    ∀ c, ‖c‖ ≤ 1 → ‖x c ^ l ^ m - c‖ < 1 := by
  intro c hc
  obtain ⟨ζ, hz, hcz⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.teich PadicSections.G.ArtinSchreierPicard.ResidueTorsion.rs c hc
  have hq : 0 < l ^ m := pow_pos (Fact.out : l.Prime).pos m
  have hζσ : x ζ ^ l ^ m = ζ := by
    rcases hz with rfl | ⟨n, hn, hnl, hn1⟩
    · rw [map_zero, zero_pow hq.ne']
    · exact hr ζ n hn hnl hn1
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rcases hz with rfl | ⟨n, hn, -, hn1⟩
    · simp
    · exact (PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hn hn1).le
  have e : x c ^ l ^ m - c = (x c ^ l ^ m - x ζ ^ l ^ m) + (ζ - c) := by rw [hζσ]; ring
  rw [e]
  apply PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add
  · refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw (by rw [hx]; exact hc) (by rw [hx]; exact hζ1) ?_ _
    rw [← map_sub, hx]; exact hcz
  · rw [norm_sub_rev]; exact hcz
end A

set_option maxHeartbeats 1000000 in
theorem galoisMulMemWeilNeg_isAwayFromConstantTerms (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (hC : IsometryFrobeniusPowerOnRootsOfUnity) : GaloisMulMemWeilNeg := by
  intro l _ k₀ k hNl σ hσ
  obtain ⟨Φk, f', hf', hΦk, hΦ⟩ := PadicSections.G.ArtinSchreierPicard.OnRootsOfUnity.fu hG0 l k
  have hl1 : 1 < l := (Fact.out : l.Prime).one_lt
  have hpf : 1 < l ^ f' := Nat.one_lt_pow hf'.ne' hl1
  set N₀ := l ^ f' - 1 with hN₀def
  have hN₀ : 0 < N₀ := Nat.sub_pos_of_lt hpf
  have hlN₀ : ¬ l ∣ N₀ := by
    intro hd
    have h2 : l ∣ l ^ f' := dvd_pow_self l hf'.ne'
    have h3 := Nat.dvd_sub h2 hd
    rw [show l ^ f' - N₀ = 1 by omega] at h3
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 h3)
  haveI : NeZero (N₀ : ℂ_[l]) := ⟨by exact_mod_cast hN₀.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] N₀
  obtain ⟨b₀, hb₀⟩ := hC l σ hσ.1 N₀ ω hN₀ hlN₀ hω.pow_eq_one
  set m := f' * (b₀ + 1) - b₀ with hmdef
  have hbm : b₀ + m = f' * (b₀ + 1) := by
    have : b₀ + 1 ≤ f' * (b₀ + 1) := Nat.le_mul_of_pos_left _ hf'
    omega
  have hωf : ω ^ l ^ f' = ω := by
    rw [show l ^ f' = N₀ + 1 by omega, pow_succ, hω.pow_eq_one, one_mul]
  have hωfk : ∀ c, ω ^ l ^ (f' * c) = ω := by
    intro c; induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hωf]
  have hωm : ω ^ l ^ (b₀ + m) = ω := by rw [hbm]; exact hωfk _
  have hlev : ∀ n, ∃ i : ℕ, ∀ ζ : ℂ_[l], ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (n + N₀) = 1 → (σ ((Φk ^ i) ζ)) ^ l ^ m = ζ := by
    intro n
    have hM := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.cyclotomicLevel_pos (l := l) (n + N₀)
    have hlM := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.not_dvd_cyclotomicLevel (l := l) (n + N₀)
    have hθn := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hθ (l := l) (n + N₀)
    haveI : NeZero (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (n + N₀)) := ⟨hM.ne'⟩
    obtain ⟨b, hb⟩ := hC l σ hσ.1 _ _ hM hlM hθn.pow_eq_one
    have hωM : ω ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (n + N₀) = 1 := by
      obtain ⟨c, hc⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.dvd_primeToFactorial (l := l) hN₀ hlN₀
      have h1 : ω ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l N₀ = 1 := by rw [hc, pow_mul, hω.pow_eq_one, one_pow]
      exact PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.pow_primeToFactorial_eq_one_of_le (by omega) h1
    obtain ⟨e, -, he⟩ := hθn.eq_pow_of_pow_eq_one hωM
    have hσω : σ ω = ω ^ l ^ b := by
      rw [← he, map_pow, hb, ← pow_mul, ← pow_mul, mul_comm]
    have hω1 : ω ^ (l ^ (b + m) - 1) = 1 := by
      have h1 : ω ^ l ^ (b + m) = ω := by
        have e2 : ω ^ l ^ b = ω ^ l ^ b₀ := hσω.symm.trans hb₀
        calc ω ^ l ^ (b + m) = (ω ^ l ^ b) ^ l ^ m := by rw [← pow_mul, ← pow_add]
          _ = (ω ^ l ^ b₀) ^ l ^ m := by rw [e2]
          _ = ω := by rw [← pow_mul, ← pow_add]; exact hωm
      have hpos : 1 ≤ l ^ (b + m) := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
      have hωne : ω ≠ 0 := hω.ne_zero hN₀.ne'
      calc ω ^ (l ^ (b + m) - 1) = ω ^ (l ^ (b + m) - 1) * ω * ω⁻¹ := by rw [mul_inv_cancel_right₀ hωne]
        _ = ω ^ l ^ (b + m) * ω⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = 1 := by rw [h1, mul_inv_cancel₀ hωne]
    have hdN : N₀ ∣ l ^ (b + m) - 1 := hω.pow_eq_one_iff_dvd _ |>.1 hω1
    have hdZ : ((l : ℤ) ^ f' - 1) ∣ (l : ℤ) ^ (b + m) - 1 := by
      have e1 : ((N₀ : ℕ) : ℤ) = (l : ℤ) ^ f' - 1 := by rw [hN₀def]; push_cast [Nat.one_le_pow _ _ (Fact.out : l.Prime).pos]; ring
      have e2 : ((l ^ (b + m) - 1 : ℕ) : ℤ) = (l : ℤ) ^ (b + m) - 1 := by
        push_cast [Nat.one_le_pow _ _ (Fact.out : l.Prime).pos]; ring
      rw [← e1, ← e2]; exact Int.natCast_dvd_natCast.2 hdN
    have hd : f' ∣ b + m := dvd_of_pow_sub_one_dvd_pow_sub_one hl1 hf' hdZ
    obtain ⟨i, hi⟩ := exists_pow_prime_pow_eq_self hM hlM hθn.pow_eq_one hf' hd
    refine ⟨i, fun ζ hζ => ?_⟩
    obtain ⟨a, -, ha⟩ := hθn.eq_pow_of_pow_eq_one hζ
    rw [pow_apply_rootOfUnity_eq_pow hΦ i ζ _ hM hlM hζ, map_pow, ← ha, map_pow, hb]
    calc (((PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.θ l (n + N₀) ^ l ^ b) ^ a) ^ l ^ (f' * i)) ^ l ^ m
        = (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.θ l (n + N₀) ^ l ^ (b + f' * i + m)) ^ a := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; rw [pow_add, pow_add]; ring
      _ = PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.θ l (n + N₀) ^ a := by rw [hi]
  choose i hi using hlev
  have hGk : ∀ n, IsIsometryFixingField k (Φk ^ i n) := fun n => Gk_pow₂ hΦk (i n)
  have hroot : ∀ n (ζ : ℂ_[l]), ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (n + N₀) = 1 → ((Φk ^ i n) ζ) ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (n + N₀) = 1 := by
    intro n ζ hζ
    rw [pow_apply_rootOfUnity_eq_pow hΦ (i n) ζ _ (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.cyclotomicLevel_pos _) (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.not_dvd_cyclotomicLevel _) hζ, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hforce : ∀ a c, a ≤ c → ∀ ζ : ℂ_[l], ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (a + N₀) = 1 → (Φk ^ i a) ζ = (Φk ^ i c) ζ := by
    intro a c hac ζ hζ
    have hζc : ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (c + N₀) = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.pow_primeToFactorial_eq_one_of_le (by omega) hζ
    have hx : ((Φk ^ i a) ζ) ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (c + N₀) = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.pow_primeToFactorial_eq_one_of_le (by omega) (hroot a ζ hζ)
    have hy := hroot c ζ hζc
    have hsx : (σ ((Φk ^ i a) ζ)) ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (c + N₀) = 1 := by rw [← map_pow, hx, map_one]
    have hsy : (σ ((Φk ^ i c) ζ)) ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (c + N₀) = 1 := by rw [← map_pow, hy, map_one]
    have := eq_of_pow_prime_pow_eq_of_pow_eq_one (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.not_dvd_cyclotomicLevel _) m hsx hsy ((hi a ζ hζ).trans (hi c ζ hζc).symm)
    exact σ.injective this
  let A : ℕ → (ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) := fun n => IsometryAlgHom hG0 (Φk ^ i n) (hGk n).1
  have hKle : ∀ a c, a ≤ c → (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (a + N₀)) ≤ AlgHomEqualizerField (A a) (A c) := by
    intro a c hac
    refine sup_le (fun x hx => ?_) ?_
    · show (Φk ^ i a) x = (Φk ^ i c) x
      rw [(hGk a).2 x hx, (hGk c).2 x hx]
    · rw [adjoin_simple_le_iff]
      exact hforce a c hac _ (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hθ (a + N₀)).pow_eq_one
  have hmono : Monotone (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀))) := fun a c h => sup_le_sup_left (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.mono (by omega)) _
  let f : ∀ n, (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)).toSubalgebra →ₐ[ℚ_[l]] ℂ_[l] := fun n => (A n).comp ((k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀))).toSubalgebra.val
  have hdir : Directed (· ≤ ·) (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)).toSubalgebra) :=
    Monotone.directed_le (fun a c h => toSubalgebra_le_toSubalgebra.mpr (hmono h))
  have hf : ∀ (a c : ℕ) (h : (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (a + N₀)).toSubalgebra ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (c + N₀)).toSubalgebra), f a = (f c).comp (Subalgebra.inclusion h) := by
    intro a c h
    ext ⟨x, hx⟩
    show (Φk ^ i a) x = (Φk ^ i c) x
    rcases le_total a c with hac | hca
    · exact hKle a c hac hx
    · exact (hKle c a hca (h hx)).symm
  have hT : (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l]).toSubalgebra ≤ ⨆ n, (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)).toSubalgebra := by
    rw [toSubalgebra_iSup_of_directed (Monotone.directed_le hmono)]
  let f0 := Subalgebra.iSupLift _ hdir f hf _ hT
  have hf0 : ∀ n x (hxK : x ∈ (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l])) (hxn : x ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀))), f0 ⟨x, hxK⟩ = (Φk ^ i n) x := fun n x hxK hxn =>
    Subalgebra.iSupLift_mk (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)).toSubalgebra) (⟨x, hxn⟩ : (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)).toSubalgebra) hxK
  have hfd : ∀ n, FiniteDimensional ℚ_[l] (↥(k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l])) := fun n => by
    haveI : FiniteDimensional ℚ_[l] k.1 := k.2
    haveI : FiniteDimensional ℚ_[l] (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)) := adjoin.finiteDimensional (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hint _)
    infer_instance
  have halg : Algebra.IsAlgebraic ℚ_[l] (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l]) := isAlgebraic_iSup fun n => by haveI := hfd n; exact Algebra.IsAlgebraic.of_finite ℚ_[l] _
  obtain ⟨h, hhi, hh⟩ := (hG0 l).2.1 (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l]) (f0 : (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l]) →ₐ[ℚ_[l]] ℂ_[l]) halg
  have hval : ∀ n x, x ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀)) → h x = (Φk ^ i n) x := fun n x hx => by
    have hxK : x ∈ (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀) : IntermediateField ℚ_[l] ℂ_[l]) := le_iSup (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (n + N₀))) n hx
    exact (hh ⟨x, hxK⟩).trans (hf0 n x hxK hx)
  have hfixk : ∀ c ∈ k.1, h c = c := fun c hc =>
    (hval 0 c ((le_sup_left : k.1 ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (0 + N₀))) hc)).trans ((hGk 0).2 c hc)
  refine ⟨h, m, ⟨hhi, hfixk⟩, ?_⟩
  have hKp : ∀ c, h c ∈ k.1 ↔ c ∈ k.1 := by
    intro c; constructor
    · intro hc
      have h1 := (Gk_inv₂ (k := k) ⟨hhi, hfixk⟩).2 _ hc
      rw [show h⁻¹ (h c) = c from h.symm_apply_apply c] at h1
      rw [h1]; exact hc
    · intro hc; rw [hfixk c hc]; exact hc
  have hiso : ∀ z, ‖(σ * h) z‖ = ‖z‖ := fun z => by show ‖σ (h z)‖ = ‖z‖; rw [hσ.1, hhi]
  refine ⟨hiso, mul_apply_mem_iff (hNl.2 σ hσ) hKp, ?_⟩
  apply norm_pow_sub_lt_one_of_rootsOfUnity (σ * h) hiso m
  intro ζ N hN hlN hζ
  have hζM : ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l (N + N₀) = 1 := by
    obtain ⟨c, hc⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.dvd_primeToFactorial (l := l) hN hlN
    have h1 : ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l N = 1 := by rw [hc, pow_mul, hζ, one_pow]
    exact PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.pow_primeToFactorial_eq_one_of_le (by omega) h1
  have hζK : ζ ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (N + N₀)) := (le_sup_right : PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (N + N₀) ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l (N + N₀))) (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.root_mem hζM)
  show σ (h ζ) ^ l ^ m = ζ
  rw [hval N ζ hζK]
  exact hi N ζ hζM

end PadicSections.G.LocalCurveModels
