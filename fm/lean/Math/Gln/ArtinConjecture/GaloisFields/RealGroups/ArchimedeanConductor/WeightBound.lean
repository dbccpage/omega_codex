import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanConductor.Matching
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanConductor.ProductBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanPolynomial
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.L4 ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.PW
open DworkFamily.St (Fld)

theorem card_le_sum {q : ℕ} (n : Fin q → ℕ) (h : ∀ i, 1 ≤ n i) : q ≤ ∑ i, n i := by
  calc q = ∑ _i : Fin q, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem t_det {k : Fld} [NumberField k] (hT : Tree) (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (t : ℝ) (hn : g.n = f.n)
    (h : ∀ τ, formInfinitesimalCharacter g τ = (formInfinitesimalCharacter f τ).map (· + (t : ℂ) * I)) :
    ∑ τ, (formInfinitesimalCharacter g τ).sum = ((g.n * Fintype.card (k →+* ℂ) : ℕ) : ℂ) * ((t : ℂ) * I) := by
  have hcard : ∀ τ, (formInfinitesimalCharacter f τ).card = f.n := card_infinitesimalChar_eq hT f hf.1
  simp only [h, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, Finset.sum_add_distrib, hf.2, zero_add, hcard, Finset.sum_const, Finset.card_univ, hn]
  push_cast
  ring

theorem part1 (hT : Tree) (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) : ∃ (Kx : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (k' L K : Fld) [NumberField K] [NumberField L] (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
      (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k) (S : RamanujanSelberg.RealIsobaricSum k) (s : ℝ), IsDatumOfIsobaricSum Sg r S x → 0 ≤ s →
      WXw T Sg r (fun c u => CcI c.2.1 u ^ s) x ≤ ENNReal.ofReal (C ^ (s + 1) * isobaricArchimedeanConductor S ^ (Kx * s)) := by
  set d := Fintype.card (k →+* ℂ)
  set Kn : ℕ := r * d + 1
  set C1 : ℝ := (((r + 1) ^ (r + 1) * r.factorial * 2 ^ (r * Kn) : ℕ) : ℝ)
  have hC1 : 1 ≤ C1 := by
    have : 1 ≤ (r + 1) ^ (r + 1) * r.factorial * 2 ^ (r * Kn) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    simp only [C1]
    exact_mod_cast this
  refine ⟨Kn, C1, hC1, ?_⟩
  intro k' L K _ _ hS T Sg x S s hX hs
  obtain ⟨hSS, hrank, h0, hx⟩ := hX
  choose σ hσu hσl using fun i => ArtinGaloisProofs.a12_l1d.down_form (S.f i)
  have mex : ∀ p : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x), ∃ e : Fin p.1.1 → Fin S.r, Function.Injective e ∧
      ∀ a, (S.f (e a)).n = ((p.1.2.1 a).out).1.n ∧
      (∀ τ, formInfinitesimalCharacter (S.f (e a)) τ = (formInfinitesimalCharacter ((p.1.2.1 a).out).1 τ).map (· + (p.2.1 a : ℂ) * I)) ∧
      ∀ᶠ v in cofinite, sat ((p.1.2.1 a).out).1.φ v =
        (RamanujanSelberg.satR (σ (e a)) v).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((p.2.1 a : ℂ) * I)) := fun p =>
    matching hT S hSS hx σ (fun i => ⟨hσu i, hσl i⟩) (fun a => ((p.1.2.1 a).out).1)
      (fun a => ((p.1.2.1 a).out).2) (p.1.2.2.trans hrank.symm) p.2.1 (fun v hv => (p.2.2 v hv).2)
  choose E hEinj hE using mex
  have hSr : S.r ≤ r := by
    have := card_le_sum (fun i => (S.f i).n) (fun i => (S.f i).pos)
    rw [show ∑ i, (S.f i).n = S.rank from rfl, hrank] at this
    exact this
  have hA1 : 1 ≤ isobaricArchimedeanConductor S := one_le_fprod _ (fun i => Aof (S.f i)) (fun i => one_le_Aof (S.f i))
  set B : ℝ := ((2 : ℝ) ^ (r * Kn)) ^ s * isobaricArchimedeanConductor S ^ ((Kn : ℝ) * s) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have term : ∀ p : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x),
      (Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) *
        ENNReal.ofReal (CcI p.1.2.1 p.2.1 ^ s) ≤ ENNReal.ofReal (r.factorial * B) := by
    intro p
    have hm : (p.1.1 : ℕ) ≤ r := Nat.lt_succ_iff.1 p.1.1.2
    have hnr : ∀ a, ((p.1.2.1 a).out).1.n ≤ r := fun a => by
      have := Finset.single_le_sum (f := fun a => ((p.1.2.1 a).out).1.n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
      exact this.trans p.1.2.2.le
    have hy0 : ∀ a, 0 ≤ archimedeanConductor ((p.1.2.1 a).out).1 * (1 + |p.2.1 a|) := fun a =>
      mul_nonneg (le_trans zero_le_one (one_le_Aof _)) (by positivity)
    have hCcI : CcI p.1.2.1 p.2.1 ≤ 2 ^ (r * Kn) * isobaricArchimedeanConductor S ^ Kn := by
      unfold CcI
      exact prod_bound (fun i => Aof (S.f i)) (fun i => one_le_Aof _) (E p) (hEinj p) _ hy0 Kn r
        (fun a => per_form hT _ _ ((p.1.2.1 a).out).2 _ r (hnr a) (hE p a).2.1) hm
    have hconductorNonneg : 0 ≤ CcI p.1.2.1 p.2.1 := Finset.prod_nonneg fun a _ => hy0 a
    have hpow : CcI p.1.2.1 p.2.1 ^ s ≤ B := by
      calc CcI p.1.2.1 p.2.1 ^ s ≤ (2 ^ (r * Kn) * isobaricArchimedeanConductor S ^ Kn) ^ s := Real.rpow_le_rpow hconductorNonneg hCcI hs
        _ = B := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (isobaricArchimedeanConductor S) Kn,
            ← Real.rpow_mul (by linarith)]
    have hcard : Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} ≤
        r.factorial := by
      calc _ ≤ Nat.card (Equiv.Perm (Fin p.1.1)) := Finite.card_subtype_le _
        _ = (p.1.1 : ℕ).factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        _ ≤ r.factorial := Nat.factorial_le hm
    calc _ ≤ (r.factorial : ENNReal) * ENNReal.ofReal B :=
          mul_le_mul' (by exact_mod_cast hcard) (ENNReal.ofReal_le_ofReal hpow)
      _ = _ := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  let enc : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x) → Fin (r + 1) × (Fin r → Option (Fin S.r)) := fun p =>
    (p.1.1, fun j => if h : j.1 < p.1.1.1 then some (E p ⟨j.1, h⟩) else none)
  have henc : Function.Injective enc := by
    rintro ⟨⟨m, π, hπ⟩, t, ht⟩ ⟨⟨m', π', hπ'⟩, t', ht'⟩ heq
    obtain ⟨hm, hfun⟩ := Prod.mk.inj heq
    dsimp only at hm
    subst hm
    have hEq : ∀ a : Fin m, E ⟨⟨m, π, hπ⟩, t, ht⟩ a = E ⟨⟨m, π', hπ'⟩, t', ht'⟩ a := fun a => by
      have := congrFun hfun ⟨a.1, lt_of_lt_of_le a.2 (Nat.lt_succ_iff.1 m.2)⟩
      simp only [dif_pos a.2, Option.some.injEq] at this
      exact this
    have hE1 := hE ⟨⟨m, π, hπ⟩, t, ht⟩
    have hE2 := hE ⟨⟨m, π', hπ'⟩, t', ht'⟩
    dsimp only at hE1 hE2
    have ht_eq : t = t' := funext fun a => by
      have h1 := t_det hT _ _ ((π a).out).2 (t a) (hE1 a).1 (hE1 a).2.1
      have h2 := t_det hT _ _ ((π' a).out).2 (t' a) (hE2 a).1 (hE2 a).2.1
      rw [← hEq a, h1] at h2
      have hN : (((S.f (E ⟨⟨m, π, hπ⟩, t, ht⟩ a)).n * d : ℕ) : ℂ) ≠ 0 := by
        have := (S.f (E ⟨⟨m, π, hπ⟩, t, ht⟩ a)).pos
        have := d_pos (k := k)
        exact_mod_cast (by positivity : (S.f (E ⟨⟨m, π, hπ⟩, t, ht⟩ a)).n * d ≠ 0)
      have h3 := mul_right_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ hN h2)
      exact_mod_cast h3
    subst ht_eq
    have hπ_eq : π = π' := funext fun a => by
      have hnear : ArtinGalois.Pair.Near ((π a : ArtinGalois.PW.Form k).out).1 ((π' a : ArtinGalois.PW.Form k).out).1 := by
        unfold ArtinGalois.Pair.Near ArtinGalois.Pair.EqAtAlmostAllPlaces
        filter_upwards [(hE1 a).2.2, (hE2 a).2.2] with v h1 h2 j hj
        simp only [ArtinGalois.Pair.cuspFormDatum]
        rw [h1, h2, hEq a]
      have := Quotient.sound (s := ArtinGalois.PW.near) (a := (π a : ArtinGalois.PW.Form k).out)
        (b := (π' a : ArtinGalois.PW.Form k).out) hnear
      exact ((Quotient.out_eq (s := ArtinGalois.PW.near) (π a : ArtinGalois.PW.Form k)).symm.trans
        (this.trans (Quotient.out_eq (s := ArtinGalois.PW.near) (π' a : ArtinGalois.PW.Form k))) :)
    subst hπ_eq
    rfl
  letI : Fintype (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x) := Fintype.ofInjective enc henc
  have hcardP : Fintype.card (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x) ≤ (r + 1) ^ (r + 1) := by
    refine (Fintype.card_le_of_injective enc henc).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_option]
    rw [pow_succ' (r + 1) r]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hSr) r)
  have hsig : WXw T Sg r (fun c u => CcI c.2.1 u ^ s) x = ∑' p : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x),
      (Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) *
        ENNReal.ofReal (CcI p.1.2.1 p.2.1 ^ s) :=
    (ENNReal.tsum_sigma' (fun p : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x) =>
      (Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) *
        ENNReal.ofReal (CcI p.1.2.1 p.2.1 ^ s))).symm
  rw [hsig, tsum_fintype]
  have hN0 : (1 : ℝ) ≤ ((r + 1) ^ (r + 1) * r.factorial : ℕ) := by
    have : 1 ≤ (r + 1) ^ (r + 1) * r.factorial := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (r * Kn) := one_le_pow₀ (by norm_num)
  have e1 : (((r + 1) ^ (r + 1) * r.factorial : ℕ) : ℝ) ≤ C1 := by
    simp only [C1]
    push_cast
    push_cast at hN0
    nlinarith
  have e2 : (2 : ℝ) ^ (r * Kn) ≤ C1 := by
    simp only [C1]
    push_cast
    push_cast at hN0
    nlinarith
  calc ∑ p, _ ≤ ∑ _p : (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x), ENNReal.ofReal (r.factorial * B) :=
        Finset.sum_le_sum fun p _ => term p
    _ = (Fintype.card (Σ c : Cf (base T) r, LiftSummationSet Sg c.2.1 x) : ENNReal) * ENNReal.ofReal (r.factorial * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (((r + 1) ^ (r + 1) : ℕ) : ENNReal) * ENNReal.ofReal (r.factorial * B) :=
        mul_le_mul' (by exact_mod_cast hcardP) le_rfl
    _ = ENNReal.ofReal ((((r + 1) ^ (r + 1) * r.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ (r * Kn)) ^ s *
          isobaricArchimedeanConductor S ^ ((Kn : ℝ) * s)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hBdef]
        push_cast
        ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_add_one (by linarith : C1 ≠ 0)]
        have h3 : ((2 : ℝ) ^ (r * Kn)) ^ s ≤ C1 ^ s := Real.rpow_le_rpow (by positivity) e2 hs
        have h4 : 0 ≤ isobaricArchimedeanConductor S ^ ((Kn : ℝ) * s) := by positivity
        calc _ = (((r + 1) ^ (r + 1) * r.factorial : ℕ) : ℝ) * (((2 : ℝ) ^ (r * Kn)) ^ s *
              isobaricArchimedeanConductor S ^ ((Kn : ℝ) * s)) := by ring
          _ ≤ C1 * (C1 ^ s * isobaricArchimedeanConductor S ^ ((Kn : ℝ) * s)) :=
              mul_le_mul e1 (mul_le_mul_of_nonneg_right h3 h4) (by positivity) (by linarith)
          _ = _ := by ring

end ArtinGaloisProofs.ArchimedeanPolynomial
