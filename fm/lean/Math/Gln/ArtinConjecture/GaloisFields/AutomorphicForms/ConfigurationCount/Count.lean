import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConfigurationCount.MembersDetermined
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistConductorCount
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem tw_comb {f g h : RamanujanSelberg.Form k} {t t' : ℝ} (h1 : Tw f h t) (h2 : Tw g h t') : Tw f g (t - t') := by
  filter_upwards [h1, h2] with v e1 e2 m hm
  have e1' := e1 m hm
  have e2' := e2 m hm
  have hq := residueCard_cast_ne_zero₁₀ v
  have hw : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t' : ℂ) * Complex.I * m)) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I * m) = 1 := by
    rw [← Complex.cpow_add _ _ hq, neg_add_cancel, Complex.cpow_zero]
  show cuspFormDatum g v m = cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(((t - t' : ℝ) : ℂ) * Complex.I * m))
  calc cuspFormDatum g v m = cuspFormDatum g v m * (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t' : ℂ) * Complex.I * m)) *
        ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I * m)) := by rw [hw, mul_one]
    _ = cuspFormDatum h v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I * m) := by rw [e2']; ring
    _ = cuspFormDatum f v m * (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I * m)) *
        ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I * m)) := by rw [e1']; ring
    _ = cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(((t - t' : ℝ) : ℂ) * Complex.I * m)) := by
        rw [← Complex.cpow_add _ _ hq]
        congr 2
        push_cast
        ring

theorem class_eq (hT : Tree) {a b : ArtinGalois.PW.Form k} {t t' : ℝ} {h : RamanujanSelberg.Form k} (h1 : Tw a.out.1 h t) (h2 : Tw b.out.1 h t') :
    a = b ∧ t = t' := by
  have e := tw_comb h1 h2
  have ht : t - t' = 0 := ArtinGaloisProofs.a12_l1d.tw_shift hT _ _ a.out.2 b.out.2 _ e
  have ht' : t = t' := by linarith
  refine ⟨?_, ht'⟩
  rw [ht, ArtinGaloisProofs.a12_ht.tw_zero] at e
  calc a = ⟦a.out⟧ := (Quotient.out_eq a).symm
    _ = ⟦b.out⟧ := Quotient.sound e
    _ = b := Quotient.out_eq b

theorem main (hT : Tree) (hF : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : ArtinGalois.FieldTowers.Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {x : Dat k}
    {S : RamanujanSelberg.RealIsobaricSum k} (s : ℝ) (hX : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x) :
    ArtinGalois.AutomorphicHeckeAnalysis.L4.WXw T Sg r (fun c _ => ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF c.2.1 ^ s) x ≤
      ENNReal.ofReal ((r.factorial : ℝ) ^ 2 * (∏ a, ArtinGalois.AutomorphicHeckeAnalysis.L4.finiteConductor (S.f a)) ^ s) := by
  classical
  set P := ∏ a, ArtinGalois.AutomorphicHeckeAnalysis.L4.finiteConductor (S.f a) with hP
  let D := Σ c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r, ArtinGalois.AutomorphicHeckeAnalysis.L4.LiftSummationSet Sg c.2.1 x
  have hE : ∀ p : D, ∃ e : Fin p.1.1 ≃ Fin S.r, ∀ a, Tw (p.1.2.1 a).out.1 (S.f (e a)) (p.2.1 a) :=
    fun p => exists_equiv_twist_members hT hF hX p.1.2.1 p.2.1 p.2.2
  choose E hE using hE
  have hm : ∀ p : D, (p.1.1 : ℕ) = S.r := fun p => by simpa using Fintype.card_congr (E p)
  have hcond : ∀ p : D, ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF p.1.2.1 = P := by
    intro p
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF
    rw [hP, ← Equiv.prod_comp (E p)]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact finiteConductor_eq_of_twist hT _ _ _ (hE p a) (p.1.2.1 a).out.2.1 (hX.1.2 _)
  let ι : D → Equiv.Perm (Fin S.r) := fun p => (finCongr (hm p)).symm.trans (E p)
  have hι : Function.Injective ι := by
    rintro ⟨⟨m, π, hπ⟩, t, ht⟩ ⟨⟨m', π', hπ'⟩, t', ht'⟩ he
    have hmm : m = m' := Fin.ext ((hm ⟨⟨m, π, hπ⟩, t, ht⟩).trans (hm ⟨⟨m', π', hπ'⟩, t', ht'⟩).symm)
    subst hmm
    have hE' : E ⟨⟨m, π, hπ⟩, t, ht⟩ = E ⟨⟨m, π', hπ'⟩, t', ht'⟩ := by
      ext i
      have := congrArg (fun e : Equiv.Perm (Fin S.r) => e (finCongr (hm ⟨⟨m, π, hπ⟩, t, ht⟩) i)) he
      simp [ι] at this
      rw [this]
    have key : ∀ a, π a = π' a ∧ t a = t' a := fun a =>
      class_eq hT (hE ⟨⟨m, π, hπ⟩, t, ht⟩ a) (by rw [hE']; exact hE ⟨⟨m, π', hπ'⟩, t', ht'⟩ a)
    have hππ : π = π' := funext fun a => (key a).1
    subst hππ
    have htt : t = t' := funext fun a => (key a).2
    subst htt
    rfl
  have : Finite D := Finite.of_injective ι hι
  have : Fintype D := Fintype.ofFinite D
  have hN : ∀ p : D, (Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) ≤
      r.factorial := by
    intro p
    have h1 := Finite.card_subtype_le (fun e : Equiv.Perm (Fin p.1.1) => p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1)
    have h2 : Nat.card (Equiv.Perm (Fin p.1.1)) = (p.1.1 : ℕ).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast (h1.trans h2.le).trans (Nat.factorial_le (Nat.lt_succ_iff.1 p.1.1.2))
  have hcard : Nat.card D ≤ r.factorial := by
    rcases isEmpty_or_nonempty D with hD | hne
    · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
    · obtain ⟨p⟩ := hne
      calc Nat.card D ≤ Nat.card (Equiv.Perm (Fin S.r)) := Nat.card_le_card_of_injective ι hι
        _ = S.r.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        _ ≤ r.factorial := Nat.factorial_le (by rw [← hm p]; exact Nat.lt_succ_iff.1 p.1.1.2)
  have hPs : 0 ≤ P ^ s :=
    Real.rpow_nonneg (Finset.prod_nonneg fun a _ => finprod_nonneg fun v => pow_nonneg (q_pos v).le _) s
  calc ArtinGalois.AutomorphicHeckeAnalysis.L4.WXw T Sg r (fun c _ => ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF c.2.1 ^ s) x
      = ∑' p : D, (Nat.card {e : Equiv.Perm (Fin p.1.1) // p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) *
          ENNReal.ofReal (ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF p.1.2.1 ^ s) := by
        unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.WXw
        exact (ENNReal.tsum_sigma' (fun p : D => (Nat.card {e : Equiv.Perm (Fin p.1.1) //
          p.1.2.1 ∘ e = p.1.2.1 ∧ p.2.1 ∘ e = p.2.1} : ENNReal) * ENNReal.ofReal (ArtinGalois.AutomorphicHeckeAnalysis.L4.CcF p.1.2.1 ^ s))).symm
    _ ≤ ∑' p : D, (r.factorial : ENNReal) * ENNReal.ofReal (P ^ s) :=
        ENNReal.tsum_le_tsum fun p => by rw [hcond p]; gcongr; exact_mod_cast hN p
    _ = (Nat.card D : ENNReal) * ((r.factorial : ENNReal) * ENNReal.ofReal (P ^ s)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (r.factorial : ENNReal) * ((r.factorial : ENNReal) * ENNReal.ofReal (P ^ s)) :=
        by gcongr
    _ = ENNReal.ofReal ((r.factorial : ℝ) ^ 2 * P ^ s) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        ring

end ArtinGaloisProofs.TwistConductorCount
