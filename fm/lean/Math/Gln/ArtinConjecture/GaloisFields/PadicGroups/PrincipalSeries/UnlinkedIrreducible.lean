import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.WeightMonodromyVariants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
noncomputable section
namespace ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters
variable {x : WeilDeligneTheory.Pt} {n : ℕ}
def chR (χ : Fin n → (x.Kˣ →* ℂˣ)) (i : Fin n) : Rp (GLv ((borel n).B i) x.v) :=
  twC (triv _) ((χ i).comp GeneralLinearGroup.det)

theorem card_blk (i : Fin n) : Fintype.card ((borel n).B i) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun b => Subtype.ext b.2⟩

theorem characterRep_good {χ : Fin n → (x.Kˣ →* ℂˣ)} (hχ : ∀ i, Continuous (χ i)) (i : Fin n) : (chR χ i).Good :=
  ZelevinskyClassification.good_charTwist Lc.good_triv (hχ i)

theorem characterRep_supercuspidal {χ : Fin n → (x.Kˣ →* ℂˣ)} (hχ : ∀ i, Continuous (χ i)) (i : Fin n) : SC (reindexToFin (chR χ i)) :=
  ⟨by rw [card_blk]; exact one_pos, Lc.good_reidx _ (characterRep_good hχ i),
    fun c ⟨b, e⟩ => by have := card_blk i; omega⟩

def sg {χ : Fin n → (x.Kˣ →* ℂˣ)} (hχ : ∀ i, Continuous (χ i)) (i : Fin n) : Sg x.v := ⟨_, _, 0, characterRep_supercuspidal hχ i⟩

def IsUnlinked₂ (χ : Fin n → (x.Kˣ →* ℂˣ)) : Prop :=
  ∀ k l : Fin n, k ≠ l → ¬ ∀ z : x.Kˣ, (χ k z : ℂ) = (χ l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ)

theorem det_onto {m : ℕ} (h : m = 1) (z : x.Kˣ) : ∃ g : GLv (Fin m) x.v, GeneralLinearGroup.det g = z := by
  subst h
  exact ⟨GeneralLinearGroup.scalar (Fin 1) z, Units.ext (by simp [GeneralLinearGroup.scalar])⟩

theorem fold_tw {m : ℕ} {σ : Rp (GLv (Fin m) x.v)} {s : ℂ} {g : GLv (Fin m) x.v} {z : x.Kˣ} {y : σ.Y} {c : ℂ}
    (dg : GeneralLinearGroup.det g = z) (h : (σ.tw s).π g y = c • y) :
    ((‖(z : x.K)‖ : ℝ) : ℂ) ^ s • σ.π g y = c • y := by
  subst dg; exact h

theorem irr {χ : Fin n → (x.Kˣ →* ℂˣ)} (hχ : ∀ i, Continuous (χ i)) (h : IsUnlinked₂ χ) :
    IrrFn (ParabolicInducedSpace (borel n) (chR χ) 0) := by
  refine LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n (borel n) (chR χ) (sg hχ) (fun i => ZelevinskyClassification.seg_self (characterRep_supercuspidal hχ i)) fun i j ⟨h1, _, D, e⟩ => ?_
  have ch : ∀ a d τ, (sg hχ a).Mem d τ →
      d = 1 ∧ ∀ g y, τ.π g y = (χ a (GeneralLinearGroup.det g) : ℂ) • y := by
    rintro a d τ ⟨f, k, l, T, hT⟩
    obtain rfl : k = 0 := Nat.le_zero.1 l
    refine ⟨(Fin.equiv_iff_eq.1 ⟨f⟩).trans (card_blk a), fun g y => ?_⟩
    obtain ⟨y, rfl⟩ := T.surjective y
    rw [← hT, ← map_smul]; congr 1
    have e : ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (q : ι' ≃ ι) (u : GLv ι' x.v),
        GeneralLinearGroup.det (Lc.rx q u) = GeneralLinearGroup.det u := fun q u => Units.ext (Lc.det_reindexGL₂ q u)
    show (‖(Lc.rx _ g).val.det‖ : ℂ) ^ _ • ((χ a (GeneralLinearGroup.det (Lc.rx _ (Lc.rx _ g))) : ℂ) • y) = _
    rw [e, e]
    simp [sg]
  rcases Nat.eq_zero_or_pos D.k with k0 | k0
  · refine h1 fun d τ m => ?_
    have a := (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 ((e _ _).2 (.inl m))
    have m' : (sg hχ j).Mem _ ((sg hχ j).σ.tw (((0 : ℕ) : ℂ) - (sg hχ j).k / 2)) :=
      ⟨.refl _, 0, le_rfl, Lc.RIso.refl⟩
    have b := (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 ((e _ _).2 (.inr m'))
    rw [k0, LocalHarmonicAnalysis.GeometricLemma.mem_pts] at a b
    obtain ⟨r, r0, a⟩ := a
    obtain ⟨s, s0, b⟩ := b
    rw [Nat.le_zero.1 r0] at a; rw [Nat.le_zero.1 s0] at b
    rw [LocalHarmonicAnalysis.GeometricLemma.mem_cl, ← a, b]; exact (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 m'
  · have k : ∀ r : ℕ, r ≤ D.k → ∃ a : Fin n, D.m = 1 ∧
        ∀ g y, (D.σ.tw (r - D.k / 2)).π g y = (χ a (GeneralLinearGroup.det g) : ℂ) • y :=
      fun r l => ((e _ _).1 ⟨.refl _, r, l, Lc.RIso.refl⟩).elim (fun m => ⟨_, ch _ _ _ m⟩) fun m => ⟨_, ch _ _ _ m⟩
    obtain ⟨a, m1, ha⟩ := k 0 k0.le
    obtain ⟨b, -, hb⟩ := k 1 k0
    obtain ⟨y, y0⟩ := @exists_ne _ D.sc.2.1.2.1 0
    have key : ∀ z : x.Kˣ, (χ b z : ℂ) = (χ a z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ) := fun z => by
      obtain ⟨g, dg⟩ : ∃ g : GLv (Fin D.m) x.v, GeneralLinearGroup.det g = z := det_onto m1 z
      have nz : ((‖(z : x.K)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.ne_zero)
      have e1 := fold_tw dg (ha g y)
      have e2 := fold_tw dg (hb g y)
      rw [dg] at e1 e2
      refine smul_left_injective ℂ y0 ?_
      simp only []
      rw [← e2, mul_comm, mul_smul, ← e1, smul_smul]; congr 1
      nth_rw 2 [← Complex.cpow_one ((‖(z : x.K)‖ : ℝ) : ℂ)]
      rw [← Complex.cpow_add _ _ nz]; congr 1; push_cast; ring
    by_cases hab : b = a
    · subst hab
      have := key (unif x.v)
      rw [norm_unif] at this
      refine absurd ?_ (inv_ne_one.2 (one_lt_residueCard₇ (v := x.v)).ne')
      exact_mod_cast (mul_eq_left₀ (Units.ne_zero _)).1 this.symm
    · exact h b a hab key
end ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters
