import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectParameterRing
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedTensor
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.PatchingPointsLemmas
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open MonoidAlgebra (single mapRingHom)
variable (p j : ℕ) [Fact p.Prime] [NeZero j] (O P D Γ κ : Type) [CommRing O] [IsCoef p O] [CommRing P] [CharP P p] [PerfectRing P p]
  [CommGroup D] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Field κ] [CharP κ p]

theorem TruncatedWittQuotient.isThick : IsThick p j (TruncatedWittQuotient.red p j P) (TruncatedWittQuotient.teich p j P) (Units.coeHom P) := by
  refine ⟨fun a => ⟨TruncatedWittQuotient.mk p j P (.teichmuller p a), rfl⟩, (PatchingPoints.mk_surj p j).forall.2 fun x => ⟨fun h => ?_, fun ⟨y, e⟩ => by simp [e]⟩,
    (PatchingPoints.mk_surj p j).forall.2 fun x h => ?_, fun _ => rfl⟩
  · simpa using map_dvd (TruncatedWittQuotient.mk p j P) (Ideal.mem_span_singleton.1 (x.mem_span_p_iff_coeff_zero_eq_zero.2 h))
  · obtain ⟨y, e⟩ := (PatchingPoints.mk_zero p j (B := P) (p * x)).1 (by simpa)
    rw [Nat.cast_pow, ← pow_sub_one_mul (NeZero.ne j)] at e
    have : (p : WittVector p P) ^ (j - 1) ∣ x := ⟨y, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination e))⟩
    simpa using map_dvd (TruncatedWittQuotient.mk p j P) this

theorem TruncatedWittQuotient.isThick_monos : IsThick p j (mapRingHom D (TruncatedWittQuotient.red p j P)) (TruncatedWittQuotient.monos p j P D) (mono D P) := by
  have h := TruncatedWittQuotient.isThick p j P
  refine ⟨PatchingPoints.map_surj h.surj, PatchingPoints.map_zero_iff _ h.ker, fun a z => ?_, fun _ => MonoidAlgebra.mapRingHom_single ..⟩
  rw [← Nat.cast_pow, PatchingPoints.dvd_iff, Nat.cast_pow]
  exact fun g => h.flat _ (by rw [← PatchingPoints.coeff_nat, z]; rfl)

instance PatchingPoints.truncatedWittQuotient_complete : PComplete p (TruncatedWittQuotient p j P) := .of_isNilpotent ⟨j, TruncatedWittQuotient.p_pow p j P⟩

theorem TruncatedWittQuotient.isCNL_iwasawa_wittQuotient [PerfectRing κ p] : CA.IsCNL (Iwasawa (TruncatedWittQuotient p j κ) Γ) := by
  have := Stalk.wittVector_isCompleteNoetherianLocal p κ
  have := (TruncatedWittQuotient.red p j κ).domain_nontrivial
  have := CA.isCNL_of_surjective_of_nontrivial (TruncatedWittQuotient.mk p j κ) (PatchingPoints.mk_surj p j)
  exact {}

variable {O P Γ κ}

theorem seq_ext [PerfectRing κ p] {x y : (ℕ → Iwasawa O Γ) →+* Iwasawa (TruncatedWittQuotient p j κ) Γ} (e : ∀ t, (x fun _ => of O t) = y fun _ => of O t)
    (c : ∀ a, TruncatedWittQuotient.red p j κ (aug _ _ (x a)) = TruncatedWittQuotient.red p j κ (aug _ _ (y a))) : x = y := by
  have := TruncatedWittQuotient.isCNL_iwasawa_wittQuotient p j Γ κ
  have := FFinite.of_completeNoetherianLocal p O
  exact ((IsPatch.iwasawa Γ (PatchingPoints.etale p O)).comp (.pi p _ ℕ)).ext (maximalIdeal _) (Ideal.le_radical (PComplete.mem_maximalIdeal p _)) e
    fun a u => by simpa [c] using (u.map (aug _ _)).map (TruncatedWittQuotient.red p j κ)

theorem exists_first [Finite D] (a : OO O →+* P) {s : Set StageIndex₂} (hs : s ∈ StageUltrafilter₃) : ∃ (φ : (s → ResidueField O) →+* P)
    (ξ : (s → MonoidAlgebra (ResidueField O) D) →+* MonoidAlgebra P D),
    (∀ x : StageIndex₂ → O, φ (fun i => residue O (x i)) = a (ultraLimitHom O x)) ∧ ∀ t (x : s → _), ξ (fun i => single t (x i)) = single t (φ x) := by
  let q : (StageIndex₂ → O) →+* s → ResidueField O := .pi fun i => (residue O).comp (Pi.evalRingHom _ i.1)
  have su : Function.Surjective q := residue_surjective.comp_left.comp Subtype.val_injective.surjective_comp_right
  obtain ⟨φ, h⟩ : ∃ φ : _ →+* P, ∀ x, φ (q x) = a (ultraLimitHom O x) :=
    ⟨_, q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv su) ⟨a.comp (ultraLimitHom O), fun x z => by
      have := (ArtinAllFields.Pat.ultraLimitHom_mem_maximalIdeal_pow_iff O (a := x) (n := 1)).2 (Filter.eventually_of_mem hs fun i m => by rw [pow_one, PatchingPoints.res_zero]; exact congrFun z ⟨i, m⟩)
      rw [pow_one, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton] at this
      simpa using map_dvd a this⟩⟩
  exact ⟨φ, (PatchingPoints.exists_piAlg D φ).imp fun _ H => ⟨h, H.2⟩⟩

theorem exists_first_lift [Finite D] [Nontrivial P] [CharP (ResidueField O) p] (a : OO O →+* P) {s : Set StageIndex₂} (φ : (s → ResidueField O) →+* P)
    (ξ : (s → MonoidAlgebra (ResidueField O) D) →+* MonoidAlgebra P D) (hφ : ∀ x : StageIndex₂ → O, φ (fun i => residue O (x i)) = a (ultraLimitHom O x))
    (hξ : ∀ t (x : s → _), ξ (fun i => single t (x i)) = single t (φ x)) (e : ℕ) :
    ∃ (ξ' : (s → MonoidAlgebra (TruncatedWittQuotient p j (ResidueField O)) D) →+* MonoidAlgebra (TruncatedWittQuotient p j P) D) (w₀ : O →+* TruncatedWittQuotient p j (ResidueField O))
      (w : OO O →+* TruncatedWittQuotient p j P), (∀ x, TruncatedWittQuotient.red p j _ (w₀ x) = residue O x ^ p ^ e) ∧ (∀ x, TruncatedWittQuotient.red p j _ (w x) = a x ^ p ^ e) ∧
      (∀ t (x : StageIndex₂ → O), ξ' (fun i => single t (w₀ (x i))) = single t (w (ultraLimitHom O x))) ∧
      (∀ x, mapRingHom D (TruncatedWittQuotient.red p j P) (ξ' x) = ξ fun i => mapRingHom D (TruncatedWittQuotient.red p j _) (x i)) ∧
      ∀ (b : s → D × (ResidueField O)ˣ) c, ξ (fun i => mono D _ (b i)) = mono D P c →
        ξ' (fun i => TruncatedWittQuotient.monos p j _ D (b i)) = TruncatedWittQuotient.monos p j P D c := by
  have ker (P : Type) [CommRing P] [CharP P p] [PerfectRing P p] : IsAdicComplete (RingHom.ker (TruncatedWittQuotient.red p j P)) (TruncatedWittQuotient p j P) := by
    rw [show RingHom.ker (TruncatedWittQuotient.red p j P) = .span {(p : TruncatedWittQuotient p j P)} from Ideal.ext fun a => ((TruncatedWittQuotient.isThick p j P).ker a).trans Ideal.mem_span_singleton.symm]
    exact PComplete.out
  have K {O P : Type} [CommRing O] [IsCoef p O] [CommRing P] [CharP P p] [PerfectRing P p] (a : O →+* P) :
      ∃ w : O →+* TruncatedWittQuotient p j P, ∀ x, TruncatedWittQuotient.red p j _ (w x) = a x ^ p ^ e :=
    ((PatchingPoints.etale p O).lift _ (TruncatedWittQuotient.isThick p j P).surj (by simp) (Int.castRingHom _) ((iterateFrobenius P p e).comp a) (Subsingleton.elim _ _)).exists.imp
      fun _ h => RingHom.congr_fun h.2
  obtain ⟨w₀, h₀⟩ := K (residue O)
  obtain ⟨w, h⟩ := K a
  obtain ⟨ψ, red, te⟩ := PatchingPoints.exists_piWitt p j φ (fun _ => .id _) (fun _ => TruncatedWittQuotient.mk p j _) (fun _ => TruncatedWittQuotient.red p j _) (fun _ => PatchingPoints.mk_surj p j)
    (fun _ => PatchingPoints.mk_zero p j) fun _ => rfl
  obtain ⟨ξ', co', sg⟩ := PatchingPoints.exists_piAlg D ψ
  have co (x g) : (ξ x).coeff g = φ fun i => (x i).coeff g := by
    classical
    have := Fintype.ofFinite D
    conv_lhs => rw [show x = ∑ t, fun i => single t ((x i).coeff t) by ext; simp]
    simp [hξ, Finsupp.single_apply]
  refine ⟨ξ', w₀, w, h₀, h, fun t x => (sg _ _).trans (congrArg _ ?_), fun x => ?_, fun b c H => ?_⟩
  · have := FFinite.of_completeNoetherianLocal p O
    refine RingHom.congr_fun (((PEtale.pi p O StageIndex₂).comp (PatchingPoints.etale p O)).ext (RingHom.ker (TruncatedWittQuotient.red p j P)) (Ideal.le_radical (by simp))
      (x := ψ.comp (.pi fun i => w₀.comp (Pi.evalRingHom _ i.1))) (y := w.comp (ultraLimitHom O)) (Subsingleton.elim _ _) fun x => ?_) x
    rw [RingHom.sub_mem_ker_iff, ψ.comp_apply, w.comp_apply, red, h, ← hφ, ← map_pow]
    exact congrArg φ (funext fun _ => h₀ _)
  · ext; simp [co, co', red]
  · have T {P : Type} [CommRing P] (c g) : (TruncatedWittQuotient.monos p j P D c).coeff g = TruncatedWittQuotient.mk p j P (.teichmuller p ((mono D P c).coeff g)) := by
      by_cases h : c.1 = g <;> simp [TruncatedWittQuotient.monos, mono, TruncatedWittQuotient.teich, h]
    ext g
    simp only [co', T, ← H, co]
    exact te _ _ fun _ => rfl

theorem exists_second (y : (ℕ → Iwasawa O Γ) →+* κ) : ∃ (P : Type) (_ : CommRing P) (_ : IsLocalRing P) (_ : CharP P p) (_ : PerfectRing P p)
    (_ : Algebra (ZMod p) P) (a : O →+* P) (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (_ : CharP κ' p) (_ : Algebra (ZMod p) κ') (ι : κ →+* κ')
    (ξ : (∀ i : ℕ × ℕ, MonoidAlgebra P (Qt Γ i.2)) →+* κ'), Pat.Patchable p (fun i : ℕ × ℕ => mono (Qt Γ i.2) P) (Units.coeHom κ') ξ ∧
    ∀ f, ξ (fun i => mapRingHom _ a (proj (pw Γ i.2) (f i.1))) = ι (y f) := by
  have := PatchingPoints.charP p O
  obtain ⟨y, rfl⟩ := AdicCompletionLimits.exists_factor (show Function.Surjective ((mapCoeff Γ (residue O)).compLeft ℕ) from (mapCoeff_surjective residue_surjective).comp_left)
    (g := y) fun x z => by
      have : (p : ℕ → Iwasawa O Γ) ∣ x := pi_dvd_iff.2 fun n => by
        have : x n ∈ RingHom.ker (mapCoeff Γ (residue O)) := congrFun z n
        rwa [ker_mapCoeff, ker_residue, IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
        all_goals exact IsNoetherian.noetherian _
      simpa using map_dvd y this
  obtain ⟨K, _, b, x, hx⟩ := PatchingPoints.exists_point p Γ y
  obtain ⟨s, t, gen⟩ := PatchingPoints.exists_gens p Γ
  have pg (i : ℕ × ℕ) : IsPGroup p (Qt Γ i.2) := fun g => ⟨_, PatchingPoints.quotient_pow_prime_pow_eq_one p Γ _ g⟩
  obtain ⟨P, _, l, c, pf, a, u, κ', _, ac, b', ξ, h1, h2⟩ := exists_perfect_point p pg (fun j i => t j i.2) (fun i => gen i.2) x
  have c' := charP_of_injective_ringHom (b'.comp b).injective p
  let _ := ZMod.algebra P p; let _ := ZMod.algebra κ' p
  refine ⟨P, _, l, c, pf, _, a.comp (residue O), κ', _, ac, c', _, b'.comp b, ξ,
    Pat.patchable_mono (P := fun _ => P) pg (fun j i => t j i.2) (fun i => gen i.2) ξ (fun j _ => u j) h2, fun f => ?_⟩
  rw [b'.comp_apply, y.comp_apply, ← hx, ← h1]
  exact congrArg ξ (by ext; simp)

theorem exists_second_lift {ι : Type} {D : ι → Type} [∀ i, CommGroup (D i)] (ξ : (∀ i, MonoidAlgebra P (D i)) →+* κ) :
    ∃ ξ' : (∀ i, MonoidAlgebra (TruncatedWittQuotient p j P) (D i)) →+* TruncatedWittQuotient p j κ, (∀ x, TruncatedWittQuotient.red p j κ (ξ' x) = ξ fun i => mapRingHom _ (TruncatedWittQuotient.red p j P) (x i)) ∧
      ∀ (b : ∀ i, D i × Pˣ) (c : κˣ), ξ (fun i => mono _ P (b i)) = c → ξ' (fun i => TruncatedWittQuotient.monos p j P _ (b i)) = TruncatedWittQuotient.teich p j κ c := by
  obtain ⟨ξ', red, te⟩ := PatchingPoints.exists_piWitt p j ξ (fun i => MonoidAlgebra.liftNCRingHom (WittVector.map (algebraMap P _))
    ((WittVector.teichmuller p).comp (MonoidAlgebra.of P (D i))) fun _ _ => .all _ _) (fun _ => mapRingHom _ (TruncatedWittQuotient.mk p j P))
    (fun _ => mapRingHom _ (TruncatedWittQuotient.red p j P)) (fun _ => PatchingPoints.map_surj (PatchingPoints.mk_surj p j)) (fun _ => PatchingPoints.map_zero_iff _ (PatchingPoints.mk_zero p j))
    fun _ => MonoidAlgebra.ringHom_ext (by simp [PatchingPoints.red_mk, WittVector.mul_coeff_zero]) (by simp)
  refine ⟨ξ', red, fun b c h => ?_⟩
  have := te (fun i => single (b i).1 (.teichmuller p (b i).2.1)) (fun i => mono _ P (b i)) fun i => by simp [← _root_.map_mul, mono]
  simp only [h, MonoidAlgebra.mapRingHom_single] at this
  exact this

omit [Fact p.Prime] in
variable (Γ) in
include p in
theorem exists_piMeas {ι B : Type} {A : ι → Type} [∀ i, CommRing (A i)] [CommRing B] (ξ : (∀ i, A i) →+* B) :
    ∃ x : (∀ i, Iwasawa (A i) Γ) →+* Iwasawa B Γ, ∀ μ U g, (proj U (x μ)).coeff g = ξ fun i => (proj U (μ i)).coeff g := by
  have b : Function.Bijective (RingHom.pi fun i => mapCoeff Γ (Pi.evalRingHom A i)) := by
    refine ⟨fun x y h => Iwasawa.ext fun U => by ext g i; simpa using congr((proj U ($h i)).coeff g), fun μ => ?_⟩
    have K (U : OpenSubgroup Γ) : ∃ x, ∀ i, mapRingHom _ (Pi.evalRingHom A i) x = proj U (μ i) :=
      ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun g i => (proj U (μ i)).coeff g), fun _ => by ext; simp⟩
    choose x hx using K
    refine ⟨.mk x fun U V h => ?_, funext fun i => Iwasawa.ext fun U => by simp [hx]⟩
    ext g i
    have n : (mapRingHom _ (Pi.evalRingHom A i)).comp (transition _ h).toRingHom = (transition _ h).toRingHom.comp (mapRingHom _ (Pi.evalRingHom A i)) :=
      MonoidAlgebra.ringHom_ext (fun a => by rw [← QuotientGroup.mk_one]; simp [-QuotientGroup.mk_one]) (QuotientGroup.forall_mk.2 (by simp))
    simpa [hx U, ← hx V] using congr(($n (x U)).coeff g)
  refine ⟨(mapCoeff Γ ξ).comp (RingEquiv.ofBijective _ b).symm, (RingEquiv.ofBijective _ b).surjective.forall.2 fun μ U g => ?_⟩
  rw [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]; simp

end ArtinAllFields.SphereSpectrum.Lim
