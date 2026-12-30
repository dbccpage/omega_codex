import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Edge.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Edge.Value
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.TranscendentalRoots
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble.CA IsLocalRing RankInduction₂ RankInduction₂.Purity₃ Filter
open Gal (wildLev)
open Pat (OO)
open ArtinSoluble (PComplete)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R]
  {D : Setting p} {A : D.Cls} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔨 : GlobalChoices₂ D.B}

namespace MainConjecturePropagation.EdgeProductFormula

theorem exists_gen {U : Type} [CommRing U] [IsLocalRing U] {I : Ideal U} (_ : I.IsPrime) (c : IsCNL (U ⧸ I)) (s : U →+* R) (loc : IsLocalHom s) (le : I ≤ RingHom.ker s) :
    ∃ (B K : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsDomain B) (_ : Field K) (q : U →+* B) (σ : B →+* R) (φ : B →+* K),
      IsLocalHom q ∧ IsLocalHom σ ∧ σ.comp q = s ∧ RingHom.ker q = I ∧ Function.Injective φ ∧ ∀ a, ∃ x c, c ≠ 0 ∧ φ c * a = φ x :=
  ⟨_, FractionRing (U ⧸ I), _, c, inferInstance, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.lift I s le, algebraMap _ _, .of_surjective _ Ideal.Quotient.mk_surjective,
    ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => (loc.1 a u).map _⟩, rfl, Ideal.mk_ker, IsFractionRing.injective _ _,
    fun a => let ⟨x, e⟩ := IsLocalization.surj (nonZeroDivisors (U ⧸ I)) a; ⟨x.1, x.2, nonZeroDivisors.coe_ne_zero _, (mul_comm ..).trans e⟩⟩

theorem ideal_le (Z) (P : Loc D.K n (𝒰 (OO W) D.K n)) : Cond.ideal (OO W) {} P ≤ Cond.ideal (OO W) { zero := Z } P := Ideal.span_mono fun r (h : Cond.Eqn ..) => by
  induction h with
  | w => exact Cond.Eqn.w
  | tri v g i k o => exact Cond.Eqn.tri v g i k o
  | chr v g i => exact Cond.Eqn.chr v g i
  | tors v g j m => exact Cond.Eqn.tors v g j m
  | _ => exfalso; simp_all [Across]

theorem sheet_le (y : IsBase A 𝔶) {c k e} (l : c + k ≤ n) (t : ∀ j < n, j + 1 = c ∨ j = c + k → j = e) :
    ∀ᶠ S in high A, Cond.locus {} (summand 𝔶 c k) S ≤ summand (Cond.locus { zero := {e} } 𝔶 S) c k := by
  refine .filter_mono inf_le_left ?_
  filter_upwards [y.summand_locus l, y.eventually_isUnobstructed, (y.summand l).eventually_isUnobstructed] with S h U V
  rw [h _ (U.at_of_std (std {e})) rfl t]
  exact locus_mono (ideal_le ((c + ·) ⁻¹' {e}) _) le_rfl V V (V.at_of_std (std _)).toValid (V.at_of_std (std _))

theorem Holds.at [IsDomain R] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {C : Cut n} (H : Holds u C 𝔶) (U : IsUnobstructed₃ 𝔶 S) (a : Simple (𝔱.fr n S) 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S)))
    (a₁ : Simple (𝔱.fr _ S) 𝔱.𝔫 (hecke (Cond.locus {} (summand 𝔶 C.c C.k) S))) (a₂ : Simple (𝔱.fr _ S) 𝔱.𝔫 (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)))
    (l₁ : Cond.locus {} (summand 𝔶 C.c C.k) S ≤ summand (Cond.locus { zero := {C.edge} } 𝔶 S) C.c C.k)
    (l₂ : Cond.locus {} (summand 𝔶 C.c' C.k') S ≤ summand (Cond.locus { zero := {C.edge} } 𝔶 S) C.c' C.k') (s : _ →+* R) (loc : IsLocalHom s)
    (le : Cond.locus { zero := {C.edge} } 𝔶 S ≤ RingHom.ker s) (j d) {Θ Θ₁ Θ₂} (h : (cond d (𝔷.𝔬 j).patchedTheta.dual (𝔷.𝔬 j).patchedTheta).IsSheetEigenvalue 𝔱 𝔶 S s Θ)
    (h₁ : (cond d (𝔷.𝔬 j).patchedTheta.dual (𝔷.𝔬 j).patchedTheta).IsSheetEigenvalue 𝔱 (summand 𝔶 C.c C.k) S (s.comp (subMap (OO W) D.K n C.c C.k).toRingHom) Θ₁)
    (h₂ : (cond d (𝔷.𝔬 j).patchedTheta.dual (𝔷.𝔬 j).patchedTheta).IsSheetEigenvalue 𝔱 (summand 𝔶 C.c' C.k') S (s.comp (subMap (OO W) D.K n C.c' C.k').toRingHom) Θ₂) (lT : (𝔷.𝔬 j).X ⊔ S ≤ T) :
    ∃ (g : OO (𝔱.fr n S).Λ →+* R) (_ : IsLocalHom g), (∀ z, g z = s (data _ _ n ((𝔱.fr n S).ι z))) ∧ Θ T = glob (wildLev D.K) T (measureRingMap g (u (some j, d)).1) * Θ₁ T * Θ₂ T := by
  have N := U.nice (U.at_of_std (std {C.edge}))
  obtain ⟨B, K, _, _, _, _, q, σ, φ, _, _, rfl, ker, inj, fr⟩ := exists_gen N.prime (Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols (OO W) n S) (le_sup_left.trans N.ge) le_rfl N.prime) s loc le
  have : PComplete p B := .of_mem (maximalIdeal B) fun u => PComplete.mem_maximalIdeal p R (by simpa using u.map σ)
  have k := (RingHom.ker_comp_of_injective q inj).trans ker
  have e : (φ.comp q).comp (C.other (OO W) D.K).toRingHom = φ.comp (q.comp (subMap (OO W) D.K n C.c' C.k').toRingHom) :=
    RingHom.ext (ProductFormula₂.other_eq C (φ.comp q) (k.ge (N.ge (ProductFormula₂.w_mem _ S))))
  replace H := (congrArg (fun s => ZetaOperatorFamily.Times u _ _ ((𝔷.zetaAlphabet false S).val (summand 𝔶 C.c' C.k') s) _) e).mp (H K _ k)
  rw [← ker] at l₁ l₂
  obtain ⟨g, l, hg, e⟩ := of_times (σ := σ) (T := T) inj fr (q.comp (C.data₃ (OO W) D.K).toRingHom) ⟨fun _ u => .of_map (C.data₃ (OO W) D.K) _ (.of_map q _ u)⟩ H (κ := (some j, d))
    (fun _ _ _ => ⟨lT, nofun, fun _ => ZetaOperatorFamily.isLetter a.deep lT⟩) 
    (takes_sys a inj ((locus_mono (ideal_le {C.edge} _) le_rfl U U (U.at_of_std (std _)).toValid (U.at_of_std (std _))).trans ker.ge) h)
    (takes_sys (q := q.comp (subMap (OO W) D.K n C.c C.k).toRingHom) a₁ inj l₁ h₁) (takes_sys (q := q.comp (subMap (OO W) D.K n C.c' C.k').toRingHom) a₂ inj l₂ h₂)
  exact ⟨g, l, fun z => (hg z).trans (congrArg (σ.comp q) (DFunLike.congr_fun (C.data₃_comp (O := OO W) (D := D)).1 _)), e⟩

end MainConjecturePropagation.EdgeProductFormula
open MainConjecturePropagation.EdgeProductFormula

variable (𝔱) in
theorem FieldChoices.edge [OverWitt p W] (𝔬 : FieldChoices 𝔨 𝔱.𝔫) (inp : Inputs) (d : Bool) {a b : ℕ} (e : a + b + 1 = n) (y : ∀ c k, c + k ≤ n → SimpleBase A (summand 𝔶 c k))
    (y' : SimpleBase A 𝔶) : ∀ᶠ S in high A, ∃ u : (Witt p)ˣ,
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] (f : Witt p →+* R) [IsLocalHom f] (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) Θ Θ₁ Θ₂,
    f = (const W R).comp (algebraMap _ _) → IsLocalHom s → Cond.locus { zero := {a} } 𝔶 S ≤ RingHom.ker s → (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta).IsSheetEigenvalue 𝔱 𝔶 S s.toRingHom Θ →
    (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta).IsSheetEigenvalue 𝔱 (summand 𝔶 0 a) S (s.comp (subMap _ _ _ 0 a)).toRingHom Θ₁ →
    (cond d 𝔬.patchedTheta.dual 𝔬.patchedTheta).IsSheetEigenvalue 𝔱 (summand 𝔶 (a + 1) b) S (s.comp (subMap _ _ _ (a + 1) b)).toRingHom Θ₂ →
    ∀ T ≥ 𝔬.X ⊔ S, Θ T = f u • (glob (wildLev D.K) T (𝔬.edgeUnit f a b ((uS (OO W) D.K n).map s).toPar d) * Θ₁ T * Θ₂ T) := by
  obtain ⟨𝔷, j, rfl, h⟩ : ∃ (𝔷 : ZetaOperatorFamily 𝔱) (j : _), 𝔷.𝔨 j = 𝔨 ∧ HEq (𝔷.𝔬 j) 𝔬 :=
    let ⟨O, _, _, _, _, _, ⟨𝒪⟩⟩ := inp.exists_th D.K W; ⟨⟨O, 𝒪, Unit, _, fun _ => 𝔬⟩, (), rfl, .rfl⟩
  subst h
  filter_upwards [exists_kap 𝔷 e y y', y'.1.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _), y'.2, (y 0 a (by omega)).2, (y (a + 1) b (by omega)).2,
    sheet_le (c := 0) (k := a) (e := a) y'.1 (by omega) (by intros; omega), sheet_le (c := a + 1) (k := b) (e := a) y'.1 (by omega) (by intros; omega)] with S ⟨u, kap, H⟩ U s₀ s₁ s₂ l₁ l₂
  refine (kap j d).imp fun c k R _ _ _ _ _ f _ s Θ Θ₁ Θ₂ hf loc le h h₁ h₂ T lT => ?_
  obtain ⟨g, _, hg, e⟩ := H.at U (s₀ _ _) (s₁ _ _) (s₂ _ _) l₁ l₂ s.toRingHom ⟨loc.1⟩ le j d h h₁ h₂ lT
  rw [e, k R f s g hf loc ((sup_le_sup_left (ideal_le {a} _) _).trans ((U.nice (U.at_of_std (std {a}))).ge.trans le)) hg T, smul_mul_assoc, smul_mul_assoc]

end ArtinAllFields.EF.MC
