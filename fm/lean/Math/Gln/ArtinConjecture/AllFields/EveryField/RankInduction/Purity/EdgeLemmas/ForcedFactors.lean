import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FactorLetters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.HeckeFactorisation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.LevelChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.CohomologyLines
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
open CategoryTheory IsLocalRing Gal FaceLemmas FaceLemmas.ProductConstituents HomologicalComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n c a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' : Bool} {f : OO ν.Λ →+* k} {j j' : ℤ}
  {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {σ : HIx S → Module.End k V} {σ' : HIx S → Module.End k V'}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd Frame.cx Frame.op
set_option maxHeartbeats 600000

variable (𝔱 S) in
abbrev noLetter : LevelAlphabet 𝔱 S := ⟨Empty, fun _ => Empty.elim, fun _ l => l.elim⟩

theorem ev_eigen {L E : Type} [Ring E] [Algebra k E] (F : E →ₐ[k] Module.End k V) (T : L → E) (t : L → k) {x} (h : ∀ l, F (T l) x = t l • x) (q) : F (ModuleAnnihilators.evA k T q) x = ModuleAnnihilators.evA k t q • x := by
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b, add_smul]
  | single w r =>
    suffices F (FreeMonoid.lift T w) x = FreeMonoid.lift t w • x by simp [ModuleAnnihilators.evalAlgHom_apply₃, ModuleAnnihilators.ev_single, this, mul_smul]
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | _ l w ih => simp [ih, h, smul_smul, mul_comm]

theorem deg_le {g : 𝕋 (OO W) D.K n →+* k} (o : (𝔱.fr n S).Occurs ((𝔱.fr n S).ord 𝔱.𝔫) g j) (h : (𝔱.fr n S).IsLine 𝔱.𝔫 (RingHom.ker g)) : j ≤ Sh.top (n + 1) 𝔱.𝔫.K := not_lt.1 fun lt => by
  have key {A : Type} [CommRing A] (g : A →+* k) : ∃ φ : _ →+* k, φ.comp (gen (RingHom.ker g)) = g :=
    have := RingHom.ker_isPrime g
    ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun _ => IsFractionRing.lift_algebraMap g.kerLift_injective _⟩
  obtain ⟨φ, eq⟩ := key g
  obtain ⟨e, su, l⟩ := h.line
  replace l := l.map φ
  rw [eq] at l
  obtain ⟨c, -, ex, -⟩ := ModulusChange.on_acts (noLetter S 𝔱) l fun T m => su T (Finsupp.support_mapRange m)
  obtain ⟨q, pr, one⟩ := ex 0
  obtain ⟨_, _, -, -, P⟩ := PurityFamilies.of_vec c
  obtain ⟨x, ne, eig⟩ := o
  have := ev_eigen (Sh.OperatorProjectors.hAlg j _) (ModulusChange.acts (noLetter S 𝔱) ((𝔱.fr n S).ord 𝔱.𝔫) g) (ModulusChange.full S g 0) (x := x)
    (Sum.rec (fun l => l.elim) fun v => (eig v.1.1 v.1.2 v.2).trans (congrArg (· • x) (mul_one _).symm)) q
  rw [one, one_smul] at this
  exact ne (this.symm.trans (LinearMap.congr_fun ((P _ pr).2 j lt) x))

structure Fac (x : OO (𝔱.fr a S).Λ →+* k) (j : ℤ) (σ : HIx S → Module.End k V) : Prop where
  fin : Module.Finite k V
  comm : ∀ h l, Commute (σ h) (σ l)
  one : ∀ v, σ (v, 0) = 1
  big : ∀ h : HIx S, a + 1 < h.2 → σ h = 0
  occ : ∀ g : _ →+* k, x = g.comp (𝔱.fr a S).ι → (∃ v, v ≠ 0 ∧ ∀ h, σ h v = g ((uT _ _ a).rev h.1.1 h.2) • v) → (𝔱.fr a S).Occurs ((𝔱.fr a S).ord 𝔱.𝔫) g j

theorem fac (dp : S.IsDeep) (ω : NumberedSubdatum ν c a w) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (j) :
    Fac (f.comp ω.oo) j fun h => hm j (𝔱.𝔫.patchedOperatorEnd (f.comp (Sh.lim _)) ⊥ (𝔱.𝔫.hecke (a + 1) S (Sh.TruncatedStageRing ν.Λ) h.1.1.1 h.2) ω.y.st) := by
  suffices ∀ {Y op 𝒵}, ω.IsFac f 0 .ord Y op 𝒵 → Fac (f.comp ω.oo) j fun h => hm j (op (𝔱.𝔫.hecke (a + 1) S (Sh.TruncatedStageRing ν.Λ) h.1.1.1 h.2)) from (this .ord :)
  intro Y op _ h
  have H := FactorLetters.isCoh dp h un (noLetter S 𝔱) j
  simp only [← FactorLetters.push_inr ω (noLetter S 𝔱)]
  refine ⟨H.fin, fun _ _ => H.comm _ _, H.one, H.big, fun g ov ⟨v, ne, eig⟩ => ?_⟩
  obtain ⟨e, he⟩ := h.equiv dp un ov
  have key {X : ArtinAllFields.OperatorCalculus.Cx k} (e : HomotopyEquiv X Y) : ∃ x, x ≠ 0 ∧ ∀ {T U} {r : k}, ArtinAllFields.OperatorCalculus.Htpy (T ≫ e.hom) (e.hom ≫ U) → hm j U v = r • v → hm j T x = r • x := by
    obtain ⟨x, rfl⟩ := (e.toHomologyIso j).toLinearEquiv.surjective v
    refine ⟨x, ne_zero_of_map ne, fun h l => (e.toHomologyIso j).toLinearEquiv.injective ?_⟩
    have := h.some.homologyMap_eq j
    rw [homologyMap_comp, homologyMap_comp] at this
    rw [map_smul, ← l]; exact congr($(this).hom x)
  obtain ⟨x, ne, l⟩ := key e
  exact ⟨x, ne, fun v m i => l (he (𝔱.𝔫.hecke _ S _ v.1 i)) (eig (⟨v, m⟩, i))⟩

theorem on_symm {θ : HIx S → k} (o : IsConstituentOf k θ fun h => ∑ i ∈ .range (h.2 + 1), σ (h.1, i) ⊗ₜ[k] σ' (h.1, h.2 - i)) : IsConstituentOf k θ fun h => ∑ i ∈ .range (h.2 + 1), σ' (h.1, i) ⊗ₜ[k] σ (h.1, h.2 - i) := by
  refine .of_map (Algebra.TensorProduct.comm k (Module.End k V') (Module.End k V)).toAlgHom ((congrArg _ (funext fun h => ?_)).mp o)
  rw [map_sum, ← Finset.sum_flip]
  exact Finset.sum_congr rfl fun i m => by rw [Nat.sub_sub_self (Finset.mem_range_succ_iff.1 m)]; rfl

theorem sum_le [IsAlgClosed k] (dp : S.IsDeep) {C : Cut n} {ω : NumberedSubdatum ν C.c C.k true} {ω' : NumberedSubdatum ν C.c' C.k' false} {s : 𝒰 (OO W) D.K n →+* k} (fo : Forced S 𝔱 (RingHom.ker s) C)
    (ov : f.comp ν.oo = (s.comp (data _ _ n).toRingHom).comp (𝔱.fr n S).ι) (ker : rel₀ _ n S ≤ RingHom.ker (s.comp (data _ _ n).toRingHom)) (sp : ν.Splits C f (s.comp (C.data₃ _ _).toRingHom))
    (h : Fac (f.comp ω.oo) j σ) (h' : Fac (f.comp ω'.oo) j' σ') : letI θ (h : HIx S) := s (data _ _ n ((uT _ _ n).rev h.1.1 h.2))
    (IsConstituentOf k θ fun h => ∑ i ∈ .range (h.2 + 1), σ (h.1, i) ⊗ₜ[k] σ' (h.1, h.2 - i)) ∨ (IsConstituentOf k θ fun h => ∑ i ∈ .range (h.2 + 1), σ' (h.1, i) ⊗ₜ[k] σ (h.1, h.2 - i)) →
    j ≤ Sh.top (C.k + 1) 𝔱.𝔫.K ∧ j' ≤ Sh.top (C.k' + 1) 𝔱.𝔫.K := fun o => by
  have := h.fin
  have := h'.fin
  obtain ⟨Q, Q', o⟩ := (o.elim id on_symm).exists_con (FreeAlgebra.lift k σ) (FreeAlgebra.lift k σ') fun l ℓ ℓ' v => by
    replace v : (∀ l, ℓ (σ l) = 0) ∨ ∀ l, ℓ' (σ' l) = 0 := by refine v.imp ?_ ?_ <;> exact fun v l => by simpa only [FreeAlgebra.lift_ι_apply] using v (FreeAlgebra.ι _ l)
    obtain v | v := v <;> simp [v]
  choose e he using fun v => Q.scalar v (h.comm v)
  choose e' he' using fun v => Q'.scalar v (h'.comm v)
  have ev {m} {X : Module.End k (Fin (m + 1) → k)} {c : k} (h : X = c • 1) : c = X 1 0 := by simp [h]
  obtain ⟨g, g₀, pr, sp', o₁, o₂, val⟩ := FaceLemmas.exists_point dp ω ω' ov ker (e := e) (e' := e')
    (fun v => by rw [ev (he _), ev (he' _), h.one, h'.one, Q.r_one, Q'.r_one]; exact ⟨rfl, rfl⟩)
    (fun v => ⟨fun l => by simp [ev (he v), h.big v l], fun l => by simp [ev (he' v), h'.big v l]⟩) fun v => o.scalar v (mul_one _).symm (by
      simp only [map_sum, TensorProduct.map_tmul, he, he', TensorProduct.smul_tmul_smul, Finset.sum_smul]; rfl)
  have x := Q.isSubquotient_quotient
  have x' := Q'.isSubquotient_quotient
  simp only [he, he', ← (val _).1, ← (val _).2] at x x'
  replace x := h.occ _ o₁ (x.eigen h.comm)
  replace x' := h'.occ _ o₂ (x'.eigen h'.comm)
  obtain rfl := fo.eq k s g j' rfl pr (RingHom.congr_fun g₀) (fun v i m => by
    have := congrArg (·.coeff i) ((sp' ⟨⟨v.1, m⟩, v.2⟩).trans (sp _).symm)
    simp only [Polynomial.coeff_map] at this
    rw [← NumberedRoots.coeff_qOf ((uT _ _ _).a v) i]; exact this) x'
  refine ⟨deg_le x ((congrArg _ (Ideal.ext fun r => ?_)).mp fo.ours), deg_le x' ((congrArg _ (Ideal.ext fun r => ?_)).mp fo.other)⟩ <;> refine iff_of_eq (congrArg (s · = 0) (Eq.symm ?_))
  exacts [AlgHom.congr_fun (C.data₃_comp (O := OO W) (D := D)).2.1 r, AlgHom.congr_fun (C.data₃_comp (O := OO W) (D := D)).2.2 r]

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
