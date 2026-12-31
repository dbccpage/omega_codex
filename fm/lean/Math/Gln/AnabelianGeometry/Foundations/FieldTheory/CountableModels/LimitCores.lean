import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ExistenceStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TransitivityOnPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Count
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.ClassRules
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.CountablePlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltrapowerCountableModels

open B FrattiniFrame FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

theorem unc (F : Fam) (hF : PrimeCharFamilyHypotheses F) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    Uncountable (UP U (kS F)) := by
  haveI : IsAlgClosed F.k := hF.1.1
  haveI : Infinite F.k := inferInstance
  refine ⟨fun hc => ?_⟩
  haveI : Nonempty (UP U (kS F)) := ⟨0⟩
  obtain ⟨c', hc'⟩ := exists_surjective_nat (UP U (kS F))
  choose c hc using fun n => ultraproduct_exists_mk_eq (U := U) (c' n)
  obtain ⟨z, -, hz⟩ := infiniteSetAvoidance_U8 U hU (fun _ => F.k) (fun _ => Set.univ)
    (fun N => Filter.Eventually.of_forall fun i => by
      rw [Set.Infinite.encard_eq Set.infinite_univ]; exact le_top) c
  obtain ⟨n, hn⟩ := hc' (mk U z)
  exact hz n (ultraproduct_mk_eq_mk_iff₂.1 (hn.symm.trans (hc n).symm))

theorem restr {K E : Type} [Field K] [Field E] [Algebra K E] (σ : E ≃+* E)
    (h : Set.range (fun c : K => σ (algebraMap K E c)) = Set.range (algebraMap K E)) :
    ∃ τ : K ≃+* K, ∀ c, σ (algebraMap K E c) = algebraMap K E (τ c) := by
  classical
  have h1 : ∀ c, ∃ d, σ (algebraMap K E c) = algebraMap K E d := fun c => by
    have : σ (algebraMap K E c) ∈ Set.range (algebraMap K E) := h ▸ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := this; exact ⟨d, hd.symm⟩
  have h2 : ∀ d, ∃ c, σ (algebraMap K E c) = algebraMap K E d := fun d => by
    have : algebraMap K E d ∈ Set.range (fun c : K => σ (algebraMap K E c)) := h.symm ▸ ⟨d, rfl⟩
    obtain ⟨c, hc⟩ := this; exact ⟨c, hc⟩
  choose f hf using h1
  choose g hg using h2
  have inj := (algebraMap K E).injective
  refine ⟨RingEquiv.mk (Equiv.mk f g ?_ ?_) ?_ ?_, hf⟩
  · intro c; exact inj (σ.injective ((hg (f c)).trans (hf c).symm))
  · intro d; exact inj ((hf (g d)).symm.trans (hg d))
  · intro a b; apply inj; rw [map_mul, ← hf, ← hf, ← hf, map_mul, map_mul]
  · intro a b; apply inj; rw [map_add, ← hf, ← hf, ← hf, map_add, map_add]

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem notOff_count (hM : IsModel k1 KK F1 F) (hk : Countable k1) :
    {V : HPlace KK F | ¬ Off (F1 := F1) V}.Countable := by
  obtain ⟨-, hKK, hF1, hF, -⟩ := hM
  have := hKK
  have := hk
  haveI : Countable F1 := countable_of_isFunField k1 F1 hF1
  refine (Set.countable_iUnion fun a : F1 => (OOpMvB_fin_pole hF (algebraMap F1 F a)).countable).mono ?_
  intro V hV
  simp only [Off, Set.mem_ofPred_eq, not_forall] at hV
  obtain ⟨a, ha⟩ := hV
  exact Set.mem_iUnion.2 ⟨a, ha⟩

theorem fix_notOff (hC1 : C1 k1 KK F1 F) (hM : IsModel k1 KK F1 F) (σ : F ≃ₐ[F1] F)
    (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) (hV : ¬ Off (F1 := F1) V) : galoisActPlace σ hσ V = V := by
  obtain ⟨hu, hd⟩ := hC1 hM
  obtain ⟨x, hx⟩ := (hd V).resolve_left hV
  have hx' : Over x (galoisActPlace σ hσ V) := by
    unfold Over at hx ⊢
    rw [← hx]
    ext a
    simp only [ValuationSubring.mem_comap]
    rw [mem_galoisActPlace_iff, AlgEquiv.commutes]
  exact (hu x).unique hx' hx

theorem carriesPlace_of_galoisActPlace_eq {As : Type} [Field As] [Algebra F As] (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F)
    (th : As ≃+* As) (hth : ∀ a : F, th (algebraMap F As a) = algebraMap F As (σ.toRingEquiv a))
    (V W : HPlace KK F) (h : galoisActPlace σ hσ V = W) : CarriesPlace₄ th V W := by
  intro x x' hx
  have : x' = σ x := (algebraMap F As).injective (hx.symm.trans (hth x))
  subst this
  rw [← h, mem_galoisActPlace_iff]
  simp
end


theorem snoc_of_val {α : Type} {k : ℕ} (P : Fin k → α) (x : α) (a : Fin (k + 1)) (ha : (a : ℕ) = k) :
    Fin.snoc (α := fun _ => α) P x a = x := by
  have : a = Fin.last k := Fin.ext ha
  subst this
  exact Fin.snoc_last (α := fun _ => α) _ _

theorem snoc_of_lt {α : Type} {k : ℕ} (P : Fin k → α) (x : α) (a : Fin (k + 1)) (b : Fin k)
    (ha : (a : ℕ) = b) : Fin.snoc (α := fun _ => α) P x a = P b := by
  have : a = b.castSucc := Fin.ext ha
  subst this
  exact Fin.snoc_castSucc (α := fun _ => α) _ _ _

theorem core_of
    (hSf : ∀ (F : Fam) (U : Ultrafilter ℕ) (ix : ℕ → F.I) (D : GeneralUltralimitData F U ix),
      UltralimitFunctionField.LimitFieldIsFunctionField (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b) (GeneralLabelSequence F ix)
        (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) D.Sf D.iota D.pl D.As)
    (hC1 : ∀ (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
      [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
      [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F], UltralimitFunctionField.C1 k1 KK F1 F)
    (hC0X : CountableModelExistence.C0X) (hNu : CountableModelExistence.NuFix) : NewPointExtension.NewPointsIsomorphicLimits := by
  intro F hF U hU n o ho D
  obtain ⟨hKK, hfun, -⟩ := hSf F U _ D D.lay
  obtain ⟨X, hXc, hX⟩ := hNu F hF U hU _ D
  have hunc := unc F hF U hU
  let z0 : UP U (kS F) := mk U fun i => F.ze (o i).i
  let Z : Set (HPlace (UP U (kS F)) D.Sf) :=
    Set.range (fun c => D.pl (GeneralLabelSequence F (fun i => (o i).i) c)) ∪ Set.range (fun a => D.pl (PS F o ho a))
  have hZ : Z.Countable := (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨k1, F1, _, _, _, _, _, _, _, _, hM, hk1, hY, hZn, hXF⟩ :=
    hC0X (UP U (kS F)) D.Sf hKK hfun {z0} Z X (Set.countable_singleton _) hZ hXc
  refine ⟨{V | ¬ Off (F1 := F1) V}, notOff_count hM hk1, ?_⟩
  intro x y hx hy hxC hyC
  simp only [Set.mem_ofPred_eq, not_not] at hxC hyC
  obtain ⟨σ, hσ, hσV⟩ := (transitive_on_places_off_rational_points (k1 := k1) (KK := UP U (kS F)) (F1 := F1) (F := D.Sf) hM hk1 hunc).1 _ _ hxC hyC
  obtain ⟨th, hth, hnu⟩ := hX σ.toRingEquiv (fun a ha => by
    obtain ⟨b, rfl⟩ := hXF ha
    exact σ.commutes b)
  obtain ⟨τ, hτ⟩ := restr (K := UP U (kS F)) σ.toRingEquiv hσ
  have hfix : ∀ V ∈ Z, galoisActPlace σ hσ V = V := fun V hV =>
    fix_notOff (hC1 _ _ _ _) hM σ hσ V (hZn V hV)
  have hsz : ∀ (z : ∀ i, HPlace F.k (F.L (o i).i)) (hz : ∀ i, NewPointExtension.New (o i) (z i)) i,
      (NewPointExtension.snocObject (o i) (z i) (hz i)).s = n + 1 := fun z hz i => by
    show (o i).s + 1 = n + 1
    rw [ho i]
  have hlast : ∀ (z : ∀ i, HPlace F.k (F.L (o i).i)) (hz : ∀ i, NewPointExtension.New (o i) (z i)),
      PS F (fun i => NewPointExtension.snocObject (o i) (z i) (hz i)) (hsz z hz) (Fin.last n) = z := by
    intro z hz
    funext i
    exact snoc_of_val (o i).P (z i) _ (by simp [ho i])
  have hold : ∀ (z : ∀ i, HPlace F.k (F.L (o i).i)) (hz : ∀ i, NewPointExtension.New (o i) (z i)) (a : Fin n),
      PS F (fun i => NewPointExtension.snocObject (o i) (z i) (hz i)) (hsz z hz) a.castSucc = PS F o ho a := by
    intro z hz a
    funext i
    exact snoc_of_lt (o i).P (z i) _ _ (by simp)
  refine ⟨LimIso.mk (n + 1) (hsz x hx) (hsz y hy) D D τ th ?_ ?_ ?_ ?_ ?_ ⟨1, ?_⟩⟩
  · intro c
    rw [hth, hτ]
  · intro z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨σ.toRingEquiv a, (hth a).symm⟩
    · rintro ⟨b, hb⟩
      refine ⟨σ.toRingEquiv.symm b, th.injective ?_⟩
      rw [hth, RingEquiv.apply_symm_apply, hb]
  · intro c
    exact carriesPlace_of_galoisActPlace_eq σ hσ th hth _ _ (hfix _ (Or.inl ⟨c, rfl⟩))
  · intro a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [hlast x hx, hlast y hy]
      exact carriesPlace_of_galoisActPlace_eq σ hσ th hth _ _ hσV
    · rw [hold x hx, hold y hy]
      exact carriesPlace_of_galoisActPlace_eq σ hσ th hth _ _ (hfix _ (Or.inr ⟨a, rfl⟩))
  · show τ z0 = z0
    obtain ⟨e, he⟩ := hY (Set.mem_singleton z0)
    apply (algebraMap (UP U (kS F)) D.Sf).injective
    rw [← hτ, ← he, ← IsScalarTower.algebraMap_apply k1 (UP U (kS F)) D.Sf,
      IsScalarTower.algebraMap_apply k1 F1 D.Sf]
    exact σ.commutes _
  · intro g g' hc
    rw [one_mul, inv_one, mul_one]
    exact hnu g g' hc

end UltrapowerCountableModels
end G
end PadicSections
