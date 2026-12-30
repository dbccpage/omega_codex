import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.RegularSequences
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open IsLocalRing Function
open ArtinSoluble.CA (IsCNL)
open Sh.PatchedCrossing (Col LeAt)
variable {A B G C : Type} [CommRing A] [CommRing B] [CommRing G] [CommRing C]

theorem exists_flat_cohenMacaulay_completion [IsNoetherianRing A] [IsCM A] (P : Ideal A) [P.IsPrime] :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (g : A →+* C), IsCM C ∧ g.Flat ∧ (maximalIdeal C).comap g = P := by
  obtain ⟨C, _, u, c, cm⟩ : ∃ (C : Type) (_ : CommRing C) (u : A →+* C), AdicCompletionLimits.IsLocalisedAdicCompletion P P.primeCompl u ∧ IsCM C :=
    ⟨_, _, _, AdicCompletionLimits.isCpl (I := P) (M := P.primeCompl) (Localization.AtPrime P), inferInstance⟩
  obtain ⟨lo, m, e⟩ := c.isLocalRing le_rfl
  exact ⟨C, _, @ArtinSoluble.CA.IsCNL.mk C _ lo c.noetherian (m ▸ c.complete), u, cm, c.flat, e⟩

theorem isCompleteNoetherianLocal_quotient [IsCNL A] {I : Ideal A} (h : I ≤ maximalIdeal A) : IsCNL (A ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top h)
  ⟨ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, .of_surjective _ Ideal.Quotient.mk_surjective⟩

theorem exists_flat [IsCNL B] [IsCNL G] [IsCM B] {γ : B →+* G} (su : Surjective ((residue G).comp γ)) {I 𝔮 : Ideal G} [I.IsPrime] [𝔮.IsPrime] (le : I ≤ 𝔮) :
    ∃ (B' O : Type) (_ : CommRing B') (_ : CommRing O) (_ : IsCNL B') (_ : IsCNL O) (f : B →+* B') (g : B' →+* O) (q : G →+* ResidueField O), IsCM O ∧ (g.comp f).Flat ∧
      (maximalIdeal B').comap f = 𝔮.comap γ ∧ RingHom.ker q = I ∧ (residue O).comp (g.comp f) = q.comp γ := by
  obtain ⟨A, _, _, _, c, φ, fc, sφ, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (_ : IsCM A) (c : B →+* A) (φ : A →+* G), c.Flat ∧ Surjective φ ∧ φ.comp c = γ := by
    obtain ⟨m, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal G))
    obtain ⟨φ, sφ, e, -⟩ := ArtinAllFields.Stalk.exists_surjective γ (residue G) su y (fun i => (residue_eq_zero_iff _).2 (hy.le (Ideal.subset_span ⟨i, rfl⟩))) (le_sup_of_le_right hy.ge)
    have := Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) B).toLinearEquiv
    have : IsScalarTower B (MvPolynomial (Fin m) B) (MvPowerSeries (Fin m) B) := .of_algebraMap_eq fun a => by
      simp [MvPowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply]
    exact ⟨MvPowerSeries (Fin m) B, _, inferInstance, inferInstance, algebraMap _ _, φ, RingHom.flat_algebraMap_iff.2 (.trans B (MvPolynomial (Fin m) B) _), sφ, RingHom.ext e⟩
  obtain ⟨B', _, cb, f, _, ff, ef⟩ := exists_flat_cohenMacaulay_completion (𝔮.comap φ)
  obtain ⟨P, _, eP⟩ : ∃ P : Ideal B', P.IsPrime ∧ P.comap f = I.comap φ := by
    let _ := f.toAlgebra
    have : Module.Flat A B' := ff
    have : (maximalIdeal B').LiesOver (𝔮.comap φ) := ⟨ef.symm⟩
    obtain ⟨P, -, a, b⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal B') (Ideal.comap_mono (f := φ) le)
    exact ⟨P, a, b.1.symm⟩
  obtain ⟨O, _, co, g, cm, fg, eg⟩ := exists_flat_cohenMacaulay_completion P
  have k : RingHom.ker (((residue O).comp g).comp f) = I.comap φ := by rw [← RingHom.comap_ker, ← RingHom.comap_ker, ker_residue, eg, eP]
  obtain ⟨q, e⟩ : ∃ q : G →+* _, q.comp φ = ((residue O).comp g).comp f := ⟨_, φ.liftOfRightInverse_comp _ (rightInverse_surjInv sφ) ⟨_, (Ideal.ker_le_comap φ).trans k.ge⟩⟩
  rw [← e] at k
  exact ⟨B', O, _, _, cb, co, f.comp c, g, q, cm, (fc.comp ff).comp fg, congrArg (Ideal.comap c) ef, Ideal.comap_injective_of_surjective φ sφ k, congrArg (·.comp c) e.symm⟩

def Slice (w : B) (l : List B) (𝔡 : Ideal B) (g : B →+* C) : Prop := ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (ψ : B →+* R) (ρ : R →+* C), IsCM R ∧ Col ψ (.span {w}) ⊥ ∧ ψ w = 0 ∧
  (maximalIdeal R).comap ψ = 𝔡 ∧ AlongRegularLocalRings ⊥ (l.map ψ) ∧ Surjective ρ ∧ RingHom.ker ρ = .ofList (l.map ψ) ∧ ρ.comp ψ = g

theorem exists_slice [IsCNL A] [IsCM A] {g : B →+* A} (fl : g.Flat) {w l} (h : AlongRegularLocalRings ⊥ ((w :: l).map g)) (m : .ofList ((w :: l).map g) ≤ maximalIdeal A) :
    ∃ (O O' : Type) (_ : CommRing O) (_ : CommRing O') (_ : IsCNL O) (_ : IsCNL O') (φ : A →+* O) (π : O →+* O'), IsLocalHom φ ∧ .ofList l ≤ RingHom.ker (φ.comp g) ∧
      IsSMulRegular O (φ (g w)) ∧ Surjective π ∧ RingHom.ker π = .span {φ (g w)} ∧ Slice w l ((maximalIdeal A).comap g) (π.comp (φ.comp g)) := by
  have r := (CyclicPatchedModules.CommonCurve.reg_snoc.1 (isWeaklyRegular_of_perm_of_subset_maximalIdeal (regularSeq_bot_iff_isWeaklyRegular.1 h) (List.perm_append_singleton (g w) (l.map g)).symm fun _ i => m (Ideal.subset_span i))).2
  have cm := IsCM.quotient_regular ((regularSeq_bot_iff_isWeaklyRegular (l := [g w])).1 ⟨h.1, trivial⟩)
  rw [Ideal.ofList_singleton] at cm
  rw [List.map_cons, Ideal.ofList_cons, sup_le_iff] at m
  have ex {A : Type} [CommRing A] [IsCNL A] {I} (h : I ≤ maximalIdeal A) : ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (φ : A →+* O), IsLocalHom φ ∧ Surjective φ ∧ RingHom.ker φ = I :=
    ⟨_, _, (isCompleteNoetherianLocal_quotient h).1, _, (isCompleteNoetherianLocal_quotient h).2, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨O, _, c, φ, lφ, sφ, kφ⟩ := ex m.2
  obtain ⟨O', _, c', π, -, sπ, kπ⟩ := ex ((Ideal.map_mono m.1).trans (map_maximalIdeal_le φ))
  have k : RingHom.ker (π.comp φ) = .span {g w} ⊔ .ofList (l.map g) := by rw [← RingHom.comap_ker, kπ, Ideal.comap_map_of_surjective' _ sφ, kφ]
  obtain ⟨cr, lr⟩ := isCompleteNoetherianLocal_quotient m.1
  refine ⟨O, O', _, _, c, c', φ, π, lφ, Ideal.le_comap_of_map_le (f := g) (K := RingHom.ker φ) ((Ideal.map_ofList g l).le.trans kφ.ge), sφ.forall₂.2 fun a b e => ?_, sπ, by rw [kπ, Ideal.map_span, Set.image_singleton],
    _, _, cr, (Ideal.Quotient.mk _).comp g, Ideal.Quotient.lift _ (π.comp φ) fun _ m => k.ge (Ideal.mem_sup_left m), cm, col_quot fl (by rw [Ideal.map_span, Set.image_singleton]), Ideal.Quotient.mk_singleton_self _,
    by rw [← Ideal.comap_comap, maximalIdeal_comap], ?_, Ideal.Quotient.lift_surjective_of_surjective _ _ (sπ.comp sφ), ?_, rfl⟩
  · refine (RingHom.sub_mem_ker_iff φ).1 (kφ.ge (r _ (kφ.le ?_)))
    rwa [mul_sub, RingHom.sub_mem_ker_iff, map_mul, map_mul]
  · rw [RingHom.coe_comp, ← List.map_map, regularSeq_bot_map_mk_iff]; simpa only [bot_sup_eq] using h.2
  · rw [Ideal.ker_quotient_lift, k, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_ofList, List.map_map]; rfl

theorem exists_rings [IsCNL B] [IsCNL G] [IsCM B] [IsRegularLocalRing A] {γ : B →+* G} (su : Surjective ((residue G).comp γ)) {I 𝔮 : Ideal G} [I.IsPrime] [𝔮.IsPrime] (le : I ≤ 𝔮)
    {α : A →+* B} (fl : α.Flat) {w l} (h : Along (Param (I.comap (γ.comp α))) ⊥ (w :: l)) :
    ∃ (B' O O' : Type) (_ : CommRing B') (_ : CommRing O) (_ : CommRing O') (_ : IsCNL B') (_ : IsCNL O) (_ : IsCNL O') (_ : Algebra O' (ResidueField O)) (f : B →+* B') (g : B' →+* O)
      (π : O →+* O') (q : G →+* ResidueField O), IsLocalHom (algebraMap O' (ResidueField O)) ∧ RingHom.ker ((residue B').comp f) = 𝔮.comap γ ∧ RingHom.ker q = I ∧
      (∀ b, residue O (g (f b)) = q (γ b)) ∧ (∀ b, algebraMap O' _ (π (g (f b))) = q (γ b)) ∧ (∀ a ∈ Ideal.ofList l, g (f (α a)) = 0) ∧
      IsSMulRegular O (g (f (α w))) ∧ Surjective π ∧ RingHom.ker π = .span {g (f (α w))} ∧ Slice (α w) (l.map α) (I.comap γ) (π.comp (g.comp f)) := by
  obtain ⟨B', R, _, _, cb, _, f, g, q, _, fg, ef, kq, e⟩ := exists_flat su le
  have d : (maximalIdeal R).comap (g.comp f) = I.comap γ := by rw [← ker_residue, RingHom.comap_ker, e, ← RingHom.comap_ker, kq]
  rw [← Ideal.comap_comap, ← d] at h
  have mem {P : Ideal A} (l) : ∀ K, Along (Param P) K l → .ofList l ≤ P := by
    induction l with
    | nil => simp
    | cons a l ih => exact fun K h => (Ideal.ofList_cons ..).le.trans (sup_le ((Ideal.span_singleton_le_iff_mem _).2 h.1.1) (ih _ h.2))
  obtain ⟨O, O', _, _, c, c', φ, π, _, z, r, sπ, kπ, sl⟩ := exists_slice fg (w := α w) (l := l.map α) (by rw [← List.map_cons, List.map_map]; exact regular_sequence_map_of_flat (fl.comp fg) h)
    (by rw [← List.map_cons, ← Ideal.map_ofList, ← Ideal.map_ofList]; exact Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap (mem _ _ h)))
  obtain ⟨k, ek⟩ : ∃ k : O' →+* _, ∀ a, k (π a) = residue O a :=
    ⟨_, π.liftOfRightInverse_comp_apply _ (rightInverse_surjInv sπ) ⟨residue O, (le_maximalIdeal (RingHom.ker_ne_top π)).trans ker_residue.ge⟩⟩
  have res (b) : residue O (φ (g (f b))) = ResidueField.map φ (q (γ b)) := congrArg (ResidueField.map φ) (RingHom.congr_fun e b)
  exact ⟨B', O, O', _, _, _, cb, c, c', k.toAlgebra, f, φ.comp g, π, (ResidueField.map φ).comp q, .of_surjective k (residue_surjective.forall.2 fun a => ⟨_, ek a⟩),
    by rw [← RingHom.comap_ker, ker_residue, ef], (RingHom.ker_comp_of_injective q (RingHom.injective _)).trans kq, res, fun b => (ek _).trans (res b),
    fun a m => z ((Ideal.map_ofList α l).le (Ideal.mem_map_of_mem α m)), r, sπ, kπ, d ▸ sl⟩

def Tame (p : ℕ) (w : B) (T : Ideal B) (Φ : (B →+* C) → Prop) : Prop := ∀ (R : Type) [CommRing R] [IsCNL R] [IsCM R] (ψ : B →+* R), Col ψ (.span {w}) ⊥ → ψ w = 0 → IsUnit (p : R) →
  T.map ψ ≠ ⊤ → IsCM (R ⧸ T.map ψ) ∧ ∀ l (ρ : R →+* C), AlongRegularLocalRings ⊥ l → AlongRegularLocalRings (T.map ψ) l → Surjective ρ → RingHom.ker ρ = .ofList l → Φ (ρ.comp ψ)

theorem Slice.cross [IsNoetherianRing B] {p : ℕ} {w u : B} {l 𝔡 X T Φ} {g : B →+* C} (sl : Slice w l 𝔡 g) (meet : Sh.PatchedCrossing.Meet 𝔡 X T) (tame : Tame p w (T false) Φ) (le : ∀ b, T b ≤ X)
    (ne : ¬ LeAt 𝔡 X (T false ⊔ .span {w})) (h : AlongRegularLocalRings (X ⊔ .span {w}) (l ++ [u])) (x : X ≤ 𝔡) (m : .ofList l ≤ 𝔡) (mu : u ∈ 𝔡) (hp : (p : B) ∉ 𝔡)
    (br : ∀ Q ≤ 𝔡, Q.IsPrime → T false ≤ Q → ¬ X ≤ Q → u ∈ Q) : Φ g ∧ g u ∉ ((T false).map g).radical ∧ ∃ k ∈ (T true).map g, k ∉ (T false).map g ∧
      ∀ x, g u * x ∈ (T false).map g → k * x ∈ (T false).map g → x ∈ (T false).map g := by
  obtain ⟨R, _, _, ψ, ρ, _, col, z, rfl, rs, su, ker, rfl⟩ := sl
  have mw (I : Ideal B) : (I ⊔ .span {w}).map ψ = I.map ψ := by rw [map_step, z, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq]
  have loc {Z} : LeAt ((maximalIdeal R).comap ψ) X Z → X.map ψ ≤ Z.map ψ := fun h => h.map.elim fun s k a m => (Ideal.unit_mul_mem_iff_mem _ (not_not.1 k.1)).1 (k.2 a m)
  obtain ⟨k, hk, e⟩ : ∃ k ∈ (T true).map ψ, X.map ψ = (T false).map ψ ⊔ .span {k} := by
    obtain ⟨a, m, c⟩ := meet.cyc false
    obtain ⟨k, hk, t, ht, e⟩ := Submodule.mem_sup.1 ((Ideal.map_sup ..).le (loc meet.sum (Ideal.mem_map_of_mem ψ m)))
    refine ⟨k, hk, le_antisymm ((loc c).trans ?_) (sup_le (Ideal.map_mono (le _)) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.map_mono (le _) hk)))⟩
    rw [map_step, sup_le_iff, Ideal.span_singleton_le_iff_mem, ← e]
    exact ⟨le_sup_left, add_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self k)) (Ideal.mem_sup_left ht)⟩
  obtain ⟨cm, thin⟩ := tame R ψ col z (map_natCast ψ p ▸ not_not.1 hp) (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.map_le_of_le_comap ((le _).trans x)))
  replace h := regularSeq_map col le_sup_right h
  rw [mw, List.map_append] at h
  obtain ⟨a, b, c, d⟩ := regular_sequence_at_crossing (u := ψ u) e (fun c => ne (col.leAt le_sup_right (.of_le (by rwa [mw])))) h (Ideal.map_le_of_le_comap x)
    ((Ideal.map_ofList ψ l).ge.trans (Ideal.map_le_of_le_comap m)) mu fun Q q t => or_iff_not_imp_left.2 fun n =>
      br (Q.comap ψ) (Ideal.comap_mono (le_maximalIdeal q.ne_top)) inferInstance (Ideal.le_comap_of_map_le t) (mt Ideal.map_le_of_le_comap n)
  rw [← ker, ← Ideal.comap_map_of_surjective' ρ su, Ideal.map_map] at b c d
  rw [← Ideal.comap_radical] at b
  exact ⟨thin _ ρ rs a su ker, b, ρ k, (Ideal.map_map ψ ρ).le (Ideal.mem_map_of_mem ρ hk), c, su.forall.2 fun x a b => d x (by rw [Ideal.mem_comap, map_mul, map_add, add_mul]; exact add_mem a b)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
