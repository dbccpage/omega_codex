import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.LetterMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.Noetherian
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Gal Function ArtinSoluble.CA
open MC (𝔸 co measureRingMap glob)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool} {κ : 𝔷.Kind}
  {k B B' ι ι' : Type} [CommRing k] [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [Fintype ι] [Fintype ι']
namespace CancellationLemmas₂

theorem exists_class (dp : S.IsDeep) (𝔞 : LevelAlphabet 𝔱 S) (n b) : ∃ (Φ : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L → Prop) (I : Ideal (𝕋 (OO W) D.K n)), HasGen Φ ∧ IsNoetherianRing (_ ⧸ I) ∧
    (∀ M, Φ M → I ≤ RingHom.ker M.g ∧ ∃ (t : Test) (b : ℕ), 𝔞.OccursInTower (t.tower n b S 𝔱) M) ∧ ∀ o b' M, o = true ∨ b' = b → 𝔞.Occurs o b' M → Φ M := by
  have k (o b) : ∃ I : Ideal (𝕋 (OO W) D.K n), HasGen (𝔞.Occurs (n := n) o b) ∧ IsNoetherianRing (_ ⧸ I) ∧
      ∀ M, 𝔞.Occurs o b M → I ≤ RingHom.ker M.g ∧ ∃ (t : Test) (b : ℕ), 𝔞.OccursInTower (t.tower n b S 𝔱) M := by
    obtain ⟨N, _, _, fin, h⟩ := 𝔞.exists_ann dp o n b
    have no {A A' : Type} [CommRing A] [IsCNL A] [CommRing A'] {f : A →+* A'} (h : f.Finite) : IsNoetherianRing A' := by
      algebraize [f]; exact Algebra.FiniteType.isNoetherianRing A A'
    replace no : IsNoetherianRing (_ ⧸ centre N) := by first | with_reducible exact fin | exact no fin
    refine ⟨centre N, by simpa only [← h] using hasGen N no, no, fun M oc => ⟨fun _ m => ModuleAnnihilators.alg_mem.1 (((h M).1 oc).2 m), .of o, b, ?_⟩⟩
    rw [show (Test.of o).tower n b S 𝔱 = tower 𝔱 o n b S by cases o <;> simp only [Test.of, tower, Test.tower, cond_true, cond_false]]
    exact ⟨oc.simple, oc.sub⟩
  obtain ⟨I, g, i, h⟩ := k true (n + 1)
  obtain ⟨J, g', j, h'⟩ := k false b
  refine ⟨_, _, g.or g', noeth_inf i j, fun M => Or.rec (fun o => (h M o).imp_left inf_le_left.trans) fun o => (h' M o).imp_left inf_le_right.trans, ?_⟩
  rintro (_ | _) b' M e oc
  · obtain rfl := e.resolve_left Bool.false_ne_true; exact .inr oc
  refine .inl ⟨oc.simple, le_trans (sup_le_sup_right (sup_le_sup_left (Ideal.span_le.2 ?_) _) _) oc.ker, ?_⟩
  · rintro _ ⟨v, g, i, h, e, -⟩
    have := (Option.ite_none_right_eq_some.1 e).1.2.1
    omega
  · rw [show tower 𝔱 true n (n + 1) S = tower 𝔱 true n b' S by simp only [tower, cond_true]]; exact oc.sub

theorem map_surjective_of_isLocalHom {π : B →+* B'} [IsLocalHom π] (su : Surjective π) : Surjective (MC.𝕆.map π) := fun y => by
  have ex (b : B') (N : ℕ) : ∃ a, π a = b ∧ ∀ e < N, b ∈ maximalIdeal B' ^ e → a ∈ maximalIdeal B ^ e := by
    induction N with
    | zero => exact (su b).imp fun _ e => ⟨e, nofun⟩
    | succ N ih =>
      by_cases m : b ∈ maximalIdeal B' ^ N
      · rw [← map_maximalIdeal_of_surjective π su, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective π su] at m
        exact m.imp fun a h => ⟨h.2, fun e l _ => Ideal.pow_le_pow_right (by omega) h.1⟩
      · exact ih.imp fun a h => ⟨h.1, fun e l k => h.2 e (by have : e ≠ N := fun q => m (q ▸ k); omega) k⟩
  choose a eq m using fun k : ℤ => ex (y.coeff k) k.natAbs
  obtain ⟨x, h⟩ := (MC.𝕆.exists_iff (c := a)).2 fun e => by
    filter_upwards [MC.𝕆.exists_iff.1 ⟨y, fun _ => rfl⟩ e, Filter.eventually_lt_atBot (-e : ℤ)] with k h l
    exact m k e (by omega) h
  exact ⟨x, MC.𝕆.ext fun k => by rw [MC.𝕆.coeff_map, h, eq]⟩

variable (S T r κ B) in
structure Expr where
  I : Type
  [fin : Fintype I]
  a : I → (𝔷.zetaAlphabet r S).L
  ν : I → 𝔸 B T.LevelClassGroup
  same : ∀ i, (a i).1.1 = κ ∧ (a i).1.2.S = T
attribute [instance] Expr.fin

def Expr.Gives {V : Type} [AddCommGroup V] [Module k V] (e : Expr S T r κ B) (f : 𝔸 B T.LevelClassGroup) (φ : B →+* k) (ρ ρ' : (𝔷.zetaAlphabet r S).L → V) : Prop :=
  ∀ U g j ok, ρ' ⟨(κ, ⟨T, U, g, j⟩), ok⟩ = ∑ i, φ (co (f * e.ν i) U g j) • ρ (e.a i)

theorem Expr.Gives.isMeas {V : Type} [AddCommGroup V] [Module k V] {e : Expr S T r κ B} {f} {φ : B →+* k} {ρ ρ' : (𝔷.zetaAlphabet r S).L → V} (h : e.Gives f φ ρ ρ')
    (L : V →ₗ[k] k) : ZetaOperatorFamily.IsMeas φ κ T (L ∘ ρ') (fun i => L (ρ (e.a i))) fun i => f * e.ν i := fun U g j ok =>
  (congrArg L (h U g j ok)).trans (by simp only [map_sum, map_smul, smul_eq_mul, mul_comm (φ _)])

variable (T κ) in
theorem exists_expr (dp : S.IsDeep) {Φ : GeometricPointModule (𝕋 (OO W) D.K n) (𝔷.zetaAlphabet r S).L → Prop} {I : Ideal (𝕋 (OO W) D.K n)} (H : HasGen Φ) (no : IsNoetherianRing (_ ⧸ I))
    (oc : ∀ M, Φ M → I ≤ RingHom.ker M.g ∧ ∃ (t : Test) (b : ℕ), (𝔷.zetaAlphabet r S).OccursInTower (t.tower n b S 𝔱) M) (g : 𝕋 (OO W) D.K n →+* B) [IsLocalHom g] (le : I ≤ RingHom.ker g) :
    ∃ e : Expr S T r κ B, ∀ M, Φ M → ∀ φ : B →+* M.k, φ.comp g = M.g → e.Gives 1 φ M.ρ M.ρ := by
  obtain ex | ⟨_, _, _, ok⟩ := em' (∃ U g j, 𝔷.Ok r S (κ, ⟨T, U, g, j⟩))
  · exact ⟨⟨Empty, Empty.elim, Empty.elim, (·.elim)⟩, fun _ _ _ _ U g j ok => (ex ⟨U, g, j, ok⟩).elim⟩
  obtain ⟨N, hN, -, iff⟩ := exists_sub dp ok
  obtain ⟨A, _, _, q, su, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (q : 𝕋 (OO W) D.K n →+* A), Surjective q ∧ RingHom.ker q = I :=
    ⟨_ ⧸ I, inferInstance, Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (RingHom.ker_ne_top g) le), _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨π, rfl⟩ := factor su le
  have := su.isLocalHom
  have : IsLocalHom π := ⟨su.forall.2 fun x u => (IsUnit.of_map (π.comp q) x u).map q⟩
  let ℓ (b : Idx N) : (𝔷.zetaAlphabet r S).L := ⟨(κ, ⟨T, b.1.1, b.2.1, b.2.2⟩), (iff _ _ _).2 b.1.2⟩
  obtain ⟨ι, _, a, ν, h⟩ := H.rep (p := p) hN ℓ su (fun M o => (oc M o).1) fun M o φ e f => by
    obtain ⟨t, b, h⟩ := (oc M o).2
    obtain ⟨A', _, _, s, _, ψ, sur, inj, rfl⟩ := exists_image φ
    obtain ⟨m, x, μ, me⟩ := ZetaOperatorFamily.exists_meas dp h (s.comp q) (φ := ψ) e f κ T
    obtain ⟨μ, rfl⟩ := (show Surjective (measureRingMap s : 𝔸 A T.LevelClassGroup → _) from ArtinSoluble.Iwasawa.mapCoeff_surjective (p := p) (map_surjective_of_isLocalHom sur)).comp_left μ
    exact ⟨m, x, μ, fun b => (me b.1.1 b.2.1 b.2.2 (ℓ b).2).trans (by simp only [comp_apply, coeff_measureMap, RingHom.comp_apply])⟩
  refine ⟨⟨ι, fun i => ℓ (a i), fun i => measureRingMap π (ν i), fun _ => ⟨rfl, rfl⟩⟩, fun M o φ e U g j ok => ?_⟩
  simp only [one_mul, coeff_measureMap]
  exact h M o (φ.comp π) e (⟨U, (iff U g j).1 ok⟩, g, j)

theorem exists_subst (dp : S.IsDeep) (e : ∀ (κ : 𝔷.Kind) T, Expr S T true κ B) (f : ∀ (_ : 𝔷.Kind) (T : D.K.Lev), 𝔸 B T.LevelClassGroup)
    (reg : ∀ κ T N, 𝔷.X κ ⊔ S ≤ T → 𝔷.Reg S κ T N → ∀ 𝔭 : Ideal B, 𝔭.IsPrime → (p : B) ∉ 𝔭 → NoDiv N 𝔭 (f κ T)) :
    ∃ (d d' : (𝔷.zetaAlphabet true S).L → (𝔷.zetaAlphabet true S).L →₀ B) (c : (𝔷.zetaAlphabet true S).L → ℕ), (∀ l, ∀ l' ∈ (d l).support, l'.1.1 = l.1.1 ∧ l'.1.2.S = l.1.2.S) ∧
      ∀ {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (φ : B →+* k) (ρ : (𝔷.zetaAlphabet true S).L → V), (∀ κ T, (e κ T).Gives (f κ T) φ ρ (subst d φ ρ)) ∧
        ((∀ κ T, (e κ T).Gives 1 φ ρ ρ) → ∀ l, subst d' φ (subst d φ ρ) l = p ^ c l • ρ l) := by
  let x (κ T) (i : (e κ T).I) : (𝔷.zetaAlphabet true S).L →₀ B := .single ((e κ T).a i) 1
  obtain ⟨d, hd⟩ : ∃ d : (𝔷.zetaAlphabet true S).L → (𝔷.zetaAlphabet true S).L →₀ B,
      ∀ κ T U g j ok, d ⟨(κ, ⟨T, U, g, j⟩), ok⟩ = comb (fun i => f κ T * (e κ T).ν i) (x κ T) U g j :=
    ⟨fun l => comb (fun i => f l.1.1 l.1.2.S * (e l.1.1 l.1.2.S).ν i) (x l.1.1 l.1.2.S) l.1.2.U l.1.2.g l.1.2.k, fun _ _ _ _ _ _ => rfl⟩
  have ex (l : (𝔷.zetaAlphabet true S).L) : ∃ (c : ℕ) (y : (𝔷.zetaAlphabet true S).L →₀ B),
      (y.sum fun i a => a • d i) = (p : B) ^ c • comb (e l.1.1 l.1.2.S).ν (x l.1.1 l.1.2.S) l.1.2.U l.1.2.g l.1.2.k := by
    obtain ⟨⟨κ, T, U, g, j⟩, ok⟩ := l
    obtain ⟨N, hN, re, iff⟩ := exists_sub dp ok
    obtain ⟨c, h⟩ := cancel (p := p) (e κ T).ν (x κ T) hN (reg κ T N ok.le (re rfl))
    refine ⟨c, Finsupp.mem_span_range_iff_exists_finsupp.1 (coefs_le ?_ (h _ (mem_coefs ((iff U g j).1 ok) g j)))⟩
    exact fun U g j l => Submodule.subset_span ⟨_, hd κ T U g j ((iff U g j).2 l)⟩
  choose c d' hd' using ex
  refine ⟨d, d', c, ?_, fun φ ρ => ?_⟩
  · rintro ⟨⟨κ, T, U, g, j⟩, ok⟩ l m
    rw [hd, comb] at m
    obtain ⟨i, -, m⟩ := Finsupp.mem_support_finsetSum _ m
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul m))]
    exact (e κ T).same i
  obtain ⟨E, one, sub⟩ := exists_lin φ ρ
  have va (κ T) (ν : (e κ T).I → 𝔸 B T.LevelClassGroup) (U g j) : E (comb ν (x κ T) U g j) = ∑ i, φ (co (ν i) U g j) • ρ ((e κ T).a i) := by
    rw [comb, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [E.map_smulₛₗ, ← one]
  rw [sub]
  refine ⟨fun κ T U g j ok => (congrArg E (hd κ T U g j ok)).trans (va κ T _ U g j), fun h l => ?_⟩
  have a := congrArg E (hd' l)
  have b := h l.1.1 l.1.2.S l.1.2.U l.1.2.g l.1.2.k l.2
  simp only [one_mul] at b
  rw [E.map_smulₛₗ, va, ← b, ← Nat.cast_pow, map_natCast, Nat.cast_smul_eq_nsmul, map_finsuppSum] at a
  exact (Finsupp.sum_congr fun _ _ => (E.map_smulₛₗ _ _).symm).trans a

theorem exists_ring {O σ L : Type} [CommRing O] [IsCNL O] {Ψ : GeometricPointModule (Ser O σ) L → Prop} (ex : ∃ M, Ψ M) {J : Ideal (Ser O σ)} (no : IsNoetherianRing (_ ⧸ J))
    (le : ∀ M, Ψ M → J ≤ RingHom.ker M.g) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : Ser O σ →+* B), Surjective g ∧ (p : B) ∈ nonZeroDivisors B ∧
      J ≤ RingHom.ker g ∧ ∀ M, Ψ M → ∃ φ : B →+* M.k, φ.comp g = M.g := by
  obtain ⟨I, h⟩ : ∃ I : Ideal (Ser O σ), ∀ x, x ∈ I ↔ ∀ M, Ψ M → M.g x = 0 := ⟨⨅ (M) (_ : Ψ M), RingHom.ker M.g, by simp⟩
  have l : J ≤ I := fun x m => (h x).2 fun M o => le M o m
  have ke (M) (o : Ψ M) : I ≤ RingHom.ker M.g := fun x m => (h x).1 m M o
  have := noeth_le l no
  obtain ⟨M, o⟩ := ex
  refine ⟨_ ⧸ I, inferInstance, Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (RingHom.ker_ne_top _) (ke M o)), _, Ideal.Quotient.mk_surjective, ?_, l.trans Ideal.mk_ker.ge,
    fun M o => factor Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans (ke M o))⟩
  refine mem_nonZeroDivisors_iff_right.2 (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
  rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  simp [h, (Fact.out : p.Prime).ne_zero]

variable (T κ) in
theorem exists_one (dp : S.IsDeep) (hS : S.Large) (e : n = 0) (nz : (p : B) ∈ nonZeroDivisors B) (g : 𝕋 (OO W) D.K n →+* B) [IsLocalHom g]
    (ker : hecke (Cond.all (OO W) n {} S) ≤ RingHom.ker g) : ∃ θ : 𝔸 B T.LevelClassGroup, 𝔷.X κ ⊔ S ≤ T →
      (∀ N, 𝔷.Reg S κ T N → ∀ 𝔭 : Ideal B, 𝔭.IsPrime → (p : B) ∉ 𝔭 → NoDiv N 𝔭 θ) ∧ ∀ (k : Type) [CommRing k] (φ : B →+* k) val,
        (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (φ.comp g) val → ∀ U a j, val (𝔷.op n S (κ, ⟨T, U, a, j⟩)) = φ (co θ U a j) := by
  obtain l | l := em' (𝔷.X κ ⊔ S ≤ T)
  · exact ⟨0, l.elim⟩
  subst e
  obtain ⟨val, has, -⟩ := has_one 𝔱 dp hS ker
  obtain ⟨θ, h⟩ := ZetaOperatorFamily.meas_has dp l nz has
  refine ⟨θ, fun _ => ⟨fun N re 𝔭 _ => noDiv rfl re ker has h 𝔭, fun k _ φ v hv U a j => ?_⟩⟩
  rw [h, (has_one 𝔱 dp hS (g := φ.comp g) fun x m => (congrArg φ (ker m)).trans φ.map_zero).unique hv (has.map φ), comp_apply]

variable (u) in
theorem exists_bd (dp : S.IsDeep) (hS : S.Large) (e : C.k' = 0) (b) : ∃ d, ZetaOperatorFamily.IsBd u C b d ∧ (𝔷.zetaAlphabet true S).Cancels C d b ∧
    ∀ l, ∀ l' ∈ (d l).support, l'.1.1 = l.1.1 ∧ l'.1.2.S = l.1.2.S := by
  obtain ⟨Φ, I, H, no, oc, mem⟩ := exists_class dp (𝔷.zetaAlphabet true S) C.k b
  obtain ex | ex := em' (∃ M : GeometricPointModule (C.𝕋₃ (OO W) D.K) (𝔷.zetaAlphabet true S).L, ends₃ (OO W) C S ≤ RingHom.ker M.g ∧ Φ (M.on (M.g.comp (C.in₁ (OO W) D.K).toRingHom) M.ρ))
  · exact ⟨fun _ => 0, fun o b' M _ h l c => (ex ⟨M, l, mem o b' _ h c⟩).elim, ⟨0, 0, fun o M l c => (ex ⟨M, l, mem o b _ (.inr rfl) c⟩).elim⟩,
      fun _ _ m => (Finset.notMem_empty _ m).elim⟩
  obtain ⟨B, _, _, g, su, nz, le, fac⟩ := exists_ring (p := p) ex (J := ends₃ (OO W) C S ⊔ I.map (C.in₁ (OO W) D.K))
    (noeth_ends e le_sup_left (noeth_le (Ideal.map_le_iff_le_comap.1 le_sup_right) no)) fun M h => sup_le h.1 (Ideal.map_le_iff_le_comap.2 (oc _ h.2).1)
  have := su.isLocalHom
  choose x hx using fun κ T => exists_expr T κ dp H no oc (g.comp (C.in₁ (OO W) D.K).toRingHom) (fun _ m => le (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₁ (OO W) D.K) m)))
  choose θ hθ using fun (κ : 𝔷.Kind) T => exists_one T κ dp hS e nz (g.comp (C.in₂ (OO W) D.K).toRingHom) (by exact ends_le (sup_le_iff.1 le).1)
  obtain ⟨s, s', c, sup, h⟩ := exists_subst dp x (fun κ T => unit T u κ g * θ κ T) fun κ T N l re 𝔭 q ch =>
    (NoDiv.unit (p := p) 𝔭 (isUnit_unit g)).mul ((hθ κ T l).1 N re 𝔭 q ch)
  obtain ⟨d, sub, hd⟩ := lift_subst su s
  obtain ⟨d', -, hd'⟩ := lift_subst su s'
  have pt (M : GeometricPointModule (C.𝕋₃ (OO W) D.K) (𝔷.zetaAlphabet true S).L) (l : ends₃ (OO W) C S ≤ RingHom.ker M.g) (o : Φ (M.on (M.g.comp (C.in₁ (OO W) D.K).toRingHom) M.ρ)) :
      ∃ φ : B →+* M.k, φ.comp g = M.g ∧ ∀ κ T, (x κ T).Gives 1 φ M.ρ M.ρ :=
    (fac M ⟨l, o⟩).imp fun φ e => ⟨e, fun κ T => hx κ T _ o φ (by rw [← RingHom.comp_assoc, e])⟩
  refine ⟨d, fun o b' M val ho l oc has L => ?_, ⟨c, d', fun o M l oc => ?_⟩, fun l l' m => sup l l' (sub l m)⟩
  · obtain ⟨φ, eq, gi⟩ := pt M l (mem o b' _ ho oc)
    rw [← eq, RingHom.comp_assoc] at has
    rw [← eq, hd]
    refine times_of su fun κ T => ?_
    have a := (gi κ T).isMeas L
    simp only [one_mul] at a
    exact .of (θ := θ κ T) a (fun U a j ok => (hθ κ T ok.le).2 _ φ val has U a j) (((h φ M.ρ).1 κ T).isMeas L)
  · obtain ⟨φ, eq, gi⟩ := pt M l (mem o b _ (.inr rfl) oc)
    rw [← eq, hd, hd']
    exact (h φ M.ρ).2 gi

end CancellationLemmas₂
end ArtinAllFields.EF.RankInduction₂.Purity₃
