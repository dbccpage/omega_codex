import Gln.ArtinConjecture.AllFields.Lifts.DirectSummands.Generization
import Gln.ArtinConjecture.AllFields.Lifts.DirectSummands.SmoothSheetStep
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands.SmoothStalks
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
variable {p : ℕ} [hp : Fact p.Prime] {A R D D' k : Type} [CommRing A] [CommRing R] [CommRing D] [CommRing D'] [Field k] {r : R →+* k} {s : Set R} {I : Ideal R}

local instance completeNoetherianLocal_powerSeries (σ A : Type) [Finite σ] [CommRing A] [IsCNL A] : IsCNL (MvPowerSeries σ A) := {}

variable (p s) in
def dom : Subring R := sInf {C | ∃ (Q k : Type) (_ : CommRing Q) (_ : IsCNL Q) (_ : Field k) (_ : CharP k p) (r : Q →+* k) (f g : R →+* Q),
  r.comp f = r.comp g ∧ Set.EqOn f g s ∧ C = f.eqLocus g}

theorem subset_dom : s ⊆ dom p s := fun _ m => Subring.mem_sInf.2 fun _ ⟨_, _, _, _, _, _, _, _, _, _, e, h⟩ => h ▸ e m

theorem dom_ext [IsCNL D] [CharP k p] (r : D →+* k) {f g : R →+* D} (c : r.comp f = r.comp g) (e : Set.EqOn f g s) {a} (m : a ∈ dom p s) : f a = g a :=
  Subring.mem_sInf.1 m _ ⟨D, k, _, ‹_›, _, ‹_›, r, f, g, c, e, rfl⟩

variable [IsCNL R]

theorem isCompleteNoetherianLocal_quotient₃ (ne : I ≠ ⊤) : IsCNL (R ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem exists_series [IsCNL A] (c : A →+* R) (su : Surjective (r.comp c)) : ∃ (m : ℕ) (q : MvPowerSeries (Fin m) A →+* R), Surjective q ∧ (∀ a, q (.C a) = c a) ∧
    r.comp q = (r.comp c).comp MvPowerSeries.constantCoeff := by
  obtain ⟨m, y, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal R))
  obtain ⟨q, a, b, -, c⟩ := ArtinAllFields.Stalk.exists_surjective c r su y (fun i => (ker_eq_maximalIdeal r (Surjective.of_comp su)).ge (e.le (Ideal.subset_span ⟨i, rfl⟩))) (e.ge.trans le_sup_right)
  exact ⟨m, q, a, b, c⟩

theorem prime_of [IsDomain D] (f : A →+* D) (ne : (p : A) ≠ 0) (c : (p : D) = 0) (h : ∀ a, f a = 0 → (p : A) ∣ a) : Prime (p : A) := by
  rw [← Ideal.span_singleton_prime ne, show Ideal.span {(p : A)} = RingHom.ker f from le_antisymm (by simpa using c) fun a m => Ideal.mem_span_singleton.2 (h a m)]
  exact RingHom.ker_isPrime f

theorem exists_cover {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (c : Iwasawa O Γ →+* R) (su : Surjective (r.comp c))
    (le : tors O Γ ≤ RingHom.ker c) : ∃ (D : Type) (_ : CommRing D) (_ : IsCNL D) (_ : IsRegularLocalRing D) (q : D →+* R) (c' : Iwasawa O Γ →+* D),
      Prime (p : D) ∧ Surjective q ∧ q.comp c' = c ∧ tors O Γ ≤ RingHom.ker c' := by
  obtain ⟨reg, -, no⟩ := LinkedCharacters.regular_tors (p := p) O Γ
  have := Common.regular_cut reg (PComplete.mem_maximalIdeal p _) no
  have : IsCNL (Iwasawa O Γ) := {}
  have := isCompleteNoetherianLocal_quotient₃ (ne_top_of_le_ne_top (RingHom.ker_ne_top c) le)
  obtain ⟨m, q, onto, e, -⟩ := exists_series (r := r) (Ideal.Quotient.lift _ c le) (Surjective.of_comp (g := Ideal.Quotient.mk _) su)
  refine ⟨_, _, inferInstance, inferInstance, q, MvPowerSeries.C.comp (Ideal.Quotient.mk _), ?_, onto, RingHom.ext fun _ => e _, fun a m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]⟩
  have := ArtinAllFields.RegularLocalRings.isDomain (Iwasawa O Γ ⧸ tors O Γ ⊔ Ideal.span {(p : Iwasawa O Γ)})
  have : IsDomain (MvPowerSeries (Fin m) (_ ⧸ tors O Γ ⊔ Ideal.span {(p : Iwasawa O Γ)})) := NoZeroDivisors.to_isDomain _
  refine prime_of (MvPowerSeries.map (Ideal.Quotient.factor (le_sup_left (b := Ideal.span {(p : Iwasawa O Γ)}))))
    (fun z => no (Ideal.mem_sup_left (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congrArg MvPowerSeries.constantCoeff z)))) ?_
    (ArtinAllFields.Stalk.series_ker (Ideal.Quotient.mk_surjective.forall.2 fun a z => ?_))
  · rw [← map_natCast MvPowerSeries.C, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), map_zero]
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.mem_span_singleton] at z

variable [CharP k p] [IsAlgClosed k]

variable (p) in
theorem exists_witt (su : Surjective r) : ∃ w : WittVector p k →+* R, r.comp w = WittVector.constantCoeff :=
  have := ArtinAllFields.Stalk.complete_ker r
  ((PEtale.wittVector p k).lift r su (by simp) (Int.castRingHom R) WittVector.constantCoeff (RingHom.ext_int _ _)).exists.imp fun _ => And.right

theorem dom_onto (su : Surjective r) (ne : I ≠ ⊤) (h : Gen p (↑I ∪ s)) : Surjective ((Ideal.Quotient.mk I).comp (dom p s).subtype) := by
  have := ArtinAllFields.Stalk.wittVector_isCompleteNoetherianLocal p k
  have := isCompleteNoetherianLocal_quotient₃ ne
  obtain ⟨w, hw⟩ := exists_witt p su
  have sw : Surjective (r.comp w) := hw ▸ WittVector.constantCoeff_surjective p
  have := ArtinAllFields.Stalk.isFFinite (p := p) sw
  have ker := ker_eq_maximalIdeal r su
  have le := (le_maximalIdeal ne).trans ker.ge
  have wm (c : WittVector p k) : w c ∈ dom p s := Subring.mem_sInf.2 fun _ ⟨_, _, _, _, _, _, r, f, g, e, _, h⟩ => h ▸ by
    have := ArtinAllFields.Stalk.complete_ker r
    exact RingHom.congr_fun ((PEtale.wittVector p k).ext (RingHom.ker r) (Ideal.le_radical (by simp)) (x := f.comp w) (y := g.comp w) (RingHom.ext_int _ _)
      fun _ => (RingHom.sub_mem_ker_iff r).2 (RingHom.congr_fun e _)) c
  have near (a : R) : ∃ c, a - w c ∈ maximalIdeal R := (sw (r a)).imp fun _ e => ker.le ((RingHom.sub_mem_ker_iff r).2 e.symm)
  have gen : maximalIdeal R ≤ .span (dom p s ∩ maximalIdeal R) ⊔ I := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
    refine le_of_forall_ge fun J l a m => ?_
    obtain rfl | pr := eq_or_ne J ⊤; · trivial
    simp only [sup_le_iff, Ideal.span_le] at l
    have z {a} (m : a ∈ J) : a ∈ ((dom p s).map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := ⟨0, (dom p s).zero_mem, (Ideal.Quotient.eq_zero_iff_mem.2 m).symm⟩
    have pm : (p : R) ∈ maximalIdeal R := ker.le (by simp)
    obtain ⟨b, d, e⟩ := h _ (Set.union_subset (fun _ m => z (l.1.2 m)) fun a m => ⟨a, subset_dom m, rfl⟩)
      (fun b => (near b).elim fun c m => ⟨_, pow_mem (wm c) p, (Ideal.Quotient.eq.2 (l.2 (pow_sub_mem pm le_rfl m))).symm⟩)
      (fun _ => z (Ideal.mul_mem_right _ J (l.1.1 ⟨natCast_mem _ _, pm⟩))) a
    rw [Ideal.Quotient.eq] at e
    exact (J.sub_mem_iff_right (l.1.1 ⟨d, (Submodule.sub_mem_iff_left _ m).1 (le_maximalIdeal pr e)⟩)).1 e
  obtain ⟨t, sub, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (dom p s ∩ maximalIdeal R : Set R)).1 (IsNoetherian.noetherian _)
  obtain ⟨u, rfl⟩ := IsNoetherian.noetherian I
  obtain ⟨q, onto, qc, qx, qr⟩ := ArtinAllFields.Stalk.exists_surjective ((Ideal.Quotient.mk _).comp w) (Ideal.Quotient.lift _ r le) sw (fun i : t => Ideal.Quotient.mk _ i.1)
    (fun i => ker.ge (sub i.2).2) (le_sup_of_le_right <| Ideal.Quotient.mk_surjective.forall.2 fun a m => by
      have := gen fun u : IsUnit a => m (u.map _)
      rwa [Ideal.span, sp, ← Ideal.mem_quotient_iff_mem_sup, Ideal.submodule_span_eq (s := (t : Set R)), Ideal.map_span, Set.image_eq_range] at this)
  have ext {Q k' : Type} [CommRing Q] [IsCNL Q] [Field k'] [CharP k' p] (r : Q →+* k') (f g : MvPowerSeries t (WittVector p k) →+* Q) (e : ∀ a, r (f a) = r (g a))
      (c : ∀ a, f (.C a) = g (.C a)) (x : ∀ i, f (.X i) = g (.X i)) : f = g :=
    have := ArtinAllFields.Stalk.complete_ker r
    (PEtale.mvPowerSeries p _ t).ext (RingHom.ker r) (Ideal.le_radical (by simp)) (MvPolynomial.ringHom_ext (by simpa using c) fun i => by simpa using x i)
      fun _ => (RingHom.sub_mem_ker_iff r).2 (e _)
  obtain ⟨φ, -, φc, φx, φr⟩ := ArtinAllFields.Stalk.exists_surjective w r sw (Sum.elim (Subtype.val : t → R) (Subtype.val : u → R))
    (Sum.forall.2 ⟨fun i => ker.ge (sub i.2).2, fun i => le (Submodule.subset_span i.2)⟩) (le_sup_of_le_right (by
      rw [Ideal.span, sp] at gen; simpa [Ideal.span_union] using gen))
  obtain ⟨ψ, c, x, e⟩ : ∃ ψ : MvPowerSeries t (WittVector p k) →+* R, (∀ a, ψ (.C a) = w a) ∧ (∀ i, ψ (.X i) = i) ∧ ∀ a, r (ψ a) = r (w a.constantCoeff) :=
    ⟨φ.comp (MvPowerSeries.rename Sum.inl).toRingHom, by simp [φc], by simp [φx], fun _ => (RingHom.congr_fun φr _).trans (by simp)⟩
  obtain rfl := ext (Ideal.Quotient.lift _ r le) q ((Ideal.Quotient.mk _).comp ψ) (fun a => (RingHom.congr_fun qr a).trans (e a).symm) (by simp [qc, c]) (by simp [qx, x])
  exact onto.forall.2 fun a => ⟨⟨ψ a, Subring.mem_sInf.2 fun _ ⟨_, _, _, _, _, _, r, f, g, e, o, h⟩ => h ▸ RingHom.congr_fun (ext r (f.comp ψ) (g.comp ψ)
    (fun _ => RingHom.congr_fun e _) (fun a => dom_ext r e o (c a ▸ wm a)) fun i => dom_ext r e o (x i ▸ (sub i.2).1)) a⟩, rfl⟩

theorem exists_fibre [IsCNL D] {r' : D →+* k} (su : Surjective r) (su' : Surjective r') (char : (p : D) = 0) : ∃ (P : Type) (_ : CommRing P) (_ : IsCNL P) (α : P →+* R) (β : P →+* D),
    r'.comp β = r.comp α ∧ Injective (α.prod β) ∧ ∀ {A : Type} [CommRing A] (f : A →+* R) (g : A →+* D), r.comp f = r'.comp g → ∃ h, α.comp h = f ∧ β.comp h = g := by
  obtain ⟨w, hw⟩ := exists_witt p su'
  obtain ⟨s, hs⟩ : ∃ s : k →+* D, ∀ a, r' (s a) = a := ⟨RingHom.liftOfSurjective _ (WittVector.constantCoeff_surjective p) ⟨w, by simpa [WittVector.ker_constantCoeff] using char⟩,
    (WittVector.constantCoeff_surjective p).forall.2 fun a => by rw [RingHom.liftOfRightInverse_comp_apply]; exact RingHom.congr_fun hw a⟩
  have e : r'.comp (s.comp r) = r := RingHom.ext fun _ => hs _
  obtain ⟨m, q, onto, c, res⟩ := exists_series (r := r') (s.comp r) (by rwa [e])
  rw [e] at res
  let φ := MvPowerSeries.constantCoeff.prod q
  refine ⟨φ.range, _, isCNL_of_surjective_of_nontrivial _ φ.rangeRestrict_surjective, (RingHom.fst ..).comp φ.range.subtype, (RingHom.snd ..).comp φ.range.subtype,
    RingHom.ext (φ.rangeRestrict_surjective.forall.2 (RingHom.congr_fun res)), Subtype.val_injective, fun f g h => ⟨(f.prod g).codRestrict φ.range fun a => ?_, rfl, rfl⟩⟩
  obtain ⟨u, hu⟩ := onto (g a)
  have : r (f a) = r u.constantCoeff := (RingHom.congr_fun h a).trans ((congrArg r' hu).symm.trans (RingHom.congr_fun res u))
  exact ⟨u + .C (f a - u.constantCoeff), by simp [φ, c, this, hu]⟩

theorem exists_stalk [IsRegularLocalRing R] [FFinite p R] (pr : Prime (p : R)) (e : R →+* k) : ∃ (D : Type) (_ : CommRing D) (_ : IsCNL D) (_ : IsDomain D) (i : R →+* D) (r : D →+* k),
    Surjective r ∧ r.comp i = e ∧ ∀ m a, (p : D) ^ m ∣ i a → (p : R) ^ m ∣ a := by
  obtain ⟨D, _, i, r, st, h⟩ := exists_isStalk (p := p) e
  have := st.cnl
  have := ArtinAllFields.Stalk.isFFinite (p := p) st.surj
  have pm : (p : D) ∈ maximalIdeal D := (ker_eq_maximalIdeal r st.surj).le (by simp)
  have : PComplete p D := .of_mem _ pm
  have := LinkedCharacters.regular_map st.etale (I := ⊥) (.of_ringEquiv (RingEquiv.quotientBot R).symm) (by simp)
  rw [Ideal.map_bot] at this
  have := ArtinAllFields.RegularLocalRings.isDomain (D ⧸ (⊥ : Ideal D))
  have : IsDomain D := (RingEquiv.quotientBot D).symm.isDomain
  have fl := st.flat
  algebraize [i]
  have down (J : Ideal R) [J.IsPrime] (l : J ≤ (maximalIdeal D).under R) := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal D) l
  have := (Ideal.span_singleton_prime pr.1).2 pr
  obtain ⟨Q, -, -, ⟨q⟩⟩ := down (.span {(p : R)}) (by simpa using pm)
  have := ArtinAllFields.RegularLocalRings.isDomain R
  obtain ⟨Z, -, -, ⟨z⟩⟩ := down ⊥ bot_le
  refine ⟨D, _, ‹_›, ‹_›, i, r, st.surj, h, fun m a d => ?_⟩
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at d ⊢
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 (q.ge (Q.mem_of_dvd (dvd_of_mul_right_dvd d) (by simpa using q.le)))
    rw [map_mul, map_natCast, mul_dvd_mul_iff_left fun c => pr.1 (z.ge (by simp [c]))] at d
    exact mul_dvd_mul_left _ (ih a d)

end ArtinAllFields.GaloisLifts.DirectSummands.SmoothStalks
