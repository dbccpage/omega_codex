import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Torus
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.GaloisPoints.Symmetries
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.FlagVector
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {R R' W A : Type} [CommRing R] [CommRing R'] [CommRing W] [CommRing A] {φ : W →+* A} {D : W → A}

theorem coord_of_height [IsLocalRing A] [IsNoetherianRing A] {ι : Type} [Fintype ι] {τ : ι → A} (e : Ideal.span (Set.range τ) = maximalIdeal A)
    (h : Fintype.card ι ≤ (maximalIdeal A).height) : IsCoord τ := by
  classical
  have K (s : Finset ι) : (Ideal.span (τ '' s)).spanFinrank ≤ s.card :=
    (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  refine ⟨.of_spanFinrank_maximalIdeal_le _ ?_, fun i => e.le (Ideal.subset_span ⟨i, rfl⟩), fun c m i u => ?_⟩
  · rw [← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 (le_trans (by simpa [e] using K .univ) h)
  have o j (a : j ∈ Finset.univ.erase i) : τ j ∈ Ideal.span (τ '' Finset.univ.erase i) ⊔ maximalIdeal A • maximalIdeal A :=
    Ideal.mem_sup_left (Ideal.subset_span ⟨j, a, rfl⟩)
  have : Ideal.span (τ '' Finset.univ.erase i) = maximalIdeal A := le_antisymm (e ▸ Ideal.span_mono (by simp)) <|
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) <| e.ge.trans <| Ideal.span_le.2 <|
      Set.range_subset_iff.2 fun j => by
        obtain ne | rfl := ne_or_eq j i
        · exact o j (by simpa)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq] at m
        exact (Ideal.unit_mul_mem_iff_mem _ u).1 ((Ideal.add_mem_iff_left _ (sum_mem fun k a => Ideal.mul_mem_left _ _ (o k a))).1 (Ideal.mem_sup_right m))
  exact ((this ▸ K _).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ i))).not_ge
    (Nat.cast_le.1 (h.trans (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')))

theorem coord_of_regular [IsLocalRing A] [IsNoetherianRing A] {ι : Type} [Fintype ι] {τ : ι → A} {I} (e : Ideal.span (Set.range τ) = I)
    (r : IsRegularLocalRing (A ⧸ I)) (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → Fintype.card ι ≤ P.height) : IsCoord τ := by
  have su := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalHom.of_surjective _ su
  have K (k : ℕ) (Q : Ideal (A ⧸ I)) (_ : Q.IsPrime) (l : k ≤ Q.height) : Fintype.card ι + k ≤ (Q.comap (Ideal.Quotient.mk I)).height := by
    induction k generalizing Q with
    | zero => exact h _ inferInstance (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
    | succ k ih =>
      have := mt (Ideal.height_le_iff (p := Q) (n := k)).2 fun c => k.not_succ_le_self (Nat.cast_le.1 (l.trans c))
      simp only [not_forall, not_lt] at this
      obtain ⟨q, pr, lt, l⟩ := this
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add (ih q pr l) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime ((Ideal.orderEmbeddingOfSurjective _ su).strictMono lt))
  obtain ⟨s, c, sp⟩ := (IsNoetherian.noetherian (maximalIdeal (A ⧸ I))).exists_span_finset_card_eq_spanFinrank
  obtain ⟨x, hx : _ ∘ x = _⟩ := su.comp_left (Subtype.val : s → _)
  refine (coord_of_height (τ := Sum.elim τ x) ?_ ?_).comp Sum.inl_injective <;> rw [← maximalIdeal_comap (Ideal.Quotient.mk I)]
  · rw [Set.Sum.elim_range, Ideal.span_union, e, ← Ideal.comap_map_quotientMk, Ideal.map_span, ← Set.range_comp, hx, ← sp]; simp
  · rw [Fintype.card_sum, Fintype.card_coe, c]
    exact K _ _ inferInstance (WithBot.coe_le_coe.1 (r.spanFinrank_maximalIdeal.trans maximalIdeal_height_eq_ringKrullDim.symm).le)

open IntermediateField Polynomial in
theorem mem_of_unramified {K : Type} [Field K] [CharP K p] (L : Subfield K) (pw : ∀ x, x ^ p ∈ L)
    (h : ∀ M : Subfield K, L ≤ M → Algebra.FormallyUnramified M K) (a : K) : a ∈ L := by
  by_contra ha
  obtain ⟨M, l, mx⟩ := zorn_le_nonempty₀ {M : Subfield K | a ∉ M} (fun c s ch y hy => ⟨sSup c, fun m =>
    let ⟨_, u, v⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 m; s u v, fun _ => le_sSup⟩) L ha
  have := h M l
  have : IsPurelyInseparable M K := (isPurelyInseparable_iff_pow_mem M p).2 fun x => ⟨1, ⟨_, l (pw x)⟩, by rw [pow_one]; rfl⟩
  have i (x : K) : IsIntegral M x := IsPurelyInseparable.isIntegral' M x
  have fin x := adjoin.finiteDimensional (i x)
  have rk (x : K) (hx : x ∉ M) : Module.finrank M M⟮x⟯ = p := by
    rw [adjoin.finrank (i x), ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime (p := p) (a := (⟨_, l (pw x)⟩ : M)) Fact.out
      fun y e => hx (frobenius_inj K p (a₁ := y) (a₂ := x) congr($e.1) ▸ y.2)) (by rw [map_sub, aeval_C, aeval_X_pow]; exact sub_self _)
      (monic_X_pow_sub_C _ (NeZero.ne p)), natDegree_X_pow_sub_C]
  have (x : K) : x ∈ M⟮a⟯ := by
    by_cases hx : x ∈ M
    · exact M⟮a⟯.algebraMap_mem ⟨x, hx⟩
    have : a ∈ M⟮x⟯ := by_contra fun c => hx (mx.2 (y := M⟮x⟯.toSubfield) c (fun y m => M⟮x⟯.algebraMap_mem ⟨y, m⟩) (mem_adjoin_simple_self M x))
    exact (eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 this) ((rk a mx.1).trans (rk x hx).symm)).ge (mem_adjoin_simple_self M x)
  have := Module.Finite.of_surjective M⟮a⟯.val.toLinearMap fun x => ⟨⟨x, this x⟩, rfl⟩
  have := Algebra.FormallyUnramified.isSeparable M K
  obtain ⟨y, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable M K a
  exact mx.1 y.2

theorem isFFinite [FFinite p R] [IsCNL W] {g : R →+* W} (h : PEtale p g) (hp : (p : W) ∈ maximalIdeal W) : FFinite p W := by
  suffices ∀ (K : Type) [Field K] [CharP K p] (ρ : W →+* K), Function.Surjective ρ → FFinite p K from
    have _ : CharP (ResidueField W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
    .of_complete (maximalIdeal W) (this _ _ residue_surjective)
  intro K _ _ ρ su
  obtain ⟨n, s, G⟩ := RelPerf.exists_gens (p := p) (A := R)
  let L := IntermediateField.adjoin (frobenius K p).fieldRange (Set.range fun i => ρ (g (s i)))
  have pw (x : K) : x ^ p ∈ L := L.algebraMap_mem ⟨_, x, rfl⟩
  have : FiniteDimensional (frobenius K p).fieldRange L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    .of_pow (NeZero.pos p) (isIntegral_algebraMap (R := (frobenius K p).fieldRange) (x := ⟨_, x, rfl⟩))
  have m r : ρ (g r) ∈ L := by
    obtain ⟨c, d, e⟩ := G r
    simp only [e, add_zero, _root_.map_add, _root_.map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_add, map_sum, map_pow]
    exact sum_mem fun i _ => mul_mem (pw _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have all := mem_of_unramified L.toSubfield pw fun M l => Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I sq x y e => by
    have := complete_of_nilpotent (I := I) ⟨2, sq⟩
    exact AlgHom.ext (su.forall.2 (RingHom.congr_fun (h.ext I (x := x.toRingHom.comp ρ) (y := y.toRingHom.comp ρ)
      (by rw [← map_natCast x, CharP.cast_eq_zero]; simp) (RingHom.ext fun r => (x.commutes ⟨_, l (m r)⟩).trans (y.commutes _).symm)
      fun w => Ideal.Quotient.eq.1 congr($e (ρ w)))))
  exact FFinite.iff_frobenius.2 ((RingHom.finite_algebraMap.2 (Module.Finite.of_surjective L.val.toLinearMap fun x => ⟨⟨x, all x⟩, rfl⟩)).comp
    (.of_surjective _ (frobenius K p).rangeRestrictField_bijective.2))

theorem fibre_regular [IsNoetherianRing R] [FFinite p R] [IsCNL W] {g : R →+* W} (h : PEtale p g) (hp : (p : W) ∈ maximalIdeal W) :
    IsRegularLocalRing (W ⧸ ((maximalIdeal W).comap g).map g) := by
  set P := (maximalIdeal W).comap g
  have : Nontrivial (W ⧸ P.map g) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top Ideal.map_comap_le)
  have su := Ideal.Quotient.mk_surjective (I := P.map g)
  have := isCNL_of_surjective_of_nontrivial _ su
  have := IsLocalHom.of_surjective _ su
  obtain ⟨l, e⟩ : ∃ l : FractionRing (R ⧸ P) →+* W ⧸ P.map g, l.comp (algebraMap _ _) = Ideal.quotientMap (P.map g) g Ideal.le_comap_map :=
    ⟨_, IsLocalization.lift_comp (M := nonZeroDivisors _) (by
      rintro ⟨⟨y⟩, a⟩
      exact IsUnit.map (Ideal.Quotient.mk (P.map g)) (x := g y) (by_contra fun c => nonZeroDivisors.ne_zero a (Ideal.Quotient.eq_zero_iff_mem.2 c)))⟩
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing (R ⧸ P)) (nonZeroDivisors (R ⧸ P))
  have := isFFinite h hp
  exact ((PEtale.of_comp (p := p) (g := l) (f := algebraMap (R ⧸ P) _) (e ▸ h.quotient P) .of_formallyEtale).regular_iff
    ((CollisionDescent.mem_max (Ideal.Quotient.mk (P.map g))).2 hp)).2 inferInstance

theorem der_etale [h : PComplete p A] {g : R →+* W} (et : PEtale p g) {d} (hd : d ∈ Der (φ.comp g) ∅) : ∃ D ∈ Der φ ∅, D ∘ g = d := by
  algebraize [g, φ, φ.comp g]
  have : IsAdicComplete (Ideal.span {(p : W)}) A := (IsAdicComplete.map_algebraMap_iff (S := A) _ _).1 (by simpa [Ideal.map_span] using h.out)
  obtain ⟨D, e, -⟩ := PEtale.derivation (B := W) et (Univ.toDer hd)
  exact ⟨D, ⟨D.map_add, D.leibniz, by simp⟩, funext e⟩

theorem der_quot {t : R} {f : R ⧸ Ideal.span {t} →+* A} {d} (hd : d ∈ Der (f.comp (Ideal.Quotient.mk _)) ∅) (h : d t = 0) :
    ∃ D ∈ Der f ∅, D ∘ Ideal.Quotient.mk _ = d := by
  refine ⟨Quotient.lift d fun a b e => ?_, ⟨by rintro ⟨a⟩ ⟨b⟩; exact hd.1 a b, by rintro ⟨a⟩ ⟨b⟩; exact hd.2.1 a b, by simp⟩, rfl⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 ((Submodule.quotientRel_def _).1 e)
  simp [eq_add_of_sub_eq e, hd.1, hd.2.1, h]

theorem der_pow (h : D ∈ Der φ ∅) (I : Ideal W) (k : ℕ) : ∀ x ∈ I ^ (k + 1), D x ∈ I.map φ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b x y => h.1 a b ▸ add_mem x y
    rw [h.2.1]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.map_pow φ I _ ▸ Ideal.mem_map_of_mem _ ha))
      (pow_succ' (I.map φ) k ▸ Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb) (ih a ha))

def vec (h : D ∈ Der φ ∅) : W →+* DualNumber A :=
  .mk' ⟨⟨fun y => inl (φ y) + inr (D y), by simp [show D 1 = 0 by simpa using h.2.1 1 1]⟩, fun x y => by ext <;> simp [h.2.1, mul_comm]⟩
    fun x y => by ext <;> simp [h.1]
@[simp] theorem fst_vec (h : D ∈ Der φ ∅) (y) : (vec h y).fst = φ y := add_zero _
@[simp] theorem snd_vec (h : D ∈ Der φ ∅) (y) : (vec h y).snd = D y := zero_add _

variable {E : ImagQuad p} {F : Fld E} {O B : Type} [CommRing O] [IsCoef p O] [CommRing B] {T : F.Lev} {n : ℕ} {b : Frame F}

open Polynomial in
theorem reflect [IsCNL R] [IsCNL A] [IsLocalRing W] [IsLocalHom φ] {P : GPt F n R} (hP : IsLocPt b T P) (hT : T.IsDeep) {f : R →+* W} {α : Root F n}
    (h : D ∈ Der φ ∅) (hp : (p : A) ∈ maximalIdeal A) (root : P.rootIdeal α ≤ RingHom.ker (φ.comp f))
    (m : P.map (D ∘ f) = (P.map (φ.comp f)).flagVec α) (dδ : ∀ g ∈ Dec α.v, ∃ c : A, ∀ i, D (f (P.δ α.v i g)) = rootVec α.i α.k i • c)
    (sep : ∀ w ∈ T.primes, Deep w → (P.map f).Sep w) {δ : Pt O (T.Tor (n + 1)) B} (et : PEtale p δ) {g : B →+* W} {ι : O →+* R}
    (hx : P.ToTorus b T ι f (δ.map g)) (ho : (P.map f).InOrder T (δ.map g).chr (maximalIdeal W)) {s : B →+* B}
    (hs : δ.map s = δ.pull (T.perm ⟨α.v, α.wild.mem T⟩ (Equiv.swap α.j.castSucc α.j.succ))) (res : ∀ y, g (s y - y) ∈ maximalIdeal W) :
    ((vec h).comp g).comp s = (vec (neg_mem h)).comp g := by
  have fin : Module.Finite A (DualNumber A) := inferInstanceAs (Module.Finite A (A × A))
  have := IsNoetherianRing.of_finite A (DualNumber A)
  have : IsLocalHom (fstHom A A A).toRingHom := ⟨fun _ => isUnit_iff_isUnit_fst.2⟩
  have := (fstHom A A A).toRingHom.domain_isLocalRing
  have mx (y : DualNumber A) : y ∈ maximalIdeal _ ↔ y.fst ∈ maximalIdeal A := isUnit_iff_isUnit_fst.not
  have hp' := (mx p).2 hp
  have near y y' : vec h y - vec (neg_mem h) y' ∈ maximalIdeal _ ↔ y - y' ∈ maximalIdeal W := by rw [mx, fst_sub, fst_vec, fst_vec, ← map_sub, CollisionDescent.mem_max]
  have c y := (near _ _).2 (map_sub g _ _ ▸ res y)
  refine et.ext (maximalIdeal _) (Ideal.le_radical hp') ?_ c
  refine Pt.ext_of_sub_mem (x := ((δ.map s).map g).map (vec h)) (y := (δ.map g).map (vec (neg_mem h))) _ hp' (fun _ => c _) ?_
  rw [hs, ← Pt.map_pull]
  generalize δ.map g = x at *
  have z {y} (e : D y = 0) : vec h y = vec (neg_mem h) y := by ext <;> simp [e]
  have et : ((P.map f).map (vec h)).t = ((P.map f).map (vec (neg_mem h))).t := funext fun j => z congr(($m).t j)
  have ex : ((P.map f).map (vec h)).x = ((P.map f).map (vec (neg_mem h))).x := funext fun x =>
    El.ext (Matrix.ext fun j l => z congr((($m).x x).y j l)) (funext fun j => z congr((($m).x x).e j))
  have ch := (hx.chars hP.p_mem).1
  refine MonoidHom.pi_ext fun i a => ?_
  change Pt.chr _ (T.emb i a) = Pt.chr _ (T.emb i a)
  rw [← T.prod_incl_proj a, _root_.map_prod, _root_.map_prod, _root_.map_prod]
  refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ => Units.ext ?_
  obtain ⟨γ, hγ, e⟩ := CollisionDescent.exists_loc (S := T) (T.proj ⟨w, hw⟩ a)
  rw [e, Pt.coe_chr_map, Pt.coe_chr_map, Pt.chr_pull, CollisionDescent.perm_loc]
  dsimp only at hγ ⊢
  split_ifs with ne
  · subst ne
    obtain ⟨c, dδ⟩ := dδ γ hγ
    have e : φ (f _) = φ (f _) := (RingHom.sub_mem_ker_iff (φ.comp f)).1 (root (Ideal.subset_span (.inl ⟨γ, hγ, rfl⟩)))
    have ne : α.j.castSucc ≠ α.j.succ := Fin.castSucc_lt_succ.ne
    rw [ch.wild _ α.wild γ hγ, ch.wild _ α.wild γ hγ, GPt.δ_map, GPt.δ_map, Equiv.swap_apply_def]
    unfold Root.i Root.k at e dδ
    ext <;> simp only [fst_vec, snd_vec, Pi.neg_apply, dδ]
    · clear * - e; split_ifs at e ⊢ <;> simp_all
    · clear * - ne; have := ne.symm; split_ifs <;> simp_all [rootVec]
  obtain wi | d := hT _ (T.mem_primes.1 hw)
  · have ek : ((P.map f).map (vec h)).k w = ((P.map f).map (vec (neg_mem h))).k w :=
      Matrix.ext fun j l => z (by simpa [GPt.flagVec, ne] using congr(($m).k w j l))
    rw [ch.wild w wi γ hγ, ← GPt.δ_map, ← GPt.δ_map, GPt.δ, GPt.loc, et, ex, ek]; rfl
  have eφ : vec h (CollisionDescent.rt x w i) = vec (neg_mem h) (CollisionDescent.rt x w i) := by
    have r (k : W →+* DualNumber A) : (((P.map f).map k).mat (frob w)).charpoly = ∏ i, (X - Polynomial.C (k (CollisionDescent.rt x w i))) := by
      rw [GPt.mat_map, Matrix.charpoly_map, ch.roots w hw d]; simp [Polynomial.map_prod, CollisionDescent.rt]
    refine CollisionDescent.eq_root (r := fun i => vec (neg_mem h) (CollisionDescent.rt x w i)) (Finset.mem_univ i) ?_ fun l _ ne e => ?_
    · rw [← r, GPt.mat, ← et, ← ex, ← GPt.mat, r, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · exact (Ideal.Quotient.eq (I := maximalIdeal W)).1 ((Ideal.Quotient.eq.2 (ho w hw d i)).symm.trans
        ((Ideal.Quotient.eq.2 ((near _ _).1 (Ideal.Quotient.eq.1 e))).trans (Ideal.Quotient.eq.2 (ho w hw d l)))) (sep w hw d ne.symm)
  let η := ((x.map (vec h)).chr / (x.map (vec (neg_mem h))).chr).comp (T.emb i).toMonoidHom
  have k a : η a = 1 ↔ vec h (x.chr (T.emb i a)) = vec (neg_mem h) (x.chr (T.emb i a)) := div_eq_one.trans Units.ext_iff
  have := complete_of_finite (I := maximalIdeal A) inferInstance (RingHom.finite_algebraMap.2 fin)
  have sm : Pt.Small p η := .of_radical ((maximalIdeal A).map (algebraMap A _)) (Ideal.le_radical (Ideal.mem_map_of_mem (algebraMap A (DualNumber A)) hp)) fun a => by
    have : (η a).1.fst = 1 := by
      simp only [η, MonoidHom.comp_apply, MonoidHom.div_apply]
      rw [div_eq_mul_inv, ← map_inv, Units.val_mul, Pt.coe_chr_map, Pt.coe_chr_map, fst_mul, fst_vec, fst_vec, ← _root_.map_mul]; simp
    exact Ideal.radical_mono bot_le (isNilpotent_iff_isNilpotent_fst.2 (by simp [this]))
  have := fun a b => CollisionDescent.chr_loc_eq_one (Pt.ofChr (((vec h).comp f).comp ι) η) d a b hγ
  simp only [Pt.chr_ofChr _ sm, k] at this
  refine this ?_ eφ
  have eη a : vec h ((P.map f).η w a) = vec (neg_mem h) ((P.map f).η w a) := z congr(($m).η w a)
  unfold CollisionDescent.rt at eφ
  simp only [ch.chart w hw d, _root_.map_add, _root_.map_sum, _root_.map_mul, _root_.map_pow, _root_.map_sub, _root_.map_one, eφ, eη]

end ArtinAllFields.EisensteinContinuation₃.WildCollision.FlagVector
